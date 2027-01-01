#!/usr/bin/env python3
"""Break what each gate guards, in disposable copies, and check that the gate refuses it.

`check_gate_controls.py [GROUP...]` runs the groups named, or every group when none is named. A
document group runs its gate on the clean copy first, which must pass, then on one mutation at a
time: each must exit 1 and name its intended failure, since a crash or an unrelated failure is not
evidence. `formal` does the same to `check_formal.sh` and the axiom gate, and `consumer` builds a
project that requires `tools/formal`. The last three groups are programs of their own.

Run `check_formal.sh` first, under `nix develop`: the copies read what it wrote.
"""

import base64
from contextlib import contextmanager
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent


def replace_once(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"control needs exactly one {old!r} in {path.name}")
    path.write_text(text.replace(old, new))


def text_control(file, old, new):
    return lambda root: replace_once(root / file, old, new)


def psbt_control(kind):
    def mutate(root):
        path = root / "08-wire-contract.md"
        text = path.read_text()
        start = text.index("**WIR-7**")
        match = re.search(r"```json\n(.*?)\n```", text[start:], re.S)
        doc = json.loads(match.group(1))
        binary = base64.b64decode(doc["spend"]["spend"])
        if kind == "truncated":
            binary = binary[:-1]
        elif kind == "trailing":
            binary += b"\x00"
        elif kind == "duplicate":
            # WIR-7's single global key/value has a one-byte transaction length.
            end = 8 + binary[7]
            binary = binary[:end] + binary[5:end] + binary[end:]
        elif kind == "transaction":
            # The unsigned transaction's first CompactSize is its input count.
            binary = binary[:12] + b"\xfc" + binary[13:]
        elif kind == "compact":
            binary = binary[:5] + b"\xfd\x01\x00" + binary[6:]
        else:
            raise ValueError(f"unknown mutation {kind}")
        doc["spend"]["spend"] = base64.b64encode(binary).decode()
        text = text[:start + match.start(1)] + json.dumps(doc) + text[start + match.end(1):]
        path.write_text(text)
    return mutate


def corrupt_node_key(root):
    path = root / "tools/protocol-vectors.json"
    doc = json.loads(path.read_text())
    secret = doc["node_key"]["parent_secret"]
    doc["node_key"]["parent_secret"] = ("0" if secret[0] != "0" else "1") + secret[1:]
    path.write_text(json.dumps(doc, indent=2) + "\n")


def corrupt_node_key_channel(root):
    path = root / "tools/protocol-vectors.json"
    doc = json.loads(path.read_text())
    secret = doc["node_key"]["channel_secret"]
    doc["node_key"]["channel_secret"] = ("0" if secret[0] != "0" else "1") + secret[1:]
    path.write_text(json.dumps(doc, indent=2) + "\n")


def corrupt_descriptor(root):
    path = root / "tools/protocol-vectors.json"
    doc = json.loads(path.read_text())
    entry = doc["descriptor_manifest"]["descriptors"][0]
    text = entry["canonical"]
    entry["canonical"] = text[:-1] + ("q" if text[-1] != "q" else "p")
    path.write_text(json.dumps(doc, indent=2) + "\n")


def corrupt_sealed_field(field):
    """A sealed value is only uniform because MAN-2 covers it (F50, F15)."""
    def mutate(root):
        path = root / "tools/protocol-vectors.json"
        doc = json.loads(path.read_text())
        doc["descriptor_manifest"]["manifest"][field] += 1
        path.write_text(json.dumps(doc, indent=2) + "\n")
    return mutate


def remove_fenced_vectors(root):
    pattern = re.compile(r"^```vector\s*\n.*?^```\s*\n?", re.M | re.S)
    removed = 0
    for path in list(root.glob("*.md")) + list((root / "docs/adr").glob("*.md")):
        text, count = pattern.subn("", path.read_text())
        if count:
            path.write_text(text)
            removed += count
    if not removed:
        raise ValueError("control needs published fenced vectors to remove")


def appended(file, text):
    def mutate(root):
        path = root / file
        path.write_text(path.read_text() + text)
    return mutate


def vector_control(edit):
    """Edit the published vectors through their parsed form."""
    def mutate(root):
        path = root / "tools/protocol-vectors.json"
        doc = json.loads(path.read_text())
        edit(doc)
        path.write_text(json.dumps(doc, indent=2) + "\n")
    return mutate


def index_row(decl, req):
    """A tagged declaration the documents do not know; the formal group plants a real one."""
    return appended("tools/formal/.lake/index.jsonl",
                    json.dumps({"req": req, "decl": decl, "kind": "def", "axioms": []}) + "\n")


def renumber(root):
    """Delete one requirement and leave no trace of it: a gap in its namespace."""
    path = root / "00-overview.md"
    text = path.read_text()
    last = max(int(n) for n in re.findall(r"^\*\*OVR-(\d+)\*\*", text, re.M))
    path.write_text(text + f"\n**OVR-{last + 2}** A requirement that skips a number.\n")


def swap_copy(root):
    """One copy made unrecognisable and a valid one added in the same file: the per-file hit
    count is unchanged, so only the shape scan can see it."""
    path = root / "docs/gates.md"
    replace_once(path, "`POL-20`'s `(2 − 1/t)`", "`POL-20`'s `(3 − one/t)`")
    path.write_text(path.read_text() + "\nThe coefficient is `(2 − 1/t)`.\n")


def untagged_value(root):
    path = root / "tools/formal/.lake/values.jsonl"
    path.write_text(path.read_text() + json.dumps(
        {"decl": "S25.Nowhere.stray", "req": "CHN-4", "part": "", "value": "1"}) + "\n")


def corrupt_witness_weight(field):
    def mutate(root):
        path = root / "tools/protocol-vectors.json"
        doc = json.loads(path.read_text())
        if field == "shape_table":
            doc["witness_weight"]["shape_table"][3]["max_witness_weight_per_input"] -= 1
        elif field == "drop_row":
            del doc["witness_weight"]["shape_table"][3]
        elif field == "worked":
            doc["witness_weight"]["worked_transaction"]["maximum_finalized_vsize"] -= 1
        else:
            doc["witness_weight"][field] -= 1
        path.write_text(json.dumps(doc, indent=2) + "\n")
    return mutate


IDS = [
    ("a dangling citation", appended("00-overview.md", "\nA citation to `DOM-9999`, which does not exist.\n"),
     "DANGLING: ['DOM-9999']"),
    ("a duplicate identifier", appended("00-overview.md", "\n**OVR-1** A second definition.\n"), "DUPES: [('OVR-1', '00-overview.md', '00-overview.md')]"),
    ("a skipped number", renumber, "NUMBER GAPS: {'OVR': ["),
    ("an ADR that does not exist", appended("00-overview.md", "\nSee `ADR-9999`.\n"), "BAD ADR REFS: ['9999'"),
    ("a withdrawn id cited as current", appended("05-duress-and-lockdown.md", "\nThe rung is chosen by `DUR-26`.\n"),
     "WITHDRAWN IDS CITED AS CURRENT: [('05-duress-and-lockdown.md', 'DUR-26'"),
    ("a withdrawn id defined again", appended("05-duress-and-lockdown.md", "\n**DUR-26** A reused number.\n"),
     "WITHDRAWN IDS DEFINED AGAIN: ['DUR-26'"),
    ("a tag naming an undefined id", index_row("S25.bogus", "CHN-9999"),
     "TAGS NAMING UNDEFINED IDS: [('S25.bogus', 'CHN-9999')]"),
    ("a tag naming a withdrawn id", index_row("S25.ladder", "CHN-16"),
     "TAGS NAMING UNDEFINED IDS: [('S25.ladder', 'CHN-16')]"),
    ("an undefined id in the proof record", appended("docs/research/proof-boundaries.md", "\nSee `DOM-9999`.\n"),
     "DANGLING: ['DOM-9999']"),
]


OBLIGATIONS = [
    ("a duty its target never mentions", appended("00-overview.md",
        "\n**OVR-9998** The node `DOM-1` MUST record `a_column_dom1_never_mentions`.\n"),
     "orphaned obligation(s)"),
]


COVERAGE = [
    ("a requirement no item exercises", appended("00-overview.md", "\n**OVR-9998** A requirement with no item.\n"),
     "exceeds baseline"),
]


# Each is an edit to an OWNING sentence or one of its copies; the copies gate reads the figure back
# and compares it to what the declaration emits (ADR-0023 decision 5).
COPIES = [
    ("registration expiry refusal", text_control("04-spend-lifecycle.md",
        "refusing `EXPIRY_TOO_SHORT` / `commitment_expiry` as a registration refusal",
        "refusing `PSBT_INCONSISTENT` / `candidate_identity` as a registration refusal"),
     "SPN-30 missing the text S25.Render.retestSentence"),
    ("timelock value", text_control("02-onchain-contract.md", "MUST be `older(4224679)`", "MUST be `older(4224680)`"), "CHN-4 publishes 4224680 where S25.Figures.defaultNSequence emits 4224679"),
    ("timelock copy in CHN-8", text_control("02-onchain-contract.md", "an `older` other than `4224679`", "an `older` other than `4224678`"), "CHN-8 publishes 4224678"),
    ("timelock days", text_control("02-onchain-contract.md", "that is 180 days", "that is 181 days"), "CHN-4 publishes 181 where S25.Figures.defaultDays emits 180"),
    ("a zero-unit recovery lock", text_control("02-onchain-contract.md", "1 ≤ units ≤ 65535", "0 ≤ units ≤ 65535"), "CHN-4 publishes 0 where S25.Figures.minUnits emits 1"),
    ("missing owner", text_control("02-onchain-contract.md", "**CHN-4**", "**CHN-404**"), "missing CHN-4"),
    ("unrecognised owner wording", text_control("02-onchain-contract.md", "that is 180 days", "that is six months"), "CHN-4: cannot parse"),
    ("federation shape", text_control("02-onchain-contract.md", "up to 8-of-15", "up to 8-of-14"), "CHN-2 publishes 14 where S25.Figures.maxN emits 15"),
    ("shape formula", text_control("02-onchain-contract.md", "`t ≥ 2` and exactly `n = 2t − 1`", "`t ≥ 2` and exactly `n = 3t − 1`"), "CHN-2 publishes 3 where S25.Figures.coefficient emits 2"),
    ("shape formula copy in CHN-34", text_control("02-onchain-contract.md", "production shape `n = 2t − 1` (`CHN-2`)", "production shape `n = 2t − 2` (`CHN-2`)"), "CHN-34 publishes 2 where S25.Figures.offset emits 1"),
    ("admission coefficient", text_control("03-policy-checks.md", "`(2 − 1/t)`", "`(3 − 1/t)`"), "03-policy-checks.md publishes 3 where Figures.upperMultiple emits [2]"),
    ("freshness width", text_control("06-node-channel.md", "`timestamp ∈ [now − 300, now + 60]`", "`timestamp ∈ [now − 301, now + 60]`"), "NCH-12 publishes 301 where S25.Figures.past emits 300"),
    ("freshness copy in WIR-16", text_control("08-wire-contract.md", "| freshness window | `[now − 300, now + 60]` seconds |", "| freshness window | `[now − 300, now + 61]` seconds |"), "WIR-16 publishes 61 where S25.Figures.future emits 60"),
    ("Spend padding", text_control("06-node-channel.md", "`}` to `S + 912` for", "`}` to `S + 911` for"), "NCH-21 publishes 911 where S25.Figures.spendPad emits 912"),
    ("effect queue bound", text_control("11-state-and-persistence.md", "bounded at 64 MiB", "bounded at 65 MiB"), "STO-16 publishes 65 where S25.Limits.outboxMiB emits 64"),
    ("lineage edges", text_control("11-state-and-persistence.md", "ancestor transactions and 16,384 edges", "ancestor transactions and 16,385 edges"), "STO-7 publishes 16385 where S25.Figures.maxEdges emits 16384"),
    ("guardian key width", text_control("09-manifest-config-ceremony.md", "as 32 bytes (256 bits)", "as 32 bytes (255 bits)"), "MAN-16 publishes 255 where S25.Figures.keyBits emits 256"),
    ("PIN digest passes", text_control("09-manifest-config-ceremony.md", "`t = 3` passes", "`t = 2` passes"), "MAN-21 publishes 2 where S25.Figures.slotPasses emits 3"),
    ("PIN digest parallelism", text_control("09-manifest-config-ceremony.md", "parallelism `p = 4`", "parallelism `p = 1`"), "MAN-21 publishes 1 where S25.Figures.slotLanes emits 4"),
    ("settled depth copy in ADR-0024", text_control("docs/adr/0024-the-wallet-import-settles-ten-blocks-below-the-scan.md", "The settled depth is 10 blocks", "The settled depth is 11 blocks"), "0024-the-wallet-import-settles-ten-blocks-below-the-scan.md publishes 11 where S25.Figures.settledDepth emits 10"),
    ("delta window copy in ADR-0024", text_control("docs/adr/0024-the-wallet-import-settles-ten-blocks-below-the-scan.md", "carry the cache 32 blocks further", "carry the cache 33 blocks further"), "0024-the-wallet-import-settles-ten-blocks-below-the-scan.md publishes 33 where S25.Figures.deltaWindow emits 32"),
    # Restatements away from the owner, caught by the corpus-wide scan.
    ("shape formula copy in DOM-8", text_control("01-domain-model.md", "exactly `n = 2t − 1` members", "exactly `n = 2t − 2` members"), "01-domain-model.md publishes 2 where Figures.offset emits [1]"),
    ("timelock figures copy in CNF-6", text_control("15-conformance-checklist.md", "`4224679 = 30375 | (1 << 22)`", "`4224679 = 30376 | (1 << 22)`"), "15-conformance-checklist.md publishes 30376 where Figures.defaultUnits emits [30375]"),
    ("encoded value in CNF-6's equation", text_control("15-conformance-checklist.md", "`4224679 = 30375 | (1 << 22)`", "`4224680 = 30375 | (1 << 22)`"), "15-conformance-checklist.md publishes 4224680 where Figures.defaultNSequence emits [4224679]"),
    ("days copy in CNF-6", text_control("15-conformance-checklist.md", "is a time-based relative lock of 180\n      days;", "is a time-based relative lock of 181\n      days;"), "15-conformance-checklist.md publishes 181 where Figures.defaultDays emits [180]"),
    ("freshness copy in CNF-61", text_control("15-conformance-checklist.md", "An envelope one second outside `[now − 300, now + 60]`", "An envelope one second outside `[now − 300, now + 61]`"), "15-conformance-checklist.md publishes 61 where Figures.future emits [60]"),
    ("inequality-form shape copy in MAN-9", text_control("09-manifest-config-ceremony.md", "n ≠ 2t − 1", "n ≠ 2t − 2"), "09-manifest-config-ceremony.md publishes 2 where Figures.offset emits [1]"),
    ("node limit copy in CNF-79", text_control("15-conformance-checklist.md", "`t ≥ 2, n = 2t − 1, n ≤ 15`", "`t ≥ 2, n = 2t − 1, n ≤ 16`"), "15-conformance-checklist.md publishes 16 where Figures.nodeLimit emits [15]"),
    ("coefficient copy in the gate guide", text_control("docs/gates.md", "`POL-20`'s `(2 − 1/t)`", "`POL-20`'s `(3 − 1/t)`"), "gates.md publishes 3 where Figures.upperMultiple emits [2]"),
    ("a copy with a wrong operand", text_control("docs/gates.md", "`POL-20`'s `(2 − 1/t)`", "`POL-20`'s `(2 − 2/t)`"), "gates.md publishes 2 where Figures.c0Numerator emits [1]"),
    ("a copy that stops matching", text_control("docs/gates.md", "`POL-20`'s `(2 − 1/t)`", "`POL-20`'s `(2 − one/t)`"), "stopped matching: {'docs/gates.md': (1, 0)}"),
    ("a malformed copy swapped for a valid one in the same file", swap_copy, "gates.md carries '(3 − one/t)', shaped like \\((\\d+) − (\\d+)/t\\) but not matching it"),
    ("a malformed new copy", text_control("00-overview.md", "**OVR-11** Covenants are out of scope.", "**OVR-11** Covenants are out of scope; the coefficient is `(2 − 2/t)`."), "00-overview.md publishes 2 where Figures.c0Numerator emits [1]"),
    ("a new copy without the baseline", text_control("00-overview.md", "**OVR-11** Covenants are out of scope.", "**OVR-11** Covenants are out of scope; the federation is `n = 2t − 1`."), "new copies found, not recorded"),
    ("equality turned into a refusal in DOM-8", text_control("01-domain-model.md", "exactly `n = 2t − 1` members", "exactly `n ≠ 2t − 1` members"), "copies of n = (\\d+)t − (\\d+) stopped matching"),
    ("an example lock without its type flag", text_control("08-wire-contract.md", "older(4224679),multi(2,03c6e0d5", "older(30375),multi(2,03c6e0d5"), "08-wire-contract.md publishes 30375 where Figures.defaultNSequence emits [4224679]"),
    ("default combine slack", text_control("09-manifest-config-ceremony.md", "| `combine_slack_secs` | u64 | no | 180 | no |", "| `combine_slack_secs` | u64 | no | 60 | no |"), "MAN-7 publishes 60 where S25.Figures.defaultCombineSlack emits 180"),
    ("standard wait", text_control("09-manifest-config-ceremony.md", "**standard wait** of 21600 seconds", "**standard wait** of 3600 seconds"), "MAN-27 publishes 3600 where S25.Figures.standardWait emits 21600"),
    ("standard wait in the checklist", text_control("15-conformance-checklist.md", "21600 for what is missing", "3600 for what is missing"), "15-conformance-checklist.md publishes 3600 where S25.Figures.standardWait emits 21600"),
    ("least commitment age at the defaults", text_control("09-manifest-config-ceremony.md", "refuses one below 21780 seconds", "refuses one below 21600 seconds"), "MAN-27 publishes 21600 where S25.Figures.standardAge emits 21780"),
    ("quiet time at the defaults", text_control("docs/adr/0039-one-standard-wait-of-six-hours.md", "floor of 21540 seconds", "floor of 21600 seconds"), "0039-one-standard-wait-of-six-hours.md publishes 21600 where S25.Figures.standardFloor emits 21540"),
    ("default export window length", text_control("09-manifest-config-ceremony.md", "which is 120 seconds long", "which is 121 seconds long"), "MAN-7 publishes 121 where S25.Figures.defaultExportWindow emits 120"),
    ("export interval copy in DUR-38", text_control("05-duress-and-lockdown.md", "defaults it is `(T + 60, T + 180]`", "defaults it is `(T + 60, T + 60]`"), "05-duress-and-lockdown.md publishes 60 where Figures.defaultCombineSlack emits [180]"),
    ("export interval copy in CNF-171", text_control("15-conformance-checklist.md", "`(T + 60, T + 180]`: a finalized", "`(T + 61, T + 180]`: a finalized"), "15-conformance-checklist.md publishes 61 where Figures.defaultDeliveryHorizon emits [60]"),
    ("default slack copy in ADR-0031", text_control("docs/adr/0031-multi-host-mtls-and-cpfp-defaults.md", "rises from 60 to 180", "rises from 60 to 120"), "0031-multi-host-mtls-and-cpfp-defaults.md publishes 120 where S25.Figures.defaultCombineSlack emits 180"),
    ("emitted value with no tagged declaration", untagged_value, "emitted value S25.Nowhere.stray is not a tagged declaration"),
]


GATES = "<!-- formal: S25.Render.spn5Gates -->"
CHECKS = "<!-- formal: S25.Render.api14Checks -->"
TIMELINE = "docs/adr/0014-hot-spend-bound.md"
TRACE = "docs/adr/0023-a-formalized-clause-lives-in-lean-and-the-markdown-renders-it.md"
# Each is a hand edit inside or around a rendered region; the regions gate diffs it against the
# declaration. SPN-5's decided columns are a `match` region, so a flipped cell names its column.
REGIONS = [
    ("a check string changed in API-14", text_control("07-node-api.md", "| `EXPIRY_TOO_SHORT` | `delivery_horizon` |", "| `EXPIRY_TOO_SHORT` | `expiry_horizon` |"), "S25.Render.api14Checks drifted"),
    ("a row dropped from API-14", text_control("07-node-api.md", "| `REFRESH_FEE_EXCEEDS_CAP` | `refresh_fee_cap` |\n", ""), "S25.Render.api14Checks drifted"),
    ("a heading between API-14 and its table", text_control("07-node-api.md", "\n" + CHECKS, "\n## An unrelated section\n\n" + CHECKS), "is tagged API-14 but sits in None"),
    ("gate 13 no longer staging", text_control("04-spend-lifecycle.md", "| `consumed` | `yes` | `yes` |\n| 14 |", "| `consumed` | `yes` | `no` |\n| 14 |"), "spn5Gates: row 15, column 6: declaration says ['`yes`'], document says ['`no`']"),
    ("gate 14 renumbered", text_control("04-spend-lifecycle.md", "| 14 | PIN attempt budget", "| 41 | PIN attempt budget"), "spn5Gates: row 16, key column: expected ['14'] in order, document has ['41']"),
    ("an unknown declaration", text_control("04-spend-lifecycle.md", GATES, GATES.replace("Gates", "Gate")), "which the declarations do not emit"),
    # Records written before Protocol v2 keep the regions v1 rendered, by digest.
    ("the frozen ADR-0014 timeline", text_control(TIMELINE, "| 141 | Second `fire_at` reached", "| 142 | Second `fire_at` reached"), "differs from its recorded text"),
    ("the frozen ADR-0023 trace", text_control(TRACE, "0000050000000264000000", "0000050000000264000001"), "differs from its recorded text"),
]


FIXTURES = [
    ("truncated PSBT", psbt_control("truncated"), "truncated PSBT"),
    ("PSBT trailing byte", psbt_control("trailing"), "trailing bytes"),
    ("duplicate PSBT map key", psbt_control("duplicate"), "duplicate PSBT map key"),
    ("nonminimal CompactSize", psbt_control("compact"), "noncanonical CompactSize"),
    ("malformed unsigned transaction", psbt_control("transaction"), "truncated PSBT field or unsigned transaction"),
    # A descriptor string smuggles keys and a checksum past every field-name check (F50).
    ("bad descriptor checksum", text_control("08-wire-contract.md", "))))#6rzn6n8d", "))))#6rzn6n8e"), "does not verify"),
    ("off-curve descriptor key", text_control("08-wire-contract.md", "multi(2,02531fe6068134503d2723133227c867ac8fa6c83c537e9a44c3c5bdbdcb1fe337", "multi(2,03b0a1c2d3e4f5061728394a5b6c7d8e9fa0b1c2d3e4f5061728394a5b6c7d8e9f"), "not a point on secp256k1"),
    # A fingerprint beginning with 02 is not a compressed key (WIR-13's positive fixture),
    # but skipping its origin must not hide a malformed or off-curve key immediately after it.
    ("short key after origin", text_control("08-wire-contract.md", "multi(2,02531fe6068134503d2723133227c867ac8fa6c83c537e9a44c3c5bdbdcb1fe337", "multi(2,[02e62151/0']02531f"), "not 66 lowercase hex"),
    ("off-curve key after origin", text_control("08-wire-contract.md", "multi(2,02531fe6068134503d2723133227c867ac8fa6c83c537e9a44c3c5bdbdcb1fe337", "multi(2,[02e62151/0']03b0a1c2d3e4f5061728394a5b6c7d8e9fa0b1c2d3e4f5061728394a5b6c7d8e9f"), "not a point on secp256k1"),
    ("non-canonical node order", text_control("08-wire-contract.md", "multi(2,02531fe6068134503d2723133227c867ac8fa6c83c537e9a44c3c5bdbdcb1fe337,031b84c5", "multi(2,03b8039cfb1e7998e2bcc12b50abffbbadffe815486af0b82c118d0f62e35863ed,031b84c5"), "not in ascending order"),
    ("malformed pubkey field", text_control("08-wire-contract.md", "{\"node_id\": 0, \"signing_pubkey\": \"031b84c5567b126440995d3ed5aaba0565d71e1834604819ff9c17f5e9d5dd078f\"", "{\"node_id\": 0, \"signing_pubkey\": \"031b84c5567b126440995d3ed5aaba0565d71e1834604819ff9c17f5e9d5dd07\""), "must be a 33-byte compressed pubkey"),
    ("off-curve pubkey field", text_control("08-wire-contract.md", "{\"node_id\": 0, \"signing_pubkey\": \"031b84c5567b126440995d3ed5aaba0565d71e1834604819ff9c17f5e9d5dd078f\"", "{\"node_id\": 0, \"signing_pubkey\": \"03b0a1c2d3e4f5061728394a5b6c7d8e9fa0b1c2d3e4f5061728394a5b6c7d8e9f\""), "not a point on secp256k1"),
    # WIR-13/WIR-14 once carried an extended key that decoded to 63 bytes (F50).
    ("truncated extended key", text_control("08-wire-contract.md", "tpubD8THQQqNN2prHGuUY7SvJNtYhe4tpvS4ugBTMhnatHWJxod8MVTnPqnAX7xvFZdzKUkzxXLxVbNqgTj2TnmL8uiXi7DBnt8FNqtxzeYmeaR/*)\"\n  ],", "tpubD8THQQqNN2prHGuUY7SvJNtYhe4tpvS4ugBTMhnatHWJxod8MVTnPqnAX7xvFZdzKUkzxXLxVbNqgTj2TnmL8uiXi7DBnt8FNqtxzeYmea/*)\"\n  ],"), "Base58Check"),
    ("a ceremony input recovery key off the curve", text_control("08-wire-contract.md", '"039fc64f0580c29f0d71d350d1cb845b1478af03184d14b35c14f8e1c125e17b14"', '"039fc64f0580c29f0d71d350d1cb845b1478af03184d14b35c14f8e1c125e17b15"'), "recovery_pubkeys is not a point on secp256k1"),
]
FIXTURES += [
    ("a ladder member in a Spend", text_control("08-wire-contract.md", '{"spend": {"spend": ', '{"spend": {"escape_bumps": [], "spend": '), "member 'escape_bumps' is not in the revision 5 schema"),
    ("a retired guardian field in the ceremony input", text_control("08-wire-contract.md", '"user_pubkey": "03fc5e2f', '"pin_normal_hash": "x", "user_pubkey": "03fc5e2f'), "member 'pin_normal_hash' is a retired guardian field"),
    ("an envelope at revision 4", text_control("08-wire-contract.md", '{"msg_type": "partial", "protocol_version": 5', '{"msg_type": "partial", "protocol_version": 4'), "protocol_version 4 is not the current revision 5"),
    # OPS-23 names descriptor-backup.json's members; a reader following it refuses any other spelling (bps-ybzt).
    ("a descriptor backup whose member is `descriptor`", text_control("08-wire-contract.md", '{"vault_descriptor": "wsh(or_i(and_v(v:pk(03a0434d', '{"descriptor": "wsh(or_i(and_v(v:pk(03a0434d'), "missing ['vault_descriptor'], unknown ['descriptor'] (OPS-23)"),
    ("a descriptor backup with an extra member", text_control("08-wire-contract.md", '"network": "bitcoin"}\n```', '"network": "bitcoin", "wallet_id": "6c675667d48f3d9025463d26b08cc534bc536bf3d6431f9514bdb36afcad757e"}\n```'), "missing [], unknown ['wallet_id'] (OPS-23)"),
    ("a descriptor backup without a network", text_control("08-wire-contract.md", '#tmgp6ygh", "network": "bitcoin"}', '#tmgp6ygh"}'), "missing ['network'], unknown [] (OPS-23)"),
    ("a descriptor backup on an unsupported network", text_control("08-wire-contract.md", '#tmgp6ygh", "network": "bitcoin"}', '#tmgp6ygh", "network": "testnet4"}'), "network 'testnet4' is not one of"),
    ("a descriptor backup naming another network than its manifest", text_control("08-wire-contract.md", '#tmgp6ygh", "network": "bitcoin"}', '#tmgp6ygh", "network": "signet"}'), "is not WIR-34's sealed 'bitcoin'"),
    # The Mermaid check reads docs/research/ too, where the whitepaper's diagrams are.
    ("an unbalanced bracket in a research diagram", text_control("docs/research/whitepaper-v2.md", 'OP["Operator"] -->', 'OP["Operator" -->'), "unbalanced []"),
]


VECTORS = [
    ("node-key parent secret", corrupt_node_key, "node-key parent_pubkey"),
    ("node-key signing child", vector_control(lambda d: d["node_key"].update(
        signing_secret=d["node_key"]["parent_secret"], signing_pubkey=d["node_key"]["parent_pubkey"])),
     "node-key signing_secret"),
    ("the guardian chain code", text_control("09-manifest-config-ceremony.md", "= c4fd894e", "= c4fd894f"),
     "MAN-16 does not publish the chain code"),
    ("a wallet policy in another key order", vector_control(lambda d: d["wallet_policy"][0].update(
        wallet_policy_json=d["wallet_policy"][0]["wallet_policy_json"].replace("@1/**,@2/**", "@2/**,@1/**"))),
     "wallet-policy wallet_policy_json"),
    ("a guardian key that is not its parent's child", vector_control(lambda d: d["wallet_policy"][1]["guardians"][0].update(
        signing_pubkey=d["wallet_policy"][1]["guardians"][0]["parent_pubkey"])), "wallet-policy guardians"),
    ("a derivation field without the child path", vector_control(lambda d: d["wallet_policy"][0]["user"].update(
        derivation=d["wallet_policy"][0]["user"]["derivation"][:-16])), "wallet-policy user"),
    ("a missing wallet-policy vault", vector_control(lambda d: d["wallet_policy"].pop()), "are not WIR-44's two"),
    ("a bundle of another guardian", text_control("08-wire-contract.md", '"parent_pubkey": "0324ad21', '"parent_pubkey": "0224ad21'),
     "WIR-13's bundle is not the node-key vector's guardian"),
    ("canonical descriptor result", corrupt_descriptor, "canonical descriptor"),
    ("missing fenced vectors", remove_fenced_vectors, "no ```vector blocks found"),
    ("sealed policy_version", corrupt_sealed_field("policy_version"), "manifest preimage differs"),
    ("sealed refresh interval", corrupt_sealed_field("refresh_min_interval_secs"), "manifest preimage differs"),
    ("sealed refresh feerate", corrupt_sealed_field("refresh_max_feerate"), "manifest preimage differs"),
    ("node-key channel derivation", corrupt_node_key_channel, "node-key channel_secret"),
    # CHN-34 must be measured from serialized bytes, so both halves have to be breakable (F51).
    ("published W_N", corrupt_witness_weight("max_witness_weight_per_input"), "serialized witness measures"),
    ("published witness script size", corrupt_witness_weight("witness_script_bytes"), "serialized witness script differs"),
    ("published worked vsize", corrupt_witness_weight("worked"), "worked transaction vsize differs"),
    ("published shape table row", corrupt_witness_weight("shape_table"), "witness measures"),
    # A shape table missing a CHN-2 shape passed the gate (F56).
    ("dropped shape table row", corrupt_witness_weight("drop_row"), "shape table covers"),
    ("CHN-34 outer framing term", text_control("02-onchain-contract.md", "⌊(4 × B + 2 + input_count × W_N + 3) / 4⌋", "⌊(4 × B + 1 + input_count × W_N + 3) / 4⌋"), "worked transaction weight measures"),
    ("CHN-34 W_N constant", text_control("02-onchain-contract.md", "W_N = 73 × t + 34 × n + 232", "W_N = 73 × t + 34 × n + 233"), "measured witness disagrees"),
    ("CHN-34 L constant", text_control("02-onchain-contract.md", "L = 10 × t + u + 34 × n + 160", "L = 10 × t + u + 34 × n + 161"), "is not CHN-34's L"),
    ("CHN-34 L per-signature term", text_control("02-onchain-contract.md", "L = 10 × t + u + 34 × n + 160", "L = 11 × t + u + 34 × n + 160"), "is not CHN-34's L"),
    ("CHN-34 W_R constant", text_control("02-onchain-contract.md", "W_R = 34 × n + 304", "W_R = 34 × n + 303"), "is not CHN-34's W_R"),
    *((f"CHN-34 a term after {name}", text_control("02-onchain-contract.md", end, end.replace(old, new)),
       "cannot parse the published witness-size terms") for name, end, old, new in (
        ("the vsize framing", "input_count × W_N + 3) / 4⌋", "4⌋", "4⌋ + 1"),
        ("W_N", "34 × n + 232  ", "232", "232 + 1"), ("L", "34 × n + 160  ", "160", "160 + 1"),
        ("W_R", "34 × n + 304  ", "304", "304 + 1"),
        ("W_R on the next line", "34 × n + 304        weight units", "units", "units\n    + 1"))),
    ("CHN-34 DER ceiling", text_control("02-onchain-contract.md", "at most 71 bytes of strict-DER", "at most 72 bytes of strict-DER"), "maximum DER measures"),
    ("CHN-34 script-size term", text_control("02-onchain-contract.md", "witness script is\n`34 × n + 152` bytes", "witness script is\n`34 × n + 153` bytes"), "witness script measures"),
    # The first `sha256 =` block in any document, ADR-0023's published trace: the gate's plain-SHA-256
    # branch must go red when one digit of the published digest is flipped.
    ("trace digest digit", text_control("docs/adr/0023-a-formalized-clause-lives-in-lean-and-the-markdown-renders-it.md", "sha256 = 044512aa477ac903226ee0c1fc346101d8d95f20dbd7c1e24238c037c8b79fe1", "sha256 = 144512aa477ac903226ee0c1fc346101d8d95f20dbd7c1e24238c037c8b79fe1"), "document says"),
]
VECTORS += [
    ("a Spend pad the wire vector does not have", text_control("06-node-channel.md", "`P = S + 912`", "`P = S + 913`"), "spend: computed sizes"),
    ("a Spend request digest", vector_control(lambda d: d["wire"]["requests"][0].update(digest="00" * 32)), "spend: computed request digest"),
    ("a Spend signed for another expiry", vector_control(lambda d: d["wire"]["requests"][0]["fields"].update(expiry=1)), "spend: computed request digest"),
    ("a swapped channel signature", vector_control(lambda d: d["wire"]["envelope"]["cases"][0].update(
        channel_sig=d["wire"]["envelope"]["cases"][1]["channel_sig"])), "signature does not verify"),
    ("an emitted envelope's digest", vector_control(lambda d: d["wire"]["envelope"]["cases"][2].update(wire_sha256="00" * 32)), "partial: emitted envelope is"),
    ("a zero-unit lock listed as accepted", vector_control(lambda d: d["recovery_locks"]["accepted"].append(4194304)), "CHN-4"),
    ("the default lock listed as refused", vector_control(lambda d: d["recovery_locks"]["refused"].append(4224679)), "CHN-4 refuses lock 4224679, the template parser accepts it"),
    ("a member's TLS certificate listed under another member", vector_control(lambda d: d["tls_binding"]["cases"][0].update({"class": "member-1"})), "tls_binding member-0: computed class member-0, vector says member-1"),
    ("an unbound TLS certificate listed as bound", vector_control(lambda d: d["tls_binding"]["cases"][8].update({"class": "member-0"})), "tls_binding high-s: computed class unbound, vector says member-0"),
    ("a TLS certificate whose validity names no date listed as bound", vector_control(lambda d: next(
        c for c in d["tls_binding"]["cases"] if c["name"] == "impossible-not-before").update({"class": "member-0"})), "tls_binding impossible-not-before: computed class refused, vector says member-0"),
    ("a configuration line out of its canonical order", text_control("08-wire-contract.md", "delivery_horizon_secs = 60\nread_auth = true\n", "read_auth = true\ndelivery_horizon_secs = 60\n"), "WIR-15 configuration line 22: computed 'delivery_horizon_secs = 60\\n'"),
    ("a configuration line ending in CRLF", text_control("08-wire-contract.md", "read_auth = true\n", "read_auth = true\r\n"), "WIR-15 configuration line 23: computed 'read_auth = true\\n'"),
    ("a setup input its configuration does not follow", text_control("08-wire-contract.md", '"hot_max_per_tx": 50000000', '"hot_max_per_tx": 50000001'), "WIR-15 configuration line 10: computed 'hot_max_per_tx = 50000001\\n'"),
    ("another check code", vector_control(lambda d: d["setup"].update(check_code="AAAA-AAAA-AAAA-AAAA")), "differs from the vector"),
    ("a guardian's bundle of another parent secret", vector_control(lambda d: d["setup"]["parent_secrets"].reverse()), "setup: the bundles are not those of the parent secrets"),
    ("a good pairing code listed as refused", vector_control(lambda d: d["setup"]["codes"]["refused"][1].update(code=d["setup"]["codes"]["accepted"][0]["code"])), "WIR-45 admits the code published as refused, missing-part"),
    ("a setup certificate for another guardian listed as bound", vector_control(lambda d: d["setup"]["binding"]["cases"][1].update(certificate=d["setup"]["binding"]["cases"][0]["certificate"])), "setup binding another-guardian: computed True, vector says False"),
    ("a setup certificate that fails for another reason", vector_control(lambda d: d["setup"]["binding"]["cases"][2].update(certificate=d["setup"]["binding"]["cases"][1]["certificate"])), "setup binding coordinator-tag: its proof is not the one its name says"),
    ("a setup attempt's hash changed", vector_control(lambda d: d["setup"].update(attempt="00" * 32)), "the hash of the attempt is not API-19's"),
    ("a refused pairing code with a second fault", vector_control(lambda d: d["setup"]["codes"]["refused"][1].update(code=d["setup"]["codes"]["refused"][1]["code"][:-1] + "g")), "the checksum of the code missing-part is not as its name says"),
    ("a refused pairing code left out", vector_control(lambda d: d["setup"]["codes"]["refused"].pop()), "the refused codes are not WIR-47's"),
    ("an escape-operator proof for another recipient", vector_control(lambda d: d["escape_operator"].update(recipient=8)), "escape_operator: computed listener proof differs from the vector"),
    ("a revision 4 manifest", vector_control(lambda d: d["descriptor_manifest"]["manifest"].update(protocol_version=4)), "manifest vector is not revision 5"),
    ("the sealed ladder ceiling restored", vector_control(lambda d: d["descriptor_manifest"]["manifest"].update(escape_bump_max_fee_pct=0)), "manifest fields differ from revision 5"),
]


SHARDS = [
    ("a control step on every shard", text_control(".github/workflows/gates.yml",
        "      - name: Prove the document gates can fail\n        if: matrix.shard == 1\n",
        "      - name: Prove the document gates can fail\n"),
     "FAIL: step 'Prove the document gates can fail' has if: None, not 'matrix.shard == N' with N in the shard list"),
    ("a step on a shard that does not exist", text_control(".github/workflows/gates.yml",
        "      - name: Prove the document gates can fail\n        if: matrix.shard == 1\n",
        "      - name: Prove the document gates can fail\n        if: matrix.shard == 99\n"),
     "has if: 'matrix.shard == 99'"),
    ("a missing control group", text_control(".github/workflows/gates.yml",
        "ids obligations coverage copies regions fixtures vectors shards",
        "ids obligations coverage copies regions fixtures shards"),
     "control group inventory differs: missing {'vectors': 1}"),
    ("a missing formal plant shard", text_control(".github/workflows/gates.yml",
        "tools/check_formal_controls.py --shard 3/3", "tools/check_formal_controls.py --shard 2/3"),
     "formal plant shard inventory differs"),
    ("a control whose failure is ignored", text_control(".github/workflows/gates.yml",
        "      - name: Prove the citation gate can fail\n",
        "      - name: Prove the citation gate can fail\n        continue-on-error: true\n"),
     "step 'Prove the citation gate can fail' must fail the job when its control fails"),
]


DOCUMENT_GATES = {"ids": IDS, "obligations": OBLIGATIONS, "coverage": COVERAGE, "copies": COPIES,
                  "regions": REGIONS, "fixtures": FIXTURES, "vectors": VECTORS, "shards": SHARDS}


def skip_build(directory, names):
    """The document gates read only the files the formal gate writes beside its build tree."""
    skip = {".git", ".beads", "__pycache__"}
    if Path(directory).name == ".lake":
        skip |= {n for n in names if not n.endswith((".jsonl", ".txt"))}
    return [n for n in names if n in skip]


def document_controls(gate):
    def run(root):
        return subprocess.run([sys.executable, str(root / "tools" / f"check_{gate}.py")],
                              cwd=root, text=True, capture_output=True)
    with tempfile.TemporaryDirectory(prefix=f"btc-spec-{gate}-controls-") as directory:
        pristine = Path(directory) / "pristine"
        shutil.copytree(ROOT, pristine, ignore=skip_build)
        positive = run(pristine)
        if positive.returncode != 0:
            raise ValueError(f"positive control failed:\n{positive.stdout}{positive.stderr}")
        if gate == "regions":
            # An edit one line outside a region is not drift, or every prose edit near a table is red.
            replace_once(pristine / "07-node-api.md", CHECKS, "An edit just above the table.\n\n" + CHECKS)
            if run(pristine).returncode != 0:
                raise ValueError("the regions gate refused an edit outside every region")
            print("OK regions passes an edit outside every region")
        for name, mutate, expected in DOCUMENT_GATES[gate]:
            scratch = Path(directory) / "mutant"
            shutil.copytree(pristine, scratch)
            mutate(scratch)
            result = run(scratch)
            shutil.rmtree(scratch)
            if result.returncode != 1 or expected not in result.stdout:
                raise ValueError(f"{name}: expected named refusal {expected!r}; exit={result.returncode}\n{result.stdout}{result.stderr}")
            print(f"OK {gate} rejects {name}", flush=True)


# Content the formal gate refuses from the source, before any build: (name, {file: appended text}, refusal).
# The text goes at the end of the file; a file that does not exist is created.
ROOT_MODULE = "S25Exhibits.lean"
SOURCE_REFUSALS = [
    ("content in an emitter's root", {"Values.lean": "\n/-- a leak -/ @[simp] axiom leak : (1 : Nat) = 1\n"},
     "Values.lean is not the one-line executable root"),
    ("content in the gate's own root", {"Gate.lean": '\n@[req "CHN-4"] theorem leak : False := by sorry\n'},
     "Gate.lean is not the one-line executable root"),
    ("a Lean file outside the libraries", {"Scratch/Proof.lean": "axiom stray : False\n"},
     "Scratch/Proof.lean is a Lean file outside the four libraries"),
    # Lean accepts a bracket split over lines; a per-line or exact-spacing grep would not see it.
    ("implemented_by written over several lines", {ROOT_MODULE:
        "\ndef fastN := S25.Figures.nOf\nattribute [\n  implemented_by fastN\n] S25.Figures.nOf\n"},
     "implemented_by / extern / csimp in tools/formal/"),
    # It leaves no record in the compiled module, so the gate below could not see it.
    ("a local csimp by a macro", {ROOT_MODULE:
        "\nsyntax \"here_via\" : attr\nmacro_rules | `(attr| here_via) => `(attr| csimp)\n"
        "def S25.kept (n : Nat) : Nat := n\ndef S25.swapped (n : Nat) : Nat := 0 + n\n"
        "@[local here_via] theorem S25.keptSwapped : @S25.kept = @S25.swapped := by funext n; simp [S25.kept, S25.swapped]\n"},
     "csimp named in tools/formal/"),
    ("a local csimp entry made by a command", {"S25Gate/Emit.lean":
        "\ndef S25.kept (n : Nat) : Nat := n\ndef S25.swapped (n : Nat) : Nat := 0 + n\n"
        "theorem S25.keptSwapped : @S25.kept = @S25.swapped := by funext n; simp [S25.kept, S25.swapped]\n"
        "run_cmd Lean.Elab.Command.liftCoreM (Lean.Compiler.CSimp.add ``S25.keptSwapped .local)\n"},
     "./S25Gate/Emit.lean\nFAIL: csimp named in tools/formal/"),
    ("a local csimp where the emitters compile", {"S25Gate/Emit.lean":
        "\ndef S25.kept (n : Nat) : Nat := n\ndef S25.swapped (n : Nat) : Nat := 0 + n\n"
        "@[local csimp] theorem S25.keptSwapped : @S25.kept = @S25.swapped := by funext n; simp [S25.kept, S25.swapped]\n"},
     "./S25Gate/Emit.lean\nFAIL: csimp named in tools/formal/"),
    ("a declaration tagged twice", {ROOT_MODULE: '\n@[req "CHN-4", req "CHN-2"] def S25.twice : Nat := 1\n'},
     "tagged @[req] twice"),
    ("a declaration tagged twice over several lines", {ROOT_MODULE:
        '\n@[req\n  "CHN-4", req\n  "CHN-2"] def S25.twice : Nat := 1\n'}, "tagged @[req] twice"),
    ("a tag applied after the declaration", {ROOT_MODULE: '\nattribute [\n  req "CHN-4"\n] S25.Figures.nOf\n'},
     "attribute [req …] applied after the declaration"),
    ("a conformance item named in the tree", {ROOT_MODULE: "\n-- exercised by CNF-47\n"},
     "a CNF identifier in tools/formal/"),
    # Reachability is read through Lean, so a commented-out import does not count.
    ("a module reachable only through a comment", {
        "S25Core/Orphan.lean": "prelude\nimport S25Core.Req\ndef S25.unread : Nat := 1\n",
        "S25Core.lean": "\n-- import S25Core.Orphan\n"}, "nothing imports S25Core.Orphan"),
]


def own_ctor_idx(name, ctors, compiled, cases):
    """A type whose `ctorIdx` and override the source declares itself, in the form Lean gives them."""
    t = f"S25.{name}"
    return (f"set_option genCtorIdx false in\ninductive {t} | {ctors}\n"
            f"unsafe def {t}.ctorIdx._impl (x : {t}) : Nat := {compiled}\n"
            f'syntax "own_{name}" : attr\n'
            f"macro_rules | `(attr| own_{name}) => `(attr| implemented_by {t}.ctorIdx._impl)\n"
            f"@[own_{name}] def {t}.ctorIdx (x : {t}) : Nat :=\n"
            f"  {t}.casesOn (motive := fun _ => Nat) x {cases}")


def other_argument(name, params, applied):
    """Such a pair, proved about the first of two arguments and compiled from the second."""
    t = f"S25.{name}"
    return (f"set_option genCtorIdx false in\ninductive {t} {params}| a | b\n"
            f"unsafe def {t}.ctorIdx._impl (_ y : {t}{applied}) : Nat := getObjTagNat y\n"
            f'syntax "own_{name}" : attr\n'
            f"macro_rules | `(attr| own_{name}) => `(attr| implemented_by {t}.ctorIdx._impl)\n"
            f"@[own_{name}] def {t}.ctorIdx (x : {t}{applied}) : {t}{applied} → Nat :=\n"
            f"  {t}.casesOn (motive := fun _ => {t}{applied} → Nat) x (fun _ => nat_lit 0) (fun _ => nat_lit 1)")


# Content Lean builds and the axiom gate refuses, whatever its spelling. Each plant has its own names,
# so one build holds them all and each refusal still belongs to one plant.
AXIOM_REFUSALS = [
    ("a proof by sorry", "theorem S25.bySorry : (1 : Nat) = 1 := sorry", "S25.bySorry depends on [sorryAx]"),
    ("native_decide", "theorem S25.byNative : (1 : Nat) = 1 := by native_decide",
     "S25.byNative depends on [S25.byNative._native.native_decide"),
    ("a project axiom", "axiom S25.assumed : (1 : Nat) = 1", "S25.assumed is an axiom; the project declares none"),
    ("a project axiom outside the namespace", "axiom rootLeak : (1 : Nat) = 1", "rootLeak is an axiom"),
    ("an attributed axiom named like a minted one",
     "/-- looks minted -/ @[simp] axiom S25.foo._native.native_decide.ax_1_1 : (1 : Nat) = 1",
     "S25.foo._native.native_decide.ax_1_1 is an axiom"),
    # The source scan reads text; the gate reads the tag and the attribute as Lean did.
    ("an escaped conformance tag", '@[req "CNF-\\x337"] def S25.escaped : Nat := 1',
     'S25.escaped is tagged @[req "CNF-37"], a conformance item'),
    ("an implemented_by a macro expands to",
     "def S25.slow : Nat := 1\ndef S25.fast : Nat := 2\nopen Lean in\nsyntax \"impl_via\" : attr\n"
     "macro_rules | `(attr| impl_via) => `(attr| implemented_by S25.fast)\nattribute [impl_via] S25.slow",
     "S25.slow has an implemented_by attribute"),
    # The one override the gate accepts is Lean's own for `T.ctorIdx`; each of these is one step from it.
    ("another function in the place of a generated override",
     # The body is the accepted one, so the name alone is what the gate refuses.
     "inductive S25.Rerouted | a | b\n"
     "unsafe def S25.Rerouted.other (x : S25.Rerouted) : Nat := getObjTagNat x\n"
     "syntax \"reroute_via\" : attr\n"
     "macro_rules | `(attr| reroute_via) => `(attr| implemented_by S25.Rerouted.other)\n"
     "attribute [reroute_via] S25.Rerouted.ctorIdx",
     "S25.Rerouted.ctorIdx has an implemented_by attribute"),
    ("a constructor number the source declares wrong", own_ctor_idx("WrongNumber", "a | b", "getObjTagNat x", "(nat_lit 1) (nat_lit 0)"),
     "S25.WrongNumber.ctorIdx has an implemented_by attribute"),
    ("a constructor number the source compiles to another body", own_ctor_idx("WrongBody", "a | b", "nat_lit 7", "(nat_lit 0) (nat_lit 1)"),
     "S25.WrongBody.ctorIdx has an implemented_by attribute"),
    # Stored as `inner` alone, so the compiled body reads 1 where the kernel's is 0.
    ("an override for a type with one constructor",
     own_ctor_idx("Single", "mk (inner : S25.Rerouted) (h : True)", "getObjTagNat x", "(fun _ _ => nat_lit 0)"),
     "S25.Single.ctorIdx has an implemented_by attribute"),
    ("a constructor number compiled from another argument", other_argument("Shifted", "", ""),
     "S25.Shifted.ctorIdx has an implemented_by attribute"),
    # With a parameter the compiled body has the count that the gate expects; the proved one lacks one.
    ("a constructor number proved about another argument", other_argument("Applied", "(α : Type) ", " Nat"),
     "S25.Applied.ctorIdx has an implemented_by attribute"),
    ("an untagged csimp lemma proved by sorry",
     "def S25.plain (n : Nat) : Nat := n\ndef S25.quick (_ : Nat) : Nat := 99\n"
     "syntax \"fast_via\" : attr\nmacro_rules | `(attr| fast_via) => `(attr| csimp)\n"
     "@[fast_via] theorem S25.plain_quick : @S25.plain = @S25.quick := sorry",
     "S25.plain_quick depends on [sorryAx]"),
    # Proved, so the axiom policy accepts it; the compiled function is still another one.
    ("a proved csimp lemma",
     "def S25.kept (n : Nat) : Nat := n\ndef S25.swapped (n : Nat) : Nat := 0 + n\n"
     "syntax \"swap_via\" : attr\nmacro_rules | `(attr| swap_via) => `(attr| csimp)\n"
     "@[swap_via] theorem S25.keptSwapped : @S25.kept = @S25.swapped := by funext n; simp [S25.kept, S25.swapped]",
     "S25.keptSwapped has a csimp attribute"),
    ("a definition whose value an init procedure replaces",
     "def S25.startValue : IO Nat := pure 2\n@[init S25.startValue] def S25.started : Nat := 1",
     "S25.started has an init attribute"),
    ("an unsafe definition", "unsafe def S25.raw : Nat := 1", "S25.raw is unsafe"),
    ("a partial definition", "partial def S25.loops (n : Nat) : Nat := if n = 0 then 0 else S25.loops (n - 1)",
     "S25.loops is opaque"),
    ("an opaque constant", "opaque S25.hidden : Nat := 7", "S25.hidden is opaque"),
    # The compiler looks this name up before `S25.shown` itself: with a body it can compile,
    # `#eval S25.shown` prints 99 beside a proof that it is 1. Lean's code generator panics on such a
    # pair and exits 0, so the plant leaves it no body.
    ("a body declared under the name the compiler takes first",
     "noncomputable def S25.shown._unsafe_rec : Nat := 99\ndef S25.shown : Nat := 1",
     "S25.shown._unsafe_rec has the name of a body the compiler takes for another"),
]


@contextmanager
def planted(formal, files):
    """Append to files under tools/formal and put back what was there."""
    before = {}
    try:
        for name, text in files.items():
            path = formal / name
            before[path] = path.read_bytes() if path.exists() else None
            path.parent.mkdir(exist_ok=True)
            path.write_bytes((before[path] or b"") + text.encode())
        yield
    finally:
        for path, content in before.items():
            if content is None:
                path.unlink(missing_ok=True)
                if not any(path.parent.iterdir()):
                    path.parent.rmdir()
            else:
                path.write_bytes(content)


def formal_controls():
    def run(*command, cwd):
        return subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    with tempfile.TemporaryDirectory(prefix="btc-spec-formal-controls-") as directory:
        repo = Path(directory) / "repo"
        subprocess.run(["bash", "tools/scratch_copy.sh", str(repo)], cwd=ROOT, check=True)
        formal = repo / "tools/formal"
        for name, files, expected in SOURCE_REFUSALS:
            with planted(formal, files):
                result = run("bash", "tools/check_formal.sh", "--no-replay", cwd=repo)
            if result.returncode != 1 or expected not in result.stdout:
                raise ValueError(f"{name}: expected {expected!r}; exit={result.returncode}\n{result.stdout}")
            print(f"OK formal rejects {name}", flush=True)
        with planted(formal, {ROOT_MODULE: "".join(f"\n{text}\n" for _, text, _ in AXIOM_REFUSALS)}):
            built = run("lake", "build", "S25Gate", "gate", cwd=formal)
            if built.returncode != 0:
                raise ValueError(f"the plants must build, or the gate is not what refuses them\n{built.stdout}")
            result = run("lake", "exe", "gate", cwd=formal)
        # One run refuses them all, so its exit status is only theirs together. It is 1 when the gate's own
        # count is not 0; that count has to hold every refusal printed, or one plant could hide another.
        printed = len(re.findall(r"^FAIL  ", result.stdout, re.M))
        if f", {printed} constants outside the policy" not in result.stdout:
            raise ValueError(f"the gate prints {printed} refusals and counts another number\n{result.stdout}")
        for name, _, expected in AXIOM_REFUSALS:
            if result.returncode != 1 or expected not in result.stdout:
                raise ValueError(f"{name}: expected {expected!r}; exit={result.returncode}\n"
                                 + "\n".join(line for line in result.stdout.splitlines() if "FAIL" in line))
            print(f"OK axiom gate rejects {name}", flush=True)
        # A node limit the shapes do not reach breaks a proof, not a text check.
        figures = formal / "S25Core/Figures.lean"
        source = figures.read_text()
        replace_once(figures, "abbrev nodeLimit : Nat := 15", "abbrev nodeLimit : Nat := 17")
        result = run("lake", "build", "S25Core.Figures", cwd=formal)
        figures.write_text(source)
        if result.returncode == 0 or not re.search(r"error: S25Core/Figures\.lean:.*decide", result.stdout):
            raise ValueError(f"a node limit the shapes do not reach: {result.stdout}")
        print("OK the build rejects a node limit the shapes do not reach", flush=True)
        # The length is derived, so only the strict ordering theorem should fail.
        replace_once(figures, "abbrev defaultCombineSlack : Nat := 180", "abbrev defaultCombineSlack : Nat := 60")
        result = run("lake", "build", "S25Core.Figures", cwd=formal)
        figures.write_text(source)
        errors = re.findall(r"^error: .*?\.lean:\d+:\d+:.*$", result.stdout, re.M)
        if (result.returncode != 1 or len(errors) != 1
                or not errors[0].startswith("error: S25Core/Figures.lean:")
                or "defaultDeliveryHorizon < defaultCombineSlack\nis false" not in result.stdout):
            raise ValueError(f"a default export window that is empty: {result.stdout}")
        print("OK the build rejects a default export window that is empty", flush=True)
        # End to end: a real tag on a withdrawn id, through the index the formal gate writes.
        with planted(formal, {ROOT_MODULE: '\n@[req "CHN-16"] def S25.onWithdrawn : Nat := 1\n'}):
            indexed = run("bash", "tools/check_formal.sh", "--no-replay", cwd=repo)
        result = run(sys.executable, "tools/check_ids.py", cwd=repo)
        if (indexed.returncode != 0 or result.returncode != 1
                or "TAGS NAMING UNDEFINED IDS: [('S25.onWithdrawn', 'CHN-16')]" not in result.stdout):
            raise ValueError(f"a tag on a withdrawn id:\n{indexed.stdout}\n{result.stdout}")
        print("OK ids rejects a real tag naming a withdrawn id", flush=True)


def git(folder, *args):
    return subprocess.run(["git", *args], cwd=folder, check=True, text=True, capture_output=True).stdout.strip()


def consumer_control():
    """The formal layer builds as a lake git dependency from its subdirectory at HEAD."""
    head = git(ROOT, "rev-parse", "HEAD")
    with tempfile.TemporaryDirectory(prefix="btc-spec-consumer-") as directory:
        # Git gives lake no commit from a checkout without history, which CI has: the dependency is
        # a repository with one commit, whose tree is that of HEAD.
        source, consumer = Path(directory, "source"), Path(directory, "consumer")
        source.mkdir()
        consumer.mkdir()
        archive = subprocess.run(["git", "archive", head], cwd=ROOT, check=True, capture_output=True).stdout
        subprocess.run(["tar", "-x"], cwd=source, input=archive, check=True)
        git(source, "init", "-q")
        git(source, "add", "--all", "--force")
        git(source, "-c", "user.name=consumer", "-c", "user.email=consumer@example.invalid", "commit", "-q", "-m", head)
        if git(source, "rev-parse", "HEAD^{tree}") != git(ROOT, "rev-parse", "HEAD^{tree}"):
            raise ValueError("the consumer's source is not the tree of HEAD")
        sha = git(source, "rev-parse", "HEAD")
        shutil.copy2(ROOT / "tools/formal/lean-toolchain", consumer)
        (consumer / "lakefile.toml").write_text(
            'name = "consumer"\ndefaultTargets = ["Consumer"]\n\n[[lean_lib]]\nname = "Consumer"\n\n'
            f'[[require]]\nname = "btc-policy-formal"\ngit = "file://{source}"\nrev = "{sha}"\n'
            'subDir = "tools/formal"\n')
        (consumer / "Consumer.lean").write_text(
            "import S25Proofs\n"
            "theorem consumer_sees_the_laws (cfg : S25.Config) : S25.Law2 cfg := S25.law2 cfg\n"
            "theorem consumer_sees_the_shape : S25.Figures.nOf 3 = 5 := by decide\n")
        result = subprocess.run(["lake", "build"], cwd=consumer, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode != 0:
            raise ValueError(f"consumer build failed\n{result.stdout}")
        package = json.loads((consumer / "lake-manifest.json").read_text())["packages"][0]
        if (package["subDir"], package["rev"]) != ("tools/formal", sha):
            raise ValueError(f"the consumer resolved {package}")
        print(f"OK a consumer project builds against tools/formal at {head}")


def program(name):
    return lambda: subprocess.run([sys.executable, str(ROOT / "tools" / name)], cwd=ROOT, check=True)


GROUPS = {gate: (lambda gate=gate: document_controls(gate)) for gate in DOCUMENT_GATES} | {
    "formal": formal_controls,
    "consumer": consumer_control,
    "citations": program("control_citations.py"),
    "plants": program("check_formal_controls.py"),
    "quick": program("control_quick.py"),
}


def main():
    names = sys.argv[1:] or list(GROUPS)
    if set(names) - set(GROUPS):
        raise ValueError(f"no groups {sorted(set(names) - set(GROUPS))}; groups: {list(GROUPS)}")
    for name in names:
        start = time.monotonic()
        print(f"== {name}", flush=True)
        GROUPS[name]()
        print(f"== {name}: {time.monotonic() - start:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"FAIL: {error}")
        sys.exit(1)
