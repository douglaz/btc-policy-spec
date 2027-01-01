#!/usr/bin/env python3
"""Copies gate (ADR-0023 decision 5): every figure inline in a requirement is what its
declaration emits.

The formal layer proves the rules; this gate keeps the DOCUMENT bound to them. A
theorem over Lean-side constants reads nothing of the Markdown, so without this
gate `CHN-4` could say `older(4224680)` while `defaultNSequence = 4224679` stayed
green. It reads every operand and stated result from the owning requirement --
and from every copy of it in another requirement -- with the regexes
`check_arithmetic.py` used until 2026-09-16, and compares what it reads to the
value `lake exe values` emitted for the declaration named. A second, corpus-wide
scan (ANYWHERE) binds the figures the set restates in many places -- a README
row, an ADR, a conformance item -- wherever they appear, with a hit-count
baseline (tools/copies-baseline.json) so a copy that stops matching is red, and
a new copy is red until `--write` records it in the same commit. Missing owners or
unrecognised wording fail closed, so a prose edit cannot silently disable a
check.

Two kinds of comparison. A NUMBER: the regex's groups, as integers, equal the
named values. A TEXT: the emitted string appears verbatim in the owner's body
(a formula, a sentence whose wording the declaration determines).

Reads the file `tools/check_formal.sh` writes, so `check-all.sh` runs that gate
first. A missing values file is a red gate, not a skipped one.

Exit 0 = every inline figure matches, 1 = a mismatch, an unparseable owner or a
missing owner, 2 = the formal build's output is missing.
"""

import json
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VALUES = ROOT / "tools" / "formal" / ".lake" / "values.jsonl"

V = "S25."
F = V + "Figures."
L = V + "Limits."

ADR_0024 = "docs/adr/0024-the-wallet-import-settles-ten-blocks-below-the-scan.md"
ADR_0031 = "docs/adr/0031-multi-host-mtls-and-cpfp-defaults.md"
ADR_0039 = "docs/adr/0039-one-standard-wait-of-six-hours.md"

# (file, requirement or None for a whole ADR, regex, emitted value names for the groups[, the
# owner this entry copies -- absent when the requirement IS the owner])
NUMBERS = [
    ("02-onchain-contract.md", "CHN-4", r"MUST be `older\((\d+)\)`", [F + "defaultNSequence"]),
    ("02-onchain-contract.md", "CHN-4", r"lock of `(\d+)` units of (\d+) seconds",
     [F + "defaultUnits", F + "secondsPerUnit"]),
    ("02-onchain-contract.md", "CHN-4", r"type-flag bit (\d+) set", [F + "typeFlagBit"]),
    ("02-onchain-contract.md", "CHN-4", r"that is (\d+) days", [F + "defaultDays"]),
    ("02-onchain-contract.md", "CHN-4", r"`(\d+) \| \(1 << (\d+)\)`",
     [F + "defaultUnits", F + "typeFlagBit"]),
    ("02-onchain-contract.md", "CHN-4", r"`(\d+) ≤ units ≤ (\d+)`", [F + "minUnits", F + "maxUnits"]),
    # The default's copies: CHN-1's rendering, CHN-8's refusal, CHN-10's recovery spend. A copy
    # entry's fifth element names the owner whose declaration it reads.
    ("02-onchain-contract.md", "CHN-1", r"`RECOVERY_TIMELOCK` renders as `(\d+)`", [F + "defaultNSequence"], "CHN-4"),
    ("02-onchain-contract.md", "CHN-8", r"an `older` other than `(\d+)`", [F + "defaultNSequence"], "CHN-4"),
    ("02-onchain-contract.md", "CHN-10", r"`nSequence` to `(\d+)` exactly", [F + "defaultNSequence"], "CHN-4"),
    ("02-onchain-contract.md", "CHN-2", r"MUST have `t ≥ (\d+)`", [F + "minT"]),
    # Every occurrence of the shape formula in CHN-2, not only the first: both figures.
    ("02-onchain-contract.md", "CHN-2", r"`n = (\d+)t − (\d+)`", [F + "coefficient", F + "offset"]),
    ("02-onchain-contract.md", "CHN-34", r"`n = (\d+)t − (\d+)`", [F + "coefficient", F + "offset"], "CHN-2"),
    ("02-onchain-contract.md", "CHN-2", r"up to (\d+)-of-(\d+)", [F + "maxT", F + "maxN"]),
    ("02-onchain-contract.md", "CHN-2", r"`n ≤ (\d+)`", [F + "nodeLimit"]),
    ("06-node-channel.md", "NCH-12", r"\[now − (\d+), now \+ (\d+)\]", [F + "past", F + "future"]),
    ("08-wire-contract.md", "WIR-16", r"\[now − (\d+), now \+ (\d+)\]", [F + "past", F + "future"], "NCH-12"),
    ("06-node-channel.md", "NCH-13", r"below `now − (\d+)`", [F + "pruneOffset"]),
    ("06-node-channel.md", "NCH-21", r"`S \+ (\d+)` for a Spend", [F + "spendPad"]),
    ("06-node-channel.md", "NCH-21", r"`S \+ (\d+)` for a Refresh", [F + "refreshPad"]),
    ("06-node-channel.md", "NCH-43", r"`P = S \+ (\d+)` for a Spend", [F + "spendPad"], "NCH-21"),
    ("06-node-channel.md", "NCH-43", r"`P = S \+ (\d+)` for a Refresh", [F + "refreshPad"], "NCH-21"),
    ("06-node-channel.md", "NCH-43", r"Partial payload is (\d+) bytes", [F + "partialPayload"]),
    ("06-node-channel.md", "NCH-43", r"padded to (\d+) bytes", [F + "envelopeBytes"]),
    ("06-node-channel.md", "NCH-43", r"`(\d+) \+ 4 × ⌈P / 3⌉`", [F + "envelopeBytes"]),
    ("06-node-channel.md", "NCH-43", r"`P ≤ 3 × ⌊\(B − (\d+)\) / 4⌋`", [F + "envelopeBytes"]),
    ("06-node-channel.md", "NCH-43", r"Partial envelope (\d+) bytes", [F + "partialWire"]),
    ("06-node-channel.md", "NCH-43", r"default `B = (\d+)` admits (\d+)",
     [F + "defaultMaxMessage", F + "maxPayload"]),
    ("09-manifest-config-ceremony.md", "MAN-16", r"at its ceremony as (\d+) bytes \((\d+) bits\)",
     [F + "keyBytes", F + "keyBits"]),
    ("09-manifest-config-ceremony.md", "MAN-20", r"each of 1 to\s+(\d+) bytes", [F + "pinMaxBytes"]),
    ("09-manifest-config-ceremony.md", "MAN-21", r"a fresh\s+(\d+)-byte salt", [F + "slotSaltBytes"]),
    ("09-manifest-config-ceremony.md", "MAN-21",
     r"`t = (\d+)` passes, `m = (\d+)` KiB, parallelism `p = (\d+)` and a (\d+)-byte output",
     [F + "slotPasses", F + "slotMemKib", F + "slotLanes", F + "slotOutputBytes"]),
    ("09-manifest-config-ceremony.md", "MAN-9", r"`escape_coverage_pct` outside `(\d+)\.\.=(\d+)`",
     [F + "coverageFloor", F + "coverageCeiling"]),
    ("11-state-and-persistence.md", "STO-7", r"(\d+) candidates", [L + "candidates"]),
    ("11-state-and-persistence.md", "STO-7", r"candidates and (\d+) MiB", [L + "candidateMiB"]),
    ("11-state-and-persistence.md", "STO-7", r"coordinator nonces, with their intents and tombstones \| (\d+)", [L + "nonceSlots"]),
    ("11-state-and-persistence.md", "STO-7", r"Hot reservations \| (\d+)", [L + "ledgerSlots"]),
    ("11-state-and-persistence.md", "STO-7", r"pending entries \| (\d+)", [L + "pendingSlots"]),
    ("11-state-and-persistence.md", "STO-7", r"alerts \| (\d+)", [L + "alerts"]),
    ("11-state-and-persistence.md", "STO-7", r"(\d+) proper ancestor transactions", [F + "maxAncestors"]),
    ("11-state-and-persistence.md", "STO-7", r"ancestor transactions and (\d+) edges", [F + "maxEdges"]),
    ("11-state-and-persistence.md", "STO-7", r"each sweep attempt at (\d+) edge", [F + "maxComparisons"]),
    ("11-state-and-persistence.md", "STO-16", r"bounded at (\d+) MiB", [L + "outboxMiB"], "STO-7"),
    ("11-state-and-persistence.md", "STO-16", r"own included, is at most (\d+) MiB", [L + "relayMiB"], "STO-7"),
    ("10-watchtower-and-chain.md", "WTC-6", r"delta walk of at most (\d+) blocks", [F + "deltaWindow"]),
    ("10-watchtower-and-chain.md", "WTC-6", r"and (\d+) blocks above that anchor", [F + "deltaWindow"]),
    ("10-watchtower-and-chain.md", "WTC-7", r"\*\*settled depth\*\* — (\d+) blocks", [F + "settledDepth"]),
    # The immature coinbase's maturity (OPR-33), and its copies in OPR-38's report and WTC-28's inventory.
    ("17-operator-program.md", "OPR-33", r"fewer than (\d+) confirmations", [F + "coinbaseMaturity"]),
    ("17-operator-program.md", "OPR-33", r"has (\d+) at tip height `h \+ (\d+)`",
     [F + "coinbaseMaturity", F + "clearOffset"]),
    ("17-operator-program.md", "OPR-38", r"every coin counted in `I` has (\d+) confirmations, `h \+ (\d+)`",
     [F + "coinbaseMaturity", F + "clearOffset"], "OPR-33"),
    ("10-watchtower-and-chain.md", "WTC-28", r"at least (\d+) confirmations for a coinbase",
     [F + "coinbaseMaturity"], "OPR-33"),
    # ADR-0024's copies of the two figures: the ADR stands, and it restates two requirements'
    # figures, so each entry names its owner.
    (ADR_0024, None, r"The settled depth is (\d+) blocks", [F + "settledDepth"], "WTC-7"),
    (ADR_0024, None, r"the block (\d+) below it", [F + "settledDepth"], "WTC-7"),
    (ADR_0024, None, r"A reorg no deeper than (\d+) leaves", [F + "settledDepth"], "WTC-7"),
    (ADR_0024, None, r"and (\d+) blocks above its anchor", [F + "deltaWindow"], "WTC-6"),
    (ADR_0024, None, r"and (\d+) blocks above that anchor", [F + "deltaWindow"], "WTC-6"),
    (ADR_0024, None, r"carry the cache (\d+) blocks further", [F + "deltaWindow"], "WTC-6"),
    (ADR_0024, None, r"more than (\d+) blocks behind", [F + "deltaWindow"], "WTC-6"),
    (ADR_0024, None, r"at most (\d+) blocks each", [F + "deltaWindow"], "WTC-6"),
    # MAN-7's two node-local timing defaults and the export interval they give. The interval's
    # copies in DUR-38, the checklist and ADR-0031 are held by the ANYWHERE pattern below.
    ("09-manifest-config-ceremony.md", "MAN-7", r"`combine_slack_secs` \| u64 \| no \| (\d+) \|",
     [F + "defaultCombineSlack"]),
    ("09-manifest-config-ceremony.md", "MAN-7", r"`delivery_horizon_secs` \| u64 \| no \| (\d+) \|",
     [F + "defaultDeliveryHorizon"]),
    ("09-manifest-config-ceremony.md", "MAN-7",
     r"`delivery_horizon_secs` is (\d+) and `combine_slack_secs` is (\d+)",
     [F + "defaultDeliveryHorizon", F + "defaultCombineSlack"]),
    ("09-manifest-config-ceremony.md", "MAN-7", r"which is (\d+) seconds long", [F + "defaultExportWindow"]),
    (ADR_0031, None, r"rises from \d+ to (\d+)", [F + "defaultCombineSlack"], "MAN-7"),
    (ADR_0031, None, r"keeps its default of (\d+)", [F + "defaultDeliveryHorizon"], "MAN-7"),
    (ADR_0031, None, r"A default export window of (\d+) seconds", [F + "defaultExportWindow"], "MAN-7"),
    ("09-manifest-config-ceremony.md", "MAN-7", r"`epsilon_secs` \| u64 \| no \| (\d+) \|", [F + "defaultEpsilon"]),
    ("09-manifest-config-ceremony.md", "MAN-27", r"\*\*standard wait\*\* of (\d+) seconds", [F + "standardWait"]),
    ("09-manifest-config-ceremony.md", "MAN-27", r"refuses one below (\d+) seconds", [F + "standardAge"], "MAN-9"),
    ("15-conformance-checklist.md", None, r"(\d+) for what is missing", [F + "standardWait"], "MAN-27"),
    (ADR_0039, None, r"are (\d+) seconds each", [F + "standardWait"], "MAN-27"),
    (ADR_0039, None, r"floor of (\d+) seconds", [F + "standardFloor"], "SEC-37"),
    (ADR_0039, None, r"commitment age of at least (\d+)", [F + "standardAge"], "MAN-9"),
]

# (file, owner id, emitted text name): the emitted string must appear in the owner's body.
TEXTS = [
    ("03-policy-checks.md", "POL-20", V + "Render.c0Formula"),
    ("04-spend-lifecycle.md", "SPN-30", V + "Render.retestSentence"),
    ("17-operator-program.md", "OPR-38", F + "extraFormula"),
]

# (regex, per-group admissible emitted values): scanned over EVERY document, every match must
# agree. The owner registry above binds a figure where it is stated; this binds every place the
# set restates it -- DOM-8's and POL-20's `n = 2t − 1`, CNF-6's timelock figures, CNF-61's
# window -- without a registry that a new copy could silently miss. Only patterns whose every
# occurrence means the same thing belong here; `hold_secs = 20` does not (configs carry other
# values), `2-of-3` does not (the recovery keyset is 2-of-3 for its own reason).
ANYWHERE = [
    # The equality (the rule) and the refusal (`n ≠`) are separate patterns with separate
    # baselines, so turning one into the other in a copy is a fall in one of them.
    (r"n = (\d+)t − (\d+)", [[F + "coefficient"], [F + "offset"]]),
    (r"n ≠ (\d+)t − (\d+)", [[F + "coefficient"], [F + "offset"]]),
    # `older(…)` means the default everywhere EXCEPT the trap phrasings CHN-4 and CNF-6 use
    # for the bare-units height lock and the zero-unit lock, which are matched separately so
    # each context has one value.
    (r"older\((\d+)\)(?!` (?:would be|by name|carries no))", [[F + "defaultNSequence"]]),
    (r"older\((\d+)\)` (?:would be|by name)", [[F + "defaultUnits"]]),
    (r"\((\d+) − (\d+)/t\)", [[F + "upperMultiple"], [F + "c0Numerator"]]),
    (r"(\d+) \| \(1 << (\d+)\)", [[F + "defaultUnits"], [F + "typeFlagBit"]]),
    (r"(\d+) = (\d+) \| \(1 << (\d+)\)",
     [[F + "defaultNSequence"], [F + "defaultUnits"], [F + "typeFlagBit"]]),
    (r"`?(\d+)`? units of (\d+) seconds", [[F + "defaultUnits"], [F + "secondsPerUnit"]]),
    (r"(\d+)-day default", [[F + "defaultDays"]]),
    (r"\b(\d+) days\b", [[F + "defaultDays"]]),   # every "N days" in the set is the default
    (r"\[now − (\d+), now \+ (\d+)\]", [[F + "past"], [F + "future"]]),
    # CHN-2's bounds as the set restates them. `t ≥ N` is NOT here: 08-wire-contract.md's `t ≥ 8`
    # is a different bound, so that one stays owner-only.
    (r"\bt < (\d+)", [[F + "minT"]]),
    (r"\bn ≤ (\d+)", [[F + "nodeLimit"]]),
    (r"\bn > (\d+)", [[F + "nodeLimit"]]),
    (r"up to (\d+)-of-(\d+)", [[F + "maxT"], [F + "maxN"]]),
    # The default export interval, wherever the set writes it with its figures.
    (r"\(T \+ (\d+), T \+ (\d+)\]", [[F + "defaultDeliveryHorizon"], [F + "defaultCombineSlack"]]),
]

# The corpus scan fails closed on ZERO hits; a known copy that stops matching while another
# still hits would otherwise vanish from validation silently. So the hit count per pattern is
# a ratchet against this baseline: it may rise (a new copy, recorded), never fall.
BASELINE = ROOT / "tools" / "copies-baseline.json"

# A count cannot see a SWAP: one copy made unrecognisable and a valid one added in the same
# file leaves the per-file count unchanged. So every corpus-wide pattern is also scanned with
# its operands wildcarded to a word (its SHAPE), and a shape hit the exact pattern does not
# match at the same place is a malformed copy, red by name. Two patterns are exempt because
# their shape is ordinary prose or a named constant, not a copy: `within days` / `fifteen days`
# (an ADR about a different duration) and `older(RECOVERY_TIMELOCK)` (CHN-1's name for it).
SHAPE_EXEMPT = {r"\b(\d+) days\b", r"older\((\d+)\)(?!` (?:would be|by name|carries no))"}


def shape_of(pattern):
    return pattern.replace(r"(\d+)", r"(\w+)")

SUPERSCRIPT = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789")


sys.path.insert(0, str(ROOT / "tools"))
from check_citations import read_index  # noqa: E402  -- one index reader, not one per gate


def values():
    """{decl or decl.part: value}, and {decl: tag}. Every decl must be a tagged declaration: an
    emitted value is "scalar or formula string a tagged declaration owns" (ADR-0023 decision
    5), and a refusal must name a declaration a reader can open."""
    if not VALUES.exists():
        print(f"FAIL: {VALUES} missing -- run tools/check_formal.sh first "
              f"(check-all.sh orders it before this gate)")
        sys.exit(2)
    index = read_index()
    out = {}
    for row in map(json.loads, VALUES.read_text().splitlines()):
        if row["decl"] not in index:
            raise ValueError(f"emitted value {row['decl']} is not a tagged declaration")
        if row["req"] != index[row["decl"]]:
            raise ValueError(f"emitted value {row['decl']} claims {row['req']} but the declaration "
                             f"is tagged {index[row['decl']]}")
        out[row["decl"] + ("." + row["part"] if row["part"] else "")] = row["value"]
    return out, index


def owner_of(name):
    """The tagged declaration an emitted value belongs to: `S25.Limits` emits its fields as parts."""
    return V + "Limits" if name.startswith(L) else name


def digits(text):
    """Figures are published grouped (`1 048 576`, `1,024`) and compared as integers."""
    return re.sub(r"(?<=\d)[ ,\u00a0\u202f](?=\d{3}(?!\d))", "", text)


def requirement(file, rid):
    """The owner's body, whitespace-normalised; the whole file for an ADR."""
    text = (ROOT / file).read_text()
    if rid is None:
        return digits(" ".join(text.split())).translate(SUPERSCRIPT)
    match = re.search(r"^\*\*" + re.escape(rid) + r"\*\*.*?(?=^\*\*[A-Z]+-\d+\*\*|\Z)",
                      text, re.M | re.S)
    if not match:
        raise ValueError(f"{file}: missing {rid}")
    return digits(" ".join(match.group().split())).translate(SUPERSCRIPT)


def main():
    emitted, index = values()
    failures = 0

    def tagged_with(names, expected, where):
        """Each declaration an entry reads must be tagged with the entry's owner: a retagged
        declaration, retagged consistently in Render.values, is otherwise still compared to
        the old owner's prose (one rule, one home)."""
        nonlocal failures
        for name in names:
            decl = owner_of(name)
            if index.get(decl) != expected:
                print(f"  {where} reads {decl}, tagged {index.get(decl)}, as if it were {expected}'s")
                failures += 1

    for entry in NUMBERS:
        file, rid, pattern, names = entry[:4]
        copied = entry[4] if len(entry) > 4 else None
        owner = rid or os.path.basename(file)
        tagged_with(names, copied or rid, owner)
        body = requirement(file, rid)
        matches = list(re.finditer(pattern, body))
        if not matches:
            raise ValueError(f"{owner}: cannot parse published arithmetic: {pattern}")
        # EVERY occurrence in the owner's body, not the first: a formula the requirement
        # states twice can drift in its second statement.
        for match in matches:
            for group, name in zip(match.groups(), names):
                if name not in emitted:
                    raise ValueError(f"{owner}: {name} is not an emitted value")
                if int(group) != int(emitted[name]):
                    print(f"  {owner} publishes {group} where {name} emits {emitted[name]} ({pattern})")
                    failures += 1
                else:
                    print(f"OK {owner} {name.removeprefix(V)} = {group}")
    # CHN-2's published shapes are a subset of the declaration's list.
    body = requirement("02-onchain-contract.md", "CHN-2")
    shapes = set(emitted[F + "shapes"].split(", "))
    for t, n in re.findall(r"(\d+)-of-(\d+)", body):
        if f"{t}-of-{n}" not in shapes:
            print(f"  CHN-2 publishes {t}-of-{n}, which {F}shapes does not emit")
            failures += 1
    print(f"OK CHN-2 published shapes ⊆ {sorted(shapes)}")
    import glob
    try:
        baseline = json.loads(BASELINE.read_text())["hits"]
    except OSError:
        baseline = {}
    except (KeyError, ValueError):
        raise ValueError(f"{BASELINE.name} is unreadable -- regenerate it with --write")
    if not all(isinstance(v, dict) for v in baseline.values()):
        raise ValueError(f"{BASELINE.name} is not per-file -- regenerate it with --write")
    counts = {}
    for pattern, groups in ANYWHERE:
        hits = 0
        counts[pattern] = {}
        for file in sorted(glob.glob(str(ROOT / "*.md"))) + sorted(glob.glob(str(ROOT / "docs/*.md"))) + sorted(glob.glob(str(ROOT / "docs/adr/*.md"))):
            body = " ".join(open(file).read().split()).translate(SUPERSCRIPT)
            for match in re.finditer(pattern, body):
                hits += 1
                rel = os.path.relpath(file, ROOT)
                counts[pattern][rel] = counts[pattern].get(rel, 0) + 1
                for group, names in zip(match.groups(), groups):
                    admissible = {int(emitted[n]) for n in names}
                    if int(group) not in admissible:
                        print(f"  {os.path.basename(file)} publishes {group} where "
                              f"{' or '.join(n.removeprefix(V) for n in names)} emits {sorted(admissible)} ({pattern})")
                        failures += 1
            if pattern not in SHAPE_EXEMPT:
                exact = re.compile(pattern)
                for match in re.finditer(shape_of(pattern), body):
                    if not exact.match(body, match.start()):
                        print(f"  {os.path.basename(file)} carries {match.group()!r}, shaped like "
                              f"{pattern} but not matching it -- a malformed copy")
                        failures += 1
        if hits == 0:
            raise ValueError(f"corpus-wide pattern matched nothing: {pattern}")
        # Per FILE, not an aggregate: a copy that stops matching in one file while a new one
        # appears in another must not net to zero.
        fell = {f: (n, counts[pattern].get(f, 0)) for f, n in baseline.get(pattern, {}).items()
                if counts[pattern].get(f, 0) < n}
        if fell:
            print(f"  copies of {pattern} stopped matching: {fell} (recorded, found) -- edit the "
                  f"copy back, or its owner's declaration, together")
            failures += 1
        else:
            print(f"OK {hits} occurrence(s) of {pattern} agree")
    removed = [pattern for pattern in baseline if pattern not in counts]
    for pattern in removed:
        print(f"  pattern {pattern} is in the baseline but no longer scanned -- removing a "
              f"pattern removes a check; record it with --write if that is meant")
    if counts != baseline:
        # A rise is a new copy and must be RECORDED, in the same commit, or CI only ever
        # rewrites an ephemeral checkout and the ratchet never persists; a fall was reported
        # above. `--write` regenerates, as the regions gate's does -- and a removed pattern is
        # exactly what `--write` is for, so it does not block the write.
        if "--write" in sys.argv and not failures:
            BASELINE.write_text(json.dumps({"hits": counts, "note": "Hit count per corpus-wide "
                "pattern, per file. Ratchet: may rise (a new copy, recorded with `check_copies.py --write`), "
                "never fall (a copy that stopped matching)."}, indent=2, ensure_ascii=False) + "\n")
            print(f"baseline written: {len(counts)} pattern(s)")
        else:
            risen = {k: {f: (baseline.get(k, {}).get(f, 0), n) for f, n in v.items()
                         if n > baseline.get(k, {}).get(f, 0)} for k, v in counts.items()}
            risen = {k: v for k, v in risen.items() if v}
            if risen:
                print(f"  new copies found, not recorded: {risen} -- run tools/check_copies.py --write "
                      f"and commit tools/copies-baseline.json with the copy")
                failures += 1
            failures += len(removed)
    for file, rid, name in TEXTS:
        tagged_with([name], rid, rid)
        body = requirement(file, rid)
        text = " ".join(emitted[name].split())
        if text not in body:
            print(f"  {rid} missing the text {name} emits: {text}")
            failures += 1
        else:
            print(f"OK {rid} carries {name.removeprefix(V)}")
    if failures:
        print(f"\nFAIL: {failures} inline figure(s) differ from what the declarations emit. "
              f"Change the declaration and the sentence together.")
        return 1
    print("All inline figures match their declarations.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError) as error:
        print(f"FAIL: {error}")
        sys.exit(1)
