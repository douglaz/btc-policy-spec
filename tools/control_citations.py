#!/usr/bin/env python3
"""Negative and positive controls for tools/check_citations.py.

Runs on a scratch copy of the tree. The grammar cases run in process
(check_citations.reader): the tree is read once, each case adds one probe text in a root
document, a Lean docstring and an ADR, and the exit status and the one diagnostic must be the
named ones. On the clean copy the in-process result must equal the entry point's. The other
cases run the entry point: suffix quotations, text only another ADR carries, names, frozen
records, nested block comments and a missing declaration list. A red for another reason is not
evidence, so every red case names its diagnostic.
"""

import contextlib
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = pathlib.Path(__file__).resolve().parent.parent
assert (ROOT / "tools/formal/.lake/declarations.txt").is_file(), "run tools/check_formal.sh first"


def ignored(directory, names):
    skip = {".git", "__pycache__", ".beads"}
    return [n for n in names if n in skip or (n == "build" and pathlib.Path(directory).name == ".lake")]


scratch = tempfile.TemporaryDirectory(prefix="citation-controls-")
os.chdir(shutil.copytree(ROOT, pathlib.Path(scratch.name) / "repo", ignore=ignored))

def gate():
    """The gate's entry point, on the scratch copy."""
    result = subprocess.run([sys.executable, "tools/check_citations.py"],
                            capture_output=True, text=True)
    return result.returncode, result.stdout + result.stderr


def requirement(text, identifier):
    """A requirement's body, for a case that must quote its current words."""
    found = re.search(rf"^\*\*{identifier}\*\*(.*?)(?=^\*\*[A-Z]+-\d+\*\*|^#|\Z)", text, re.M | re.S)
    assert found, f"{identifier} has no body; re-point this control"
    return " ".join(found[1].split())


def count(output):
    match = re.search(r"quoted attributions verified: (\d+), (\d+) of them", output)
    assert match, output
    return tuple(map(int, match.groups()))

rc, output = gate()
assert rc == 0, output
initial = count(output)
sys.path.insert(0, "tools")
import check_citations
probe_gate = check_citations.reader()
assert probe_gate({}) == (rc, output), "in-process report differs from the entry point's"
in_process = 0

def verify(label, source, rc, output, owner=None, kind="attributes", delta=0):
    if owner is None:
        assert rc == 0, (label, rc, output)
        expected = (initial[0] + delta,
                    initial[1] + (delta if source.endswith(".lean") else 0))
        assert count(output) == expected, (label, expected, output)
    else:
        assert rc == 1, (label, rc, output)
        diagnostics = [line.strip() for line in output.splitlines()
                       if line.startswith("  ") and not line.startswith("      ")]
        if kind == "attributes":
            expected = f"{source} attributes to {owner} a phrase {owner} does not contain:"
        elif kind == "unquoted":
            expected = f"{source} reports what {owner} says without quoting it:"
        elif kind == "refused":
            expected = (f"{source} quotation after `{owner}` has no closing mark in its "
                        "chunk; join quoted fragments with … within one chunk")
        elif kind.startswith("worded:"):
            expected = (f"{source} puts “{kind[7:]}” between `{owner}` and its verb, "
                        "which the gate does not read")
        else:
            expected = (f"{source} quotation after `{owner}` is cut by nested straight "
                        "quotes; write the inner quotes curly")
        assert diagnostics == [expected], (label, expected, output)
    print(f"PASS {source}: {label} (gate exit {rc})", flush=True)

false = "the moon is made of green cheese and nothing else"
good = "No signature path MAY bypass the policy checks"
inner = ('`DUR-5`\'s “A refused Carrier MUST NOT open any candidate” '
         'preserves the existing opening bits')
delivery = ('The state starts “definitely not sent”, advances to “possibly delivered, '
            'exact bytes” on EVERY attempt that is not `NotSent` — BEFORE the status '
            'line or body is decoded — and never moves backward')
man_inner = ('Unsealed they were not adjustable either — `OPS-1` states '
             '“Once a vault is sealed, nothing an Operator can do reconfigures it”, and')
ratchet = 'below the time ratchet (`DUR-7`) that `SPN-38` reads the close against'
# Long cases defeat the bounded matcher; near and far strays distinguish
# attribution repair from a length-only change. Delayed openers require
# repair at reads too. A following mark counts as a direct opener where
# a quotation can open at it. The ending-attribution cases exercise that
# qualification; later verb openers expose intervening strays.
long_false = false + " filler" * 70
far_prose = "ordinary prose " * 35
assert len(long_false) > 400 and len(far_prose) > 400
long_match = re.search(r"A pass whose tip is below [^\"“”]{400,900}?(?=[.;])",
                       requirement(pathlib.Path("10-watchtower-and-chain.md").read_text(), "WTC-14"))
assert long_match, "WTC-14 no longer carries the long sentence this control quotes"
long_good = re.sub(r"[.!?](?= )", " …", long_match.group())
assert len(long_good) > 400
long_tail = long_good[:400] + long_good[400:].replace(" ", " umbrella ", 1)
partials = ('The store holds at most one partial per `(candidate, input, signer)`. '
            'A duplicate is an idempotent `ACCEPTED` and never displaces the first')
joined = partials.replace('. ', ' … ')
cases = [
    # A sentence end leaves both direct forms without a closing mark in the chunk.
    ("colon quotation crosses sentence end", f'`NCH-25`: "{partials}"',
     "NCH-25", "refused", 0),
    ("curly possessive quotation crosses sentence end", f"`NCH-25`'s “{partials}”",
     "NCH-25", "refused", 0),
    # An unclosed direct opener is refused even when its attribution owns a later
    # closed quotation. Keep that later quotation genuine to isolate the refusal.
    ("unclosed colon opener owns later closed quotation", f'`OVR-1`: "foo “{good}” and more',
     "OVR-1", "refused", 0),
    ("unclosed possessive opener owns later closed quotation", f'`OVR-1`\'s "foo “{good}” and more',
     "OVR-1", "refused", 0),
    # The named fix checks the second fragment, including a changed word there.
    ("colon quotation joins sentences with ellipsis", f'`NCH-25`: "{joined}"',
     None, "attributes", 1),
    ("joined colon quotation checks second fragment",
     f'`NCH-25`: "{joined.replace("never", "always")}"',
     "NCH-25", "attributes", 0),
    # Teaching prose outside the AGENTS.md example does not bypass the refusal.
    ("teaching prose does not exempt split quotation",
     f'This is checkable; `NCH-25`: "{partials}"', "NCH-25", "refused", 0),
    ("delayed quotation ending in reads",
     f'`OVR-1` reads, in full, "{false} when `DOM-1` reads" here',
     "OVR-1", "attributes", 0),
    ("that quotation ending in reads",
     f'`OVR-1` reads that "{false} when `DOM-1` reads" here',
     "OVR-1", "attributes", 0),
    # Red only under the earlier pairing: dropping that reading turns it green.
    ("unintroduced quotation with inner attribution preserves later false quote",
     f'`SPN-30` requires "{ratchet}"; `OVR-1` says that "{false}"',
     "OVR-1", "attributes", 0),
    ("second quotation ending in reads",
     f'`OVR-1` says "{good}" and "{false} when `DOM-1` reads" here',
     "OVR-1", "attributes", 0),
    ("delayed quotation ending in colon",
     f'`OVR-1` reads, in full, "{false} under `DOM-1`:" here',
     "OVR-1", "attributes", 0),
    ("genuine delayed quotation ending in states",
     '`MAN-2` says that "Unsealed they were not adjustable either — `OPS-1` states" in full',
     None, "attributes", 1),
    ("later verb owns its quote after possessive and short stray",
     f'`OVR-1`\'s "{good}", but the " mark, `DOM-1` says "{false}"',
     "DOM-1", "attributes", 0),
    ("later verb owns its quote after short stray",
     f'`OVR-1` says "{good}"; a " b, `DOM-1` says "{false}"',
     "DOM-1", "attributes", 0),
    ("long false colon", f'`OVR-1`: "{long_false}"',
     "OVR-1", "attributes", 0),
    ("long false curly possessive", f"`OVR-1`'s “{long_false}”",
     "OVR-1", "attributes", 0),
    ("long false reads", f'`OVR-1` reads "{long_false}"',
     "OVR-1", "attributes", 0),
    ("near stray before reads", f'A 6" field and the node reads it, and `OVR-1` reads "{false}"',
     "OVR-1", "attributes", 0),
    ("near stray before delayed reads quote",
     f'A 6" field and the node reads it, and `OVR-1` reads, in full, "{false}"',
     "OVR-1", "attributes", 0),
    ("far inch mark before reads", f'Field is 6" {far_prose} and `OVR-1` reads "{false}"',
     "OVR-1", "attributes", 0),
    ("far non-digit stray before reads", f'Field is " {far_prose} and `OVR-1` reads "{false}"',
     "OVR-1", "attributes", 0),
    ("later verb owns its quote after stray",
     f'`OVR-1` says "{good}"; a " mark, and `DOM-1` says "{false}"',
     "DOM-1", "attributes", 0),
    ("changed word beyond the earlier bound", f'`WTC-14`: "{long_tail}"',
     "WTC-14", "attributes", 0),
    ("changed word beyond the earlier bound, curly", f'`WTC-14`: “{long_tail}”',
     "WTC-14", "attributes", 0),
    ("genuine long reads", f'`WTC-14` reads "{long_good}"',
     None, "attributes", 1),
    ("long straight quotation followed by another quotation",
     f'`WTC-14` says "{long_good}", which every pass must follow and repeat, and '
     '"A pass whose tip is below the newest anchor MUST return without advancing"',
     "WTC-14", "attributes", 0),
    ("curly marks fix long quotation followed by another quotation",
     f'`WTC-14` says “{long_good}”, which every pass must follow and repeat, and '
     '“A pass whose tip is below the newest anchor MUST return without advancing”',
     None, "attributes", 1),
    ("valid straight", f'`OVR-1`\'s "{good}"', None, "attributes", 1),
    ("valid curly", f'`OVR-1`\'s “{good}”', None, "attributes", 1),
    ("false straight", f'`OVR-1`\'s "{false}"', "OVR-1", "attributes", 0),
    ("false curly", f'`OVR-1`\'s “{false}”', "OVR-1", "attributes", 0),
    ("possessive then colon", f'`OVR-1`\'s "{good}"; `DOM-1`: “{false}”',
     "DOM-1", "attributes", 0),
    ("verb then possessive", f'`OVR-1` says "{good}"; `DOM-1`\'s “{false}”',
     "DOM-1", "attributes", 0),
    ("bare citation takes no quote", f'`OVR-1`\'s "{good}"; `DOM-1` “{false}”',
     "OVR-1", "attributes", 0),
    ("historical prose does not exempt", f'Previously, `OVR-1`\'s "{false}"',
     "OVR-1", "attributes", 0),
    ("historical quote does not exempt", f'`OVR-1`\'s "the original {false}"',
     "OVR-1", "attributes", 0),
    ("for example prose does not exempt possessive", f'For example, `OVR-1`\'s "{false}"',
     "OVR-1", "attributes", 0),
    ("for example prose does not exempt verb",
     'For example, `OVR-1` says "a phrase OVR-1 has never contained anywhere"',
     "OVR-1", "attributes", 0),
    ("for example inside quote does not exempt", '`OVR-1` says "x for example y z w"',
     "OVR-1", "attributes", 0),
    ("teaching phrase inside quote does not exempt", f'`OVR-1` says "x checkable; y {false}"',
     "OVR-1", "attributes", 0),
    ("for example prose keeps unquoted counted", 'For example, `OVR-1` says this rule applies',
     "OVR-1", "unquoted", 0),
    ("teaching prose does not exempt false quote",
     f'`OVR-1` says "{false}" is checkable; the rest is an assertion',
     "OVR-1", "attributes", 0),
    ("checkable prose does not exempt false quote",
     f'`OVR-1` says "{false}" is checkable; more prose follows',
     "OVR-1", "attributes", 0),
    ("assertion prose does not exempt false quote",
     f'`OVR-1` says "{false}" is an assertion',
     "OVR-1", "attributes", 0),
    ("claim prose does not exempt false quote",
     f'`OVR-1` says "{false}" is a claim, and more prose follows',
     "OVR-1", "attributes", 0),
    ("quoted inner verb", '`MAN-2`\'s "Unsealed they were not adjustable either — '
     '`OPS-1` states “Once a vault is sealed, nothing an Operator can do reconfigures '
     'it”, and"', None, "attributes", 1),
    ("quoted inner possessive", f'`DUR-10`\'s "{inner}"', None, "attributes", 1),
    ("colon quotes inner possessive", f'`DUR-10`: "{inner}"', None, "attributes", 1),
    ("stray straight quote", f'Field is 6" wide and `OVR-1`\'s “{false}”',
     "OVR-1", "attributes", 0),
    ("stray straight quote before false straight", f'Field is 6" wide and `OVR-1`\'s "{false}"',
     "OVR-1", "attributes", 0),
    ("stray straight quote before valid straight", f'Field is 6" wide and `OVR-1`\'s "{good}"',
     None, "attributes", 1),
    ("stray straight quote before colon", f'Field is 6" wide and `OVR-1`: "{false}"',
     "OVR-1", "attributes", 0),
    ("stray straight quote before short quotation", 'Field is 6" wide and `MAN-3`\'s "currently `5`"',
     None, "attributes", 0),
    ("stray straight quote before split quotation", 'Field is 6" wide and `OVR-1`\'s "The rule ends. The next sentence starts"',
     "OVR-1", "refused", 0),
    ("stray straight quote with historical prose does not exempt", f'Previously, field is 6" wide and `OVR-1`\'s "{false}"',
     "OVR-1", "attributes", 0),
    ("stray straight quote with historical word inside", f'Field is 6" wide and `OVR-1`\'s "the original {false}"',
     "OVR-1", "attributes", 0),
    ("stray straight quote with quoted inner possessive", f'Field is 6" wide and `DUR-10`\'s "{inner}"',
     None, "attributes", 1),
    ("later false after possessive", f'`OVR-1`\'s "{good}"; field is 6" wide and `DOM-1`\'s "{false}"',
     "DOM-1", "attributes", 0),
    ("later false after speech verb", f'`OVR-1` says "{good}"; field is 6" wide and `DOM-1`\'s "{false}"',
     "DOM-1", "attributes", 0),
    ("later false after consultative prefix", f'Field is 6" wide; `DOM-1` reads the record and `OVR-1`\'s "{false}"',
     "OVR-1", "attributes", 0),
    ("later false after short straight quote", f'`MAN-3`\'s "currently `5`"; field is 6" wide and `DOM-1`\'s "{false}"',
     "DOM-1", "attributes", 0),
    ("later false after short curly quote", f'`MAN-3`\'s “currently `5`”; field is 6" wide and `DOM-1`\'s "{false}"',
     "DOM-1", "attributes", 0),
    ("later valid after possessive", f'`OVR-1`\'s "{good}"; field is 6" wide and `OVR-1`\'s "{good}"',
     None, "attributes", 2),
    ("later valid after speech verb", f'`OVR-1` says "{good}"; field is 6" wide and `OVR-1`\'s "{good}"',
     None, "attributes", 2),
    ("later valid after consultative prefix", f'Field is 6" wide; `DOM-1` reads the record and `OVR-1`\'s "{good}"',
     None, "attributes", 1),
    ("later valid after short quote", f'`MAN-3`\'s "currently `5`"; field is 6" wide and `OVR-1`\'s "{good}"',
     None, "attributes", 1),
    ("later short quote stays skipped", f'`OVR-1`\'s "{good}"; field is 6" wide and `MAN-3`\'s "currently `5`"',
     None, "attributes", 1),
    ("later historical word inside", f'`OVR-1`\'s "{good}"; field is 6" wide and `DOM-1`\'s "the original {false}"',
     "DOM-1", "attributes", 0),
    ("later historical prose does not exempt", f'`OVR-1`\'s "{good}"; previously, field is 6" wide and `DOM-1`\'s "{false}"',
     "DOM-1", "attributes", 0),
    ("later quoted historical marker does not exempt", f'`POL-18`\'s "a retry keeps the original reservation time"; field is 6" wide and `DOM-1`\'s "{false}"',
     "DOM-1", "attributes", 0),
    ("later quoted inner possessive", f'`OVR-1`\'s "{good}"; field is 6" wide and `DUR-10`\'s "{inner}"',
     None, "attributes", 2),
    ("later quoted inner possessive after speech verb", f'`DUR-10` says "{inner}"; field is 6" wide and `DOM-1`\'s "{false}"',
     "DOM-1", "attributes", 0),
    ("later false after consultative read and stray quote", f'`DOM-1` reads the record; field is 6" wide and `OVR-1`\'s "{false}"',
     "OVR-1", "attributes", 0),
    ("quoted inner possessive in second quotation", '`DUR-10`\'s "Every holder decision whose intent names a pair"; '
     f'and "{inner}"', None, "attributes", 1),
    ("curly inner quotes", f'`OPR-49`\'s "{delivery}"', None, "attributes", 1),
    ("nested straight quotes", '`OPR-49`\'s "' + delivery.replace('“', '"').replace('”', '"') + '"',
     "OPR-49", "cut", 0),
    ("historical prose does not exempt nested straight quotes",
     'Previously, `OPR-49`\'s "' + delivery.replace('“', '"').replace('”', '"') + '"',
     "OPR-49", "cut", 0),
    ("short quotation stays skipped", '`MAN-3`\'s "currently `5`"', None, "attributes", 0),
    ("unquoted attribution fails", '`OVR-1` says this rule applies', "OVR-1", "unquoted", 0),
    # History markers do not exempt unquoted attributions or false quotes.
    ("historical prose keeps unquoted counted", 'Previously, `OVR-1` says this rule applies',
     "OVR-1", "unquoted", 0),
    ("no longer prose keeps unquoted counted",
     'This set no longer records status; `OVR-1` says the rule applies',
     "OVR-1", "unquoted", 0),
    ("short quoted historical marker keeps unquoted counted",
     'Here "it said" appears, and `OVR-1` says the vault is fine',
     "OVR-1", "unquoted", 0),
    # Pairing restarts after says, so the inch mark before it cannot swallow
    # its quotation: that case now fails as attributes, naming OVR-1 alone.
    ("historical prose with inch mark checks false quote",
     'Previously a 6" field and `OVR-1` says "a phrase OVR-1 has never contained anywhere"',
     "OVR-1", "attributes", 0),
    ("unquoted says remains counted beside ordinary reads prose", '`OVR-1` says this rule applies, whose close it reads',
     "OVR-1", "unquoted", 0),
    ("genuine earlier quote does not supply a later attribution's quote",
     '`POL-18` says "a retry keeps the original reservation time"; `OVR-1` says this rule applies',
     "OVR-1", "unquoted", 0),
    ("consultative reads", '`OVR-1` reads the record', None, "attributes", 0),
    ("consultative read", '`OVR-1` read the record', None, "attributes", 0),
    ("quoted reads checked", f'`OVR-1` reads "{false}"', "OVR-1", "attributes", 0),
    ("summary verb excluded", '`OVR-1` forbids automatic retry', None, "attributes", 0),
    # KNOWN words preserve checking and ownership; UNREAD stays unread. Other words
    # are refused with their owner, except consults, which leave later claims visible.
    ("known word checks false quote", f'`OVR-1` also says "{false}"',
     "OVR-1", "attributes", 0),
    ("known word verifies genuine quote", f'`OVR-1` now says "{good}"',
     None, "attributes", 1),
    ("known word keeps unquoted counted", '`OVR-1` still says the rule applies',
     "OVR-1", "unquoted", 0),
    ("known word owns its quote after another attribution",
     f'`OVR-1` says "{good}"; `DOM-1` now says "{good}"', "DOM-1", "attributes", 0),
    ("consult after another word leaves a later attribution read",
     f'`OVR-1` plainly reads x " `DOM-1` says that "{false}"', "DOM-1", "attributes", 0),
    ("withdrawn-wording form stays unread", f'`OVR-1` once said "{false}"',
     None, "attributes", 0),
    ("withdrawn-wording form after an attribution is checked",
     f'`OVR-1` says "{good}", and `DOM-1` once said "{false}"', "OVR-1", "attributes", 0),
    ("other word refused beside a genuine quote", f'`OVR-1` plainly says "{good}"',
     "OVR-1", "worded:plainly", 0),
    ("negation refused", f'`OVR-1` never says "{good}"', "OVR-1", "worded:never", 0),
    ("no longer refused without a quote", '`OVR-1` no longer says the rule applies',
     "OVR-1", "worded:no longer", 0),
    ("other word after another attribution is refused, naming it",
     f'`OVR-1` says "{good}"; `DOM-1` plainly says "{good}"', "DOM-1", "worded:plainly", 0),
    ("capitalized word refused", f'`OVR-1` Plainly says "{good}"',
     "OVR-1", "worded:Plainly", 0),
    ("hyphenated word refused", f'`OVR-1` self-evidently states "{good}"',
     "OVR-1", "worded:self-evidently", 0),
    ("apostrophe word refused", f'`OVR-1` doesn\'t read "{good}"',
     "OVR-1", "worded:doesn't", 0),
    ("uppercase withdrawn marker refused", f'`OVR-1` ONCE said "{false}"',
     "OVR-1", "worded:ONCE", 0),
    ("unquoted reads after another word is a consult", '`OVR-1` then reads the record',
     None, "attributes", 0),
    ("no longer reads without a quote is a consult", '`OVR-1` no longer reads the register',
     None, "attributes", 0),
    ("uppercase word before unquoted read is a consult",
     '`WTC-11` MUST read the tip before every pass', None, "attributes", 0),
    ("passive auxiliary is no attribution",
     '`DUR-21` through `DUR-31` are stated for one Escape', None, "attributes", 0),
    ("possessive's noun is no attribution", "`DUR-14`'s update reads the resident register",
     None, "attributes", 0),
    ("refused shape inside a quotation names the owner",
     f'`OVR-1` says "{false} where `DOM-1` never says more"', "OVR-1", "attributes", 0),
    ("refused phrase keeps its false quote from an earlier owner",
     f'`OVR-1` says "{good}"; `DOM-1` plainly says "{false}"', "DOM-1", "worded:plainly", 0),
]
# Each KNOWN and UNREAD word as decided, written out here so that dropping one from the
# gate's lists turns a row red; and the case, pairing, line-break and word-class details.
cases += [(f"known word {word} checks false quote", f'`OVR-1` {word} says "{false}"',
           "OVR-1", "attributes", 0)
          for word in ["own", "now", "also", "still", "itself", "only", "explicitly",
                       "currently"]]
cases += [(f"unread word {word} leaves the phrase unread", f'`OVR-1` {word} said "{good}"',
           None, "attributes", 0)
          for word in ["once", "is", "are", "was", "were", "be", "been", "being"]]
cases += [
    ("known word after a possessive checks false quote", f"`OVR-1`'s now says \"{false}\"",
     "OVR-1", "attributes", 0),
    ("known word matches case-sensitively", f'`OVR-1` NOW says "{good}"',
     "OVR-1", "worded:NOW", 0),
    ("word with a non-ASCII letter refused", f'`OVR-1` naïvely says "{good}"',
     "OVR-1", "worded:naïvely", 0),
    ("earlier pairing's quote makes reads no consult",
     '`SPN-46` plainly reads a 3" pipe and the long 5" line', "SPN-46", "worded:plainly", 0),
    ("consult's re-read keeps the earlier pairing",
     f'`OVR-1` plainly reads the record; `WTC-14` says "{long_good}"', "WTC-14", "unquoted", 0),
    ("possessive's part before says is no attribution",
     "`DUR-14`'s update says the register is resident", None, "attributes", 0),
    ("no longer across a line break refused", '`OVR-1` no\nlonger says the rule applies',
     "OVR-1", "worded:no longer", 0),
    ("curly apostrophe word refused", f'`OVR-1` doesn’t read "{good}"',
     "OVR-1", "worded:doesn’t", 0),
    ("token with a digit leaves a linked quotation", f'`OVR-1` v2 says "{false}"',
     "OVR-1", "attributes", 0),
]
# A quotation no attribution precedes is held to the last open id before it. The first two
# are the forms that carried false quotations of MAN-26 in CNF-78 and of SPN-34 in DUR-34.
cases += [
    ("relative clause checks false quote",
     f'It accepts both forms in `OVR-1`, whose compatibility rule is "{false}"', "OVR-1", "attributes", 0),
    ("negated verb checks false quote", f'It is pruned, since `OVR-1` does not "{false}"',
     "OVR-1", "attributes", 0),
    ("relative clause verifies genuine quote", f'`OVR-1`, whose first rule is "{good}"',
     None, "attributes", 1),
    ("summary verb verifies genuine quote", f'`OVR-1` requires “{good}”', None, "attributes", 1),
    ("second linked quote is checked", f'`OVR-1` requires "{good}" and "{false}"',
     "OVR-1", "attributes", 0),
    ("linked quote belongs to the last id", f'`OVR-1` and `DOM-1` require "{good}"',
     "DOM-1", "attributes", 0),
    ("id in a closed parenthesis links nothing", f'The rule (`OVR-1`) prints "{false}"',
     None, "attributes", 0),
    ("id in an open parenthesis links its quote", f'The rule (`OVR-1`: it needs "{false}")',
     "OVR-1", "attributes", 0),
    ("nearer ADR takes the quote", f'`OVR-1` follows `ADR-0031`, which decides "{false}"',
     None, "attributes", 0),
    ("id in another table cell links nothing", f'| `OVR-1` | "{false}" |', None, "attributes", 0),
    ("possessive withdrawn-wording form stays unread",
     f'`OVR-1`\'s withdrawn wording "{false}"', None, "attributes", 0),
]
# A skipped inner attribution must not end the outer owner's quotations.
for form in ["'s", " says", ":"]:
    prefix = f'`MAN-2`{form} "{man_inner}" and '
    cases += [
        (f"second false quote after inner attribution ({form})",
         prefix + f'"{false} `DUR-5`\'s “A refused Carrier MUST NOT open any candidate” and more"',
         "MAN-2", "attributes", 0),
        (f"second wrong-owner quote after inner attribution ({form})",
         prefix + f'"x `DOM-1`\'s “{false}” y"', "MAN-2", "attributes", 0),
        (f"second genuine quote after inner attribution ({form})",
         prefix + f'"{man_inner}"', None, "attributes", 1),
    ]
cases += [
    ("later false preserves earlier repaired opener",
     f'Field is " wide and `OVR-1`\'s "{good}"; `DOM-1`\'s "{false}"',
     "DOM-1", "attributes", 0),
    ("later valid preserves earlier repaired opener",
     f'Field is " wide and `OVR-1`\'s "{good}"; `OVR-1`\'s "{good}"',
     None, "attributes", 2),
    ("historical prose after inch mark does not exempt",
     f'`OVR-1`\'s "{good}"; field is 6" wide previously "unused sentence"; `DOM-1`\'s "{false}"',
     "DOM-1", "attributes", 0),
    ("historical word in quote after inch mark",
     f'`OVR-1`\'s "{good}"; field is 6" wide "previously unused"; `DOM-1`\'s "{false}"',
     "DOM-1", "attributes", 0),
]
for source in ["citation-probe.md", "tools/formal/S25Core/CitationProbe.lean",
               "docs/adr/citation-probe.md"]:
    path = pathlib.Path(source)
    assert not path.exists(), f"scratch probe path already exists: {source}"
    try:
        for label, text, owner, kind, delta in cases:
            probe = f"/-- {text}. -/\n" if source.endswith(".lean") else text + ".\n"
            verify(label, source, *probe_gate({source: probe}), owner=owner, kind=kind, delta=delta)
            in_process += 1
        # Quotation faults print before the unquoted check; fixing the quote reveals it.
        for quote, owner, kind in [(false, "OVR-1", "attributes"),
                                   (good, "DOM-1", "unquoted")]:
            text = (f'`SPN-30` requires "{ratchet}"; '
                    f'`OVR-1` says that "{quote}"; `DOM-1` says the rule applies')
            path.write_text(f"/-- {text}. -/\n" if source.endswith(".lean") else text + ".\n")
            verify(f"unquoted attribution beside earlier quotation ({kind})", source,
                   *gate(), owner=owner, kind=kind)
        # The earlier reading adds an unquoted owner beside a genuine long quotation.
        label = "earlier reading adds unquoted attribution"
        from check_citations import EARLIER_MAX_QUOTE_CHARS
        assert len(long_good) > EARLIER_MAX_QUOTE_CHARS, (label, len(long_good))
        text = f'`CHN-1` says the rule applies; `WTC-14` says "{long_good}"'
        path.write_text(f"/-- {text}. -/\n" if source.endswith(".lean") else text + ".\n")
        rc, output = gate()
        assert rc == 1, (label, rc, output)
        expected = (initial[0] + 1, initial[1] + source.endswith(".lean"))
        assert count(output) == expected, (label, expected, output)
        diagnostics = [line for line in output.splitlines()
                       if line.startswith("  ") and not line.startswith("      ")]
        expected = [f"  {source} reports what {owner} says without quoting it:"
                    for owner in ["CHN-1", "WTC-14"]]
        assert diagnostics == expected, (label, expected, output)
        print(f"PASS {source}: {label} (gate exit {rc})", flush=True)
        # The example's exemption belongs to AGENTS.md: the same chunk elsewhere is read.
        # No space inside the Lean delimiters: the chunk must be the example exactly.
        from check_citations import DOCSTRING, SPLIT, TEACHING_EXAMPLE
        label = "AGENTS.md example copied into another source"
        probe = (f"/--{TEACHING_EXAMPLE}-/\n" if source.endswith(".lean")
                 else TEACHING_EXAMPLE + "\n")
        read = DOCSTRING.search(probe).group(1) if source.endswith(".lean") else probe
        assert TEACHING_EXAMPLE in SPLIT.split(read), (label, "plant is not the exact chunk")
        path.write_text(probe)
        rc, output = gate()
        diagnostics = [line for line in output.splitlines()
                       if line.startswith("  ") and not line.startswith("      ")]
        expected = [f"  {source} attributes to NCH-12 a phrase NCH-12 does not contain:"] * 2
        assert rc == 1 and diagnostics == expected, (label, expected, output)
        print(f"PASS {source}: {label} (gate exit {rc})", flush=True)
    finally:
        path.unlink(missing_ok=True)
assert in_process == 3 * len(cases), (in_process, len(cases))
print(f"{len(cases)} grammar cases in process for each of 3 sources", flush=True)
# Other AGENTS.md chunks are checked even beside the protected example.
agents = pathlib.Path("AGENTS.md")
original = agents.read_bytes()
text = original.decode()
anchor = 'words. `` `NCH-12` says'
assert text.count(anchor) == 1, "Quote the sentence insertion anchor drifted"
plants = [
    ("second AGENTS.md teaching chunk (appended)", "OVR-1",
     text + f'\n\n`OVR-1` says "{false}" is checkable; more prose follows.\n'),
    ("second AGENTS.md teaching chunk (before example)", "NCH-12",
     text.replace(anchor, 'words. ' + f'`NCH-12` says "{false}" is checkable; '
                  + 'more prose follows. `` `NCH-12` says', 1)),
]
try:
    for label, owner, planted in plants:
        agents.write_text(planted)
        verify(label, str(agents), *gate(), owner=owner)
finally:
    agents.write_bytes(original)
assert agents.read_bytes() == original, "AGENTS.md bytes were not restored"
verify("restored tree", "", *gate())

@contextlib.contextmanager
def planted(changes):
    """Write texts into the copy and put back what was there; None removes a file."""
    before = {p: p.read_bytes() if p.exists() else None for p in map(pathlib.Path, changes)}
    try:
        for path, text in changes.items():
            if text is None:
                pathlib.Path(path).unlink()
            else:
                pathlib.Path(path).write_text(text)
        yield
    finally:
        for path, content in before.items():
            if content is None:
                path.unlink(missing_ok=True)
            else:
                path.write_bytes(content)


def entry(label, changes, code, *expected, absent=()):
    """Run the entry point on planted texts: the exit status, and lines it must and must not print."""
    with planted(changes):
        rc, output = gate()
    lines = output.splitlines()
    assert rc == code, (label, rc, output)
    for line in expected:
        assert any(found.startswith(line) for found in lines), (label, line, output)
    for text in absent:
        assert text not in output, (label, text, output)
    print(f"PASS {label} (gate exit {rc})", flush=True)


def appended(path, text):
    original = pathlib.Path(path).read_text()
    return {path: f"{original}\n/-- {text} -/\n" if path.endswith(".lean") else f"{original}\n\n{text}\n"}


ADR_V1 = "docs/adr/0001-vault-nodes-are-the-watchtower.md"
LEAN = "tools/formal/S25Core/Figures.lean"
PROOFS = "docs/research/proof-boundaries.md"
WHITEPAPER = "docs/research/whitepaper-v2.md"
OVERVIEW = "00-overview.md"

# A quotation followed at once by one parenthesized id is checked against that id.
for file in [OVERVIEW, ADR_V1, LEAN]:
    for left, right in [('"', '"'), ("“", "”")]:
        entry(f"suffix quotation in {file}", appended(
            file, f"An example {left}carries the plaintext PIN{right} (`OPS-50`)."), 0)
        entry(f"false suffix quotation in {file}", appended(
            file, f"An example {left}carries the encrypted PIN{right} (`OPS-50`)."), 1,
            f"  {file} attributes to OPS-50 a phrase OPS-50 does not contain")

# Text found only in another ADR owns nothing, whatever it claims to define.
poison = "docs/adr/citation-unrelated.md"
for text in ["", f"**CHN-15** {false}.\n"]:
    entry("text only another ADR carries", {poison: text, "citation-probe.md": f'`CHN-15` says "{false}".\n'}, 1,
          "  citation-probe.md attributes to CHN-15 a phrase CHN-15 does not contain")

# A docstring nesting a block comment is refused, in both shapes the detector reads.
nested = pathlib.Path(LEAN).read_text()
for comment in ["/-/ remark -/", "/- remark -/"]:
    nested += f'\n/-! Intro {comment} `OVR-1` says "{false}". -/\n'
entry("block comments nested in docstrings", {LEAN: nested}, 1,
      "FAIL: 2 Lean docstring(s) nest a block comment")

# Names. A live text cites the current layer only; a frozen record may cite the archived names.
archived = next(n for n in pathlib.Path("docs/archive/v1-cited-declarations.txt").read_text().split()
                if n.count(".") == 2)
short = archived.removeprefix("BtcPolicy.")
for file in [OVERVIEW, PROOFS, WHITEPAPER, LEAN]:
    for name in ["S25.neverDeclared", "S25Core.NoSuchModule", archived]:
        entry(f"{name} in {file}", appended(file, f"See `{name}`."), 1,
              f"  {file} cites `{name}`, which the declaration list does not carry")
entry("current names", appended(OVERVIEW, "See `S25.Node.step`, `S25.Law1`, `S25Core.Node` and `S25Core.lean`."), 0)
entry("archived names in a frozen record", appended(ADR_V1, f"See `{archived}` and `{short}`."), 0)
entry("a made-up archived name in a frozen record", appended(ADR_V1, "See `BtcPolicy.neverDeclared`."), 1,
      f"  {ADR_V1} cites `BtcPolicy.neverDeclared`, which the archived name list does not carry")
entry("a made-up short form in a frozen record", appended(ADR_V1, f"See `{short}Never`."), 1,
      f"  {ADR_V1} cites `{short}Never` (read as `{archived}Never`)")

# Quotes. The archived body supports a quotation in a frozen record and nowhere else.
from check_obligations import bodies  # noqa: E402
old = bodies(pathlib.Path("docs/archive/v1-quoted-requirements.md").read_text())
rid, words = next(
    (rid, sentence) for rid, body in sorted(old.items())
    for sentence in re.findall(r"(?<=[.;] )[A-Z][A-Za-z ,]{40,90}", " ".join(body.split()))
    if check_citations.norm(sentence) not in check_citations.norm(
        " ".join(p.read_text() for p in pathlib.Path(".").glob("*.md"))))
entry("an archived quotation in a frozen record", appended(ADR_V1, f'`{rid}` says "{words}".'), 0)
for file in [OVERVIEW, PROOFS, WHITEPAPER]:
    entry(f"an archived quotation in {file}", appended(file, f'`{rid}` says "{words}".'), 1,
          f"  {file} attributes to {rid} a phrase {rid} does not contain")
entry("a linked quotation in a frozen record", appended(ADR_V1, f'`{rid}` requires "{false}".'), 0)
entry("a linked quotation in a live record", appended(PROOFS, f'`{rid}` requires "{false}".'), 1,
      f"  {PROOFS} attributes to {rid} a phrase {rid} does not contain")
entry("a false quotation in a frozen record", appended(ADR_V1, f'`{rid}` says "{false}".'), 1,
      f"  {ADR_V1} attributes to {rid} a phrase {rid} does not contain")

# The declaration list is required, never skipped.
entry("no declaration list", {"tools/formal/.lake/declarations.txt": None}, 2, "FAIL: ")
verify("restored copy", "", *gate())
