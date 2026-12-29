#!/usr/bin/env bash
# The formal layer's gate (ADR-0023, ADR-0030): build every Lean module, then run `lake exe gate`,
# which walks every constant of every project module, tagged or not, and refuses a dependency on an
# axiom outside propext / Classical.choice / Quot.sound -- so `sorry` and `native_decide` are red
# anywhere -- an `axiom` written or minted, an `implemented_by` or `extern` attribute other than the
# one Lean itself writes for a type's constructor number, a `csimp` lemma, an `init` procedure, a
# declaration that is `unsafe`, `partial` or `opaque`, a body the compiler takes for another function
# by its name, a tag that is not an identifier or names a CNF item, and an empty index. It prints the
# requirement index and writes the declaration list. Then replay every declaration of the core, the proofs and the
# exhibits through the kernel from a fresh environment (`leanchecker --fresh`), which checks the
# .olean files the build wrote rather than trusting them. Then `lake exe render` and
# `lake exe values` write the marked regions and the emitted values; the citations, copies and
# regions gates read what this script writes, so check-all.sh runs it first.
#
# It also refuses a module the build never imports: a proof file the build never reads is
# DEF-16's green check with a .lean suffix.
#
# `--no-replay` skips the kernel replay and nothing else, for a caller that needs only the files
# this script writes; check-all.sh never passes it.
#
# Needs `lake`, `lean` and `leanchecker` on PATH: run under `nix develop` (flake.nix). A missing
# tool is a failure, not a skip.
set -uo pipefail
replay=1
case "$#:${1-}" in
  0:) ;;
  1:--no-replay) replay=0 ;;
  *) echo "usage: check_formal.sh [--no-replay]" >&2; exit 2 ;;
esac
cd "$(dirname "$0")/formal" || exit 2
# The gate writes the declaration list itself; one left by an earlier run is never read stale.
rm -f .lake/declarations.txt

for tool in lake lean leanchecker; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "FAIL: $tool not on PATH -- run under 'nix develop' (see flake.nix)"
    exit 1
  fi
done

# The regions and values gates hold the Markdown to what the compiled emitters print. An
# `implemented_by` or `extern` attribute anywhere in the chain would let the compiled code differ
# from the term the kernel proved about; decision 3 refused native_decide for exactly that trust
# in compiled evaluation, so the attributes are refused here, and `csimp` with them: it too
# replaces what the compiler runs. Lean's own override for a constructor number is in no source, so
# this check has no exception. `-z` reads each file as one
# record, so an attribute written over several lines is seen too. The load-bearing check is
# the gate's axiom walk over every constant, which reads the attributes as Lean recorded them. One leaves
# no record: a local `csimp` entry changes how its own module compiles and is gone from the .olean. So the
# word itself is refused in any letter case and inside a longer name, since `Lean.Compiler.CSimp.add` makes
# the same entry from a `run_cmd`; in a macro or a comment too. The gate's own module names it, and holds no
# emitter. What this scan does not see is a program that runs during elaboration and puts the name together.
if grep -rli csimp --include='*.lean' --exclude-dir=.lake . | grep -vxF ./S25Gate/Exe.lean ; then
  echo "FAIL: csimp named in tools/formal/ -- a local one leaves no record for the gate to read (ADR-0023 decision 3)"
  exit 1
fi
if grep -rlzE '(@\[|attribute \[)[^]]*\b(implemented_by|extern|csimp)\b' --include='*.lean' --exclude-dir=.lake . ; then
  echo "FAIL: implemented_by / extern / csimp in tools/formal/ -- the emitters must print what the kernel proved about (ADR-0023 decision 3)"
  exit 1
fi

# One declaration, one identifier: a second `req` in the same bracket is accepted by Lean and the
# attribute keeps only the last, silently, and `attribute [req …] name` could retag a declaration
# after the fact. Neither is a form this set uses; both are refused at the source. Lean accepts
# either written over several lines, so both greps read each file as one record (`-z`, as the
# implemented_by check above does) and tolerate any whitespace between `req` and its string.
if grep -rlzE '@\[[^]]*\breq\s*"[^"]*"[^]]*\breq\s*"' --include='*.lean' --exclude-dir=.lake . ; then
  echo "FAIL: a declaration tagged @[req] twice -- one declaration, one identifier (ADR-0023 decision 1)"
  exit 1
fi
if grep -rlzE 'attribute \[[^]]*\breq\b' --include='*.lean' --exclude-dir=.lake . ; then
  echo "FAIL: attribute [req …] applied after the declaration -- a tag goes on the declaration it formalizes"
  exit 1
fi

# A theorem is never conformance (ADR-0023 decision 2): no CNF identifier anywhere in the
# formal tree, docstrings included.
if grep -rnE 'CNF-[0-9]+' --exclude-dir=.lake . ; then
  echo "FAIL: a CNF identifier in tools/formal/ -- a theorem is never conformance (ADR-0023 decision 2)"
  exit 1
fi

# "the project declares no `axiom`" (ADR-0023 decision 3) is enforced by `lake exe gate`, which
# walks every constant of the four libraries, the gate and the emitters included. An executable root
# cannot be imported by the gate, so each of the three is held to exactly one import and one main. A
# Lean file outside the libraries and the roots is never built, indexed or replayed.
while IFS= read -r f; do
  case "$f" in
    ./S25Core/*|./S25Proofs/*|./S25Exhibits/*|./S25Gate/*) ;;
    ./S25Core.lean|./S25Proofs.lean|./S25Exhibits.lean|./S25Gate.lean) ;;
    ./Gate.lean|./Render.lean|./Values.lean) ;;
    *)
      echo "FAIL: $f is a Lean file outside the four libraries and the three roots -- the gate cannot walk it"
      exit 1;;
  esac
done < <(find . -name '*.lean' -not -path './.lake/*' | sort)

for exe in Gate Render Values; do
  case "$exe" in Gate) m=Exe; fn=gateMain; kw="unsafe def";; Render) m=Emit; fn=renderMain; kw=def;; Values) m=Emit; fn=valuesMain; kw=def;; esac
  if ! printf 'import S25Gate.%s\n%s main : IO UInt32 := S25.%s.%s\n' "$m" "$kw" "$m" "$fn" | cmp -s - "$exe.lean"; then
    echo "FAIL: $exe.lean is not the one-line executable root -- content there escapes the gate's walk; put it in S25Gate/$m.lean"
    exit 1
  fi
done

lake build || exit 1

# Every module must be reachable from S25Gate.lean through imports, read by Lean itself
# (`lean --deps`), not by a grep that a commented-out `import` line would fool. After the build,
# because `lean --deps` resolves imports through the built .olean files and reports nothing on a
# fresh checkout; a resolver failure is a red gate, never an empty import list.
reached="S25Gate"
queue="S25Gate.lean"
while [ -n "$queue" ]; do
  next=""
  for f in $queue; do
    deps="$(lake env lean --deps "$f")" || { echo "FAIL: lean --deps $f failed: $deps"; exit 1; }
    for olean in $(echo "$deps" | grep -oE 'S25(Core|Proofs|Exhibits|Gate)(/[A-Za-z0-9_]+)*\.olean$'); do
      m="$(echo "${olean%.olean}" | tr / .)"
      case " $reached " in *" $m "*) ;; *) reached="$reached $m"; next="$next $(echo "$m" | tr . /).lean";; esac
    done
  done
  queue="$next"
done
while IFS= read -r f; do
  m="$(echo "${f%.lean}" | tr / .)"
  case " $reached " in *" $m "*) ;; *)
    echo "FAIL: $f exists but nothing imports $m from S25Gate.lean -- the build never reads it"
    exit 1;;
  esac
done < <(find S25Core S25Proofs S25Exhibits S25Gate -name '*.lean' | sort)

# Kernel replay from a fresh environment (ADR-0023 decision 3). S25Exhibits imports the core and the
# proofs, so the replay covers every theorem; S25Gate holds emitters and no theorem. It reads only the
# .olean files, so it runs beside the emitters; its own status decides.
if [ "$replay" -eq 1 ]; then
  lake env leanchecker --fresh S25Exhibits &
  checker=$!
fi

emit() {
  lake exe gate > .lake/index.jsonl || return 1
  echo "index: $(wc -l < .lake/index.jsonl) tagged declarations -> tools/formal/.lake/index.jsonl"
  echo "declarations: $(wc -l < .lake/declarations.txt) project declarations -> tools/formal/.lake/declarations.txt"
  # The marked regions and emitted values (check_regions.py and check_copies.py read these).
  lake exe render > .lake/regions.jsonl || return 1
  echo "regions: $(wc -l < .lake/regions.jsonl) marked regions -> tools/formal/.lake/regions.jsonl"
  lake exe values > .lake/values.jsonl || return 1
  echo "values: $(wc -l < .lake/values.jsonl) emitted values -> tools/formal/.lake/values.jsonl"
}
emit
emitted=$?

if [ "$replay" -eq 1 ]; then
  wait "$checker"
  rc=$?
  [ "$rc" -eq 0 ] || { echo "FAIL: leanchecker --fresh S25Exhibits exited $rc"; exit "$rc"; }
  echo "replay: leanchecker --fresh S25Exhibits accepted every declaration"
else
  echo "replay: skipped (--no-replay)"
fi
exit "$emitted"
