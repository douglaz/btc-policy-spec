#!/usr/bin/env bash
# Run every gate that guards this specification set.
#
# Ported from the provisiond specification set on 2026-09-09, where they were
# first written after living in a scratch directory that was cleaned by age.
# They are committed here so the checks guarding the specifications outlive
# the machine that ran them last.
#
# Each gate runs to completion and its exit status is captured directly -- never
# through a pipe, which would report the status of the last command in the
# pipeline rather than the gate's own.
#
# Exit 0 means every selected stage passed. Exit 1 means a gate or cache write
# failed, exit 2 means an invocation or setup error, and exit 3 means quick mode
# requires a full run.

set -uo pipefail

start=$SECONDS
quick=false
base=HEAD
usage() {
  echo "usage: check-all.sh [--quick [--base <commit>]]" >&2
  exit 2
}

case $# in
  0) ;;
  1) [[ $1 == --quick ]] || usage; quick=true ;;
  3) [[ $1 == --quick && $2 == --base && -n $3 ]] || usage; quick=true; base=$3 ;;
  *) usage ;;
esac

cd "$(dirname "$0")/.." || exit 2

# One run per folder at a time: the gates write into the tree they check. The lock is on this
# folder itself. Full mode waits for it and quick mode reports contention immediately.
exec 9<. || exit 2
flock -n 9; lock_rc=$?
if [ "$lock_rc" -eq 1 ]; then
  if "$quick"; then
    echo "check-all.sh: another run holds this folder; retry quick mode after it finishes" >&2
    exit 2
  fi
  echo "check-all.sh: another run holds this folder; waiting for it to finish"
  flock 9; lock_rc=$?
fi
[ "$lock_rc" -eq 0 ] || { echo "check-all.sh: cannot lock this folder (flock exit $lock_rc)" >&2; exit 2; }

declare -a NAMES=()
declare -a CODES=()
overall=0
TIMEFORMAT='  Stage wall time: %3Rs'

run() {
  local name="$1"; shift
  echo
  echo "=============================================================="
  echo "  $name"
  echo "=============================================================="
  time "$@"
  local rc=$?
  NAMES+=("$name")
  CODES+=("$rc")
  [ "$rc" -ne 0 ] && overall=1
  return 0
}

if "$quick"; then
  python3 -B tools/quick_cache.py restore "$base" || exit "$?"
else
  # Source exports, including the flake check, have no Git index to key a cache.
  formal_state=
  if [[ -e .git ]]; then
    formal_state=$(python3 -B tools/quick_cache.py inputs) || overall=1
  fi
  # The document stages below read the four outputs of this stage.
  run "formal       (Lean build, axiom policy, kernel replay, @[req] index, regions, values)" bash tools/check_formal.sh
fi

run "identifiers  (append-only, dangling, gaps, ADR refs, @[req] tags)" python3 tools/check_ids.py
run "fixtures     (WIR-1 JSON profile, hex ids, mermaid)"   python3 tools/check_fixtures.py
run "obligations  (a duty assigned to another requirement)" python3 tools/check_obligations.py
run "coverage     (requirements exercised by CNF items)"   python3 tools/check_coverage.py
run "citations    (a claim about what another requirement says; BtcPolicy names, full and short)" python3 tools/check_citations.py
run "vectors      (every published digest recomputed)"     python3 tools/check_vectors.py
run "copies       (every inline figure is what its declaration emits)" python3 tools/check_copies.py
run "regions      (a marked region is what its declaration emits)" python3 tools/check_regions.py

if ! "$quick" && [[ -n $formal_state && ${CODES[0]} -eq 0 ]]; then
  python3 -B tools/quick_cache.py store "$formal_state" || overall=1
fi

echo
echo "=============================================================="
echo "  SUMMARY"
echo "=============================================================="
for i in "${!NAMES[@]}"; do
  if [ "${CODES[$i]}" -eq 0 ]; then status="PASS"; else status="FAIL"; fi
  printf '  %-4s  %s\n' "$status" "${NAMES[$i]}"
done
printf '  Total wall time: %ss\n' "$((SECONDS - start))"
echo

if [ "$overall" -eq 0 ]; then
  echo "All gates passed."
else
  echo "One or more gates FAILED."
fi
exit "$overall"
