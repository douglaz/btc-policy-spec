#!/usr/bin/env python3
"""Plant one retained Escape guard value and require exactly its designated failures."""

from collections import Counter
from pathlib import Path
import re
import subprocess
import sys


CONTROLS = {
    "accounting": (
        "RetainedRelease", "currentAccounting", "AccountingRule", "retained", "historical",
        ("retained_second_spend_releases_and_assembles",),
    ),
    "clawback": (
        "EscapeAccounting", "currentClawback", "ClawbackRule", "coverageExempt", "coverageControlled",
        (
            "clawback_after_retirement",
            "signed_clawback_first_queues_after_lockdown",
            "distinct_commitments_need_distinct_authority_slots",
            "ordinary_clawback_survives_failed_sweep_snapshot",
            "ordinary_clawback_survives_automatic_journal_advance",
            "fresh_clawback_prunes_selected_pair_before_verification",
        ),
    ),
    "cohort": (
        "EscapeAccounting", "currentCohort", "CohortRule", "checkedMaterial", "selectedIds",
        ("release_freezes_checked_cohort",),
    ),
    "depth": (
        "Retirement", "current", "Boundary", "inclusiveTen", "eleven",
        ("retirement_boundary", "retry_commit_uses_the_accepted_exact_range"),
    ),
    "frozen-prune": (
        "RetainedRelease", "currentFrozenPrune", "FrozenPrune", "ordinary", "protect",
        ("fresh_clawback_prunes_selected_pair_before_verification",
         "frozen_and_ordinary_cleanup_agree_before_T"),
    ),
    "finalization-rank": (
        "RetainedRelease", "currentFinalizationRank", "FinalizationRank", "eligible", "held",
        ("journal_eligible_quorum_drives_rank",),
    ),
}
EXHIBIT = "BtcPolicy/Exhibits/EscapeAccounting.lean"
DECLARATION = re.compile(r"^(?:private )?(?:def|theorem|abbrev|structure|inductive) (\w+)")


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in CONTROLS:
        raise SystemExit(f"Usage: {sys.argv[0]} {'|'.join(CONTROLS)}")
    module, guard, typ, current, alternate, expected = CONTROLS[sys.argv[1]]
    root = Path(__file__).resolve().parent / "formal"
    source = root / "BtcPolicy" / f"{module}.lean"
    original = source.read_bytes()
    old = f"def {guard} : {typ} := .{current}\n".encode()
    new = f"def {guard} : {typ} := .{alternate}\n".encode()
    if original.count(old) != 1:
        raise SystemExit(f"Expected one matching guard in {source.name}")

    try:
        source.write_bytes(original.replace(old, new))
        built = subprocess.run(
            ["lake", "build", "BtcPolicy", "BtcPolicy.Exhibits"],
            cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
    finally:
        source.write_bytes(original)

    errors = [
        line for line in built.stdout.splitlines() if line.startswith("error:")
        and line not in ("error: Lean exited with code 1", "error: build failed")
    ]
    pattern = rf"error: {re.escape(EXHIBIT)}:(\d+):\d+: Tactic `decide` proved that the proposition"
    matches = [re.fullmatch(pattern, error) for error in errors]
    if (built.returncode != 1 or len(matches) != len(expected) or not all(matches)
            or built.stdout.count("\nis false\n") != len(expected)):
        print(built.stdout, end="")
        raise SystemExit(f"Expected exactly {len(expected)} false proposition(s) in {EXHIBIT}")

    lines = (root / EXHIBIT).read_text().splitlines()
    failed = []
    for match in matches:
        declarations = filter(None, map(DECLARATION.match, lines[:int(match[1])]))
        failed.append(list(declarations)[-1][1])
    if Counter(failed) != Counter(expected):
        print(built.stdout, end="")
        raise SystemExit(f"Expected {expected}, found {failed}")
    print(f"{guard}: exactly {len(expected)} error(s) in {EXHIBIT}: {', '.join(expected)}")


if __name__ == "__main__":
    main()
