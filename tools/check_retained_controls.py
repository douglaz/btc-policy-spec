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
    "history-capacity": (
        "RetainedRelease", "currentCapacityBinding", "CapacityBinding", "paired", "unbound",
        (
            "cached_spend_refusal_binds_incoming_escape",
            "history_capacity_stages_bound_refusal",
            "history_capacity_preserves_exact_spend_replay",
            "history_capacity_mark_freezes_at_exact_normal_replay",
            "history_capacity_selection_requires_entry_or_slot",
            "history_capacity_tombstone_keeps_bound_ids",
        ),
    ),
    "arm-binding": (
        "RetainedRelease", "currentArmBinding", "ArmBinding", "exactAtArm", "afterComputation",
        ("lockout_mark_freezes_at_exact_normal_replay", "stored_refusal_binds_at_arm"),
    ),
    "refusal-binding-release": (
        "RetainedRelease", "currentRefusalBindingRetention", "RefusalBindingRetention",
        "release", "retain", ("cached_spend_refusal_binds_incoming_escape",),
    ),
    "early-release": (
        "RetainedRelease", "currentEarlyHistory", "EarlyHistory", "release", "retain",
        (
            "fresh_spend_early_refusal_releases_and_skips_cache",
            "clawback_early_refusal_releases_and_skips_cache",
            "refresh_commits_only_after_principal_verification",
            "empty_principals_release_history_and_skip_replay",
        ),
    ),
    "early-cache": (
        "RetainedRelease", "currentRefusalCache", "RefusalCache", "verifiedOnly", "byOrigin",
        ("fresh_spend_early_refusal_releases_and_skips_cache",
         "clawback_early_refusal_releases_and_skips_cache",
         "empty_principals_release_history_and_skip_replay"),
    ),
    "empty-principal": (
        "RetainedRelease", "currentPrincipalInputs", "PrincipalInputs", "nonempty", "vacuous",
        ("empty_principals_release_history_and_skip_replay",),
    ),
    "backend-selection": (
        "RetainedRelease", "currentBackendSelection", "BackendSelection", "released", "reserved",
        ("backend_refusal_releases_selection_slot",),
    ),
    "composer-methods": (
        "ComposerView", "currentMethods", "MethodInventory", "targeted", "confirmedOnly",
        ("tenth_read_is_targeted",),
    ),
    "composer-view": (
        "ComposerView", "currentView", "ChangeView", "sameTip", "unanchored",
        ("wrong_tip_cannot_witness_change",),
    ),
    "composer-confirmed-only": (
        "ComposerView", "currentView", "ChangeView", "sameTip", "confirmedOnly",
        ("one_root_one_change", "immature_value_is_kept_for_coverage", "extra_mature_coin_is_optional",
         "several_roots_one_parent"),
    ),
    "composer-one-parent": (
        "ComposerView", "currentParentShape", "ParentShape", "oneParent", "oneRoot",
        ("extra_mature_coin_is_optional", "several_roots_one_parent",
         "clawback_requires_the_exact_named_leaf"),
    ),
    "composer-retry-leaf": (
        "ComposerView", "currentRetry", "RetryRule", "changedLeaf", "chainOnly",
        ("moved_leaf_retries_only_within_shared_bracket_limit", "clawback_retry_keeps_the_exact_target"),
    ),
    "composer-retry-null": (
        "ComposerView", "currentRetry", "RetryRule", "changedLeaf", "changedLeafOrNull",
        ("terminal_leaf_does_not_try_another_bracket", "clawback_retry_keeps_the_exact_target"),
    ),
    "composer-claw-liveness": (
        "Coinbase", "currentClawLiveness", "ClawLiveness", "named", "whole",
        ("named_clawback_ignores_unnamed_spend",),
    ),
    "composer-claw-leaf": (
        "ComposerView", "currentClawLeaf", "ClawLeafProof", "namedLeaf", "anyLeaf",
        ("clawback_requires_the_exact_named_leaf",),
    ),
    "composer-claw-replacement": (
        "Coinbase", "currentClawReplacement", "ClawReplacement", "confirmedNow", "recordOnly",
        ("replacement_needs_confirmed_scan_and_null_reads",),
    ),
    "composer-replacement-retry": (
        "ComposerView", "currentReplacementRetry", "ReplacementRetry", "changedTip", "terminalPositive",
        ("replacement_positive_reads_obey_shared_retry",),
    ),
    "composer-replacement-order": (
        "ComposerView", "currentReplacementRetry", "ReplacementRetry", "changedTip", "earlyClosing",
        ("replacement_chain_evidence_precedes_closing_reads",),
    ),
    "parent-presence": (
        "Feasibility", "currentParentRule", "ParentRule", "refusePresent", "ignore",
        ("f48_presence_refused_under_current",),
    ),
    # The deadline driver's write on the Lockdown layer, and six deliberately broken twins of it.
    "lockdown-omitted": (
        "Lockdown", "currentDriver", "DriverRule", "latch", "omitted",
        ("driver_latches_any_view", "driver_reads_ratchet", "latched_refuses_spend"),
    ),
    "lockdown-always": (
        "Lockdown", "currentDriver", "DriverRule", "latch", "always",
        ("driver_waits", "driver_reads_ratchet"),
    ),
    "lockdown-chain": (
        "Lockdown", "currentDriver", "DriverRule", "latch", "chainGated", ("driver_latches_any_view",),
    ),
    "lockdown-sweep": (
        "Lockdown", "currentDriver", "DriverRule", "latch", "sweepGated", ("driver_latches_any_view",),
    ),
    "lockdown-mirror": (
        "Lockdown", "currentDriver", "DriverRule", "latch", "mirror", ("latch_survives_attempt",),
    ),
    "lockdown-thaw": (
        "Lockdown", "currentDriver", "DriverRule", "latch", "thaw", ("freeze_survives_latch",),
    ),
    "lockdown-halt": (
        "Lockdown", "currentDriver", "DriverRule", "latch", "halt", ("in_flight_after_latch",),
    ),
    "lockdown-poison": (
        "Lockdown", "currentPoisonAdmission", "PoisonAdmission", "bypass", "ordinary", ("poisoned_pass_admitted",),
    ),
    # The threshold-safety law's counted set and scope, each with one deliberately broken twin.
    "threshold-counted": (
        "Threshold", "currentCounted", "Counted", "released", "possession", ("copied_short_of_quorum",),
    ),
    "threshold-scope": (
        "Threshold", "currentScope", "Scope", "outsideDescriptors", "withEscape", ("escape_outside_scope",),
    ),
    # SILENCE over the rung-release steps: the observation's read, and its twin that reads the hidden duress state.
    "silence-rung": (
        "RungSilence", "currentRungRead", "RungRead", "computed", "duressRead", ("rung_read_public",),
    ),
    # SILENCE over the kernel's package step and send: the observation's read, and two twins that refuse the step at a
    # node that is armed or holds a duress Carrier, one at the package step and one at the send.
    "silence-kernel-package": (
        "KernelSilence", "currentKernelRead", "KernelRead", "computed", "armedPackage", ("package_read_public",),
    ),
    "silence-kernel-send": (
        "KernelSilence", "currentKernelRead", "KernelRead", "computed", "armedSend", ("send_read_public",),
    ),
    # The Escape destination law: gate 25's class test on the Escape, and the claw-back's no-change rule, each with one
    # deliberately broken twin that lets a submitted transaction pay outside what the law permits.
    "escape-dest-class": (
        "EscapeDest", "currentGate", "Gate", "escapeClass", "withHot", ("third_descriptor_refused",),
    ),
    "escape-dest-change": (
        "EscapeDest", "currentClaw", "ClawRule", "required", "keepChange", ("change_refused",),
    ),
    # A base-path submission's origin across an eviction: an evicting delivery, and a deliberately broken twin that
    # removes nothing, so that a claw-back is sent from a record the eviction removes.
    "eviction-origin": (
        "EvictionOrigin", "currentEvict", "Evict", "removes", "keeps", ("evicted_unsent",),
    ),
    # The Hot admission bound: the rung-bearing check's spend, the count's keep test on a run with eviction, and the
    # eviction's refund, each with one deliberately broken twin.
    "admission-rung": (
        "HotAdmission", "currentSpend", "RungSpend", "stripped", "rungTx", ("rung_rows_checked",),
    ),
    "admission-count": (
        "HotAdmission", "currentCount", "CountRule", "refundAware", "pruneOnly", ("evicted_uncounted",),
    ),
    "admission-refund": (
        "HotAdmission", "currentEvict", "EvictRule", "refund", "retain", ("refund_admits_later",),
    ),
}
LOCKDOWN = ("lockdown-omitted", "lockdown-always", "lockdown-chain", "lockdown-sweep", "lockdown-mirror",
            "lockdown-thaw", "lockdown-halt", "lockdown-poison")
THRESHOLD = ("threshold-counted", "threshold-scope")
EXHIBIT = "BtcPolicy/Exhibits/EscapeAccounting.lean"
DECLARATION = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|partial) )*"
    r"(theorem|def|abbrev|opaque|lemma|structure|inductive|class|instance|example)\b(?:\s+(\w+))?"
)
def false_proposition(exhibit):
    return re.compile(
        rf"error: {re.escape(exhibit)}:(\d+):\d+: Tactic `decide` proved that the proposition"
    )


def require_exhibit_failures(root, output, expected, exhibit=EXHIBIT):
    lines = (root / exhibit).read_text().splitlines()
    pattern = false_proposition(exhibit)
    failures = Counter()
    for diagnostic in re.split(r"(?m)(?=^(?:error|warning|info|trace): )", output):
        if not diagnostic.startswith(f"error: {exhibit}:"):
            continue
        header, _, body = diagnostic.partition("\n")
        match = pattern.fullmatch(header)
        if not match or body.splitlines().count("is false") != 1:
            raise SystemExit(f"Expected a false proposition, found {header}")
        source_line = int(match[1])
        declarations = filter(None, map(DECLARATION.match, reversed(lines[:source_line])))
        enclosing = next(declarations, None)
        if source_line > len(lines) or not enclosing or enclosing[1] != "theorem":
            raise SystemExit(f"Expected a theorem failure at {exhibit}:{source_line}")
        failures[enclosing[2]] += 1
    if failures != Counter(expected):
        raise SystemExit(f"Expected {Counter(expected)}, found {failures}")


def run_control(root, control):
    module, guard, typ, current, alternate, expected = CONTROLS[control]
    exhibit = {
        "ComposerView": "BtcPolicy/Exhibits/ComposerView.lean",
        "Coinbase": "BtcPolicy/Exhibits/Ladder.lean",
        "Feasibility": "BtcPolicy/Exhibits/Feasibility.lean",
        "Lockdown": "BtcPolicy/Exhibits/Lockdown.lean",
        "Threshold": "BtcPolicy/Exhibits/Threshold.lean",
        "RungSilence": "BtcPolicy/Exhibits/RungSilence.lean",
        "KernelSilence": "BtcPolicy/Exhibits/KernelSilence.lean",
        "EscapeDest": "BtcPolicy/Exhibits/EscapeDest.lean",
        "EvictionOrigin": "BtcPolicy/Exhibits/EscapeDest.lean",
        "HotAdmission": "BtcPolicy/Exhibits/HotAdmission.lean",
    }.get(module, EXHIBIT)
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
    if (built.returncode != 1 or len(errors) != len(expected)
            or not all(false_proposition(exhibit).fullmatch(error) for error in errors)):
        print(built.stdout, end="")
        raise SystemExit(f"Expected exactly {len(expected)} false proposition(s) in {exhibit}")
    require_exhibit_failures(root, built.stdout, expected, exhibit)
    print(f"{guard}: exactly {len(expected)} error(s) in {exhibit}: {', '.join(expected)}")


def main():
    root = Path(__file__).resolve().parent / "formal"
    if len(sys.argv) >= 4 and sys.argv[1] == "--check-log":
        require_exhibit_failures(root, Path(sys.argv[2]).read_text(), sys.argv[3:])
        return
    if len(sys.argv) != 2 or sys.argv[1] not in CONTROLS:
        raise SystemExit(f"Usage: {sys.argv[0]} {'|'.join(CONTROLS)} or --check-log LOG THEOREM...")

    control = sys.argv[1]
    run_control(root, control)
    if control == "history-capacity":
        run_control(root, "arm-binding")
    if control == "frozen-prune":
        for lockdown in LOCKDOWN:
            run_control(root, lockdown)
        for threshold in THRESHOLD:
            run_control(root, threshold)
        run_control(root, "silence-rung")
        run_control(root, "silence-kernel-package")
        run_control(root, "silence-kernel-send")
        run_control(root, "escape-dest-class")
        run_control(root, "escape-dest-change")
        run_control(root, "eviction-origin")
        run_control(root, "admission-rung")
        run_control(root, "admission-count")
        run_control(root, "admission-refund")
    if control == "composer-view":
        run_control(root, "composer-one-parent")
        run_control(root, "composer-retry-leaf")
        run_control(root, "composer-retry-null")
        run_control(root, "composer-claw-liveness")
        run_control(root, "composer-claw-leaf")
        run_control(root, "composer-claw-replacement")
        run_control(root, "composer-replacement-retry")
        run_control(root, "composer-replacement-order")
        run_control(root, "parent-presence")


if __name__ == "__main__":
    main()
