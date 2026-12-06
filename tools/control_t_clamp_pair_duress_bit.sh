#!/usr/bin/env bash
# The body of one gates workflow step, moved here unchanged: GitHub rejects a workflow file
# larger than 512,000 bytes. The step runs this file with `bash -e`, the shell of an inline body.
set -euo pipefail
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
bash tools/scratch_copy.sh "$tmp/repo"
cd "$tmp/repo/tools/formal"
sed -i 's/^  | \.priorArm => n\.armed$/  | .priorArm => pairDuress r n k/' BtcPolicy/Kernel.lean
grep -qxF '  | .priorArm => pairDuress r n k' BtcPolicy/Kernel.lean
$SHELL_CMD python3 - <<'PYTHON'
import re
from pathlib import Path
# Stub each owning proof the plant breaks first: its proof becomes `sorry`, a warning to lake build,
# and its statement stays byte for byte. A stub that matches nothing fails the step.
for file, name in [("Kernel.lean", "holderDecision_bounds_T"), ("Kernel.lean", "own_ingress_stretches_window"),
                   ("Kernel.lean", "earliest_pair_starts_at_ordinary_ingress"),
                   ("Kernel.lean", "effective_seed_due_at_once"),
                   ("Kernel.lean", "pair_latest_fallback_due_at_once"),
                   ("Kernel.lean", "shut_window_under_each_domain"),
                   ("Kernel.lean", "replay_under_each_read"),
                   ("Silence.lean", "accepted_repeat_keeps_instants_under_idAlone")]:
    path = Path("BtcPolicy") / file
    text = path.read_text()
    head = f"\ntheorem {name} "
    assert text.count(head) == 1, (file, name)
    start = text.index(head) + 1
    end = re.compile(r"\n(?=\S)").search(text, start).start()
    assert ":= by" in text[start:end], (file, name)
    statement = text[start:end].split(":= by", 1)[0]
    path.write_text(text[:start] + statement + ":= sorry" + text[end:])
    assert path.read_text().count(f"{statement}:= sorry\n") == 1, (file, name)
    print(f"stubbed {file}: {name}")
PYTHON
# Report every intended failure after the exhibit inventory grows past the default cap.
sed -i '/^defaultTargets = /a weakLeanArgs = ["-DmaxErrors=1000"]' lakefile.toml
grep -qxF 'weakLeanArgs = ["-DmaxErrors=1000"]' lakefile.toml
if $SHELL_CMD lake build BtcPolicy > build.log 2>&1; then
  echo "::error::lake build passed with the T clamp selected on the holder decision's pair duress bit"
  exit 1
fi
grep -A3 '^error: BtcPolicy/' build.log
$SHELL_CMD python3 -I ../check_retained_controls.py --check-log build.log \
  base_pass_keeps_admitted_prefix_under_higher_pressure \
  journal_eligible_quorum_drives_rank \
  fresh_clawback_prunes_selected_pair_before_verification \
  frozen_and_ordinary_cleanup_agree_before_T \
  frozen_and_ordinary_receipts_agree_before_T
$SHELL_CMD python3 - <<'PYTHON'
import re
from collections import Counter
from pathlib import Path
errors = re.findall(r"^error: BtcPolicy/([^:]+):(\d+):", Path("build.log").read_text(), re.M)
errors = [(file, line) for file, line in errors if file != "Exhibits/EscapeAccounting.lean"]
assert len(errors) == 213, errors
assert all(file in ("Exhibits/Admission.lean", "Exhibits/EndToEnd.lean", "Exhibits/Feasibility.lean", "Exhibits/Ingress.lean", "Exhibits/Ladder.lean", "Exhibits/Lifecycle.lean", "Exhibits/LifecycleSilence.lean", "Exhibits/ReceiptPossession.lean", "Exhibits/ReceiptQuota.lean", "Exhibits/Registration.lean", "Exhibits/ReleaseKernel.lean", "Exhibits/RungIngress.lean", "Exhibits/TwoRun.lean") for file, _ in errors), errors
lines = {f: Path("BtcPolicy/" + f).read_text().splitlines() for f in ("Exhibits/Admission.lean", "Exhibits/EndToEnd.lean", "Exhibits/Feasibility.lean", "Exhibits/Ingress.lean", "Exhibits/Ladder.lean", "Exhibits/Lifecycle.lean", "Exhibits/LifecycleSilence.lean", "Exhibits/ReceiptPossession.lean", "Exhibits/ReceiptQuota.lean", "Exhibits/Registration.lean", "Exhibits/ReleaseKernel.lean", "Exhibits/RungIngress.lean", "Exhibits/TwoRun.lean")}
names = [re.findall(r"^theorem (\w+)", "\n".join(lines[file][:int(line)]), re.M)[-1]
         for file, line in errors]
assert Counter(names) == {
    "armed_escape_can_broadcast": 1,
    "resubmissions_full_prefix": 1,
    "repeat_keeps_residents": 2,
    "traversal_uniform_with_current": 1,
    "traversal_leaks_with_onlyWhenMoved": 1,
    "dynamic_bound_holds_with_current": 1,
    "static_bound_fails_with_withdrawn": 1,
    "horizon_is_where_the_runs_part": 1,
    "later_commit_keeps_T": 1,
    "later_arm_keeps_T": 1,
    "chained_commit_keeps_T": 1,
    "first_arm_writes_computed": 1,
    "late_decision_writes_now": 1,
    "f60_expiry_route_leaks": 1,
    "f60_expiry_route_silent_with_current": 1,
    "f60_send_route_silent_with_current": 1,
    "f60_ratcheted_driver_alone_leaks": 1,
    "ratchet_moves_only_at_its_events": 1,
    "f68_resubmission_keeps_T": 1,
    "late_ordinary_decision_keeps_T": 1,
    "armed_removal_keeps_pending": 1,
    "removal_drops_pending_with_withdrawn": 1,
    "settlement_clears_removed_pending": 1,
    "accepted_and_replay_open": 1,
    "refused_silence_full_prefix": 1,
    "normal_copy_inherits_pair": 1,
    "duress_only_ingress": 1,
    "inherited_refusal_opens_nothing": 1,
    "backward_step_keeps_duress_start": 1,
    "backward_step_keeps_armed_T": 1,
    "arm_past_close_not_capped": 1,
    "backward_step_keeps_window_shut": 1,
    "floor_holds_on_ordinary_routes": 1,
    "replay_keeps_T_through_resident": 1,
    "shut_unfired_spend_keeps_first_arm": 1,
    "floor_holds_on_crossed_refusal": 1,
    "reused_id_spend_keeps_floor_and_releases": 1,
    "request_pair_keeps_T_and_registry": 1,
    "resigned_reads_resident_fire": 1,
    "removal_difference_outside_sticky_horizon": 1,
    "checked_binding": 1,
    "collision_breaks_binding": 1,
    "successful_sweep": 2,
    "armed_without_eligible_escape": 1,
    "insufficient_possession": 1,
    "inadmissible_beside_admissible": 1,
    "ancestry_moves_before_assembly": 1,
    "ancestry_moves_before_send": 1,
    "different_selected_sets": 1,
    "stale_assembly_not_sent": 1,
    "stale_assembly_sent_with_withdrawn": 1,
    "successful_sweep_observed": 1,
    "conflicting_confirmed_spend": 1,
    "late_confirmed_deposit": 1,
    "fed_run_silent": 1,
    "fed_horizon_is_where_the_runs_part": 1,
    "fed_marker_leaks_with_armBit": 1,
    "fed_traversal_leaks_with_onlyWhenMoved": 1,
    "fed_close_on_effective_leaks": 1,
    "adaptive_run_silent": 1,
    "hidden_state_reader_leaks": 2,
    "fed_frames_per_destination": 1,
    "fed_horizon_frames": 1,
    "fed_duress_refund_leaks": 1,
    "coupled_walks_inhabited": 1,
    "goals_are_separate": 1,
    "submitted_inhabited": 1,
    "send_after_window_closes": 1,
    "submitted_is_not_included": 1,
    "f13_starved_run": 1,
    "alternating_samples_never_latch": 1,
    "armed_no_fast_exit": 1,
    "only_not_mature": 1,
    "only_missing_custody": 1,
    "only_awaiting": 1,
    "only_fast_unavailable": 1,
    "only_normal_blocked": 1,
    "lockdown_does_not_restart": 1,
    "submission_outlives_sender": 1,
    "death_keeps_record": 1,
    "coerced_history": 1,
    "coerced_checked": 1,
    "duress_withholds": 1,
    "third_signs_alone": 2,
    "safe_without_progress": 1,
    "at_the_lock": 1,
    "armed_signs_alike": 1,
    "sent_not_included": 1,
    "coerced_silent": 1,
    "coerced_parts_at_fire": 1,
    "arm_reader_leaks": 2,
    "clawback_outside_walk": 1,
    "routes_project": 3,
    "operator_destinations": 1,
    "coercer_destinations": 1,
    "lost_destinations": 1,
    "sent_is_not_arrival": 1,
    "clawback_inside_walk": 1,
    "collision_both_families": 1,
    "handler_inside_walk": 1,
    "replay_after_prune": 1,
    "base_sweep": 1,
    "coverage_at_bound": 1,
    "observation_moves_decision": 1,
    "one_fails_other_releases": 1,
    "later_attempt_releases": 1,
    "earlier_exposure_survives": 1,
    "clawback_residency_pair": 1,
    "bypass_not_refined": 1,
    "old_history_not_refined": 1,
    "coerced_refined": 1,
    "unusable_refined": 1,
    "sent_not_included_refined": 1,
    "clawback_walk_verdict": 1,
    "escape_assembled": 1,
    "clawback_walk_guard": 1,
    "ladder_on_run": 1,
    "rung_rows": 1,
    "rung_not_base": 1,
    "rung_on_run": 1,
    "base_withheld_on_run": 1,
    "rung_held_on_run": 1,
    "rung_sent_on_run": 1,
    "hash_mismatch_sent": 1,
    "matching_held": 1,
    "mismatch_refused": 1,
    "duplicate_unchanged": 1,
    "rung_run_classed": 1,
    "mismatch_unassembled": 1,
    "base_cannot_bypass": 1,
    "lower_to_higher": 1,
    "lifecycle_run": 1,
    "resend_after_eviction": 1,
    "reorg_resend": 1,
    "resident_no_send": 1,
    "stale_tuple_refused": 1,
    "prune_keeps_history": 1,
    "fresh_after_prune": 1,
    "send_reauthorized": 1,
    "read_refuses_assembly": 1,
    "settle_ends_permit": 1,
    "kernel_escape_refused": 1,
    "settled_base_blocks_resend": 1,
    "settled_base_blocks_replacement": 1,
    "base_settle_ends_permit": 1,
    "settled_kernel_send_widened": 1,
    "lifetime_on_run": 1,
    "fresh_resets": 1,
    "repeat_on_run": 1,
    "refused_pass_keeps": 1,
    "delayed_slot_both_pins": 1,
    "lifecycle_accounts": 1,
    "quota_short": 1,
    "cumulative_passes": 1,
    "count_on_run": 1,
    "refused_inside_interval": 1,
    "nothing_released": 1,
    "base_separate": 1,
    "base_by_ladder": 1,
    "base_metered": 1,
    "base_no_ladder": 1,
    "base_only": 1,
    "fire_floor": 1,
    "repeat_passes": 1,
    "shared_peer": 1,
    "redelivery_not_release": 1,
    "no_relist_on_run": 2,
    "slot_facts": 1,
    "cut_facts": 1,
    "lost": 1,
    "lost_early": 1,
    "eviction_silent": 1,
    "exemption_silent": 1,
    "eviction_horizon": 1,
    "armed_only_exemption_leaks": 1,
    "variant_silent": 1,
    "variant_cases": 1,
    "variant_horizon": 1,
    "armed_store_leaks": 1,
    "lifecycle_lifted": 1,
    "settled_lifted": 1,
    "receipt_at_expiry": 1,
    "variant_live": 1,
    "split_clock_refunds_later": 1,
    "missing_and_pruned": 1,
    "delayed_slot_on_layer": 1,
    "duplicate_across_lifetimes": 1,
    "eviction_refuses_send": 1,
    "reregistration_resets": 1,
    "lifecycle_silent": 1,
    "lifecycle_cases": 1,
    "lifecycle_rebirth": 1,
    "lifecycle_exemption": 1,
    "lifecycle_horizon": 1,
    "quota_on_layer": 1,
    "rebirth_requeues": 1,
    "no_shared_limit": 1,
    "layer_run": 1,
    "layer_rung_facts": 1,
    "layer_base_facts": 1,
    "layer_cut_facts": 1,
    "layer_expired_first": 1,
    "layer_evicted_after": 1,
    "layer_pruned_after": 1,
    "layer_label_mismatch": 1,
}, names
print("the T clamp selected on the holder decision's pair duress bit: exactly 218 errors, all in the intended exhibits")
PYTHON
