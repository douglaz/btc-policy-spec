# Coercion procedure and stage 9: defect history

This is preparation for [F18 and F21](../../16-open-findings.md), and it closes neither. It is a
draft of the round-by-round defect history that `OPS-68` calls the brief of the stage-9 human
security review, built only from public records in this repository. It is not evidence and is
no substitute for that review or for the stranger's dry run. `OPS-69` says: “The coercion
procedure MUST NOT be closed by an automated review pass.” Nobody has been recruited or
contacted, and no reviewer is proposed.

On 2026-12-02 it was settled, under the owner's standing rule of that date that a question on
which the recommendation and the independent assessment agree is settled without a separate owner
answer, that two pieces are prepared before the freeze and two wait for it. Prepared now: this
history, and the [partial-sweep scenario design](partial-sweep-signet-scenario.md). Left for the
freeze, and not written here: the content of the reviewer brief that `OPS-68` lists, and the map
from each runbook step to a real operator command that `OPS-69` requires. The texts below can
still change before the freeze, so the history must be brought up to the frozen commit then.

## Scope and method

**Texts.** The reviewer will read three groups of clauses:

- the coercion procedure: `OPS-10` to `OPS-18` (`OPS-69` names `OPS-10`–`OPS-17` as the
  prohibitions the earlier rewrites produced), with `OPS-19`, the pending-spend incident that
  sends the Operator to `OPS-15`, and `OPR-76`, the help text that cites the procedure's order;
- stage 9: `OPS-45`, the stage-9 and stage-10 rows of `OPS-55`, `OPS-64` to `OPS-70`, `SEC-40`,
  [ADR-0017](../adr/0017-one-external-review-at-stage-9.md) and the `F18` and `F21` entries;
- the sweep: the claw-back that `OPS-15` names (`SPN-50`, `CHN-35`, `OPR-67`) with the two clauses
  that `OPR-67`'s modes use (`OPR-68`, `OPR-69`), and the clauses `OPS-15` and `OPS-16` send the
  remaining coins to (`OPS-22`, `OPS-26`).

**Sources.** The tracker (`.beads/issues.jsonl`) and the git history at base
`8bfd012cb8f100ee182b298333005c826d66a624`, `16-open-findings.md`,
[the archive of closed findings](../archive/closed-findings.md), the
[decision register](milestone-3-decision-register.md) and the ADRs. Nothing else is used.

**What is counted.** A commit that changed the text of a listed clause since the import; a bead
whose title or description names a listed clause, `F18`, `F21`, stage 9 or the coercion
procedure; a bead whose title names the claw-back; an entry of the closed-findings archive that
names a listed clause; a dated correction recorded inside ADR-0017. Comments naming the same were read.
Records matched by the search that are not defects in these texts are listed at the end.

**Columns.** *Date and record* gives the date and the record that found the defect or made the
change, or "round not recorded" where the public record does not say which round found it. *Earlier fix* says whether a record says the defect was
introduced by an earlier fix; the label `review-preexisting` records only that a defect predates
the change under review. *Disposition* gives where it was corrected, the bead it is filed as, or
the finding it stays open under. A comment is cited by its number on the named bead.

**Not covered, by the owner's decision.** The Escape that fires at `T` is also a sweep, and `OPS-13`
refers to it. Its own clauses (`DUR-19` to `DUR-33` under "The sweep" in `05-duress-and-lockdown.md`,
and `DUR-36` on the armed node's claw-back) have their own long defect record in the tracker and the
archive. The owner decided on 2026-12-03 that this history does not cover them and keeps this
pointer to where their record lives. The reason recorded with the decision: `OPS-68` asks for a
reading of the coercion procedure (`OPS-11`–`OPS-17`), the steps a person follows, “with its
round-by-round defect history as the brief”, and the Escape at `T` fires on its own and is not one
of those steps. Their record is not
reproduced here; two beads that name `SPN-50` beside `DUR-36` are included because they match the
search.

## Before this repository

The set was imported on 2026-10-02 (`28bae18`). Two records in this repository reach back before
that: ADR-0017's own dated corrections, and the archive of closed findings, which keeps the review
rounds of the set's specification repository before the import. The rounds that rewrote the
coercion procedure itself belong to the reference project's tracking record `btc-policy-tv3`,
whose contents are not in this repository.

| # | Date and record | Text | Defect | Earlier fix | Disposition |
|---|---|---|---|---|---|
| P1 | round not recorded | number of rounds | **Records disagree.** `OPS-18`: “rewritten seven consecutive times by automated review”. ADR-0017: “roughly thirteen automated review rounds”. `F21` gives no number (“rewritten repeatedly”). | — | Both records stand at the base; `F21` open |
| P2 | round not recorded | `OPS-10`–`OPS-17` | `OPS-69` counts “the eight defects those rewrites produced” and puts them in the prohibitions of `OPS-10`–`OPS-17`. Which round found each defect, and which prohibition carries which defect, is not recorded here. | Yes as a class: `OPS-18`, ADR-0017 and `F21` each record every round introducing or finding a defect from the previous fix; per defect, not recorded | Carried as prohibitions since the import; `F21` open |
| P3 | 2026-08-09, round not recorded | ADR-0017 | The loose phrasing that the harness had never been shown capable of failing. The ADR retracts it in its "Stated precisely, 2026-08-09" parenthesis: the gate had failed on its own before, and what was missing was evidence that it reports an injected safety regression | not recorded | Corrected in the ADR's text before the import |
| P6 | 2026-08-10, the measurement the ADR records under `btc-policy-nia` (reference project) | ADR-0017 | The "Relied on" list ranked the adversarial harness second, ahead of the property-test suites, which caught the mixed-class extraction fault that all sixteen harness scenarios missed | not recorded | Reordered 2026-08-10 in the ADR's text: the harness now sits third |
| P4 | 2026-08-10, round not recorded | ADR-0017 | The ADR dropped the stolen-hot-keys precondition of the extraction path ("this ADR was dropping it"), and the paragraph on its magnitude overstated it | **Yes:** "Three drafts of this paragraph overstated it in three different ways" | Corrected in the ADR's text before the import |
| P5 | 2026-08-10, "Caught in review of PR #8" (reference project) | ADR-0017 | The first run of the class-check control called the arm returning `Hot` the bypass, although `Hot` takes the Hold, the Hot budget and the duress freeze | not recorded | Corrected 2026-08-10 in the ADR's text |
| A1 | closed 2026-09-14, `F44` | `CHN-35` | No defect: the open question whether the escape-class residual gets a fee ladder | — | Closed by ADR-0022: there is no residual; the claw-back is one transaction with no ladder |
| A2 | 2026-09-13, `F55`, found by the review of the merge | the residual's admission by `DUR-22`; the remedy is in `CHN-35`, `SPN-50` | The duress claw-back residual, admitted only once its sibling confirmed, inside a sixty-second window from `T`, almost never fired, and the rest of the vault exited through Recovery | not recorded | The residual removed; the claw-back made one pin-less transaction by ADR-0022, closed 2026-09-14 |
| A3 | 2026-09-13, `F56`, the review of the merge `388f0be` | `OPR-51`, `OPR-68`, `OPR-69`, `OPS-65` | The only watch was output 1 of the primary, which an escape-class transaction and a one-in-one-out refresh do not have; `OPR-69` had the residual firing at `T` unconditionally; `OPS-65`'s policy list was wrong | No earlier fix recorded: `F56` records the wrong text as an older pass, written before ADR-0018 to ADR-0020 and against the design the review rounds had withdrawn, that survived the merge `388f0be` intact | Corrected 2026-09-13 (`F56`'s table) |
| A4 | 2026-09-14, `F57`, the review of the claw-back pass at `feb3ca0` | `CHN-35`, `SPN-50`, `OPR-67`–`OPR-69`, `OPS-10` | Vault change was permitted, so a holder of the user key and the credential could burn ten percent per block; `CHN-35` required confirmed inputs and `SPN-50` enforced nothing; a repeated claw-back over the same outpoints was refused by `OPR-34`, so the bump path could not run; a refresh could register during a claw-back's preflight; `OPS-10` still listed two request kinds | **Yes:** `F57` records that the most confident paragraph of that pass, `SPN-50`, and the ADR-0022 decision under it carried the defects; the pass was the one that removed the residual (A2) | Corrected 2026-09-14 (`F57`'s table) |

`OPS-69` gives the root cause: prose describing operations that did not exist had no
implementation to be checked against.

## Since the import: the coercion procedure

| # | Date and record | Text | Defect or change | Earlier fix | Disposition |
|---|---|---|---|---|---|
| H1 | 2026-10-05, `bps-zdv` description | `OPS-16` | `OPS-16` put the swept coins in a single-key escape wallet; the decision of 2026-10-05 made the escape wallet preferably multisig, single-sig accepted | not recorded | Corrected in `4a0eea4` ("the escape wallet"); `bps-zdv` closed 2026-10-06, comment 39 |
| H2 | 2026-10-10, `bps-2k5.7` description: the review of `bps-2k5.5`'s range `4564b78..2c48324` | `OPS-13` | A coerced hot spend was said to finalize at its Hold expiry; the bead records that "matured" now meant two things and that "Hold expiry" survived in `13` | **Yes:** the bead records the split meaning as found in the review of `bps-2k5.5`, the HotClock Hold change | Corrected in `2862b6f`, made "once it is due" with `SPN-38` cited; round 1 of `bps-2k5.7` (comment 53) |
| H3 | 2026-10-10, the same record | `OPS-19` | The same timing wording: "before its Hold expires" | **Yes,** as H2 | Corrected in `ec137e1` to "before it is due" with `SPN-38` cited; round 1 of `bps-2k5.7` (comment 53) |
| H4 | 2026-10-26, `bps-uhrw`, found during `bps-axj.1.1` | `OPS-10`, `OPS-13`, `OPS-16`, `OPS-22`, `OPS-26` | Post-Lockdown custody and permanent-loss clauses did not identify surviving in-flight authority: they sent every remaining coin to Recovery as the only exit, although an already-signed payment, an in-flight Escape or claw-back or a user-signed refresh can still move some | not recorded | Owner decision 2026-11-01 (comment 244) to qualify the claims; corrected in `f7ef6b8` (comments 245, 246). That change's review found one more copy in ADR-0012, fixed before landing (comment 245). `bps-uhrw` closed 2026-11-01 |
| H5 | 2026-11-01, `bps-g3rf` comment 253 | `OPS-26` | No defect recorded: Recovery's inputs became "the descriptor backup (`OPS-23`)" with the decision that the backup carries the network | — | Changed in `9eba03f` |
| H6 | round not recorded | `OPS-15` | `OPS-15` once said a claw-back needs, beyond the user key and the credential, `t` nodes not locked down "and nothing else". A fresh claw-back also needs valid signatures and nodes that pass the applicable gates, including retained-history admission | not recorded. `SPN-50`'s history reservation dates from `8ba83dc` (2026-11-30); no record links the two | Corrected in `b2bd9ca` (2026-12-01), which also sends a lost quorum to `OPS-22`; the history decision is `bps-7sru` comment 372 |
| H7 | 2026-12-01, `b2bd9ca` | `OPS-22`, `OPS-26`, `OPS-19` | No defect recorded: the history-exhaustion case was added to each | — | Changed in `b2bd9ca` |
| H8 | 2026-11-30, `bps-se8m`, filed in `b2bd9ca` | `OPS-22` | `OPS-22` cites the admission phrase used for singleton requests without naming Spend gate 20a | not recorded | Open, priority 2, `review-followup` |
| H9 | 2026-11-30, `bps-sjhq`, filed in `b2bd9ca` | `OPS-19` | The reason to rotate after a pending compromise (the allowlist is sealed) is gone from `OPS-19` | **Yes.** `b2bd9ca` removed the sentence "the user key is compromised and the allowlist cannot be changed", and `bps-sjhq` asks to restore its rationale | Open, priority 3, `review-nit` |

`OPS-11`, `OPS-12`, `OPS-14`, `OPS-17`, `OPS-18` and `OPR-76` have not changed since the import, and
no bead records a defect in them.

## Since the import: stage 9

| # | Date and record | Text | Defect or change | Earlier fix | Disposition |
|---|---|---|---|---|---|
| S1 | — | `OPS-45`, `OPS-55`, `OPS-64`–`OPS-70`, `SEC-40`, `F18`, `F21` | No change since the import except `F18`'s and `F21`'s place in the file (`021e008`, 2026-10-05); no bead records a defect in them | — | — |
| S2 | 2026-10-10, round 1 of `bps-2k5.7` (comment 53), under its one-meaning item; the description names `05`, `12`, `13` and `15`, not the ADRs | ADR-0017 | In the paragraph on a misclassified spend's effect on `T`, "Hold-expiry" became "fire_at" | **Yes,** as H2 | Corrected in `ec137e1` |
| S3 | 2026-10-12, `bps-pxp.2` (comment 62) | ADR-0017 | The same paragraph read the shrink input from pending hot spends; it now names the hot domain of `DUR-13` | not recorded | Corrected in `e52b1f6` |

## Since the import: the sweep

| # | Date and record | Text | Defect or change | Earlier fix | Disposition |
|---|---|---|---|---|---|
| W1 | 2026-10-02, `bps-8s0.29` | registration, as the claw-back meets it | The formal kernel's acceptance re-registered a resident pair, so a fresh-nonce resubmission revived a hot spend a claw-back had defeated | not recorded | Decision 2026-10-03; implemented in `de452ff` (comment 2); closed 2026-10-03 |
| W2 | 2026-10-04, `bps-444` comment 12 | `CHN-35` | No defect in `CHN-35` recorded: its sentence contrasting the claw-back with a non-signalling Escape went when every Escape was required to signal | — | Changed in `924be5c` |
| W3 | 2026-10-05, `bps-g7o` | `SPN-50` | No defect recorded: the replacement-test refusal gained its check name and the fault list of the new `API-25` | — | Changed in `3a12b16` |
| W4 | 2026-11-05, `bps-hmxr.5` (comment 277) | `OPR-68` | By the owner's decision that day, `--all` leaves an immature coinbase out and reports how many. The change's one review found three P2 defects, one of them `clawback --all` over an inventory emptied that way | not recorded | All three fixed and rechecked before landing in `508083b` (comment 277); the coinbase's Spend denial opened as `F69` |
| W5 | 2026-11-06, `bps-bimm` | `SPN-50`, `SPN-51` | A singleton claw-back could carry the exact bytes of a resident pair's Escape and name its commitment, with no defined response or retry rule | not recorded | Owner decision 2026-11-06; refusal and singleton acceptance key in `745d4df`; closed, comment 281 |
| W6 | 2026-11-30, `8ba83dc` | `SPN-50` | No defect recorded: retained-history reservation on a miss was added, and the registry after pruning was said to persist when verification or registration refuses | — | Changed in `8ba83dc` |
| W6b | 2026-11-30, `bps-2egj` comments 368 and 369 | `SPN-50` | The answer of comment 368, that a claw-back's clean-up keeps frozen Hot candidates and their reservations, landed as `SPN-50`'s quotation of `SPN-43`. Comment 369 replaced it the same day: it rested on the wrong premise that landed collection and refund already waited for Lockdown | **Yes:** comment 369 records the earlier answer, landed in `98d3754`, as resting on a wrong premise | Reversed in `b703dbc`, which quotes `SPN-43`'s prune-before-verification sentence instead |
| W7 | 2026-11-30, `bps-t7bo` | `SPN-50`, `DUR-36` | `DUR-36` promises that a claw-back reads no arm state, while a fresh claw-back under `SPN-50` runs `SPN-41`'s pruning, which reads the active bit | `review-preexisting`; earlier fix not recorded | Open, priority 1 |
| W8 | 2026-11-30, `bps-7sru` | claw-back history | Refused PIN-less claw-backs can fill the retained history limit and end fresh spending service | not recorded | Decision 2026-11-30 (comment 372), applied in `b2bd9ca`; open, priority 2 |
| W9 | 2026-11-30, `bps-fqev` | the paired claw-back comparison | The compared runs do not state equal journal-integrity outcomes | not recorded | Open, priority 2 |
| W10 | 2026-12-01, `bps-xmq1.9` comment 378 | `OPR-67`, `OPR-68`, `OPR-69`, `CHN-35` | No defect recorded: the named claw-back over confirmed coins or one proved unconfirmed change output | — | Changed in `8a8ccc7` |
| W11 | 2026-12-01, `bps-ohyv`, filed in `8a8ccc7` | `OPR-69` | The fee bump read its inputs from a record whose contents were not specified and skipped the inventory scan | `review-preexisting`; earlier fix not recorded | Corrected in `eb17e27` (decision `bps-xmq1.9` comment 379); closed 2026-12-01 |
| W12 | 2026-12-01, `bps-c16t`, filed in `8a8ccc7` | `OPR-69` | `UNKNOWN_INPUT` is promised for an earlier claw-back that was never resident, which the node cannot tell apart | `review-preexisting`; earlier fix not recorded | Open, priority 1 |
| W13 | 2026-12-01, `bps-uum0`, filed in `8a8ccc7` | `OPR-68`, `OPR-69` | The general fee sentence allowed the fee snapshot for a bump that needs an explicit rate | not recorded | Corrected in `eb17e27`; bead closed in `063cf38` |
| W14 | 2026-12-01, `bps-tiuw`, filed in `8a8ccc7` | `OPR-68` | With one null among several coins the Operator can isolate it only by trying named requests | not recorded | Open, priority 2 |
| W15 | 2026-12-01, `bps-xrvj`, `bps-3eei`, `bps-rmme`, filed in `8a8ccc7` | `OPR-68`, `OPR-51` | The named-leaf retry input, its evidence and wire cases, and its inconclusive watch need explaining or exercising | not recorded | Open, priority 3, `review-nit` |
| W16 | 2026-12-01, filed in `063cf38`: `bps-65de`, `bps-ps7o`, `bps-xydo` | `OPR-68`, `OPR-69` | Sweep-only pricing is not exercised; duplicate bump records are unresolved; local bump refusal guidance is unclear | not recorded | Open: two at priority 2, one at priority 3 |
| W17 | round not recorded | `OPR-69` | The order of the bump's checks within a bracket: an absent recorded input now refuses before any opening target read, and failed evidence or an immature input before any closing read | not recorded | Changed in `70ebcf8`; follow-ups `bps-1c4k` (priority 2), `bps-7x17` (priority 3) |
| W18 | 2026-12-02, `bps-xmq1.9` comments 376 and 380–382 | `OPR-68` | No defect recorded: the widened named sweep, over the pending change of the one resident parent `OPR-39` proves, with `OPR-84`'s budgets and `OPR-85`'s notice lines | — | Changed in `4bfad42` |
| W19 | 2026-12-02, `bps-8st8`, `bps-hfl2`, `bps-2ucf` | `OPR-68`, `OPR-85` | The named pending claw-back's budgets are not exercised; `OPR-68` reuses only part of `OPR-39`'s refusal list and order; disclosure item 17 does not name retirement and the claw-back restoration | not recorded | Open: two at priority 2, one at priority 3 |
| W20 | 2026-12-02 | `SPN-50` | No defect recorded: the decode step refuses a claw-back PSBT carrying a full previous transaction | — | Changed in `9892213` |
| W21 | 2026-12-02, `bps-f58l` | `SPN-8`'s pointer, as it covers `SPN-50`'s decode step | The pointer to `NCH-27` claims more than `NCH-27` covers for a relayed claw-back or refresh copy | **Yes:** the bead records it as introduced by the amendment of 2026-12-02 | Open, priority 2; evidence added as a comment |
| W22 | 2026-12-02, `bps-2ojv` | `OPR-68` `--all` | The size preflight counts an immature coinbase that `--all` then leaves out, so it can refuse a sweep that fits | `review-preexisting`; earlier fix not recorded | Open, priority 1 |
| W23 | 2026-12-01, `bps-pdzq` | `SPN-50`, cited from `SEC-9` | `SEC-9` does not point to the replacement checks at claw-back ingress | not recorded | Open, priority 3 |

## The preparation packet

The [human-review packet](coercion-human-review-packet.md) is preparation, not a text under
review, but its defects are recorded for completeness.

| # | Date and record | Defect or change | Earlier fix | Disposition |
|---|---|---|---|---|
| K1 | round not recorded; `bps-7g32`'s description (2026-11-24) | A former P1 on the horizon paragraph, which the bead records as resolved; the record does not say what it was | not recorded | Recorded as resolved; the fixing commit is not recorded |
| K2 | 2026-11-24, filed in `e181cb9` | `bps-if99` (the time-critical claw-back race, priority 2); `bps-dnx2`, `bps-7g32`, `bps-p1e6` (quotation and scope wording, priority 3) | not recorded | Open |
| K3 | 2026-12-01 | Its quotation of the claw-back followed H6 | — | Changed in `b2bd9ca` |

## Totals

Forty-nine rows: 10 before the import, 9 on the coercion procedure, 3 on stage 9, 24 on the sweep
and 3 on the packet. Seven rows are marked "round not recorded" (P1 to P4, H6, W17, K1) and one row
"records disagree" (P1). Three beads whose defect is in these texts are open at priority 1
(`bps-t7bo`, `bps-c16t`, `bps-2ojv`). Rows W6 and W6b also cite `bps-2egj`, open at priority 1,
for its decision comments; its own defect is in the retained Escape rules, outside this scope. The
other open beads in the rows are at priorities 2 and 3.

## Matched but not counted

These records match the search but record no defect in the listed texts: `bps-0lp`, `bps-69r`
(comments 151, 152), `bps-iiu` (comments 155, 156), `bps-363` (comment 141), `bps-zdv` beyond H1, and
`bps-xmq1.7` (comment 338), which cite a listed clause as context; `bps-xmq1.11`, `bps-hmxr`,
`bps-hmxr.1`, `bps-9oab`, `bps-9oab.2`, `bps-9oab.4`, `bps-9oab.7`, `bps-8s0.4`, `bps-nfx`, `bps-pc5`,
`bps-8s0.17` and `bps-8s0.23`, which are formal-model, gate or evidence-planning work; `bps-19ya` and
`bps-9nxp`, defects in a design record; and `bps-rr8g`, a defect in the decision record of `F48`.
Beads matching only "dry run" or "coercion" in another sense (`bps-3kh`, `bps-7tv`, `bps-ds8`,
`bps-loe`, `bps-x72`, `bps-amt`, `bps-uaer.5`, `bps-hmxr.3`, `bps-8s0.9`) are not counted.
