# Proof boundaries of the headline theorems

Research task `bps-uaer.1`, base commit `e1c3784`. No protocol rule, model definition or theorem
statement changes.

For seven security claims, this record says why the theorem applies, what it takes from its caller,
and which planned work would derive what it takes. A declaration owns its statement and a
requirement owns its claim and scope; neither is restated. It covers these seven claims and is not
an inventory of the formal layer. The citation and identifier gates hold its declaration names and
requirement identifiers to what the build and the documents define.

**Current frontier.** The current composed domain is the lifecycle run, `Lifecycle.Execution` (section 23), with
section 24's retained-lifetime results stated over it. The review entry point for that domain is the section *The
current composed domain*, before section 1: what each important claim reads, assumes and is limited by. Each
numbered section records how one layer was reached and keeps its own scope. On the lifecycle run:
- a rung's assembly is the ladder's finalization over the variant-bound possession (`ClassAssembly.assembleOk`), and
  an Escape is submitted only by a rung send on a live permit from such an assembly in the same registration lifetime
  (`Lifecycle.submitted_origin`, `Retained.escape_sent_selected`); no kernel send submits an Escape
  (`Lifecycle.sentAt_not_escape`);
- every submission enters one history, which no later step removes (`Lifecycle.history_kept`); for a `Recovery.St`
  with no Recovery spend published whose sent list is that history, `Recovery.awaiting` is the history's reading at
  the truth (`Lifecycle.awaiting_tie`);
- at an honest node each resident's latch stays on its ladder, and over a stretch with no birth under its commitment
  at that node the latch and the release floor do not fall (`Retained.life_latch_on_ladder`,
  `Retained.lifetime_mono`);
- the earlier layers are reached through `Lifecycle.to_classed`, `Lifecycle.to_ladder` and `Lifecycle.to_settlement`
  (section 23). Checked ingress with `CHN-16`'s relations (`LadderShape.CheckedTrace`, section 21) is a separate
  predicate on the run's federation trace, not part of the execution.

Receipt-time expiry eviction, its response and its ledger effect (`NCH-24`'s expiry branch) are modelled on the
ledgered federation run, where the Hot ledgers are (`bps-8bbx.1`, section 25). The lifecycle run's variant-bound
store still reads no expiry, and no delivery of the useful lifecycle run meets an expired lookup. The receipt is
carried onto this run by a layer beside it (`bps-xmq1.4`, section 30, as `receipt-lifecycle-contract.md` fixes it):
one receipt step on the labelled ledgered state (`ReceiptLifecycle.xvapply`) and a run of the lifecycle's steps that
takes it (`ReceiptLifecycle.Execution`). There a delivery can evict; it ends no permit, but under
`Registration.preserve` it leaves no record under the id, so no send under it is admitted until a birth ends the old
permits (`ReceiptLifecycle.no_send_until_birth`). With no evicting delivery and no birth under a resident id the layer
forgets to a `Lifecycle.Execution` (`ReceiptLifecycle.to_lifecycle`), and the useful run and the settled-Escape
histories are runs of it. The lifecycle run itself is unchanged: on the same steps it still admits the send the layer
refuses after an eviction (`Exhibits.ReceiptLifecycle.eviction_refuses_send`).

`SPN-38`'s per-pass release accounting is stated on this run (`bps-8bbx.4`, section 26): at one ladder pass, the
cursor's interval, the rows queued under the candidate's commitment, the slots consumed and the floor after it all
come from the pass's own computed release (`ReleaseQuota.pass_quota_life`), and within a lifetime no rung is listed
twice (`ReleaseQuota.life_no_relist`). Since `bps-xmq1.2` the base is under the same account, on
`LadderRelease`'s run and through `Lifecycle.to_ladder` on this one: a fire pass queues only the base of a record not
yet released whose floor is at rung 0 and which has a rung affordable (`ReleaseQuota.fire_quota`); a ladder pass whose
release lists rung 0 queues the base of a record not yet released (`ReleaseQuota.ladder_base`, at a node whose ids
are distinct); under `Registration.preserve`, at an honest node with `affordable_rungs = 0` neither pass sends
anything for the candidate (`ReleaseQuota.starved_silent_life`), and the `released` bit both passes set holds the base
to one row per lifetime, a stretch with no birth under the commitment (`ReleaseQuota.base_once_paths`). The account is per candidate and does not bound the shared per-peer
rate (`NCH-15`, `Exhibits.ReleaseQuota.shared_peer`).

That accounting holds on section 30's layer too, evicting deliveries included (the release-accounting part of
`bps-xmq1.5`, section 32): the one-pass account, a starved record's silence, no rung listed twice and the base at
most once in a lifetime (`ReceiptQuota.pass_quota_layer`, `ReceiptQuota.starved_silent_layer`,
`ReceiptQuota.no_relist_layer`, `ReceiptQuota.base_once_layer`, `ReceiptQuota.fire_no_base_slot`). On a checked run
the count's equal-input premise is derived (`ReceiptQuota.inputs_inv`). A delivery adds no row and moves no release
state, an eviction only removes records, and a birth starts at the fresh release state
(`ReceiptQuota.birth_fresh`), so after an eviction a re-registration queues the base again
(`Exhibits.ReceiptQuota.rebirth_requeues`); nothing bounds the rows of two lifetimes together
(`Exhibits.ReceiptQuota.no_shared_limit`).

A Held quorum is derived on this run from honest releases under named conditions (`bps-8bbx.3`, section 27). On a
schedule-driven run (`Possession.play`), when each contributor's pass and each row's delivery are served within slot
windows, each pass's release conditions hold where it is served, and the receiver retains compatible material, the
rung's transaction has the quorum in the receiver's variant-bound possession (`Possession.possession_window`). The
passes' admission, the rows' labels and every service bound stay premises. A bound in slots is not a bound in
seconds, and nothing concludes a submission or an inclusion.

That possession holds on section 30's layer too, evicting deliveries included (the possession part of `bps-xmq1.5`,
section 33): on `ReceiptPossession.play`, under section 27's conditions, the quorum holds in the receiver's possession
on the layer, `ReceiptLifecycle.heldAt` (`ReceiptPossession.possession_window`), with the base released by either pass.
That each served delivery did not evict and that no step births under the id are derived from retention and one record
per id. An eviction before or after the receipt, a prune or another variant's label leaves no record and no quorum
(`Exhibits.ReceiptPossession.layer_expired_first`, `Exhibits.ReceiptPossession.layer_evicted_after`,
`Exhibits.ReceiptPossession.layer_label_mismatch`).

SILENCE is carried to the expiry-aware receipt on the ledgered federation run (the first tranche of `bps-8bbx.2`,
section 28). Under one schedule, a delivery that evicts an expired candidate, answers `UNKNOWN_CANDIDATE` and refunds
its unexposed charge is observed alike under the normal and the duress PIN, inside the existing concealment horizon
(`ExpirySilence.xfed_silence`, `ExpirySilence.xfed_silence_adaptive`). The lookup, the eviction, the answer and the
refund are derived from the coupled states; the common schedule, the receipt's sample included, is the environmental
premise. Serialized bytes and timing stay outside (`F22`).

SILENCE is carried to the variant-aware receipt on the labelled receipt domain too (the variant-aware tranche of
`bps-8bbx.2`, section 29). Under one labelled schedule, the store's decisions on each delivered partial (the lookup,
the rung, the input and signer ranges, the Escape-role hash match and the duplicate test) are observed alike under
the normal and the duress PIN inside the existing horizon, and the records kept and the Held projection are the same
at every honest node (`VariantSilence.vfed_silence`, `VariantSilence.vfed_silence_adaptive`,
`VariantSilence.vfed_coupled`). They are derived from the coupled states; the common schedule, labels included, is
the environmental premise. This receipt reads no expiry and is not combined with section 28's.

SILENCE is carried to section 30's receipt step, the two receipts on one domain (the lifecycle tranche of
`bps-8bbx.2`, section 31). Under one labelled schedule, the answer to each delivered partial, an eviction with its
refund, the store's decisions on a live lookup, a birth's drop of kept records and the records kept are observed or
held alike under the normal and the duress PIN inside the existing horizon (`LifecycleSilence.xvfed_silence`,
`LifecycleSilence.xvfed_silence_adaptive`, `LifecycleSilence.xvfed_coupled`). They are derived from the coupled
states; the common schedule, labels and samples included, is the environmental premise.

SILENCE is carried to the same layer's rung-release steps too, its fire and ladder passes with the pre-release check
the run computes there (the rung tranche of `bps-8bbx.2`, section 37). Under one labelled schedule with each node's
backend readings, the withheld and starved ids, the computed ladder release and the run's admission conjuncts at each
pass are observed alike under the normal and the duress PIN inside the existing horizon, beside section 31's
observation (`RungSilence.rfed_silence`, `RungSilence.rfed_silence_adaptive_fresh`, `RungSilence.rfed_coupled`). They
are derived from the coupled states; the common schedule and the backend readings are the environmental premise.

SILENCE is carried to the same layer's kernel package step and kernel send too (a further tranche of `bps-8bbx.2`,
section 41). Under the same schedule, each resident's assembly decisions at the package step, the run's admission
conjuncts beyond `Federation.admits` at both steps and the submission entry at the send are observed alike, beside
section 37's observation (`KernelSilence.kfed_silence`, `KernelSilence.kfed_silence_adaptive_fresh`,
`KernelSilence.kfed_coupled`). They are derived from the coupled states, the inputs `Assembly.guard_pub` takes at the
package step included.

The remaining gap on this domain, a task of `bps-8bbx`: SILENCE over the lifecycle run's rung assembly, rung send and
chain steps with the rung assembly's public inputs, whose concealment proofs are not carried over this run
(`bps-8bbx.2`, sections 24, 31, 37 and 41).

The base's release under the quota, classified by the 2026-11-13 next-steps plan's review as a gap in the model and
not an unreachable case, is repaired (`bps-xmq1.2`, section 26) under the owner's direction, "the base obeys the
budget too; a starved node sends nothing", with no requirement changed: the kernel's fire pass reads the account as an
input (`Kernel.Env.starved`), which `LadderRelease`'s check binds, and the ladder pass releases the base when its
listing contains rung 0. Its limits stay open, each in section 26: the earlier layers' runs bind no account
(`Exhibits.ReleaseQuota.base_separate`); the kernel's package test (`Kernel.packageAccepted`) still reads the node's
own `released` bit; at a starved node `DUR-27`'s cumulative prefix has no pass that discharges it; the shared
per-peer rate (`NCH-15`) is not bounded by the per-candidate account.

Recorded on this domain outside `bps-8bbx`, each in its section: the user-signature hash is compared on Escape-role
candidates only, with no hash source for a spend, a Hot member or a singleton claw-back, and Refresh ingress is
outside (sections 19 and 20); the passes add a resident rung's pending vault-script outputs to the snapshot without
subtracting them, against `DUR-22`: `Sweep.passAt` for every rung, `Ladder.passAt` for a rung no selected Escape of
the registry retains; the effect is empty when every Escape and rung pays every output to the escape descriptor
(`CHN-14`, section 22). The transaction bytes, the scheduling of passes and the backend's truth stay outside
(section 23).

**Premise classes.** *Protocol*: a protocol fact that should be derivable from reachable
transitions. *Bridge*: an abstraction relation needing a bridge to another existing module.
*Environment*: an environmental condition. *Outside*: a cryptographic or hardware assumption that
stays outside this phase.

**Planned work.** Each item's beads are children of `bps-uaer`.

| Name | Work | Bead |
| --- | --- | --- |
| composition | One abstract message family and a local projection over `Kernel.step` | `bps-uaer.2` |
| provenance | Partial delivery, cumulative extracted keys, derived honest provenance | `bps-uaer.3` |
| witness | The earlier-release exhibit as one distributed history | `bps-uaer.4` |
| cohort | Hold-protected blocking cohort | `bps-uaer.5` |
| every-input | Per-input possession and authorization | `bps-uaer.6` |
| ingress | Checked ingress to accepted state | `bps-uaer.7`, `bps-uaer.8` |
| sweep | Selected Escape to permitted submission, over backend state | `bps-uaer.9`, `bps-uaer.10` |
| federation silence | SILENCE lifted over the composed execution | `bps-uaer.11` to `bps-uaer.13` |
| accounting | Federation acceptance to the admission premises; a non-normative comparison, `hot-accounting-comparison.md` | `bps-uaer.14`, `bps-uaer.15` |
| progress | Progress, resource limits and Recovery composition | `bps-uaer.16` to `bps-uaer.18` |

## The system laws

The formal layer is measured against the system-level laws below. The table lists them in their accepted order;
each row gives a law's wording in full, the clauses it rests on, what the formal layer proves for it at this commit,
and where this record says more. A status uses four terms: *carried over every composed run* (on every run of the
current composed domain, any rule values, with no premise beyond the run), *carried under supplied premises*
(proved with the premises named taken as given), *carried in part* (the parts named are carried, each as stated,
and the rest is not) and *no theorem*. A theorem whose proof only unfolds a definition is marked "by definition". A
status states what the repository proves at this commit and promises nothing; a change that moves one updates its
row (`AGENTS.md`, *Gates*).

| Law | Wording | Rests on | Status at this commit | More in this record |
| --- | --- | --- | --- | --- |
| 1. Silence (accepted two of three) | Before an armed node's own deadline `T` is reached, every observable a node emits — response bytes, timing class, every read surface and peer effects — is identical under the normal and the duress PIN, against an adversary that holds the coordinator from the wrench and the physical scene but no node, holds no copy of either PIN digest and no record of either PIN from any source, where neither PIN is enrolled in another vault and no node has run a compromised release while the current PINs were in use. | `OVR-5`, `DUR-1`, `SEC-10`, `OVR-13` | Carried in part, under supplied premises. On the ledgered federation run, from every `Federation.Fresh` start with the sweep flags clear, two runs that differ only in their enrolment tables, driven by one schedule fixed in advance or picked step by step by an observer that reads only its own run's observations, emit equal observer projections (`FedSilence.FObs`) at every step until the first step that is not admitted, whose acting node in either run is outside its concealment horizon (armed, at or past its own `T`), or whose request shape the walk does not admit (`FedSilence.fed_silence_adaptive_fresh`); so too with the claw-back handler (`ClawHandler.hfed_silence_adaptive_fresh`) and over the receipt steps (`ExpirySilence.xfed_silence_adaptive_fresh`, `VariantSilence.vfed_silence_adaptive_fresh`, `LifecycleSilence.xvfed_silence_adaptive_fresh`), and over the lifecycle layer's rung-release steps, its fire and ladder passes, where the observation also carries the pre-release check the run computes at each pass, the withheld and starved ids, the computed ladder release and the run's admission conjuncts beyond `Federation.admits` (`RungSilence.rfed_silence_adaptive_fresh`, section 37), and over the layer's kernel package step and kernel send, where the observation also carries each resident's assembly decisions at the package step, the run's admission conjuncts beyond `Federation.admits` at both and the submission entry at the send (`KernelSilence.kfed_silence_adaptive_fresh`, section 41). Supplied: the six rule and marker values, the common schedule, and each node's backend readings, the same in both runs. Not carried: the lifecycle run's rung assembly, rung send and chain steps; bytes and timing, since the observations are shapes (`F22`); the observables the projections omit, which the docstring of `BtcPolicy.Silence` names, among them allocation and lock counts and `/events`, which that docstring argues for and no theorem carries; a Refresh, which has no event on these runs; the claw-back handler's checks before its lookup and the other stages section 4 lists outside its relation; `SEC-10`'s release-history and digest premises and `DUR-1`'s "no record of either PIN from any source", which stay outside the proof | Sections 4, 28, 29 and 31; *The current composed domain* |
| 2. Freeze and Lockdown (accepted two of three) | Once an honest node arms — its own holder decision, taken when its holder set for a Carrier reaches `t` before `E` and `D`, carries the pair duress bit — that node releases no new hot partial and authorizes no hot broadcast; its Lockdown is decided by one comparison, `armed ∧ max(ratchet, effective) ≥ T`, reading no chain view, sweep outcome or further authorization, with no bound on when the attempt runs; once entered, Lockdown blocks new signing but not an in-flight Escape combine, is never reset while the process lives, and a node that dies or reboots never rejoins. | `OVR-5`, `DUR-7`, `DUR-8`, `DUR-9`, `DUR-15`, `SEC-11`; limits `SEC-48`, `F13`, `F3`, `F4` | Carried in part, under supplied premises, on the Lockdown layer beside section 30's run (`Lockdown.Execution`). Section 35's table gives each part's theorem, run and premises, with its decision theorems marked by definition. The comparison decides the driver's entry only: under `Kernel.PoisonGate.asserted` and the poisoned pass's admission as it stands (`Lockdown.currentPoisonAdmission`), a poisoned honest node's fire or ladder pass is admitted and latches the node without it (`DUR-9`, `Lockdown.poison_entry`), and, under the driver rule as it stands, every latch of an honest node on a run of the layer from a start in `Lockdown.Fresh` (every honest node unlatched) has one of those two origins (`Lockdown.latch_origin`). Not carried: occurrence without its service and enabling premises, and any latency; that a node that dies or reboots never rejoins, since the layer has no death or restart step; where an arming came from; that Lockdown blocks new signing for a Refresh, which has no kernel event on this run; section 35, *Not carried*, lists each | Section 35 |
| 3. Threshold safety (accepted three of three) | While fewer than `t` nodes have ever had their key copied or been compromised, no transaction with a destination output outside the vault and escape descriptors has valid signatures from `t` distinct nodes on every input among the partials honest nodes have let leave them and those made with copied keys, and no honest node submits it, unless some honest node opened that transaction, under some commitment, by a normal-PIN holder decision on a request it accepted or replayed as accepted. | `DUR-8`, `DUR-5`, `SEC-9`, `SEC-2` (row A5), `CHN-30` | Carried in part, under supplied premises. On the lifecycle run (`Lifecycle.Execution`) whose federation trace is checked by `RungIngress.CheckedTrace` with one check context, for the transaction `Ingress.tx ctx m` of a well-formed member with a destination output outside the vault and escape descriptors (hot-class or unclassed, `Threshold.InScope`): no list of signatures drawn from the partial inventory, which holds every partial an honest node queued for transport and every partial forged under an extracted key, has `n.t` distinct signers on every input of it, and no honest node submits it (`Threshold.law`). Supplied: `r.refusedOpening = .acceptedOnly` and `r.reauth = .beforeSend`; the checked ingress; a collision-free transaction identity; the frame's well-formedness and the scope; a node `n` whose `n.t` is taken as the vault's threshold, and fewer than `n.t` distinct signers in the cumulative extracted set at the end of the run; for a hot-class target, no honest node's normal opening of its input-0 message under any commitment (`Threshold.NoOpen`, the law's own exception). Derived there: the message binding (`Threshold.binding`); from the opening premise, no normal opening of the target's input-0 message under any commitment at any signer outside the extracted set (`Threshold.noNormal_of_noOpen`); for an unclassed target, no opening (`Threshold.unclassed_unopened`); and every submission of such a transaction is an honest node's, the target hot-class, with that node's normal opening of its message in its history (`Threshold.submitted_opened`, which takes neither the bound nor the opening premise). Over every checked `Federation.Execution` the count alone is `Threshold.no_quorum`, under the same premises less the send-time re-authorization, with the bound read on that execution's extracted set and the opening premise supplied for every target in scope. Not carried: the expiry-aware run off its quiet subdomain; refresh ingress, which is not modelled; signatures that never left an honest node, by the law's wording; deriving the opening premise from Carriers; tying an opening to its request beyond the commitment id; the binding of signature bytes and of the BIP143 message, a named assumption (`ADR-0025` point 3); possession and finalization; section 36, *Not carried*, lists each | Sections 1, 2 and 36 |
| 4. Escape destination (accepted three of three) | Every automatic Escape an honest node submits spends only vault outputs, is an escape-class transaction that node assembled itself from `t` distinct eligible signers on every input and re-authorized immediately before the send, and pays nothing but the escape descriptor and the vault-derived change `CHN-30` permits; every claw-back an honest node submits is escape-class and pays every output to the escape descriptor, with no vault-derived output. | `CHN-14`, `DUR-28`, `DUR-29`, `CHN-30`, `CHN-32`, `CHN-35` | Carried in part, under supplied premises. Over every run of the composed domain (`Lifecycle.Execution`), any rule values, with no further premise: every Escape submission is a rung's send by an honest node, at a state where its Escape-role resident under the id is due and release-authorized, on a live permit from that node's admitted assembly of the same rung in the same lifetime (`Lifecycle.submitted_origin`), and no kernel send submits an Escape (`Lifecycle.sentAt_not_escape`); each admitted assembly has `t` distinct signers among the sweep's threshold keys on every input of the rung in the node's variant-bound possession (`ClassAssembly.assemble_sound`). On section 30's layer the origin holds with evicting deliveries (`ReceiptLifecycle.submitted_origin`). The destination, on section 30's run (`ReceiptLifecycle.Execution`) with its federation steps checked by `RungIngress.CheckedTrace` with one check context (section 38): at every honest node, every resident that is not hot, and every rung a resident retains, is the transaction of a member gate 25 or `SPN-50` checked, escape-class with `Evaluate.evaluate = none` and `CHN-30`'s count of vault-derived outputs, across evicting deliveries and re-registrations (`EscapeDest.layer_strong`); every Escape submission is a rung's send of an Escape-role resident that is not hot, and its transaction is such a member's: escape-class, every input carrying a `witness_utxo` whose script is the vault's (`Evaluate.Consistent`, `Evaluate.Owned`), and no more vault-derived outputs than inputs (`EscapeDest.escape_submitted`). Supplied there: `r.registration = .preserve`, the registration rule as it stands (accepted under the panel rule, two of two); under `Kernel.Registration.rebirth`, with one commitment id shared by a spend and its Escape, a checked run submits a hot-class transaction as an Escape (`Exhibits.EscapeDest.rebirth_sends_hot`). Every claw-back submission on the lifecycle run is a kernel send of a claw-back record whose transaction is such a member's with, under `Classification.current = .required` (the rule as it stands, supplied), no vault-derived output (`EscapeDest.clawback_submitted`, under `Lifecycle.base_origin`'s premise `Kernel.Reauth.beforeSend`), and so on every run of section 30's layer whose federation steps are checked, evicting deliveries and births after one included, under the same premises (`EvictionOrigin.clawback_submitted`, section 42). That an escape-class transaction pays nothing but the escape descriptor and vault change, and a claw-back with no vault-derived output every output to the escape descriptor, is `Classification.classify`'s definition, read by definition. Not carried: the Escape half under `Kernel.Registration.rebirth`; ownership and value of the inputs beyond `POL-9`'s script equality on each `witness_utxo`, with the user signatures and prevout comparison the supplied upstream verdict; sections 38 and 42, *Not carried*, list each | Sections 23 and 30; *The current composed domain* |
| 5. Hot admission bound (accepted two of three) | A thief holding the user key and the normal PIN, with fewer than `t` nodes compromised, is bounded, not stopped: each hot spend an honest node accepts pays only allowlisted destinations within the per-transaction Hot cap; at any cut, the hot spends each accepted by at least `t − c` honest nodes inside that node's own trailing `hot_window_secs` interval, counting only reservations not refunded while unexposed, have admitted outflow at most `((n − c)/(t − c)) × hot_max_per_window`, an acceptance-time admission bound and not a rolling completion-loss bound; every honest node names each live accepted hot spend on its pending surface and releases no hot partial before the spend's Hold, which may be zero, has matured on its own HotClock; and once a node has seen a conflicting transaction, such as a claw-back of the same coins, in the mempool or confirmed, that node never releases the spend. | `POL-10`, `POL-11`, `POL-20`, `OVR-8`, `OVR-4`, `API-21`, `SPN-38`, `OPS-13`, `SPN-33` | Carried in part, under supplied premises. Per acceptance: a spend checked ingress accepts is hot-class, allowlisted and within the per-transaction cap (`Ingress.accepted_spend`). At the cuts: on the ledgered federation run from empty honest ledgers, with every honest acceptance and claw-back checked by the rungless ingress (`Ingress.CheckedTrace`), a cohort each of whose spends is counted (`Admission.Counted`) at `q` distinct honest nodes has `q` times its outflow at most the number of honest nodes times the cap (`Admission.fed_bridge`). Supplied there: the settlement and release guard values, a collision-free commitment id, distinct cohort ids, each cohort amount a checked spend's outflow, each node's HotClock samples at or before its cut, and the identifications `POL-20` leaves to the caller: `cfg.cap` with `cap`, `cfg.window` with `hot_window_secs`, `q` with `t − c`, and the cuts with one for each of the `n − c` honest nodes. The same with every honest acceptance and claw-back checked by the rung-bearing ingress (`RungIngress.CheckedTrace`), the other premises unchanged (`HotAdmission.fed_bridge_rung`). On section 30's run (`ReceiptLifecycle.Execution`) whose federation steps are checked by `RungIngress.CheckedTrace`, from empty ledgers at its start, at the ledgers the run ends with, the same bound (`HotAdmission.life_bridge`, section 39), under the same supplied premises except the count: there the supplied per-node count is `HotAdmission.Counted`, not `Admission.Counted` (accepted under the panel rule, two of two), `Admission.Counted`'s terms read on the run's own ledgers with the reservation kept through every later prune pass and every delivery the node's lookup evicts on, so a reservation refunded at a receipt-time eviction is not counted; it is `Admission.Counted` on every schedule with no evicting delivery (`HotAdmission.counted_iff`), and with `Admission.Counted` as the count the bound is false on a legal, checked run of that layer (`Exhibits.HotAdmission.old_count_breaks_bound`). Under the refund guard as it stands, `Ledger.Refund.onCollection`, every row a prune pass or an evicting delivery drops is a refund `POL-18` permits. That is the reading under which the count is the law's "counting only reservations not refunded while unexposed"; the guard is not needed by the theorems and is named for the reading, with `Ledger.Release.acceptedAdmission`, `Ledger.Settlement.retainOnMempool` and the HotClock premise supplied; `Lifecycle.Execution` carries no ledger, and the bound is not stated on it. The Hold, at each pass: under `r.holdCheck = .hotClock` a hot candidate whose Hold has not matured on the HotClock is not due (`Kernel.not_due_before_hold`, by definition), the fire pass queues partials only for due candidates (the definition of `Kernel.firePass`), and a ladder pass queues no hot partial (`Kernel.ladderPass_not_hot`), and no single theorem states it over a run; every honest submission other than an Escape is a kernel send of a candidate due at the send (`Lifecycle.base_origin`, under `Kernel.Reauth.beforeSend`). The pending surface: in the state the registration hold leaves, a fresh accepted spend is listed at every sample through its expiry (`Lifetime.hold_logs_spend`, under `Kernel.PendingSource.record`); no theorem carries it over a run. A conflict: a settlement on a chain view showing the conflicting transaction marks every resident hot candidate over another transaction sharing an input with it terminal (`Kernel.settle_marks_conflicts`, by definition), and under the terminal flag a terminal candidate is never due (`Kernel.terminal_never_due`, by definition); that a node takes such a settlement once it has seen the transaction is not derived, and the mark reaches resident candidates only | Section 3; *Proposed proofs and their non-vacuity examples* (the ingress lifetime seams) |
| Not ranked among the five: checked ingress before release (accepted two of three) | Every transaction an honest node releases a partial for or submits is, field for field, the transaction of a request that passed that node's checked ingress with the user-signature verdict accepted on every input. | `CHN-11`, `CHN-12`, `SPN-26`, `SPN-27` | No theorem. Checked ingress takes the user-signature verdict as a supplied input per member (`Ingress.Member.upstream`) and accepts a request only with it clear for every member (the definitions of `Ingress.check`, `Ingress.spendFault` and `Ingress.escapeFault`); the class invariant that follows a candidate onto a checked run (`RungIngress.resident_classed`) keeps its transaction and class but not that verdict, and the submission results (`Lifecycle.submitted_origin`, `Lifecycle.base_origin`) trace a submission to a resident, not to the request it came from. The binding of signature bytes to transaction bytes stays a named assumption, evidenced by vectors and regtest: `ADR-0025` point 3 says "Where Bitcoin Core or cryptography is the authority (script execution, BIP143 message bytes, descriptor parsing, hash and signature security), a Lean model proves only a model of that authority", and "There the evidence is protocol vectors and regtest runs, and the formal layer carries the authority's behaviour as a named assumption". In the formal model a signature is a record compared by message, input and signer | *The current composed domain* (**Cryptography**); sections 19 and 20 |

Outside the ranked table:
- **Recovery after the timelock** (accepted three of three): "After its timelock, 2 of the 3 cold keys can move a coin
  with no user key, node, coordinator or PIN; before it nobody can use that path." It is outside the model and rests on
  `CHN-4`, `CHN-10` and `OPS-26`. No theorem is cited as carrying it: script execution is the authority there, and section 7
  models a Recovery spend over abstract custody, whose retained assumptions say "Possession is a list, with no keys or
  signatures behind it". Its evidence is the kind `ADR-0025` point 3 names, "protocol vectors and regtest runs", with
  the conformance checklist's `CNF-96`.
- **Two laws named as missing and not yet worded:** fail closed (`OVR-10`, `SEC-15`), named three of three, and
  detection of Recovery-path and unrecognized spends (`WTC-17`), named two of three. No wording has been accepted for
  either, and this table does not measure them yet.

The list was accepted under the panel rule: each law's wording with the count beside it above, and the order two of
three.

## The current composed domain

The entry point for review, task `bps-8bbx.5`, base `0744b7c`; reviewed at the first milestone boundary of the
2026-11-13 next-steps plan (task `bps-xmq1.7`, base `a078cd8`), in *The first milestone's review* at the end of this
section, and at its second (task `bps-xmq1.8`, base `056b71b`), in *The second milestone's review* after it. Each row
is about one run,
`Lifecycle.Execution cfg r honest T st` from `Lifecycle.Fresh`'s start (section 23), read directly or through the
projection the row names. A theorem holds of an earlier layer's runs only as that layer's section states. What every
row shares:
- **Parameters.** `cfg : RungAssembly.Cfg` holds the ladder's `Ladder.Cfg` (its quota, cursor anchor, pre-release
  floor, and the sweep's threshold keys, book and coverage choices), the class check's witness weights and the
  backend's package verdict. `r : Rules` holds the guard values; no theorem outside `Exhibits` fixes them, and the
  exhibits take `Kernel.current`, except section 36's, which take the same values written out
  (`Exhibits.Threshold.rT`) so that no flip of `Kernel.current` reaches them. `honest`, the honest nodes, is fixed for
  the run.
- **Environment.** The chain truth and its moves, each node's observations, the median feerates and the backend's
  verdict are inputs (`Sweep.Backend`). No theorem concludes that anything is included or confirmed, and nothing
  schedules a pass or a delivery.
- **Cryptography.** Signatures are records compared by message, input and signer. A relay's sender and a partial's
  signer are taken as authenticated, with the signature scheme unmodelled (`Federation.admits`). A forged partial is
  admitted only under a signer in the cumulative extracted set (`Federation.admits` at a forge step). That set may be
  nonempty at the start, since `Federation.Fresh` does not constrain it, and it grows only by extraction steps and
  never shrinks (`Federation.extracted_grows`). So a run may forge under a key extracted at the start, with no
  extraction step before the forgery. The user-signature hash is supplied with the request (`RungIngress.Signed`), not
  computed.
- **Checked ingress** is not part of the execution. A run's acceptances are `LadderShape.check`'s only where
  `LadderShape.CheckedTrace` holds of its federation trace, a separate predicate. The useful run has both
  (`Exhibits.Lifecycle.lifecycle_execution`, `Exhibits.Lifecycle.lifecycle_checked`), and only the row that says so
  takes it.

| Claim | Execution | Checked ingress | Rule parameters | Further assumptions | Theorem | Useful example | Limiting counterexample |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Every Escape submission is a rung's send by an honest node on a live permit, from that node's admitted assembly of the same rung in the same lifetime; no kernel send submits an Escape (`DUR-28`, `DUR-29`, `DUR-31`) | Direct | None | Any `r` | None | `Lifecycle.submitted_origin`, `Retained.escape_sent_selected`, `Lifecycle.sentAt_not_escape` | `Exhibits.Lifecycle.lifecycle_run`: rung 1 sent, then rung 2 replacing it | `Exhibits.Lifecycle.stale_tuple_refused`, `Exhibits.Lifecycle.fresh_after_prune`: the classed layer admits a send on a historical assembly that this layer refuses |
| No Escape of an honest node is marked broadcast (`DUR-31`) | Direct | None | Any `r` | None | `Lifecycle.escape_never_broadcast` | `Exhibits.Lifecycle.lifecycle_settled` | `Exhibits.Lifecycle.kernel_escape_refused`, `Exhibits.Lifecycle.settled_kernel_send_widened`: on the classed layer a kernel send marks the Escape broadcast, or sends a settled base again |
| A rung's assembly is the finalization at the node's latch over the variant-bound possession, and the rung's coverage, exact fee, ancestry and package verdict pass at the node's read (`DUR-28`, `DUR-29`) | Each admitted assembly (`Lifecycle.admits_classed`); possession through `Lifecycle.to_classed` | None | Any `r` | The witness weights and the package verdict in `cfg` | `ClassAssembly.assemble_sound`, `ClassAssembly.held_origin` | `Exhibits.Lifecycle.lifecycle_run`: at node 1 rung 1 alone has the quorum on its input | `Exhibits.ClassAssembly.mismatch_unassembled`: `RungAssembly`'s possession admits an assembly this store refuses; `Exhibits.Ladder.split_across_rungs` |
| A peer partial kept for an Escape-role candidate, from a signer not extracted at the end of the execution, carries the hash of the sender's retained variant, which matches the receiver's rung (`NCH-24`) | `VariantReceipt.Execution` through `Lifecycle.to_classed` and `ClassAssembly.to_labelled` | None | Any `r` | The signer is not in the extracted set at the end: under an extracted signer any label is admitted and no sender binding follows. Escape-role candidates only; no expiry read in this store (receipt-time expiry is the next row) | `VariantReceipt.stored_binds` | `Exhibits.Lifecycle.lifecycle_run`: rung 1 reaches its quorum in node 1's variant-bound possession; `Exhibits.VariantReceipt.matching_held` | `Exhibits.VariantReceipt.mismatch_refused`: refused under another hash, so not possession, yet still in the inventory |
| A delivered partial whose candidate is expired at the receipt, with no open Escape window beside it, evicts the candidate and answers `UNKNOWN_CANDIDATE`; the Hot ledger drops only an unexposed charge past its expiry on the wall sample whose commitment is no longer resident; an exposed charge, the exposure history and the partial inventory stay (`NCH-24`, `SPN-41`, `POL-18`) | Not this run: `ReceiptExpiry.xrun`, the ledgered federation run with the expiry-aware receipt. With no evicting delivery it is `FedSilence.lrun` (`ReceiptExpiry.xrun_lrun`). It forgets to a `Federation.Execution` (`ReceiptExpiry.xrun_execution`) only when it also starts from a `Federation.Execution` and every step is admitted (`ReceiptExpiry.xlegal`): an unevicted schedule can still hold an inadmissible step | None | Any `r` and guard values; the refund theorem takes `Release.acceptedAdmission` and `Refund.onCollection`, the exposed-row theorem `Release.acceptedAdmission` | None | `ReceiptExpiry.evicts_answer`, `ReceiptExpiry.evicted_pruned`, `ReceiptExpiry.refund_only_permitted`, `ReceiptExpiry.exposed_kept`, `ReceiptExpiry.xapply_inventories`, `ReceiptExpiry.receive_duplicate` | `Exhibits.ReceiptExpiry.evicts_and_refunds`, `Exhibits.ReceiptExpiry.delayed_slot_both_pins`; `Exhibits.ReceiptExpiry.lifecycle_unevicted`: no delivery of `Exhibits.Lifecycle.lifecycle_run` evicts | `Exhibits.ReceiptExpiry.exposed_charge_stands`: an eviction refunds nothing exposed; `Exhibits.ReceiptExpiry.equality_unexpired`: at the expiry itself nothing is evicted |
| Under one schedule, two coupled ledgered federation states, one enrolling the request's PIN as the duress PIN and one as an ordinary PIN, emit equal `ReceiptExpiry.XObs`, the channel answer to each delivered partial included, at every step up to the first one outside either run's concealment horizon; an evicting delivery, its `UNKNOWN_CANDIDATE` answer and its refund included (`DUR-1`, `NCH-24`, `SPN-41`, `POL-18`) | Not this run: `ReceiptExpiry.xrun`'s steps, walked by `ExpirySilence.xwalk`, whose stop is `FedSilence.walk`'s. With no evicting delivery in either run its `FedSilence.FObs` part is `FedSilence.walk` (`ExpirySilence.xwalk_walk`) | None | The six rule and marker values of `FedSilence.fed_silence` | `FedSilence.FCoupled` and `FedSilence.FInv` at the start, discharged at `Federation.Fresh` with the sweep flags clear (`ExpirySilence.xfed_silence_fresh`); one schedule for both runs, receipt samples included, fixed in advance or picked by an `ExpirySilence.XObserver` from its own run's `XObs` history. Shapes, not bytes or timing (`F22`) | `ExpirySilence.xfed_silence`, `ExpirySilence.xfed_silence_fresh`, `ExpirySilence.xfed_silence_adaptive`, `ExpirySilence.xfed_silence_adaptive_fresh` | `Exhibits.ExpirySilence.eviction_silent`: node 3 evicts and answers `UNKNOWN_CANDIDATE` in both families while nodes 1 and 2 are armed in one; `Exhibits.ExpirySilence.exemption_silent`: the delayed slot answers found under both PINs | `Exhibits.ExpirySilence.armed_only_exemption_leaks`: an exemption read on the arm bit answers differently; `Exhibits.ExpirySilence.eviction_horizon`: the walk stops at the first step past `T` |
| Under one labelled schedule, two coupled labelled ledgered federation states, one enrolling the request's PIN as the duress PIN and one as an ordinary PIN, emit equal `VariantSilence.VObs`, the store's decisions on each delivered partial included, at every step up to the first one outside either run's concealment horizon; at every reached pair the records kept and the Held projection are the same at every honest node (`DUR-1`, `NCH-24`, `NCH-25`, `DUR-28`) | Not this run: the labelled ledgered federation run, `VariantSilence.vapply`'s steps walked by `VariantSilence.vwalk`, whose stop is `FedSilence.walk`'s and whose `FedSilence.FObs` part is `walk` (`VariantSilence.vwalk_walk`). With admissible labels it is a `VariantReceipt.Execution` (`VariantSilence.vrun_execution`). No receipt-time expiry | None | The six rule and marker values of `FedSilence.fed_silence` | `VariantSilence.VCoupled` and `FedSilence.FInv` at the start, discharged at `Federation.Fresh` with the sweep flags clear (`VariantSilence.vfed_silence_fresh`); one schedule for both runs, labels included, fixed in advance or picked by a `VariantSilence.VObserver` from its own run's `VObs` history. Escape-role hash only; no honest origin for a label under an extracted signer. Decisions, not a wire reply, bytes or timing (`F22`) | `VariantSilence.vfed_silence`, `VariantSilence.vfed_silence_fresh`, `VariantSilence.vfed_silence_adaptive`, `VariantSilence.vfed_silence_adaptive_fresh`, `VariantSilence.vfed_coupled` | `Exhibits.VariantSilence.variant_silent`, `Exhibits.VariantSilence.variant_cases`: at node 1, armed in one family, a hash mismatch, a match, a duplicate, an input and a signer out of range, a missing candidate and an extracted signer's arbitrary label, decided alike | `Exhibits.VariantSilence.armed_store_leaks`: a store that skips the hash on an armed node decides differently; `Exhibits.VariantSilence.variant_horizon`: the walk stops at the first step past `T` |
| On the lifecycle's steps with the expiry-aware receipt: a delivery evicting an expired candidate ends no permit, yet no send under the evicted id is admitted until a birth ends the old permits; every Escape submission is a rung's send on a live permit from an earlier admitted assembly over the layer's possession by the same honest node, with no birth under the id at the node between and the Escape-role record resident at the send; a kept record came through a live receipt whose store test passed, with no birth under its id since; exposure, the inventory and the submissions stay (`NCH-24`, `NCH-25`, `DUR-28`, `DUR-29`, `DUR-31`, `POL-18`) | Not this run: `ReceiptLifecycle.Execution`, the lifecycle's steps over the receipt step `ReceiptLifecycle.xvapply`. On its quiet subdomain (no evicting delivery, no birth under a resident id: `ReceiptLifecycle.Quiet`) it forgets to a `Lifecycle.Execution` (`ReceiptLifecycle.to_lifecycle`); its federation and ledger part is `ReceiptExpiry.xrun` with every step admitted (`ReceiptLifecycle.to_xrun`) | None | Any `r` and guard values; the no-send result takes `Registration.preserve`; the ledger results are `ReceiptExpiry`'s, with their premises | The no-send result: the receiver honest and no birth under the id at the node since the eviction. The re-registration bound (`ReceiptLifecycle.reregister_refused`): one request signing the evicted record's expiry at an effective time no earlier; a claw-back is outside. Wallet, sender and sighash type inside `Federation.admits`'s boundary. No converse beyond the lifted histories; SILENCE over its receipt step is the next row, not over the run | `ReceiptLifecycle.no_send_until_birth`, `ReceiptLifecycle.deliver_keeps_permits`, `ReceiptLifecycle.born_ends_permits`, `ReceiptLifecycle.submitted_origin`, `ReceiptLifecycle.permit_origin`, `ReceiptLifecycle.kept_origin`, `ReceiptLifecycle.history_kept`, `ReceiptLifecycle.to_lifecycle`, `ReceiptLifecycle.to_xrun` | `Exhibits.ReceiptLifecycle.lifecycle_lifted`: `Exhibits.Lifecycle.lifecycle_run` is a run of the layer; `Exhibits.ReceiptLifecycle.reregistration_resets`: after an eviction and a re-registration at a stated earlier sample, the old permit and records count for nothing | `Exhibits.ReceiptLifecycle.eviction_refuses_send`: on the same steps the lifecycle run admits the send on the old permit and still counts the partial toward the quorum, while the layer refuses the send and keeps no record after the eviction |
| Under one labelled schedule, two coupled labelled ledgered federation states, one enrolling the request's PIN as the duress PIN and one as an ordinary PIN, emit equal `LifecycleSilence.XVObs` at every step of section 30's receipt step up to the first one outside either run's concealment horizon: the answer to each delivered partial, an evicting delivery and its refund, and the store's decisions on a live lookup included; at every reached pair the records kept, after every eviction and birth, and the Held projection are the same at every honest node (`DUR-1`, `NCH-24`, `NCH-25`, `DUR-28`, `SPN-41`, `POL-18`) | Not this run: the federation steps of `ReceiptLifecycle.Execution`, `ReceiptLifecycle.xvapply` walked by `LifecycleSilence.xvwalk`, whose stop is `FedSilence.walk`'s; its `FObs` part with the answers is `ExpirySilence.xwalk` (`LifecycleSilence.xvwalk_xwalk`), and on the quiet subdomain from resident states it is `VariantSilence.vwalk` joined with the answers and read back (`LifecycleSilence.xvwalk_vwalk`, `LifecycleSilence.xvwalk_split`) | None | The six rule and marker values of `FedSilence.fed_silence` | `VariantSilence.VCoupled` and `FedSilence.FInv` at the start, discharged at `Federation.Fresh` with the sweep flags clear (`LifecycleSilence.xvfed_silence_fresh`); one schedule for both runs, labels and receipt samples included, fixed in advance or picked by a `LifecycleSilence.XVObserver` from its own run's `XVObs` history. Decisions shown on a live lookup only, as the contract fixes. The rung, assembly, send and chain steps are outside. Shapes, not bytes or timing (`F22`) | `LifecycleSilence.xvfed_silence`, `LifecycleSilence.xvfed_silence_fresh`, `LifecycleSilence.xvfed_silence_adaptive`, `LifecycleSilence.xvfed_silence_adaptive_fresh`, `LifecycleSilence.xvfed_coupled` | `Exhibits.LifecycleSilence.lifecycle_silent`, `Exhibits.LifecycleSilence.lifecycle_cases`, `Exhibits.LifecycleSilence.lifecycle_rebirth`: a kept delivery, a missing candidate, an evicting delivery, a re-registration birth and the new lifetime's first record, alike while nodes 1 and 2 are armed in one family; `Exhibits.LifecycleSilence.lifecycle_exemption`: the delayed slot under both PINs | `Exhibits.LifecycleSilence.expired_decisions_leak`: decisions shown on an expired lookup at a receiver without a duress Carrier differ; `Exhibits.LifecycleSilence.lifecycle_horizon`: the walk stops at the first step past `T` and a later backward sample does not restart it |
| Under one labelled schedule with each node's backend readings, two coupled walk states, one enrolling the request's PIN as the duress PIN and one as an ordinary PIN, emit equal `RungSilence.RObs` at every step up to the first one outside either run's concealment horizon: section 31's `LifecycleSilence.XVObs`, and at a fire or ladder pass the check the layer's admission computes there, the withheld and starved ids or the computed ladder release, the distinctness of the Escape-role ids, and the release conjunct with the chain-view read; at every reached pair section 31's coupling, the observations and the history part of each honest node's authorized set are the same (`DUR-1`, `DUR-21`, `DUR-27`, `SPN-38`) | Not this run: the federation and rung-release steps of `ReceiptLifecycle.Execution` and its observe steps as readings, walked by `RungSilence.rwalk`, whose stop is `LifecycleSilence.xvwalk`'s; each step from a layer state is the layer's (`RungSilence.rapply_layer`, `RungSilence.robserve_layer`), the check read is the layer's (`RungSilence.releaseOk_layer`), and at a pass the layer's admission is `Federation.admits` with the bit shown (`RungSilence.admits_rung`); its receipt part is `xvwalk` on every schedule (`RungSilence.rwalk_xvwalk`) | None | The six rule and marker values of `FedSilence.fed_silence` | `RungSilence.RCoupled` and `FedSilence.FInv` at the start, discharged at `Federation.Fresh` with the sweep flags clear, no history and the same readings in both runs (`RungSilence.rfed_silence_fresh`); one schedule for both runs, labels and backend readings included, fixed in advance or picked by a `RungSilence.RObserver` from its own run's `RObs` history. On the exhibits' runs no pass releases an Escape partial inside the horizon (section 37 says why); a fire pass there releases a claw-back's base. The assembly, send and chain steps are outside. Shapes, not bytes or timing (`F22`) | `RungSilence.rfed_silence`, `RungSilence.rfed_silence_fresh`, `RungSilence.rfed_silence_adaptive`, `RungSilence.rfed_silence_adaptive_fresh`, `RungSilence.rfed_coupled` | `Exhibits.RungSilence.rung_silent`, `Exhibits.RungSilence.rung_releases`, `Exhibits.RungSilence.rung_on_layer`: with nodes 1 and 2 armed in one family and node 3 holding a duress Carrier there, node 3's fire pass releases a claw-back's base and its ladder pass shows a nonempty computed release, alike, each a step of the layer in both families | `Exhibits.RungSilence.duress_read_leaks`: a release read off the hidden duress state differs; `Exhibits.RungSilence.rung_horizon`: the walk stops at node 1's ladder pass sampled at `T`, where the first family's pass releases the Escape's rung partials |
| Under one labelled schedule with each node's backend readings, two coupled walk states, one enrolling the request's PIN as the duress PIN and one as an ordinary PIN, emit equal `KernelSilence.KO` at every step the walk takes, until the first step that is not admitted, whose acting node in either run is outside its concealment horizon, or whose request shape the walk does not admit (section 37's stop): section 37's `RungSilence.RObs`, and at a kernel package step each resident's role, the layer's decision on it (`ReceiptLifecycle.candOk`) and, for an Escape-role resident, the sweep's check (`Sweep.check`), with the admission conjuncts beyond `Federation.admits`, and at a kernel send those conjuncts and the submission entry (`Lifecycle.sentAt`); at every reached pair the coupling, and at every honest node the authorized set, the registered claw-backs, both possessions, the observation and each resident's package bit, are the same (`DUR-1`, `SPN-39`, `DUR-29`, `DUR-31`) | Not this run: the federation, rung-release, kernel package and kernel send steps of `ReceiptLifecycle.Execution` and its observe steps as readings, walked by `KernelSilence.kwalk`, whose stop is `RungSilence.rwalk`'s; at a kernel step from a layer state the conjuncts shown are the layer's admission beyond `Federation.admits` (`KernelSilence.admits_kernel`) and the decisions shown are the layer's (`KernelSilence.checks_layer`); its `RObs` part is `rwalk` on every schedule (`KernelSilence.kwalk_rwalk`) | None | The six rule and marker values of `FedSilence.fed_silence` | `KernelSilence.KCoupled` and `FedSilence.FInv` at the start, discharged at `Federation.Fresh` with the sweep flags clear, no history and the same readings in both runs (`KernelSilence.kfed_silence_fresh`); one schedule for both runs, labels and backend readings included, fixed in advance or picked by a `KernelSilence.KObserver` from its own run's `KO` history; the class check's witness weights and package verdict as common parameters. The rung assembly, the rung send and the chain steps are outside. Shapes, not bytes or timing (`F22`) | `KernelSilence.kfed_silence`, `KernelSilence.kfed_silence_fresh`, `KernelSilence.kfed_silence_adaptive`, `KernelSilence.kfed_silence_adaptive_fresh`, `KernelSilence.kfed_coupled` | `Exhibits.KernelSilence.kernel_silent`, `Exhibits.KernelSilence.kernel_on_layer`: on section 40's history, with nodes 1 and 2 armed in one family, node 1's package step decides the claw-back's assembly true and is admitted, and its send submits the claw-back, alike, each a step of the layer in both families | `Exhibits.KernelSilence.armed_package_leaks`, `Exhibits.KernelSilence.armed_send_leaks`: an arm-dependent package or send guard is a difference the comparison sees; `Exhibits.KernelSilence.kernel_horizon`: the walk stops at node 1's package step sampled at `T` |
| Every acceptance carries `CHN-16`'s relations between the decoded rungs (`SPN-27`) | None: a predicate on the federation trace | `LadderShape.CheckedTrace` | The check's context and the template's `t` of `n` | Prevout data and decoding supplied; the base's own lock time unchecked | `LadderShape.accepted_valid`, `LadderShape.check_accepted_iff`, `LadderShape.to_rung` | `Exhibits.Lifecycle.lifecycle_checked`: fees 200, 500 and 683 | `Exhibits.LadderShape.increment_boundary`: a rise one below the rung's maximum vsize, accepted by `RungIngress.check` and refused here; the runs on `Exhibits.RungIngress.lreq` are not checked runs |
| Each id in an honest node's vault-authorized set, which a replacement reads, is a base or rung txid the node accepted (`SPN-33`, `WTC-24`) | `Federation.Execution` through `Lifecycle.to_ladder`, `LadderRelease.to_sweep` and `Sweep.fed_execution` | None | Any `r` | The node's own registrations only; the `DUR-22` effect of section 22 | `AcceptedSet.authorized_origin` | `Exhibits.Lifecycle.lifecycle_run`: rung 2 replaces the resident rung 1 | `Exhibits.AcceptedSet.replacement_refused`: a resident the node never registered, or reordered inputs (`WTC-25`) |
| Each resident of an honest node keeps its latch on its ladder; over a stretch with no birth under its id at that node, the latch and the release floor do not fall (`DUR-27`) | Direct; `LadderRelease.Execution` through `Lifecycle.to_ladder` | None | Any `r` | The node is in `honest`; no birth under the id in the stretch (`Lifecycle.births`) | `Retained.life_latch_on_ladder`, `Retained.lifetime_mono` | `Exhibits.Retained.lifetime_on_run` | `Exhibits.Retained.fresh_resets`: a fresh registration after pruning starts at zero. No `SPN-38` quota conformance follows from this row; the next row states the per-pass accounting |
| At an honest node's ladder pass, for each Escape-role record: when its computed release lists a rung, the cursor's interval `[F, U]` from `F = max(release_floor, a)`, the listed rungs (the admissible ones of `[F, U]`), the rows queued under its commitment (`Kernel.baseEffects`, the base's row when rung 0 is listed and the record is not yet released, then `Kernel.rungEffects` of the rungs above it), at most `consumed × inputs_per_variant ≤ rung_budget` of them with `consumed = U + 1 − F ≤ affordable_rungs`, and the record after the step at the verdict's latch with floor `U + 1`, released when rung 0 is listed; otherwise nothing queued, nothing consumed, the release state kept. At an honest node's fire pass every row is the base row of a record not yet released, with its floor at rung 0 and a rung affordable, its inputs within `rung_budget`, and the pass moves the floor of each record it releases past rung 0. With `affordable_rungs = 0` neither pass queues a row under the record's commitment or moves its `released` bit, latch or floor. Within a lifetime no rung is listed twice and the base is queued at most once, by either pass (`SPN-38`, `DUR-27`, `NCH-23`) | Direct, at a pass `Lifecycle.admits`; the fire pass's rows and the lifetime results over `LadderRelease.Execution` through `Lifecycle.to_ladder` | None | Any `r` and quota; the starved node's silence and the lifetime results take `Registration.preserve` | Each rung above the base spends as many inputs as the base, for the count; distinct ids at the node, for the base at a ladder pass; no birth under the id in the stretch, for the lifetime | `ReleaseQuota.pass_quota_life`, `ReleaseQuota.pass_count`, `ReleaseQuota.life_no_relist`, `ReleaseQuota.fire_quota`, `ReleaseQuota.ladder_base`, `ReleaseQuota.starved_silent_life`, `ReleaseQuota.base_once_paths`, `ReleaseQuota.base_once`, `Kernel.firePass_keeps` | `Exhibits.ReleaseQuota.lifecycle_accounts`; on a quota run, `Exhibits.ReleaseQuota.fire_floor`: the fire pass sets the floor to 1, and `Exhibits.ReleaseQuota.cumulative_passes`: then one rung a pass, floors 2 and 3; on `LadderRelease`'s run, `Exhibits.ReleaseQuota.base_metered`: with `affordable_rungs = 0` no row under the commitment, and `Exhibits.ReleaseQuota.base_by_ladder`, `Exhibits.ReleaseQuota.repeat_passes`: the base once, by the ladder pass | `Exhibits.ReleaseQuota.base_separate`: on `RungRelease`'s run, which binds no account at the fire pass, with `affordable_rungs = 0` the fire pass still queues the base's rows; `Exhibits.ReleaseQuota.shared_peer`: one fire pass sends two candidates' bases against a `rung_budget` of 1, so the per-candidate account is not `NCH-15`'s shared rate; `Exhibits.ReleaseQuota.redelivery_not_release`: a fresh registration's pass lists rung 1 again |
| On the lifecycle's steps with the expiry-aware receipt, evicting deliveries included: at an honest node's ladder pass the previous row's account for each Escape-role record; with `affordable_rungs = 0` no row under the record's commitment at either pass; within a lifetime no rung listed twice and the base queued at most once, by either pass, and after a fire pass that sends the base no ladder pass lists rung 0; a delivered partial adds no row and moves no release state, and an evicting one only removes records; a record born at a step, after an eviction included, starts at latch 0 and floor 0 (`SPN-38`, `DUR-27`, `NCH-23`, `NCH-24`) | Not this run: `ReceiptLifecycle.Execution` (section 30); the one-pass result at any pass the layer admits | For the count without the equal-input premise, `LadderShape.CheckedTrace` of the run's federation steps (`ReceiptQuota.inputs_inv`) | Any `r` and quota; the starved, lifetime and birth results take `Registration.preserve` | The node in `honest`; for the one-pass result, each rung above the base spends as many inputs as the base; no birth under the id at the node in the stretch, for the lifetime | `ReceiptQuota.pass_quota_layer`, `ReceiptQuota.starved_silent_layer`, `ReceiptQuota.pass_count_checked`, `ReceiptQuota.no_relist_layer`, `ReceiptQuota.base_once_layer`, `ReceiptQuota.fire_no_base_slot`, `ReceiptQuota.redelivery_layer`, `ReceiptQuota.evict_removes`, `ReceiptQuota.birth_fresh` | `Exhibits.ReceiptQuota.quota_on_layer`: an interval with a refused rung inside, in each lifetime around two evictions; `Exhibits.ReceiptQuota.rebirth_requeues`: a re-registration after the evictions starts fresh and queues the base again, the first lifetime's rows kept; `Exhibits.ReceiptQuota.starved_on_layer` | `Exhibits.ReceiptQuota.no_shared_limit`: the base's row and `r2`'s queued in each lifetime, four rows under one commitment, with no bound across lifetimes (`NCH-15`) |
| From honest releases served within a pass window, deliveries served within the next window and the receiver's retention, a rung's transaction has the quorum in the receiver's variant-bound possession at slot `t0 + B₁ + B₂ + 2`; when that rung is at or below the receiver's latch and the threshold is the receiver's own, the receiver's finalization is at that rung or above (`DUR-28`, `NCH-23`, `NCH-24`) | Direct, on the schedule-driven run `Possession.play`: every slot is a `Lifecycle.Execution` from `Lifecycle.Fresh` (`Possession.play_execution`) | None | Any `r` with `Registration.preserve` | Section 27's conditions: distinct contributor keys and the receiver an honest key outside them, within the threshold, and a rung transaction with at least one input; contributors and receiver with compatible material; the release conditions (`Possession.Ready`: usable, not withheld, for the base not starved by the fire pass's account (`Kernel.Env.starves`) and its `released` bit clear, or the rung listed by the pass's account) at each served pass before its rows are emitted; pass and delivery service within slot windows; each offered delivery's chain view read off the receiver's observation; every envelope of a row carrying the rung's hash; retention to the endpoint. The passes' admission is supplied. Slots, not seconds | `Possession.possession_window`, `Possession.possession_within`, `Possession.held_quorum`, `Possession.final_of_quorum` | `Exhibits.Possession.lifecycle_possession`: on `Exhibits.Lifecycle.lifecycle_run`, node 1's quorum on rung 1 at slot 11 from node 2's ladder pass and its delivery | `Exhibits.Possession.starved`, `Exhibits.Possession.lost`, `Exhibits.Possession.lost_early`: no delivery, or no candidate at the receiver, no quorum; `Progress.eventual_misses_any_expiry`, `Progress.service_without_stable_enabling`; `Exhibits.EndToEnd.sent_not_included`: a quorum is not an inclusion |
| On the lifecycle's steps with the expiry-aware receipt, evicting deliveries included: from honest releases served within a pass window, deliveries served within the next window and the receiver's retention, a rung's transaction, the base by either pass included, has the quorum in the receiver's possession on the layer at slot `t0 + B₁ + B₂ + 2`; that each served delivery did not evict and that no step births under the id are derived (`DUR-28`, `NCH-23`, `NCH-24`, `NCH-25`) | Not this run: `ReceiptLifecycle.Execution` (section 30), on the schedule-driven run `ReceiptPossession.play` from `ReceiptLifecycle.Fresh` (`ReceiptPossession.play_execution`) | None | Any `r` with `Registration.preserve` | Section 27's conditions on the layer (section 33): distinct contributor keys and the receiver an honest key outside them, within the threshold, and a rung transaction with at least one input; the release conditions (`ReceiptPossession.Ready`) at each served pass before its rows are emitted; pass and delivery service within slot windows; each offered delivery's chain view read off the receiver's observation; every envelope of a row carrying the rung's hash; retention to the endpoint. The passes' admission is supplied. Slots, not seconds | `ReceiptPossession.possession_window`, `ReceiptPossession.possession_within`, `ReceiptPossession.held_quorum`, `ReceiptPossession.final_of_quorum` | `Exhibits.ReceiptPossession.layer_possession`: node 1's quorum on `R2` at slot 15 from node 2's ladder pass; `Exhibits.ReceiptPossession.layer_base_possession`: on the base at slot 14 from node 2's fire pass | `Exhibits.ReceiptPossession.layer_starved`, `Exhibits.ReceiptPossession.layer_expired_first`, `Exhibits.ReceiptPossession.layer_evicted_after`, `Exhibits.ReceiptPossession.layer_pruned_after`, `Exhibits.ReceiptPossession.layer_label_mismatch`: no service, an eviction before or after the receipt, a prune, or another variant's label, no quorum, the rows still exposed |
| A compatible repeat leaves every record's registration-owned fields, latch, floor and the Held set as they were (`SPN-32`) | The kernel's acceptance, at any state | None | `Registration.preserve` | None | `Retained.repeat_keeps`, `Retained.repeat_held` | `Exhibits.Retained.repeat_on_run` | `Exhibits.Retained.fresh_resets`: a registration after pruning is a birth, not a repeat |
| Every row of the partial inventory names an extracted signer, or an honest one that emitted it at a fire pass on the base or at a ladder pass for a listed rung, the base included (`DUR-21`, `DUR-27`) | Direct | None | Any `r` | None | `Retained.inventory_provenance` | `Exhibits.Lifecycle.lifecycle_run`: node 2's rung 1 partial from its ladder pass | `Exhibits.EarlierRelease.exposure_without_possession`: an exposed partial is not possession |
| Exposure and submissions stay through chain moves, prunings and removals (`POL-18`, `SEC-54`) | Direct | None | Any `r` | None | `Lifecycle.history_kept` | `Exhibits.Lifecycle.resend_after_eviction`, `Exhibits.Lifecycle.prune_keeps_history` | `Exhibits.Lifecycle.lifecycle_run`: `t1`, submitted, is neither resident nor confirmed at the final truth |
| An honest node's Lockdown latch is entered only by its own driver attempt with `DUR-7`'s comparison true or by its poisoned fire or ladder pass, never clears, and leaves an acceptance, staged refusal or claw-back at the node without effect on its world, the partial inventory or the submissions; with the latch flipped, the admission of every step at a state, over the same history, is the same, and so is the next state of every step of section 30's run that is none of those three at any node, each world up to its latch bit (a driver attempt reads the latch it keeps); an armed honest node queues, publishes and submits nothing hot; occurrence only under service and enabling (`DUR-7`, `DUR-8`, `DUR-9`, `DUR-11`, `DUR-15`) | Not this run: `Lockdown.Execution`, section 30's steps, each node's driver attempt and a poisoned pass admitted beside section 30's admission (section 35); every section 30 run starting unlatched is one (`Lockdown.lift`) | None | Any `r`; the driver rule as it stands; the kernel send's result takes `Kernel.Reauth.beforeSend`, the rung send's takes the rung send's re-authorization `RungAssembly.sendOk`; the read form of occurrence takes `Kernel.ReadTime.ratchet` and `Kernel.ClampOn.priorArm` | Runs from `Lockdown.Fresh`, honest nodes starting unlatched; service and enabling for occurrence; no death or restart step | `Lockdown.latch_origin`, `Lockdown.latch_stays`, `Lockdown.latched_refuses`, `Lockdown.admits_ignores_latch`, `Lockdown.step_ignores_latch`, `Lockdown.armed_freezes_hot`, `Lockdown.no_hot_release_layer`, `Lockdown.no_hot_kernel_submission`, `Lockdown.no_hot_rung_submission`, `Lockdown.latch_of_service` | `Exhibits.Lockdown.latched_refuses_spend`, `Exhibits.Lockdown.in_flight_after_latch` | `Exhibits.Lockdown.driver_waits`; on the one-node run, `Progress.f13_starved`: a stream of refused requests that never grants the driver keeps a node that starts armed and unlatched unlatched at every slot |
| For a transaction with a destination output outside the vault and escape descriptors: no `n.t` distinct signers on every input among the partial inventory, and no honest node submits it, unless an honest node opened it normally (`DUR-8`, `SPN-37`, `SPN-39`, `DUR-11`) | Direct | `RungIngress.CheckedTrace` of the run's federation trace, one context | `Kernel.RefusedOpening.acceptedOnly`, `Kernel.Reauth.beforeSend` | `Threshold.law`'s: an injective `ctx.txId`; the target `Ingress.tx ctx m`, `m.frame.WF`, hot-class or unclassed; a node `n` whose `n.t` is taken as the vault's threshold, and fewer than `n.t` distinct extracted keys; for a hot target, no honest node's normal opening. The theorems it composes, each with its own premises, are section 36's | `Threshold.law` | `Exhibits.Threshold.law_on_run`, `Exhibits.Threshold.unclassed_on_run` | `Exhibits.Threshold.exception_real`, `Exhibits.Threshold.bound_dropped`, `Exhibits.Threshold.escape_outside_scope`, `Exhibits.Threshold.escape_submitted_unopened`, `Exhibits.Threshold.unchecked_clawback`; `Exhibits.Threshold.copied_short_of_quorum`: a quorum in one node's possession is not one among the parts |
| A settlement a node acts on was shown by its own observation; the history's reading at the truth is `Recovery.awaiting`'s (`SPN-33`, `SPN-39`) | `Settlement.Execution` through `Lifecycle.to_settlement`; the tie is a lemma about a supplied `Recovery.St`, not a projection | None | Any `r` | For the tie: a `Recovery.St` with no Recovery spend published whose sent list is the history's transactions; no projection supplies it | `Settlement.settlement_shown`, `Lifecycle.awaiting_tie` | `Exhibits.Lifecycle.lifecycle_settled` | `Exhibits.Lifecycle.reorg_resend`: a confirmation read and settled is undone by a reorganization, and the rung is sent again |

Results stated over `Federation.Execution`, such as those of sections 1 and 2, apply here through
`Sweep.fed_execution` with their own premises. These are not carried to this run: SILENCE (sections 4, 10, 11, 28
and 29; `bps-8bbx.2`), the Hot admission bound over ledgered runs (section 3; section 39 states it on section 30's
layer, which carries the ledgers this run lacks), and section 8's progress goals over
`Progress.pRun`. Possession under service is a row above (section 27), and so is its port to section 30's layer
(section 33). SILENCE over the expiry-aware receipt and over
the variant-aware receipt are rows above too, each on the ledgered federation run and not on this one (sections 28
and 29), and so is SILENCE over the two on one domain, section 30's receipt step (section 31), over that layer's
rung-release steps (section 37) and over its kernel package step and kernel send (section 41), none of which is carried
to the lifecycle run's rung assembly, rung send and chain steps.

### The first milestone's review

Task `bps-xmq1.7`, at the first milestone boundary of the 2026-11-13 next-steps plan, base `a078cd8`. Records only:
no definition, theorem statement, gate, requirement or ADR changes. The milestone landed in three commits on `2ea6354`:
`3d8e8e6` (three record corrections, and the plan's tracker), `769555f` (the base and quota classification) and
`a078cd8` (a SILENCE tranche over the variant-aware receipt).

**Exit criteria, checked against what landed.**
- *The three known proof-record defects are corrected*, at `3d8e8e6`, and their beads are closed. The cryptography
  paragraph above lets the extracted set start nonempty (`bps-8bbx.6`). The receipt-time expiry row, section 25 and
  the `ReceiptExpiry` module docstring state that `ReceiptExpiry.xrun_execution` also needs a starting
  `Federation.Execution` and `ReceiptExpiry.xlegal` (`bps-8bbx.7`). Section 28 gives the lookup's three cases, and
  found is not `NCH-17`'s `ACCEPTED` (`bps-8bbx.8`). The review of that change found one more gap of the same kind,
  filed and held: section 25 and the module docstring state `ReceiptExpiry.refund_only_permitted` without its two
  guard premises (`bps-8bbx.9`).
- *The base and quota discrepancy has a reachability-aware classification and an owner packet*, at `769555f`
  (`bps-xmq1.1`, closed). It is a gap in the model, not an unreachable case: the specification sets no lower bound on
  the quota, and no rule caps an Escape's, a hot spend's or a claw-back's input count (section 26). An owner-decision packet set out the directions without
  selecting one. The owner has since chosen the model change; its repair, `bps-xmq1.2`, was pending at `a078cd8` and
  has since landed (section 26).
- *One new variant-receipt SILENCE operation has a checked positive history and a failing control*, at `a078cd8`, a
  tranche of `bps-8bbx.2`, which stays open. The operation is the store's decision on a delivered, labelled partial
  (section 29). The positive history is `Exhibits.VariantSilence.variant_silent`, its 21-step walk decided equal by
  the Lean kernel, with the plan's acceptance cases in `Exhibits.VariantSilence.variant_cases`; it takes no
  checked-ingress predicate. The control, on shard 1, plants a store that skips the Escape-role hash match at an armed
  node and fails exactly four exhibits, these two among them. `Exhibits.VariantSilence.armed_store_leaks` is the
  limiting counterexample.
- *No protocol choice is made silently, and no implementation task is resumed.* Across the three commits no
  requirement, ADR, guard value, rule parameter, definition or existing theorem statement changed. The Lean changes
  are the `ReceiptExpiry` module docstring and the new `VariantSilence` layer with its exhibits; the gate changes, all
  at `a078cd8`, are one new control, raised counts and added stubs. The one protocol question met, the base and
  quota, went to the owner. `bps-8s0.7` stays deferred.

**Before and after.** Before is the record at the plan's baseline `2ea6354`; after is the record at `a078cd8`, with
the owner's later decision on the base and the quota added by this review (at `a078cd8` the record still said that
decision was pending).

| Assumption | Before | After |
| --- | --- | --- |
| The keys under which a partial can be forged | The record said a key is copied only by an extraction step | The cumulative extracted set may be nonempty at `Federation.Fresh` and grows only by extraction (`Federation.extracted_grows`), so a run may forge under a key extracted at the start. The model is unchanged; the record now matches it |
| Forgetting the expiry-aware run to a `Federation.Execution` | Recorded as following from the absence of an evicting delivery | Also needs a starting `Federation.Execution` and `ReceiptExpiry.xlegal`: an unevicted schedule can hold an inadmissible step |
| The expiry-aware lookup's found answer | Section 28 said every lookup that does not evict stores the partial and answers found, a missing candidate included | Three cases: a missing candidate, and an expired one with no open Escape window beside it, answer `UNKNOWN_CANDIDATE`; a live candidate, or an expired one the delayed-slot exemption keeps, answers found. Found means only that the lookup passed, not `NCH-17`'s `ACCEPTED` |
| The base's release under `SPN-38`'s quota | Open, with no task: the fire pass reads no quota | A reachable gap in the model. The owner has decided the direction, the base under the same quota and cursor as the rungs; the repair, `bps-xmq1.2`, is pending, so the model still releases the base outside the quota. On 2026-11-14 `bps-xmq1.2` repaired it (section 26): on `LadderRelease`'s run and the lifecycle run the fire pass releases a base only where the account lists it, a ladder pass listing rung 0 releases it, and a starved node sends nothing for the candidate; the earlier layers' runs, the kernel's package test, `NCH-15`'s shared rate and `DUR-27`'s prefix at a starved node stay residual |
| Equal store decisions and Held material under the two PINs at a variant-aware receipt | No SILENCE result read the variant-bound store; on the composed run, equal possession in both families is a premise of SILENCE (section 18) | Derived from the coupled states under one labelled schedule on the labelled receipt domain (`VariantSilence.vfed_coupled`, `VariantSilence.vfed_silence`). Section 18's premise on the composed run is unchanged |

**Residuals.** Each stays visible until a later change set settles it:
- **SILENCE at the byte and timing level.** Every SILENCE result compares shapes and decisions, not serialized bytes,
  timing or a wire reply (`F22`); no bound is in seconds (`F13`). SILENCE is not carried to the lifecycle run, and
  the expiry-aware and variant-aware receipts are not on one domain (`bps-8bbx.2`, sections 28 and 29). Since then
  the two receipts are on one domain, section 30's receipt step, and SILENCE is carried to it (section 31); the
  lifecycle run's other steps stay open.
- **User-signature hash sources and Refresh ingress.** The hash is compared on Escape-role candidates only: a spend, a
  Hot member and a singleton claw-back have no hash source (sections 19, 20 and 29). Refresh ingress is outside the
  composed model (sections 19 and 20).
- **The execution and checked ingress.** `Lifecycle.Execution` does not carry checked ingress;
  `LadderShape.CheckedTrace` is a separate predicate on the federation trace, and only the rows that name it take it
  (section 21). The SILENCE results of sections 28 and 29 take no checked-ingress predicate.
- **Shared peer quotas and retry scheduling.** The quota is per candidate and per pass: the shared per-peer quota
  (`NCH-15`) and retransmission schedules (`NCH-8`) are not modelled (sections 26 and 27).
- **The base and the quota.** Decided, not repaired: until `bps-xmq1.2` lands, the base is released outside the
  quota (the theorem that the fire pass reads no quota, since removed by `bps-xmq1.2`; `ReleaseQuota.base_once`;
  `Exhibits.ReleaseQuota.base_separate`, then on `LadderRelease`'s run), and no
  quota claim covers the base's emission. Whether a request at the default quota's boundary fits `NCH-10`'s
  `max_msg_bytes` was not measured. On 2026-11-14 `bps-xmq1.2` repaired it (section 26): the base's emission is
  under the account on `LadderRelease`'s run and the lifecycle run (`ReleaseQuota.fire_quota`,
  `ReleaseQuota.ladder_base`, `ReleaseQuota.starved_silent_life`, `ReleaseQuota.base_once_paths`), while the earlier
  layers' runs, the kernel's package test, `NCH-15`'s shared rate, `DUR-27`'s prefix at a starved node and the
  message size stay residual.
- **Backend, cryptography and serialization.** The chain truth, each node's observations, the feerates and the
  package verdict are inputs (`Sweep.Backend`); senders and signers are taken as authenticated, with the signature
  scheme unmodelled (`Federation.admits`); transaction and envelope bytes are not modelled.
- **Vault-script outputs in the composed sweep.** The passes add a resident rung's pending vault-script outputs to the
  snapshot without subtracting them, against `DUR-22` (section 22). A simplification that relies on every Escape
  output paying the escape descriptor (`CHN-14`) needs that checked-shape premise stated.
- **Outside the formal layer.** External human review (`F18`, `ADR-0017`); coercion usability, which needs a human
  security reviewer and a stranger's dry run of the coercion procedure (`F21`); node attrition (`F8`); and live-link
  deployment questions (`F37`, `F38`, `F39`).
- **Held record follow-ups.** `bps-8bbx.9` above, and `bps-8bbx.10`: section 29 cites `VariantSilence.vrun_execution`
  without its starting `VariantReceipt.Execution` and agreement premises.

**Summary.** On commit `a078cd8`, no new common execution is added. The proof record agrees with the model on the
extracted set, on the expiry-aware run's projection and on the lookup's three cases. The base and quota separation is
classified, with its direction decided and its repair pending. On the labelled receipt domain the store's decisions,
the kept records and the Held projection are derived equal under the two PINs, under the listed premises, with a
useful example and a failing control, each run by the gates and the four-shard CI at its commit. The residuals above
remain unresolved or accepted. No production implementation or deployment is certified by this result.

### The second milestone's review

Task `bps-xmq1.8`, at the second milestone boundary of the 2026-11-13 next-steps plan, base `056b71b`. Records only:
no definition, theorem statement, gate, requirement or ADR changes. The milestone landed in five commits on
`151aff9`, with two tracker commits between: `a8b2fc3` (the integration contract, `receipt-lifecycle-contract.md`,
`bps-xmq1.3`), `10b3d74` (the expiry-aware receipt on the lifecycle run, section 30, `bps-xmq1.4`), `a341ddb` (SILENCE
over that receipt step, section 31, a tranche of `bps-8bbx.2`), `dd43ef1` (release accounting on that layer, section
32) and `056b71b` (possession on it, section 33; both `bps-xmq1.5`).

**Exit criteria, checked against what landed.**
- *One common history contains the receipt-time effect and its later retention or permission consequence.* On
  `ReceiptLifecycle.Execution`, `Exhibits.ReceiptLifecycle.eviction_refuses_send`: node 1 assembles rung 1 and holds a
  permit (step 15), deliveries past the expiry evict its spend and its Escape and keep the permit (steps 27 and 28),
  and after step 29 the layer refuses the send on that permit and node 1 keeps no record. The same 29 steps on
  `Lifecycle` admit that send and still count node 2's partial toward rung 1's quorum at node 1. The count reads no
  sample; the send is taken at `Kernel.RegistrationCases.envFire`, a wall sample earlier than the evictions', which
  neither section 30 nor the contract says (`bps-xmq1.16`). The same layer carries the consequence into accounting and
  possession: a re-registration queues the base again (`Exhibits.ReceiptQuota.rebirth_requeues`), and a quorum held
  at slot 15 is gone after an evicting redelivery (`Exhibits.ReceiptPossession.layer_evicted_after`).
- *The useful paired prefix includes the new observable and keeps the original horizon.*
  `Exhibits.LifecycleSilence.lifecycle_silent` decides the walk equal over 20 steps while nodes 1 and 2 are armed in one
  family: a kept delivery, a missing candidate, an evicting delivery with its `UNKNOWN_CANDIDATE` answer and refund, a
  re-registration birth, the new lifetime's first record and the delayed slot. `LifecycleSilence.XVObs` carries the
  answer and, on a live lookup, the store's decisions. The walk's stop is `FedSilence.walk`'s word for word
  (`LifecycleSilence.xvwalk_xwalk`, `LifecycleSilence.xvwalk_walk`), and `Exhibits.LifecycleSilence.lifecycle_horizon`
  shows that it stops at step 20 and that a later backward sample does not restart it. The control on shard 0 fails
  exactly `Exhibits.LifecycleSilence.lifecycle_silent`; `Exhibits.LifecycleSilence.expired_decisions_leak` is the
  limiting counterexample.
- *The quota and possession claims name their exact domains and remaining premises.* Sections 32 and 33 state each
  result over `ReceiptLifecycle.Execution`, possession on `ReceiptPossession.play`, with the premises in their tables
  and what was ported, discharged and left in section 33's acceptance record. This review found one gap of this kind
  and fixed it: section 27's headline and the two possession rows of the entry table above did not name the rung
  transaction's at-least-one-input premise (`hX`), and the rows did not name the distinct contributor keys within the
  threshold (`bps-xmq1.20`, an older defect; section 33's own text already named both).
- *The lifecycle safety, earlier-release, mismatch, expiry and starvation counterexamples remain available.* Across
  the five commits no existing definition or theorem statement changed, and no line of an existing formal source was
  removed: the Lean changes are new modules and exhibits and their imports. The gates kept all 179 steps and added 5
  controls. Each counterexample of *Counterexamples that must stay counterexamples* is still built, among them
  `Exhibits.Lifecycle.stale_tuple_refused`, `Exhibits.EarlierRelease.linked_preserves_prior_quorum`,
  `Exhibits.VariantReceipt.mismatch_refused`, `Exhibits.ReceiptExpiry.equality_unexpired` and
  `Exhibits.Possession.starved`, and the table gained `Exhibits.ReceiptLifecycle.eviction_refuses_send` and the
  layer's five possession counterexamples.

No requirement, ADR, guard value or rule parameter changed, no owner question was met, and `bps-8s0.7` stays
deferred. Against the contract: the receipt step, the layer, its admission, the observer, the two controls and every
example row landed as it fixes them, and section 30 takes two statements in a narrower form. The converse by lifted
histories is one the contract allows; the per-request re-registration bound was not first written into the contract
(`bps-xmq1.22`).

**Before and after.** Before is the record at `151aff9`, the milestone's base; after is the record at `056b71b`.

| Assumption | Before | After |
| --- | --- | --- |
| Receipt-time expiry on the lifecycle run | Modelled on the ledgered federation run only (section 25); the lifecycle run's store reads no expiry, and no delivery of its useful run evicts | One layer, `ReceiptLifecycle.Execution`, runs the lifecycle's steps over the expiry-aware receipt step. A delivery can evict; it ends no permit, but under `Registration.preserve` no send under the evicted id is admitted until a birth (`ReceiptLifecycle.no_send_until_birth`). On its quiet subdomain the layer forgets to a `Lifecycle.Execution` (`ReceiptLifecycle.to_lifecycle`), and its federation and ledger part is `ReceiptExpiry.xrun` with every step admitted (`ReceiptLifecycle.to_xrun`). The lifecycle run itself is unchanged |
| A send across a registration lifetime | `Lifecycle.permit_origin`, on a run with no eviction | Restated on the layer, evictions included: every Escape submission is on a live permit from an earlier admitted assembly over the layer's possession by the same honest node, with no birth under the id between and the Escape-role record resident at the send (`ReceiptLifecycle.submitted_origin`, `ReceiptLifecycle.permit_origin`) |
| Equal observations at a receipt under the two PINs | Derived for the expiry-aware receipt (section 28) and for the variant-aware receipt (section 29), each on its own domain | Derived for both on one domain, section 30's receipt step, eviction, refund and a birth's drop of kept records included (`LifecycleSilence.xvfed_silence`, `LifecycleSilence.xvfed_coupled`). Not over the layer's other steps |
| `SPN-38`'s accounting on a run with evictions | Stated on `LadderRelease`'s run and the lifecycle run, neither of which has an evicting delivery; the count's equal-input premise taken | On every run of the layer (`ReceiptQuota.pass_quota_layer`, `ReceiptQuota.starved_silent_layer`, `ReceiptQuota.no_relist_layer`, `ReceiptQuota.base_once_layer`, `ReceiptQuota.fire_no_base_slot`, `ReceiptQuota.birth_fresh`); the equal-input premise derived on a checked run (`ReceiptQuota.inputs_inv`) |
| A quorum in the receiver's possession on a run with evictions | Derived on `Possession.play`, whose store reads no expiry | Derived on `ReceiptPossession.play`, in the layer's possession (`ReceiptPossession.possession_window`); that each served delivery did not evict and that no step births under the id are derived from retention and one record per id; the base by either pass included, the ladder pass's form without an exhibit |

**Residuals.** Each stays visible until a later change set settles it; the first milestone's list is kept, updated:
- **SILENCE at the byte and timing level, and on the rest of the run.** Every SILENCE result compares shapes and
  decisions, not serialized bytes, timing or a wire reply (`F22`); no bound is in seconds (`F13`). SILENCE now covers
  section 30's receipt step (section 31), and not the layer's rung, assembly, send and chain steps, its passes or the
  possession its deliveries lead to; the pre-release and assembly public inputs (`PreRelease.failingAt_pub`,
  `Assembly.guard_pub`) and the claw-back log's expiry and retry stay open (`bps-8bbx.2`). Since this review the
  rung-release steps, the fire and ladder passes with their pre-release check, are carried (section 37), and so are
  the kernel's package step and send, with the inputs `Assembly.guard_pub` takes at the package step (section 41); the
  rest of this item stands.
- **User-signature hash sources and Refresh ingress.** Unchanged: the hash is compared on Escape-role candidates only,
  and Refresh ingress is outside (sections 19, 20 and 29).
- **The execution and checked ingress.** Neither `Lifecycle.Execution` nor `ReceiptLifecycle.Execution` carries
  checked ingress. Section 32's derived equal-input premise takes `LadderShape.CheckedTrace` of the layer's federation
  steps and has no example on the layer (`bps-xmq1.25`); the SILENCE results of sections 28, 29 and 31 take no
  checked-ingress predicate.
- **Shared peer quotas and retry scheduling.** The quota is per candidate and per pass and restarts at a birth:
  `NCH-15`'s shared per-peer quota across candidates, messages and lifetimes
  (`Exhibits.ReceiptQuota.no_shared_limit`, `Exhibits.ReleaseQuota.shared_peer`) and retransmission schedules
  (`NCH-8`) are not modelled; the count is of effects, not wire rows (`bps-8bbx.12`), and a fire pass then a ladder
  pass are bounded one at a time (`bps-8bbx.14`).
- **The base and the quota.** Under the account on `LadderRelease`'s run, the lifecycle run and the layer (sections 26
  and 32), and in possession by either pass (section 33). Still residual: the earlier layers' runs
  (`Exhibits.ReleaseQuota.base_separate`), the kernel's package test reading the node's own `released` bit
  (`bps-8bbx.11`), `DUR-27`'s prefix at a starved node, one run-wide quota where `NCH-15` makes it per node,
  `NCH-10`'s `max_msg_bytes` at the default quota's boundary (not measured), and an exhibit of the ladder pass's base
  form in possession (`bps-xmq1.21`).
- **The receipt's admission boundary.** Wallet equality, signer equals sender, the sighash type and signature
  verification are inside `Federation.admits`'s boundary; the answer's bytes, response timing and the store lock are
  not modelled (section 30).
- **Lifetimes on the layer.** The re-registration bound is per request (`ReceiptLifecycle.reregister_refused`);
  nothing makes effective time at a node not fall, and a claw-back's birth after an eviction is unbounded. The
  no-send, quota-lifetime, possession and SILENCE results take `Registration.preserve`. The converse to
  `ReceiptLifecycle.to_lifecycle` is shown on named histories only, and no projection to `RungAssembly.Execution` that
  keeps rung steps is claimed (section 30).
- **Possession is conditional.** The passes' admission and release conditions, the service windows (slots, not
  seconds), each delivery's chain view, the labels on the row's envelopes (`bps-xmq1.23`), the receiver's retention,
  distinct contributor keys within the threshold and a rung transaction with at least one input are supplied. No
  assembly, submission or inclusion follows from possession. Signatures split across rungs have no counterexample on
  the layer at a threshold above 2 (`bps-xmq1.24`; `Exhibits.Ladder.split_across_rungs` stays). No theorem relates
  section 27's and section 33's headlines.
- **Backend, cryptography and serialization; vault-script outputs; outside the formal layer.** Unchanged from the
  first milestone's list.
- **Record follow-ups.** Held: `bps-8bbx.9` and `bps-8bbx.10`. Open for the contract: `bps-xmq1.16` (the
  send-after-eviction example's sample) and `bps-xmq1.22` (the re-registration bound).

**Summary.** On commit `056b71b`, the named common execution `ReceiptLifecycle.Execution` includes the expiry-aware
receipt, with eviction, its `UNKNOWN_CANDIDATE` answer and refund, a birth's drop of kept records, and the lifecycle's
assembly, permit and send steps. Its safety results, `SPN-38`'s per-pass and per-lifetime accounting and a conditional
quorum in the receiver's possession follow on every run of it under the listed premises, and observations at its
receipt step are equal under the two PINs inside the existing horizon. The useful examples, counterexamples and
negative controls were run by the gates and the branch CI at each commit. The availability and external-observability
questions above remain unresolved or explicitly accepted. No production implementation or deployment is certified by
this result.

## 1. Release provenance

**Owner:** `DUR-8`. **Theorem:** `Kernel.hot_release_provenance`.

**Why it applies.** Given one node's `Kernel.Execution` and a hot queue effect at input 0 in the next
step, it gives an unarmed node and `Kernel.NormalRelease` evidence in that history for this signer,
message and commitment. The evidence is derived by induction (`Kernel.openProvenance_execution`).

**Domain.** The initial boundary of `Kernel.Execution`, which leaves overlay, tombstones, clocks and
threshold unconstrained; every `Kernel.Event`.

**Excluded.** Other signers' rows, other candidate classes, inputs other than 0, and rows written by
`adversaryExposes` or `receivePartial`.

| Premise | Class | Status |
| --- | --- | --- |
| `hr`, the accepted-only refusal rule | Protocol | Discharged at `Kernel.current` |
| `hx`, the history is this node's own execution | Protocol | Discharged for an honest node of a federation by `Federation.project_execution`; given otherwise |
| Candidates an `accept` event carries are unconstrained | Bridge | Over `Ingress.CheckedTrace`, class, transaction, outflow, commitment id and expiry come from the request (`Ingress.accepted_validates`); the fire time stays the request's; given otherwise |
| One input, one candidate per rung | Bridge | Provenance stays at input 0. On a one-input transaction, with every counted signer among the keys, the counts agree with `Authority.quorum` (`Authority.exposed_refines`, `Authority.held_refines`); `Authority.input_zero_insufficient` shows the restriction is needed |
| A receipt's sender is the one the wire proved (`NCH-5`) | Outside | Retained |

**Positive:** `Exhibits.Provenance.normal_release_has_provenance`, on a reachable run.
**Negative:** `Exhibits.Provenance.holder_bypass_releases_without_provenance`, a deliberately broken
extra writer and not a withdrawn rule.

## 2. No exposed quorum

**Owner:** `DUR-8`'s "never a signing quorum". **Theorem:** `Kernel.no_exposed_quorum_without_normal`.

**Why it applies.** `Kernel.HonestExposureProvenance` and `Kernel.NoHonestNormalDecision` together say
that every input-0 row for the target message has a compromised signer, and the theorem then counts
distinct signers against `bound`. The proof is that count. Its safety content lies in those premises.

**Domain.** Any rules, signer histories and candidate, and any `Kernel.World`: `w` need not be
reachable.

**Excluded.** Possession at a combiner, other inputs, finalization, signature validity and the Bitcoin
message (`ADR-0023` decision 12).

| Premise | Class | Status |
| --- | --- | --- |
| `honestExposure`, for honest rows | Protocol | Derived over a composed execution by `Federation.honest_exposure_provenance`, with each signer's projection as its history and the extracted set as the compromised list; given otherwise |
| `honestExposure`, no honest non-hot row shares the message | Bridge | A premise of the derivation too, as `Federation.HotBinding`. For the input-0 message of an admissible hot-class member, over `Ingress.CheckedTrace`, it is `Ingress.hot_binding`, which takes a collision-free transaction identity (Outside); `Ingress.no_exposed_quorum` takes those two premises in its place for a checked spend. Over `RungIngress.CheckedTrace`, whose checked ingress registers the Escape's rungs, it is `RungIngress.hot_binding`, rung rows included, with `RungIngress.no_exposed_quorum`; for a target with a destination output outside the vault and escape descriptors, hot-class or unclassed, it is `Threshold.binding` (section 36); given otherwise |
| `noNormal`, no honest normal decision ever on this message | Environment | Given; for one target, `Federation.cohort_no_exposed_quorum` replaces it, and `bound`, with a Hold-protected cohort of honest signers whose keys are not extracted. Section 36 takes it at the honest nodes alone (`Threshold.NoOpen`) and derives it for every signer outside the extracted set (`Threshold.noNormal_of_noOpen`); for an unclassed target it is derived (`Threshold.unclassed_unopened`), for a hot one it stays given, the law's exception |
| `bound`, fewer than `t` distinct compromised signers | Outside | Retained; `Federation.no_exposed_quorum` states it over the cumulative extracted-key set |
| `w` as the exposure inventory of one federation | Bridge | The partial inventory, forged rows included, holds every honest node's rows (`Federation.node_matched`); `Exhibits.EarlierRelease.linked_preserves_prior_quorum` |

**Positive:** `Exhibits.Provenance.repeated_exposure_has_no_quorum`, on a reachable world. Each of its
honest rows has another message or another input, as the two premises force, so it exercises no honest
target row. `Exhibits.Composition.authorized_provenance` derives the premise on a composed run whose
inventory has honest target rows. **Negative:** `Exhibits.EarlierRelease.later_freeze_preserves_prior_quorum`
weakens `noNormal` to a cutoff, over an inventory not claimed reachable;
`Exhibits.EarlierRelease.linked_preserves_prior_quorum` does the same on a composed run.
`Exhibits.Composition.fabricated_honest_row_refused` drops `honestExposure` alone, on a kernel
execution whose rows the composed execution refuses, and
`Exhibits.Composition.extracted_set_reaches_threshold` drops `bound` alone, on a composed run.
`Exhibits.Ingress.checked_binding` derives the binding on a checked run, and
`Exhibits.Ingress.collision_breaks_binding` drops the collision-free identity alone: the same checked
run puts an honest Escape row on the spend's message.
**Every input.** `Federation.no_exposed_authorization` takes the composed theorem's premises and
concludes that no signatures drawn from the partial inventory give `Authority.normal` for the
candidate's transaction, on every input; the kernel theorem is unchanged.

## 3. Hot admission

**Owner:** `POL-20`, which says "The accounting theorem is `BtcPolicy.Ledger.bridge`, at one cut" and
holds the premises in prose. **Theorem:** `Ledger.bridge`, resting on `Ledgers.counting`. One node's
supply comes from `Ledger.liveSum_le_cap` and `Ledger.countsAt_of_sysRun`.

**Why it applies.** At supplied cuts, a cohort every spend of which is counted at `q` or more cuts,
over ledgers within the cap, has its outflow bounded in the cleared form of the theorem's conclusion.

**Domain.** `Ledger.bridge`: arbitrary cuts, with no execution behind them.
`Ledger.liveSum_le_cap`: any finite composed trace from any `Ledger.Sys` under the cap.
`Admission.fed_bridge`: the honest nodes' ledgers at the end of any schedule of
`FedSilence.lapply` steps from empty ledgers, legal or not, each at its own HotClock sample. A legal
schedule from a state a `Federation.Execution` reaches, with its ledgers forgotten, leaves a
`Federation.Execution` (`FedSilence.lrun_execution`); `Exhibits.Admission.run_execution` is that for the positive run. Conversely, on a schedule at each
step of which gate 24 admits over the ledgers it builds (`Admission.lfaithful`), forgetting the ledgers
leaves `Federation.run` over the same schedule (`Admission.lrun_faithful`), so the federation part of a
run built without ledgers is a ledgered run: section 10's is. Over `RungIngress.CheckedTrace`, and on section 30's
run with its receipt-time eviction and the count read there, section 39.

**Excluded.** `POL-20` says "MUST NOT be presented as a bound on funds completing or lost in an
arbitrary rolling window".

| Premise | Class | Status |
| --- | --- | --- |
| `hnd`, duplicate-free cohort ids | Bridge | Caller's list; given in `Admission.fed_bridge` too |
| `hamt`, one amount per commitment across cuts | Bridge | Derived over a ledgered federation run as `Admission.one_amount`: every row of an honest ledger is the reservation of a checked acceptance at that node (`Admission.row_origin`, `Admission.row_checked`), and `Ingress.one_amount_per_commitment` gives one amount per commitment id. Premises kept: empty ledgers at the start, every acceptance checked (`Ingress.CheckedTrace`), a collision-free commitment id (Outside), and each cohort amount a checked spend's outflow under its id (`hval`) |
| `hinv`, each cut's ledger within the cap | Protocol | Derived over a ledgered federation run as `Admission.led_le_cap`: node `i`'s ledger is `Ledger.sysRun` over its own events (`Admission.lrun_sys`), from an empty ledger |
| `hcohort`, `q` or more counted cuts per spend | Protocol | Derived over a ledgered federation run as `Admission.cohort_count`, for `POL-20`'s cohort read off the run (`Admission.Counted`): `q` distinct honest nodes at each of which the spend is counted (`Admission.counts_at_cut`). That `q` such nodes exist is the cohort's definition and stays the caller's |
| `Ledger.countsAt_of_sysRun`'s `hs`, `hr`, the guard values | Protocol | Discharged at the current values by `Exhibits.HotLedger.countsAt_of_sysRun_with_current`; premises of `Admission.fed_bridge`, discharged at the current values in `Exhibits.Admission.admission_bound_derived` |
| Its `hsplit` | Protocol | Derived: a step of the schedule at node `i` (`Admission.nodeTrace`) |
| Its `ha`, `hfresh`, `hprune`, the run holds an admission of this spend with no charge at its check, and keeps the row through every prune | Protocol | The terms of `Admission.Counted`, which is `POL-20`'s "accepted at a reservation time inside that node's own interval, counting only reservations not refunded while unexposed by the cut"; not derived from anything else |
| Its `hwin`, that admission inside the cut's trailing interval | Environment | Retained, inside `Admission.Counted` |
| Its `hm`, `Ledger.MonotoneHotClock` | Environment | Retained in the form it is used, `hclock`: every HotClock sample a node takes in the schedule is at or before its cut sample |
| The cuts are exactly the honest nodes, with `q` and the length as `t − c` and `n − c` | Environment | Retained |

**Positive:** `Ledger.bridge_nonvacuous`, hand-seeded rows;
`Exhibits.HotLedger.composed_row_counted_by_theorem_with_current`, a composed run of one node;
`Exhibits.Admission.admission_bound_derived`, a legal ledgered run of three honest nodes accepting
one checked spend, counted at all three cuts (`Exhibits.Admission.run_cuts`);
`Exhibits.LedgerSilence.coerced_admission_bound`, the end-to-end run of section 10.
**Negative:** `Ledger.rerun_exceeds_cap` and `Ledger.f61_per_spend_conclusion_false`, both hand-seeded;
`Exhibits.HotLedger.adr0014_refutes_completion_bound`, against the completion reading. Failing
siblings of the derivations: `Exhibits.Admission.collision_splits_amount` (`hamt` without a
collision-free commitment id), `Exhibits.Admission.seeded_ledger_breaks_premises` (`hinv` and
`hamt` from a hand-seeded start ledger), `Exhibits.Admission.refunded_not_counted`,
`Exhibits.Admission.retry_not_fresh` and `Exhibits.Admission.backward_clock_uncounts` (a
reservation refunded, a retry that places none, and a cut sample behind the node's own, each
uncounted).
`Exhibits.HotLedger.f63_twins_end_charging_nothing` keeps charge and authority apart and does not
refute this theorem. `Exhibits.LedgerSilence.too_late_needs_budget`: a history built without the ledger
that gate 24 refuses at the cap it runs under.

## 4. SILENCE

**Owner:** `DUR-1`, with the scope `SEC-10` holds. **Theorem:** `Silence.silence`,
`Silence.silence_initial`, and `Exhibits.TwoRun.silence_with_current`.

**Why it applies.** Two enrolment tables, one shared input trace and one coupled pair of states emit
equal `Silence.Obs` pairs along the walk `Silence.obsPair`, which stops at `Silence.preHorizon` or
`Silence.wfEvent`.

**Domain.** `Silence.silence`: any coupled pair meeting `Silence.NodeInv`. `Silence.silence_initial`:
one system taken twice, unarmed, with no candidates or Carriers and the sweep flag clear. The trace's
samples are unconstrained. The event alphabet includes a claw-back's post-check registration
(`Kernel.Event.clawback`), answered by `Silence.respond` from `ClawbackIngress.verdict`: Lockdown
first, a resident pair's id second, otherwise `Accepted` by the commitment id with the instants
`Silence.clawTarget` records. `Silence.respond_clawback_pub` and
`Silence.respond_clawback_arm_blind` show that answer reads no arm state, `Silence.clawback_pub`
couples the registration, and `Silence.inv_clawback` carries `Silence.NodeInv` through it.

**What changed.** Before `bps-9oab.2`, `Silence.wfEvent` refused every claw-back, because
`Silence.NodeInv.noWindow` forbade a window close on any candidate no selected entry acts on. The
clause now admits an unpaired candidate that is not hot, which is what `Kernel.clawbackBorn` births,
and the old clause implies it. The earlier walks are kept as `Silence.obsPairPre`,
`FedSilence.walkPre` and `FedSilence.awalkPre`; each is a prefix of the expanded walk
(`Silence.obsPairPre_prefix`, `FedSilence.walkPre_prefix`, `FedSilence.awalkPre_prefix`), so the
earlier relation still holds under the same premises (`Silence.silence_pre`,
`FedSilence.fed_silence_pre`, `FedSilence.fed_silence_adaptive_pre`), and on a trace with no claw-back
the two single-node walks are one (`Silence.obsPairPre_eq`). On a schedule with no handler request step the
handler's walks are `FedSilence.walk` and `FedSilence.awalk` (`ClawHandler.hwalk_steps`,
`ClawHandler.hawalk_lift`).

**Excluded.** Every other node. The docstring of `BtcPolicy.Silence` names what `Silence.Obs` omits.

| Premise | Class | Status |
| --- | --- | --- |
| The six rule and marker values | Protocol | Discharged at the current values by `Exhibits.TwoRun.silence_with_current` |
| `Silence.Coupled`, `Silence.NodeInv` | Protocol | Discharged by `Silence.silence_initial` for its one system taken twice, under its own `hi` and `hs`; given otherwise |
| One shared trace, with peer relays held equal | Bridge | Under one fixed exogenous schedule, discharged by `FedSilence.fed_silence` and `FedSilence.fed_silence_fresh`: the inventories, equal at the initial states, stay equal in both runs, and from a `Federation.Fresh` start the relays and partials a node receives come from the composed run. Against an observer that picks each step from its own run's observations, discharged by `FedSilence.fed_silence_adaptive` and `FedSilence.fed_silence_adaptive_fresh`. Each step's messages are compared per destination, by shape (`FedSilence.FObs`); no theorem gives their bytes, and `FedSilence.frame_preimage_length` gives an envelope preimage's length only from its payload's |
| The stop at `Silence.wfEvent` | Bridge | A pair's request shape. Under the entry target as it stands every claw-back is admitted (`Silence.wfEvent_clawback_escapeRole`), so a claw-back ends the walk only at admission or the horizon; under the withdrawn `EntryTarget.idAlone` a claw-back under a selected id stays outside. The earlier stop at every claw-back is `Exhibits.LedgerSilence.clawback_outside_walk`, against `FedSilence.walkPre` |
| The claw-back handler's retained-replay log | Bridge | In `ClawHandler.hwalk`, which adds the handler's request step to `FedSilence.walk` with the same guard. Three transitions: a retained key replays the stored response and changes no state (`ClawHandler.replay_unchanged`); otherwise fresh evaluation is the composed step on `Kernel.Event.clawback` (`ClawHandler.fresh_projection`), whose refusal retains nothing and whose acceptance retains the request's key with the commitment's first `Accepted`. Lockdown precedes the lookup (`ClawHandler.lockdown_precedes_replay`); the key ignores the nonce (`ClawHandler.key_nonce`). The log is structured; for every encoder its lookup and retention are `ClawbackIngress.lookup`'s and `ClawbackIngress.retain`'s on the encoded log (`ClawHandler.lookup_encode`, `ClawHandler.retain_encode`). `ClawHandler.hfed_silence`, `ClawHandler.hfed_silence_fresh`, `ClawHandler.hfed_silence_adaptive` and `ClawHandler.hfed_silence_adaptive_fresh` carry the relation, with equal logs, or any one log for both runs, and the premises of the `FedSilence` forms; no response equality is assumed. Outside: the checks before the lookup, nonce admission, log expiry, cacheable evaluation refusals, the relay of the request and its re-relay on replay, and serialized bytes |
| The expiry-aware receipt's lookup, eviction, answer and refund | Bridge | Derived on the ledgered federation run with `ReceiptExpiry.xapply` (section 28): inside the horizon the keep test reads the public projection and the sample (`ExpirySilence.keepsAt_factor`), so both runs evict alike, answer alike and refund alike (`ExpirySilence.deliver_pub`). `ExpirySilence.xfed_silence` and its siblings carry the relation over `ReceiptExpiry.XObs` with the premises of the `FedSilence` forms. The receipt's sample is the common schedule's. Outside: the answer's bytes and timing, and the lifecycle run |
| The receipt step on one domain: the lookup, eviction, answer and refund with the variant-bound store, the birth drop and the records kept | Bridge | Derived on the labelled ledgered federation run with `ReceiptLifecycle.xvapply` (section 31): the birth drop reads only record counts under an id, public through the projection (`LifecycleSilence.bornAt_pub`), and the records kept are equal at every honest node (`LifecycleSilence.xstore_pub`). `LifecycleSilence.xvfed_silence` and its siblings carry the relation over `LifecycleSilence.XVObs`, the store's decisions shown on a live lookup only, with the premises of the `VariantSilence` forms. Outside: the lifecycle run's other steps, bytes and timing |
| `SEC-10`'s "release-history premise" and "digest premise" | Outside | Retained |
| A coordinator honest until the wrench (`SEC-10`) | Environment | Retained |
| `DUR-1`'s "no record of either PIN from any source" | Environment | Retained |

**Positive:** `Exhibits.TwoRun.silence_on_armTrace`, whose prefix ends at the arm;
`Exhibits.LedgerSilence.coerced_silent`, the end-to-end run of section 10 against an observer;
`Exhibits.ClawSilence.clawback_inside_walk`, the claw-back at 70 on the armed and idle families
through release, a backward sample, a delayed partial, the package check and the send, and
`Exhibits.ClawSilence.collision_both_families`, the paired-id refusal in both families with the pair
kept. `Exhibits.ClawHandler.handler_inside_walk` runs the handler's request step on the same
families: a retry under another nonce answers the stored `Accepted`, a changed-bytes request at the same
commitment misses the lookup and is evaluated afresh, and the claw-back's partial is delivered late,
twice and to one node only, through the package check and the send. `Exhibits.ClawHandler.replay_after_prune`
replays a key the log still holds after the candidate was pruned, without recreating it; log expiry is not
modelled. `Exhibits.ClawSilence.late_clawback_stops` is a claw-back past `T`, where the walk stops at the
horizon. `Exhibits.ExpirySilence.eviction_silent` is an evicting delivery answered `UNKNOWN_CANDIDATE` at an
undecided node while two nodes are armed in one family, and `Exhibits.ExpirySilence.exemption_silent` the delayed
slot answered found under both PINs; `Exhibits.ExpirySilence.eviction_horizon` is a delivery past `T`, where the walk
stops (section 28).
**Negative:** `Exhibits.TwoRun.marker_leaks_with_armBit`,
`Exhibits.TwoRun.traversal_leaks_with_onlyWhenMoved`, `Exhibits.TwoRun.duress_only_insertion_leaks`,
`Exhibits.TwoRun.f60_ratcheted_close_alone_leaks`, `Exhibits.TwoRun.f60_ratcheted_driver_alone_leaks`
and `Exhibits.TwoRun.silence_needs_unarmed`. `Exhibits.TwoRun.horizon_is_where_the_runs_part` shows the
first divergence past the horizon.
On a two-node federation run, `Exhibits.FedSilence.fed_marker_leaks_with_armBit`,
`Exhibits.FedSilence.fed_traversal_leaks_with_onlyWhenMoved`,
`Exhibits.FedSilence.fed_close_on_effective_leaks`, `Exhibits.FedSilence.fed_driver_on_effective_leaks`
and `Exhibits.FedSilence.fed_duress_only_insertion_leaks` are the same leaks, and
`Exhibits.FedSilence.fed_horizon_is_where_the_runs_part` the same boundary.
`Exhibits.FedSilence.hidden_state_reader_leaks` is a scheduler that reads node 1's arm bit and so
distinguishes the families; it is not a `FedSilence.Observer`, the type `FedSilence.fed_silence_adaptive`
takes; on the end-to-end run, `Exhibits.LedgerSilence.arm_reader_leaks` is the same reader, and
`Exhibits.LedgerSilence.coerced_parts_at_fire` the boundary.
Per destination, `Exhibits.FedSilence.fed_duress_route_leaks` is a relay route that reads the duress
bit, `Exhibits.FedSilence.fed_duress_refund_leaks` a freeze that refunds a frozen charge (`POL-21`),
and `Exhibits.FedSilence.fed_horizon_frames` the post-horizon Escape partials addressed in one
family only. `Exhibits.FedSilence.equal_frames_unequal_bytes` is one frame whose envelope preimages differ
by the nonce alone.
`Exhibits.ExpirySilence.armed_only_exemption_leaks` is a receipt that grants `SPN-41`'s exemption to an armed node
only: the answer differs between the families inside the horizon (section 28).
`Exhibits.LifecycleSilence.expired_decisions_leak` is a delivery observation that shows the store's decisions on an
expired lookup at a receiver without a duress Carrier: the observation differs inside the horizon (section 31).

## 5. Escape coverage

The current requirement in `DUR-28` says "One honest node MUST NOT give automatic Escape
partial authority to two distinct co-confirmable transactions in its fixed first-authorization
cohort". Section 34 gives the premises of `EscapeAccounting.one_node_controlled` and the
remaining correspondence for that claim.

This section records the historical restore-all theorem `Coverage.per_node_single_sweep`
and its dependence on `Coverage.denominator_floor`.

**Why it applies.** Its conclusion is `False`: two Escapes whose joint delivery fits within a nonzero
`S` inside each pass's selected inputs cannot both cover at or above the floor.

**Domain.** Any passes and Escapes, with no execution, chain or kernel state behind them.

**Excluded.** Federation-wide uniqueness, a later selection, another node's selection, and
confirmation.

| Premise | Class | Status |
| --- | --- | --- |
| `hpct`, a coverage at or above the `MAN-9` floor | Bridge | Caller's value; still a premise of `Sweep.single_sweep_needs_common_floor` |
| `hS`, `hf₁`, `hf₂`, a nonzero `S` within each pass's selected inputs | Bridge | Still premises there, stated over the passes `Sweep.readsAt` builds: the common floor a global result needs |
| `hconserve`, the pair's joint delivery within `S` | Bridge | Still a premise there |
| `h₁`, `h₂`, the coverage verdict at each measured pass | Protocol | Derived: each is `Sweep.check` at an assembly of a composed run (`Sweep.assembled_of_packageOk`), against the pass that node read |

**Positive:** `Exhibits.f59_floor_holds` with `Exhibits.f59_external_refused_with_current`, hand-seeded:
the floor holds on both passes, and one Escape covers while the other does not. No exhibit instantiates
the theorem itself. **Negative:**
`Exhibits.late_selection_admits_both`, `Exhibits.cross_node_admits_both`,
`Exhibits.f54_admitted_with_restoreOne`, `Exhibits.f59_external_admits_both_with_withdrawn` and
`Exhibits.subtracting_breaks_floor_on_that_pass`. On a composed run: positive
`Exhibits.Sweep.successful_sweep`; negative `Exhibits.Sweep.inadmissible_beside_admissible` and
`Exhibits.Sweep.different_selected_sets`, in which the floor fails at one node and both Escapes are
submitted.

## 6. Package validity

**Owner:** `WTC-24` and `WTC-25`. **Theorem:** `Package.admitted_only_when`.

**Why it applies.** It reads back what an admitted `Package.validate` verdict established, under either
guard value: the resident's inputs resolved, each input shown or among them, the ancestors the walk's,
all authorized and within the limit.

**Domain.** Any snapshot, mempool read, creator map, authorized list and candidate, with no execution
behind them.

**Excluded.** The module docstring of `BtcPolicy.Package` lists what is not modelled. No theorem here
says the package enters a mempool or a block.

| Premise | Class | Status |
| --- | --- | --- |
| `snap`, `mem`, as the node's reads of the chain | Bridge | Derived: one instant of the backend a node observed (`Sweep.snapshot`, which is `VaultUnspent.attempt` there by `Sweep.snapshot_attempt`) |
| `creator` | Bridge | Still a model parameter (`Sweep.Cfg`), keyed by outpoint |
| `authorized`, the set `SPN-33` writes | Protocol | Derived: `Sweep.authorized`, the txid of the base and of every rung of every candidate the node registered, read off its history; at an honest node of an execution each is a member of a ladder one of its accepting steps registered (`AcceptedSet.authorized_origin`, section 22) |
| `Package.validate` is no conjunct of `Kernel.packageAccepted` | Bridge | The kernel is unchanged; in the composed model every assembly of an Escape needs it (`Sweep.assemblyOk`), and on section 17's refined run every assembly of every class, as a replacement of the resident `Assembly.target` derives (`Assembly.guardOk`) |

**Positive:** `Exhibits.PackageAncestry.twin_admitted_with_current`, hand-seeded. **Negative:**
`Package.twin_refused_with_plainRead`, the withdrawn read, beside the universal refusals
`Package.unshown_refused` and `Package.unauthorized_ancestor_refused`. On a composed run:
`Exhibits.Sweep.ancestry_moves_before_assembly` refuses at a later read, and
`Exhibits.Sweep.ancestry_moves_before_send` submits after the instant moved, since the send reads no
backend fact.

## 7. Recovery authority

`BtcPolicy.Recovery`, change set `bps-uaer.18`. Newly formalized behaviour: abstract custody and coin lifetime over
`Timelock`, `RefreshAge.ChainView` and the run of `BtcPolicy.Settlement`. No restartable node, no anti-rollback hardware,
no protocol change. **Owner:** `CHN-4`, `CHN-10`, `OPS-23`, `OPS-26` and `SEC-54`. **State projection:**
`Recovery.to_settlement` forgets custody, death, latches and publication and leaves a `Settlement.Execution`. Representation:
`Sweep.Backend` gains `heights` and `mtps`, read only here.

| Layer | Declaration | Reads | Status |
| --- | --- | --- | --- |
| Script-level eligibility | `Recovery.eligible`, `Recovery.eligible_iff`, `Recovery.matured_iff` | The selector, `CHN-10`'s sealed `nSequence`, and each input unspent and past its own BIP68 lock at the instant | Derived from the instant |
| Custody | `Recovery.capable`, `Recovery.incapable_refused`, `Recovery.custody_step` | 2 distinct recovery keys, the descriptor, the network (`OPS-23`) | Supplied input, moved only by the environment |
| Possible | `Recovery.publish_iff`, `Recovery.publish_reads_no_federation`, `Recovery.immature_refused` | The two above | Derived |
| Included | `Recovery.included_origin`, `Recovery.included_respects_lock` | What an inclusion implies | Derived, one direction |
| Inclusion reached | `Recovery.included_within`, `Recovery.included_eventually`, `Recovery.no_inclusion_without_service` | `Progress.Profile` and a `Recovery.Serves` promise | Conditional, with its counterexample |

**Eligibility theorem.** `Recovery.publish_iff` is the answer to "when": eligible at the truth, capable, not yet
confirmed. `Recovery.publish_reads_no_federation` is `OPS-26`'s "no user key, no node quorum, no coordinator, no PIN": the
verdict reads no federation state. `Recovery.lockAge` is BIP68's measure for the next block, `MTP(tip)` less the MTP of the
confirming block's parent; `SPN-46`'s `RefreshAge.age` reads the confirming block and stays its own rule.

**A coin's history.** `Recovery.age_moves_only_by_chain`: every step but a chain move keeps every coin's age and verdict, a
latch, a death and an arming included. `Exhibits.Recovery.lockdown_does_not_restart` runs it. `Recovery.refresh_spends_parents`
and `Recovery.successor_own_history`: a confirmed refresh spends its inputs and its outputs count from its own block.
`Exhibits.Recovery.refresh_starts_own_count` includes `SPN-46`'s age admitting a refresh of a young coin.
A chain move stays free but for `Recovery.lockRespected`, so `Exhibits.Recovery.reorg_makes_coin_young`,
`Exhibits.Recovery.reorg_undoes_inclusion` and `Exhibits.Recovery.reorg_spends_coin` are reachable.

**Death and history.** `Recovery.dead_takes_no_step`, which also refuses copying a dead node's key (`DUR-18`), `Recovery.dead_sticky`, `Recovery.sent_step`, and
`Recovery.history_persists`, which reuses `Settlement.step_keeps_exposure`; `Exhibits.Recovery.death_keeps_record`,
`Exhibits.Recovery.copy_before_death_stays`.

**The classification.** `Recovery.failures` lists a coin's classes from one composed state and `Recovery.mem_failures`
is the exact reading of each:

| Class | Reading | Alone, on a reachable run |
| --- | --- | --- |
| `Failure.normalBlocked` | `Recovery.normalOpen` false: no user signature on some input, or under `t` signers on some input among those with a record, those with a copied key and those open | `Exhibits.Recovery.only_normal_blocked`, `Exhibits.Recovery.normal_blocked_by_user_key` |
| `Failure.fastUnavailable` | No Escape over the coin stands submitted, and no living honest node holds one assembled or passing `Sweep.check` at its read; a conflicted one does not count (`Recovery.conflicted`) | `Exhibits.Recovery.only_fast_unavailable` |
| `Failure.notMature` | `Recovery.matured` false | `Exhibits.Recovery.only_not_mature` |
| `Failure.missingCustody` | `Recovery.capable` false for the Operator | `Exhibits.Recovery.only_missing_custody` |
| `Failure.awaitingInclusion` | A transaction spending the coin is out and unconfirmed | `Exhibits.Recovery.only_awaiting` |

`Exhibits.Recovery.classes_stand_alone` collects the five: every class has a reachable scenario with it alone, so no two are
one. A coin a confirmed transaction spent stands in none (`Recovery.moved_no_failures`). Classes co-occur:
`Exhibits.Recovery.dead_federation`, `Exhibits.EndToEnd.safe_without_progress`. `Recovery.publish_of_clear` ties the two
Recovery classes to the route.

**Limits of the classes.** A class reads one target and one run: at a hot target's `Failure.normalBlocked`, a non-hot target over the same
coin can still read open (`Exhibits.EndToEnd.other_target_other_scenario`), which is `SEC-54`'s per-coin condition and why these classes do not
by themselves say a coin's only exit is Recovery. `Exhibits.Clawback.armed_signs_alike` runs one such target, a claw-back, signed and submitted at armed nodes (section 11). `Failure.normalBlocked` reads the present state; that it stays blocked is not claimed, and
`Recovery.normal_of_inventory` is the only direction proved. `Recovery.openSigner` is this module's reading of who could still
sign, built from what `Kernel.accept`, `DUR-9` and `DUR-11` say; no theorem says a closed signer signs nothing later.
`Failure.fastUnavailable` reads registered Escapes: whether any bounded request exists is section 9's. No theorem decides
operator diligence or hardware reliability: `Step.lose`, `Step.loseBackup` and `Step.copy` are free environment moves.

**Assumptions retained.** A sealed lock of zero is outside: BIP68 lets such a spend confirm with its unconfirmed parent, and
`Recovery.matured` reads confirmed coins alone, while `CHN-4` says "There is no hard floor". Possession is a list, with no keys or signatures behind it. A party reads the truth, not a node's
view. Fee and relay rules on a Recovery spend are outside. An instant's fields stay independent and MTP need not grow, as in
section 8's module and `BtcPolicy.Settlement`. Only spends a party has published are bound by `Recovery.lockRespected`; another
transaction spending a vault coin is external. `Step.latch` is held beside the node, not written into it, so each node still moves by
`Kernel.step` alone. Refresh cadence as a universal claim is not proved: `Exhibits.Recovery.refresh_starts_own_count` is one
history.

**`SEC-54`.** Rows 14, L1, L3, L7 and L8 now name these results and keep the rest as "No theorem carries". `SEC-54`'s
"A possible spend, including Recovery, guarantees neither broadcast nor confirmation" is `Recovery.no_inclusion_without_service`.

## 8. Progress

`BtcPolicy.Progress`, change set `bps-uaer.16`. Newly formalized behaviour plus counterexamples: no
clock repair is chosen, no safety theorem gains a premise on the schedule, and no bound is a
deployment figure. `Progress.Profile` names three environments: `adversarial`, `eventual` and
`bounded B`. Service alone gives no progress, so each theorem below also names what must be enabled
when service comes, and eventual service does not reach a finite expiry
(`Progress.eventual_misses_any_expiry`). `Progress.pRun` plays one schedule over `Lifetime.St`, the
ingress guard of `NCH-13` and the nonce log of `SPN-10` to `SPN-14`, and every section `Lifetime`
names stays `Lifetime.step` (`Progress.op_is_lifetime`). `Progress.driverStep` is `DUR-7`'s deadline
driver, apart from `Kernel.tick` (`Progress.tick_keeps_latch`, `Progress.driver_retires_nothing`).

| Goal | Reached means | Theorem and profile, with its enabling premise | Counterexample |
| --- | --- | --- | --- |
| Local computation | `Progress.Local`, the latch | `Progress.latch_within`, bounded, the comparison at the driver's own sample; `Progress.latch_within_of_read`, bounded, the ratchet having read `T`; `Progress.latch_eventually`, eventual, the comparison stable | `F13`: `Progress.f13_starved`, `Exhibits.Progress.f13_starved_run`, adversarial; `Progress.f13_postponed`, eventual and bounded by the postponement itself; `Exhibits.Progress.alternating_samples_never_latch`, bounded service, every driver sample below `T`, the wall past `T` between them |
| Message receipt | `Progress.Received`, a nonce the guard took | `Progress.received_within`, bounded, `Progress.envelopeFits` | `F3`: `Progress.f3_blackhole`, delivery at `bounded 0`; `Exhibits.Progress.f3_no_arming_run` |
| Arming | `Progress.Armed`, the arm bit | `Progress.armed_within`, bounded, `Progress.deciding` | `F4`: `Progress.f4_no_arming`, `Exhibits.Progress.f4_no_arming_run`, delivery at `bounded 0`; `Exhibits.Progress.f3_outlasts_expiry` |
| Escape submission | `Progress.Submitted`, a broadcast | `Progress.submitted_within`, bounded, `Progress.sendable` | `Exhibits.Progress.send_after_window_closes` |
| Chain inclusion | `Progress.Settled`, a settle pass whose view showed the transaction | `Progress.settled_within`, bounded, `Progress.settleable` | `Exhibits.Progress.submitted_is_not_included` |

Under `adversarial` every goal also has the empty schedule (`Progress.adversarial_starves`).

A Held quorum on the lifecycle run, under the same profiles and with its own conditions, is section 27
(`Possession.possession_within`); it reuses `Progress.Profile` and does not read `Progress.pRun`.

What is unbounded, and what it takes to bound it:

- `F13`. The delay has no bound under the existing model. The kernel's part of the consequence does, over every schedule from a reachable world:
  `Progress.delayed_node_frozen`, a fire pass on the armed node queues no hot partial, reusing
  `Kernel.no_hot_partial_while_armed`. A positive claim takes
  driver service within a bound, and either the comparison true at the driver's samples or the ratchet
  having read `T`. `DUR-15` says "this set claims none".
- `F3`. The outage grows with the excursion and survives perfect delivery. A positive claim takes the
  high-water within `NCH-12`'s past bound of the stamp (`Progress.envelopeFits`). The guard is modelled
  with no quota.
- `F4`. A Carrier below the latch cannot count a holder for the rest of its life, however its relays
  are scheduled, and `NCH-36` says "retries are bounded by `E` and `D`, never unbounded". New requests are a separate outage:
  `Progress.f4_every_request_refused` holds while the raw sample plus the age bound is at or below the
  latch, and `Progress.f4_log_outage` places the latch arbitrarily far ahead with two excursions. That
  placement needs an expiry signed against the first excursion, which only a hostile coordinator, or
  one sharing the excursion, signs. A positive claim takes the high-water below the expiry
  (`Progress.window_open_below_latch`).

Not modelled: the guard's quota, the outer-stale path's answers, the alternate-signature work,
`SPN-11`'s absent monotonic sample, the log's length and capacity, `API-19`'s `last_deadline_tick`,
machine timing, service rates and block production. A slot is a critical section, not a second. Only
envelope and driver grants read their `Env` from the log; `Grant.op` keeps `Lifetime`'s free `Env`.
`Grant.envelope` is the composition's own route to `Kernel.receipt`: it is not wired into
`Federation.Step`, so a relay here carries no provenance and the federation's theorems do not read
this run. Fast-exit feasibility is section 9; Recovery is section 7.

## 9. Fast-exit feasibility

`BtcPolicy.Feasibility`, change set `bps-uaer.17`. Research and counterexamples over existing rules: no
protocol change, no selection rule, and `F1`, `F2` and `F48` stay open. Base `001de60`. Requirements
read: `DUR-22`, `DUR-23`, `DUR-24`, `WTC-24`, `API-4`, `API-6`, `NCH-10`, `OPR-33`, `OPR-34`, `OPR-35`,
`OPR-39`, `OPR-46`, `CHN-22`, `CHN-34`. Reused: `Sweep.snapshot`, `Sweep.covered`, `Coverage.denominator`,
`Package.validate`, `Witness.maxVsize`.

**The question has three layers, and neither inclusion reverses.**

| Layer | Holds when | Reads |
| --- | --- | --- |
| `Feasibility.Vault.nodeOk` | A node takes the request and passes it at the read | `API-4`, `API-6`, `WTC-24`, `DUR-23`, `DUR-24` |
| `Feasibility.Vault.bounded` | Also inside what any composer and signer are held to | `OPR-35`, `CHN-22` |
| `Feasibility.composeEvery` | The all-input candidate of the confirmed path builds it | `OPR-33`, `OPR-34`, `CHN-21` |
| `ComposerView.change` | The Spend composer has the accepted evidence for one resident parent's leaf over every root that read null, and the mature coins read live that selection may use | `OPR-32`, `OPR-39` |
| `ComposerView.evaluateBracket`, `ComposerView.compose` | A positive change leaf at a different tip triggers a fresh bracket within the shared limit. Only the newly accepted bracket supplies inventory. | `OPR-39`, `OPR-82` |
| `ComposerView.mayReadSpender`, `ComposerView.composeClawLeaf` | The targeted read belongs to the Spend and named unconfirmed paths. The latter accepts only its exact named leaf, or that same named coin from a fresh valid confirmed bracket. | `OPR-32`, `OPR-68`, `OPR-82` |
| `ComposerView.replacementBracket`, `ComposerView.compose` | A positive replacement target read at a different tip uses the same retry limit. Same-tip positive and malformed reads stop. The scan must contain every target before opening. The independent evidence and maturity verdict intervenes between opening and closing reads. A terminal evidence failure stops before consulting any closing reply. | `OPR-69`, `OPR-82` |

`Exhibits.ComposerView.clawback_requires_the_exact_named_leaf` and
`clawback_retry_keeps_the_exact_target` exercise the singleton and same-target rules, a
second mature coin and a second root now accepted beside the named leaf, terminal null and
shared bracket exhaustion. The projection treats the
checked confirmed selection, full parent validation and atomic leaf read as supplied
evidence. It does not model fees, authorization records or node assembly.

`Exhibits.ComposerView.tenth_read_is_targeted` checks the closed method inventory and
`old_inventory_has_nine_reads` records the historical shape.
`one_root_one_change` takes the complete scan, grounded mature root, matched exact parent
and Normal-path proof, and accepts the positive zero-confirmation leaf at that scan's tip.
`old_view_refuses_this_change` verifies the historical refusal on that same observation.
`wrong_tip_cannot_witness_change` refuses a different leaf tip even when the two endpoint
tips match. Under the guard `ComposerView.currentParentShape`, `extra_mature_coin_is_optional`
returns a mature 546-sat coin read live as an optional coin and `several_roots_one_parent`
accepts one parent over two null roots, inputs in either order;
`old_shape_refuses_extra_coin_and_second_root` gives both traces under the earlier one-root
shape. `parent_must_spend_exactly_the_null_roots` refuses a parent missing a null root, a
parent input whose coin read live, a lookup on a root other than the first null one, and a
scan with no null root. `immature_value_is_kept_for_coverage` carries a verified immature coinbase's amount, and
`unsupported_change_evidence_refuses` covers missing or invalid evidence, additional
inputs or outputs, and a reply over the cap. The projection returns the optional coins and
does not model `OPR-83`'s selection, ranking, floor or refusals, or `OPR-84`'s budgets.
`Coinbase.extraCovers` is `OPR-38`'s widened check for a Spend that leaves no mature coin out;
the values `OPR-83` adds for mature coins left out are not modelled. `moved_leaf_retries_only_within_shared_bracket_limit`
shows a parent becoming confirmed and exhaustion after three mixed triggers.
`terminal_leaf_does_not_try_another_bracket` checks nulls and terminal evidence, and
`passing_leaf_still_checks_closing_tip` preserves the existing closing-tip trigger.
`old_retry_treats_moved_leaf_as_terminal` and `retrying_null_can_reach_another_bracket`
give the same traces under the historical and over-permissive retry rules. The retry
projection takes a complete checked confirmed inventory, earlier chain-read verdicts and
reply decoding as premises. It models no extra calls, deadlines or later parent recovery.
The single-bracket evidence model takes the scanner's completeness,
the actual transaction decoding and witness verification, and the positive coin read's
chain and mempool atomicity as premises. It gives no production parser, signature,
timing, node admission or confirmation guarantee.

`Feasibility.compose_bounded` is the inclusion from the third to the second, with no unconfirmed
vault-authorized value at the read and each coin's creator outside the mempool.

**Named assumptions.** `Feasibility.Parent.inDomain` is the assumed consensus transaction-size domain, weight at most
4 000 000. `Feasibility.Limits` carries the wire sizes, which this set fixes nowhere per input: 400 bytes per input
per PSBT and the shell are the exhibits' assumptions, not deployment figures. `Feasibility.Vault.retained` reads
`OPR-35`'s "candidate multiplicity" as the number of inventory coins a parent creates. A reading that also
multiplies by rungs only raises the projection, so a refutation stands under it, and the positive
states have parents small enough not to depend on it. `Feasibility.Vault.parentOf` says whether a full
transaction can be obtained, by txid, so coins of one creator share one parent. `Feasibility.feasible_iff_best` additionally takes `Feasibility.CountOnly`,
that the bounds reduce to a count and a per-coin test; `Feasibility.countOnly_of_slack` discharges it where
no additive bound binds first.

**What is proved.** The denominator stays whole: `Feasibility.Vault.denominator_request` measures a request drawn
from a canonical read with agreeing values against all of it. With other Escapes selected,
`Feasibility.base_le_denominator` gives at least the read less `DUR-22`'s excluded outputs, given distinct outpoints
and agreement on the coins they share. Under `CountOnly`, `Feasibility.feasible_iff_best`: a bounded request exists exactly when, for some
count within `N`, the most valuable usable coins of that count less the floor's fee reach the required
share of the whole read. Without it, `Feasibility.Vault.no_request_of_value_bound` is the general refutation, with
`Feasibility.Vault.fragmented_infeasible` and `Feasibility.Vault.unreachable_infeasible` as its two forms. Inside the domain eight
inputs always fit the retention bound (`Feasibility.Vault.eight_inputs_always_retained`). `Feasibility.deep_coin_excluded`:
`WTC-24`'s walk only grows with the inputs, so no selection goes around a coin over the limit. On the
composed sweep, `Feasibility.covered_false_of_value_bound` and `Feasibility.assembly_refused` take the verdict to
a refused assembly, and `Feasibility.no_submission_of_uncovered` to no submission.

| Shape | Feasible | Composer refuses, a request exists | No bounded request |
| --- | --- | --- | --- |
| `F1`, fragments | `Exhibits.Feasibility.fragments_feasible_below`, 620 of 1 213 coins | `Exhibits.Feasibility.dust_stops_composer_only`, 621 dust coins and one input that covers | `Exhibits.Feasibility.fragments_infeasible`, 1 216 equal coins |
| `F1`, large parent | `Exhibits.Feasibility.one_large_parent_composes` | `Exhibits.Feasibility.toxic_node_would_take`, at the node's layer only | `Exhibits.Feasibility.toxic_infeasible`, sixteen equal outputs of one parent |
| `F2` | `Exhibits.Feasibility.shallow_chain_feasible`, 24 ancestors | `Exhibits.Feasibility.prior_spend_composer_refuses`, with `Exhibits.Feasibility.confirmed_only_undercovers` | `Exhibits.Feasibility.deep_chain_infeasible`, a tail of 25 residents, refused at the node |
| `F48` | `Exhibits.Feasibility.f48_moves_the_verdict`, under `ignore` and `verify` | | `Exhibits.Feasibility.f48_moves_the_verdict`, under `refuse`; `Exhibits.Feasibility.missing_parent_infeasible`, no full previous transaction |

Each state in the last column satisfies `Feasibility.Vault.admissible` (`Exhibits.Feasibility.states_admissible`), and each
refutation there quantifies over every request. On a composed run, `Exhibits.Feasibility.feasible_constructed` and
`Exhibits.Feasibility.swept_request_validates` read the swept Escape as a valid request. `Exhibits.Feasibility.armed_no_fast_exit`
runs the other side: both nodes armed and frozen, one registered Escape uncovered, its assembly refused and
nothing submitted. A request over all three coins would pass at that read, so that run is one Escape's failure and
not a state with no request.

**What this shows about the findings.** Dust alone costs an outsider little and stops the all-input
composer, the Spend's only candidate before `OPR-83`; `OPR-83`'s other candidates are not modelled here. It does
not remove every request. Under a count bound there is none exactly when, at every count within `N`, the most
valuable usable coins less the floor's fee fall short of the share (`Feasibility.feasible_iff_best`): value outside
those coins, or a fee that outweighs them. With parents stripped, one consensus-valid parent paying the vault up to
eight times passes the retention bound whatever its size; `F1`'s large parent needs multiplicity, or a wire
that carries it. `Exhibits.Feasibility.vsize_capacity` gives the count at each end of the shapes: 620 inputs at
2-of-3 and 268 at 8-of-15, for one output. `Exhibits.Feasibility.ladder_lowers_capacity` shows the body cap binding
first with a full ladder at the assumed wire sizes. Under `refuse`, no request `OPR-46` strips passes
(`Feasibility.refuse_refuses_composed`), so that reading and the stripped wire cannot both stand.

**Bounded-selection ideas, compared and not chosen.** `Exhibits.Feasibility.selection_ideas_compared`: spending
every coin fails where a prefix works, a prefix fails where largest-first works, and largest-first fails
where a third selection works. Every selection fails on a state with no bounded request, being a request.
`OPR-83` has since specified a bounded selection; this comparison does not model it, and
`F1`'s remaining candidates are the finding's to settle. Narrowing the denominator is no candidate:
`Exhibits.Feasibility.omitting_admits_two` lets two input-disjoint Escapes both cover, the case `MAN-9`'s floor
exists to refuse.

**Not modelled.** The primary spend and the pair's policy checks. `CHN-16`'s ladder beyond the PSBT count.
`DUR-26`'s rung selection and `DUR-21`'s check before release, which section 13 adds on a refined run. `WTC-26`'s verdict and relay policy, so `OPR-35`'s
vsize bound is read as the composer's and never as the backend's. Coinbase maturity: `Sweep.Backend` carries
none, so a coin `WTC-28` leaves out of the inventory while the read shows it is not a state here; section 15 adds it
beside the backend, and its composer reduces to this one when nothing is left out. Exact PSBT
framing and base64 expansion. Each state is a backend instant with hand-chosen values; `Sweep.Step.chain` can
move to any of them, `Feasibility.Vault.admissible` does not ask how one was reached, and only
`Exhibits.Feasibility.armed_no_fast_exit` is run through the federation. How
much a depositor must spend to build a state is not a theorem.

## 10. One composed history

`BtcPolicy.Exhibits.EndToEnd`, change set `bps-uaer.18`: one request and one composed model, `Recovery.Execution` over
`Kernel.current`, three honest nodes, threshold 2. Each candidate is computed by `Ingress.check`.

| Stage | Declaration, on the run `coerced` |
| --- | --- |
| Checked ingress | `Exhibits.EndToEnd.coerced_checked`, `Ingress.CheckedTrace` over the run; `Exhibits.EndToEnd.coerced_history` for the verdict; `Exhibits.LedgerSilence.coerced_ledgered` for gate 24 at each acceptance, read from the ledger the run has built |
| Local decision | `Exhibits.EndToEnd.coerced_history`: nodes 1 and 2 armed, the hot spend frozen, the Escape released |
| Distributed authority | The same theorem: `t` distinct signers on every input of the Escape at node 1, delivered over the inventory |
| Permitted submission | The same theorem: coverage, ancestry and possession at node 1's read, the assembly admitted, and the send submitting the Escape's transaction |
| Inclusion | The same theorem: the chain alone shows it confirmed |

`Exhibits.EndToEnd.ordinary_history` is the same request with no duress, to the hot spend's submission.

**What duress can still prevent.** `Exhibits.EndToEnd.duress_withholds`: `Federation.cohort_no_exposed_quorum` on this
run, every premise decided on it: no exposed quorum for the hot spend when a Hold-protected, unextracted cohort leaves fewer than
`t` keys. That is the whole of the positive claim, for one target. **What it cannot:** a node outside the cohort still signs
(`Exhibits.EndToEnd.third_signs_alone`, one signer of the two needed); partials released before it stay out
(`Exhibits.EndToEnd.duress_too_late`, a quorum with both nodes armed); copied keys sign regardless
(`Exhibits.EndToEnd.copied_keys_defeat`); a claw-back is signed at armed nodes by `DUR-36`'s rule, which the model reads (`Exhibits.EndToEnd.other_target_other_scenario`) and runs beside `coerced` (`Exhibits.Clawback.armed_signs_alike`, section 11); a coin past its lock is open to anyone holding two recovery keys, duress or not
(`Exhibits.Recovery.two_keys_gate_on_maturity`). **Escape authority:** section 12 supplies abstract escape-wallet custody beside the same run. The composed steps remain identical under arbitrary custody; Operator-only authority, coercer authority and nobody retaining authority give different destination readings. Actual usable keys and custody completeness remain inputs.

**Safety holds and progress does not.** `Exhibits.EndToEnd.safe_without_progress`: the same request at an instant its Escape
does not cover: both nodes armed, the hot spend frozen with no quorum, nothing submitted, and the coin in three classes.
`Exhibits.EndToEnd.at_the_lock`: at the coin's lock, of this target, this Escape and Recovery, Recovery is the one that stands. `Exhibits.EndToEnd.sent_not_included`: the Escape out and the
chain never moving.

**The Hot ledger and SILENCE on it.** `BtcPolicy.Exhibits.LedgerSilence`, change set `bps-hmxr.2`, base `508083b`. Proof
and representation change: existing modules composed onto this run, no protocol change. Requirements read: `POL-16`, `POL-18`,
`POL-20`, `DUR-1`, `SEC-10`, `DUR-36`. Reused: `FedSilence.lapply`, `Ingress.check` with its `fits` input,
`Admission.fed_bridge`, `FedSilence.fed_silence_adaptive_fresh`. New: `Federation.run`, `Federation.runTrace`,
`Recovery.fedSteps`, `Recovery.fed_record`, `Admission.lfaithful`, `Admission.lrun_faithful`, `Admission.checked_on_ledger`.

| Claim | Declaration | Premises and domain |
| --- | --- | --- |
| The run carries its ledgers | `Exhibits.LedgerSilence.ledgered_is_run`, `Exhibits.LedgerSilence.lstate_fed`, `Exhibits.LedgerSilence.coerced_ledgered` | Any schedule from this run's start at which `Admission.lfaithful` holds: forgetting the ledgers of the ledgered replay of its federation steps leaves the run's federation state and trace, so the composed state with its ledgers (`Exhibits.LedgerSilence.LSt`) has the replay as its federation part. The backend, chain, custody and latch parts are the run's own, which no ledger reads. Decided on `coerced` at cap 100: nodes 1 and 2 each end with one row of 55, unexposed |
| Gate 24 read from the run's ledger | `Admission.checked_on_ledger`, in `Exhibits.LedgerSilence.coerced_ledgered` | Each acceptance is `Ingress.check`'s with `fits` set to `Ledger.admits` over that node's ledger as `Ledger.checked` leaves it at that step. Premises: `Ingress.CheckedTrace`, `Admission.lfaithful` |
| `POL-20`'s bound on it | `Exhibits.LedgerSilence.coerced_admission_bound` | `Admission.fed_bridge` at the three honest cuts, `q = 2`, every premise decided on the run. What section 3 leaves to the caller is this fixture's: all three nodes honest, so `q` and the length are `t − c` and `n − c` at `c = 0`; the commitment id is `Ingress.code`, collision-free (`Ingress.code_injective`) |
| SILENCE from its start | `Exhibits.LedgerSilence.silent_from_start` | `FedSilence.fed_silence_adaptive_fresh` at the current values, from this run's start with empty ledgers, every observer, the three manifest nodes as peers |
| SILENCE on `coerced` | `Exhibits.LedgerSilence.coerced_silent` | The observer that replays `coerced`'s federation steps, with PIN 1 duress in one family and ordinary in the other. Equal at the six steps the walk covers, both requests, relays and holder decisions; nodes 1 and 2 armed at `T = 95` in one family and neither in the other |

**Where SILENCE stops on this run.** The walk ends at node 1's first fire pass, past the duress family's `T`; there the families
part (`Exhibits.LedgerSilence.coerced_parts_at_fire`). The Escape's partials, node 1's read, the assembly, the send and the chain
all lie past it, and the backend and chain steps are not federation steps and are never walked. The claw-back was outside the
walk as it stood before `bps-9oab.2` (`Exhibits.LedgerSilence.clawback_outside_walk`, now stated against `FedSilence.walkPre`):
the walk stopped at its ingress at 70, inside the horizon, because `Silence.NodeInv.noWindow` then forbade the window close
`Kernel.clawbackBorn` writes. With that clause restated (section 4), the claw-back is inside the walk
(`Exhibits.ClawSilence.clawback_inside_walk`). An observer that reads node 1's arm bit distinguishes the families on this run's prefix
(`Exhibits.LedgerSilence.arm_reader_leaks`) and is not a `FedSilence.Observer`. SILENCE's Outside and Environment premises of
section 4 stay as they are.

**What the ledger changes.** `Exhibits.LedgerSilence.too_late_needs_budget`: `tooLate` takes a second request over the same
transaction under a new commitment while the first reservation of 55 stands. Each commitment is booked in full (`POL-16`), so at
cap 100 gate 24 refuses it and the schedule is not `Admission.lfaithful`. The ledgered run stages that request, and
`Exhibits.EndToEnd.duress_too_late`'s outcome still holds there: both nodes armed, the hot spend's quorum in the inventory. At cap
110 the history is the ledgered run as written. The other histories of this section are faithful at cap 100
(`Exhibits.LedgerSilence.others_faithful`).

**What the history leaves beside it.** Time in this run is a set of sampled environments, and no service profile is applied to it.
These histories release before any read, so `DUR-21`'s check is outside them as written
(`Exhibits.CommonRun.old_history_not_refined`); section 14 runs them again with it. The ladder is outside, as in section 9. No bytes or timing beyond what `FedSilence.FObs` carries.

## 11. A claw-back run

`Kernel.Event.clawback`, `Ingress.checkClawback` and `BtcPolicy.Exhibits.Clawback`, change set `bps-hmxr.1`. Newly formalized
behaviour of existing rules: no protocol change. Base `c0791e0`. Requirements read: `SPN-50`, `SPN-51`, `DUR-7`, `DUR-11`, `DUR-36`,
`CHN-35`, `SPN-33`, `WTC-24`. Reused: `Kernel.born`, `Kernel.due`, `Kernel.releaseAuthorized`, `Classification.validateRequestShape`,
`Evaluate.evaluate`, and the model of section 10.

**The transition.** `Kernel.clawback` reads the Lockdown latch, the resident ids, the node's id and `combine_slack_secs`, and adds
`Kernel.clawbackBorn`'s one candidate: not hot, no pair, born open, its window opening at the accepting sample (`Clocks.Wall.openAt`) and
closing at the earlier of its expiry and that sample plus `combine_slack_secs`. It writes no Carrier and no overlay field
(`Kernel.clawback_records_nothing`) and reads none (`Kernel.clawback_reads_no_arm`). Every existing theorem proves with the event
in the alphabet. Statements that changed: `Kernel.OpenProvenance`, an induction invariant, reads hot residents only, because a
claw-back is open with no holder decision, and `Kernel.hot_release_provenance` is unchanged; `Federation.cand_origin` gains the
claw-back as an origin; `Ingress.CheckedTrace` also asks every claw-back to be `Ingress.checkClawback`'s candidate, which is
escape-class (`Ingress.checkClawback_classed`), so `Ingress.hot_binding` keeps its statement; `Progress.step_latW_request` and
`Progress.step_latW_other` count the claw-back among the requests a latch refuses, and so does `Recovery.baseOk`;
`EndToEnd.withholds_on` takes the claw-back requests it checks.

| Claim | Declaration | Premises and domain |
| --- | --- | --- |
| An armed node releases a claw-back as an idle one does | `Kernel.clawback_release_arm_blind` | `r.entryTarget = .escapeRole`; one candidate with no pair; equal time ratchet, `hold_secs` and `combine_slack_secs`, the overlay arbitrary |
| The same, run | `Exhibits.Clawback.armed_signs_alike` | Nodes 1 and 2 armed on `coerced`'s prefix, the claw-back taken at 70, before their `T` at 95, and the same steps on idle nodes: equal claw-back rows, both submitted |
| A locked-down node refuses it | `Kernel.clawback_refused_locked` | Any node with the latch set: the node is unchanged |
| A latched node takes none, run | `Exhibits.Clawback.latched_refuses_clawback` | Section 10's latch beside the node: the composed run admits no claw-back step there (`Recovery.baseOk`); node 3 alone signs, one of two |
| Duress still withholds the hot spend | `Exhibits.Clawback.withholds_beside_clawback` | `EndToEnd.withholds_on`, its premises decided on the run with the claw-back |
| A resident or confirmed claw-back stops the Escape at ancestry, not coverage | `Exhibits.Clawback.resident_clawback_defeats_escape` | The claw-back taken and submitted at 70, before `T` at 95; node 1's read at the Escape's assembly past `T`; the read without it, never resident or evicted before node 1's step at 90, admits the Escape; a chain move carries no clock, so "before `T`" is its place in the schedule |

**Not modelled.** `WTC-25`'s replacement test at the claw-back's ingress, and the two expiry predicates and gates before
verification, which are the request's. The claw-back's relay to peers: each node takes it by its own step. `DUR-21`'s check before
release, so the Escape's partials are released whatever the chain shows and the defeat is read at assembly, where `Sweep`'s guard
sits. Section 13 pairs the same residency at the release itself (`Exhibits.PreRelease.clawback_residency_pair`). That guard reads Escapes only, so on `Sweep`'s run the claw-back's own assembly, like a hot spend's, reads no backend: `WTC-24` is
not checked on it, and an assembly over a coin the instant does not hold is not refused. Section 17's refined run checks it in its own
class (`Exhibits.Assembly.clawback_assembled`). A refresh's ingress stays outside the kernel.

**SILENCE across the ingress** (`bps-9oab.2`, first part, base `aa96393`). Requirements read: `DUR-1`, `DUR-36`, `SPN-34`,
`SPN-50`, `SPN-51`, `SEC-10`; ADR decisions unchanged. Reused: `Silence.silence`, `FedSilence.fed_silence_adaptive_fresh`,
`Silence.clawback_pub`, `ClawbackIngress.register`, `Kernel.clawback_reads_no_arm`. The post-check registration is in the walk's
alphabet and answers `ClawbackIngress.verdict` (`Silence.respond`); the refusal is that verdict's, Lockdown first
(`ClawbackIngress.register_verdict`).

| Claim | Declaration | Premises and domain |
| --- | --- | --- |
| The response reads no arm state | `Silence.respond_clawback_pub`, `Silence.respond_clawback_arm_blind` | Two nodes with one projection, or one node with its arm bit, `T` and sweep flag changed |
| The registration keeps the invariant | `Silence.inv_clawback` | `Silence.NodeInv` before; `Silence.wfEvent` admits the claw-back |
| No claw-back is outside the shape boundary as the rule stands | `Silence.wfEvent_clawback_escapeRole` | `r.entryTarget = .escapeRole` |
| The earlier walks keep their relation | `Silence.silence_pre`, `FedSilence.fed_silence_pre`, `FedSilence.fed_silence_adaptive_pre` | The premises of `Silence.silence`, `FedSilence.fed_silence` and `FedSilence.fed_silence_adaptive` |
| Run, inside the horizon | `Exhibits.ClawSilence.clawback_inside_walk` | From `Exhibits.LedgerSilence.L0`, the six arming steps then the claw-back at nodes 1 and 2 at 70, before `T` at 95: all 14 steps walked with equal observations; `Accepted` at 70 with `remaining_secs = 0` in both families; a fire pass at the backward sample 60 releases nothing, the window `[70, 110]` opens at 70; a partial delivered later at 80; the package check and the send at 80 |
| Collision refusal in both families | `Exhibits.ClawSilence.collision_both_families` | The claw-back under the resident pair's Escape id at node 1, after the arming steps: `PSBT_INCONSISTENT` / `candidate_identity` in both families, node 1 unchanged |
| A claw-back past `T` | `Exhibits.ClawSilence.late_clawback_stops` | At 120 the duress family's node 1 is past its horizon: the walk stops at the horizon, not at the shape boundary |
| The handler's three transitions | `ClawHandler.replay_unchanged`, `ClawHandler.fresh_projection`, `ClawHandler.lockdown_precedes_replay`, `ClawHandler.nonce_independent` | A request after the checks before the lookup; a hit on a node not locked down; any encoder |
| A replay carries no tag | `ClawHandler.replay_indistinct` | A hit on a node where the claw-back is resident: the observation is fresh evaluation's with the stored response in place of the fresh one |
| The handler inside the walk | `ClawHandler.hfed_silence_adaptive_fresh` | `FedSilence.fed_silence_adaptive_fresh`'s premises and any one log for both runs |
| Retry, changed bytes and delivery, run | `Exhibits.ClawHandler.handler_inside_walk`, `Exhibits.ClawHandler.retry_changes_nothing` | After the six arming steps, all 18 steps walked against an observer: the claw-back at nodes 1 and 2 at 70, a retry under another nonce and one after release at 80 answered the stored `Accepted` with the state unchanged, a changed-bytes request at 70 evaluated afresh with node 1 unchanged and both keys retained beside the first `Accepted`, node 2's partial delivered to node 1 at 80 twice and never to node 3, the package check and the send |
| Replay after pruning, run | `Exhibits.ClawHandler.replay_after_prune` | A checked claw-back with expiry 90, accepted at 70 and pruned at 92, inside the horizon: a retry at the backward sample 80, with its key still in the log, whose expiry is not modelled, answers the stored `Accepted` at 70 and the candidate stays absent; a changed-bytes request then registers it again, answered at 80 |

Retained exclusions: nonce admission, the expiry predicates and decoding, which precede the lookup, and verification and
signing material, which follow it and precede this registration (`SPN-50`'s order: "the two expiry predicates, decode,
idempotent replay, pruning, verification"); the log's expiry at commitment expiry and cacheable evaluation refusals; the relay of the
claw-back request and its re-relay on replay; and serialized response bytes, since `Silence.Resp` carries the commitment id and
instants and the encoder is a free parameter. One negative control plants a claw-back answer that reads the arm bit and
asserts `Exhibits.ClawSilence.clawback_inside_walk`, the three `Exhibits.ClawHandler` runs and
`Exhibits.ClawHandler.retry_replays_first` fail; another plants it in the
replay's answer alone and asserts `Exhibits.ClawHandler.handler_inside_walk` and `Exhibits.ClawHandler.replay_after_prune` fail.
In `Exhibits.ClawHandler.replay_after_prune` the request that registers the claw-back again is answered `Accepted` at 80 while
its key is retained with the commitment's first `Accepted`, at 70, as `ClawbackIngress.retain` has it. `SPN-50` settles
what a later exact retry of that key answers: "a retained acceptance key MUST return the claw-back commitment's first
`Accepted` on this node verbatim", and "a later successful fresh evaluation adds its key without replacing earlier keys
or that first `Accepted`", so it answers 70, as `SPN-23` says of a spend: "A fresh evaluation's response is selected by
`SPN-34` and can differ from its later retained-key replay." `Exhibits.ClawHandler.retry_replays_first` asserts that
answer in both families. The run prunes at sample 92, past the expiry 90, then registers again at sample 80, before it.
That takes a backward wall step, and freshness needs both the raw wall sample and the high-water mark below the expiry
(`SPN-10`: "`expiry > effective_now`"; `SPN-13`: "`effective_now = max(high_water, raw_now)`"). The log must still hold
the key: `SPN-24` says "Log entries expire with their commitment", and `SPN-34` does not choose a log-pruning clock.

**Resident identity and retry.** The collision refusal is the owner-authorized amendment in
`SPN-51`: "the node MUST refuse `PSBT_INCONSISTENT` / `candidate_identity`". Identical complete
change-free Escape PSBT bytes, wallet, expiry, node policy version and fee evidence give identical
`CHN-24` commitment input; lock time and sequence equality alone do not. A fresh request nonce
changes neither that identity nor establishes a replay hit.

`ClawbackIngress.register_projection` proves, over every environment, node and candidate, that the response
wrapper's node is exactly `Kernel.clawback`'s node. `ClawbackIngress.refuses_pair` assumes Lockdown clear and
a resident paired id, and returns the refusal with the entire node unchanged; `ClawbackIngress.lockdown_first`
retains the earlier latch refusal. `Exhibits.Collision.pair_collision` takes the pair from legal idle
and armed prefixes of the existing end-to-end run; `Exhibits.Collision.checked_identity` checks the
same Escape as a claw-back. These are registration responses, not a whole-ingress SILENCE theorem.

Singleton replay is settled alongside the refusal, following the three-of-four reader majority;
the role/commitment/exact-byte key follows the two explicit exact-byte proposals rather than the
resident-id-only proposal. `ClawbackIngress.lookup` uses that key; `ClawbackIngress.retain` keeps existing entries
and the role/commitment's first acceptance bytes when adding another key. `ClawbackIngress.replay_preserves`
keeps the entire node and returns the supplied retained response verbatim. `Exhibits.Collision.retry_keys`
separates pair role, changed metadata and changed commitment from an exact singleton hit, and
`Exhibits.Collision.retry_retains_first` retains both accepted byte keys. Decoded PSBT and response
bytes are supplied, not a parser/serializer proof; log expiry, refusal eligibility, admitted nonce
consumption, actual signing material and relay work remain outside. Their structured forms, `ClawHandler.lookup` and
`ClawHandler.retain`, equal to them on the encoded log under every encoder (`ClawHandler.lookup_encode`,
`ClawHandler.retain_encode`), run inside the SILENCE walk through `ClawHandler.hwalk` (section 4). Section 10's SILENCE stop remains.

## 12. Escape-wallet custody beside the run

`BtcPolicy.EscapeCustody` and `BtcPolicy.Exhibits.EscapeCustody`, change set `bps-hmxr.3`, base `1b042b76`.
Newly formalized behaviour: the abstract custody input for `SEC-54` rows 9, 10 and L6. Representation change:
a wrapper retains the entire `Recovery.St` and adds escape custody; no protocol, ADR decision or guard value changes.
`ADR-0023` decisions 3 and 12 are retained. Reused: `Recovery.Execution`, `Recovery.admits`, `Recovery.apply`,
`Recovery.St.sent`, the checked `EndToEnd.coerced` history, and `Clawback.armedRun` with its checked candidate.

**Authority and its domain.** A supplied `EscapeCustody.Wallet` names a `k`-of-`m` wallet's distinct key ids;
`EscapeCustody.Wallet.Valid` requires a positive threshold no larger than that distinct list. A holder is any natural-number
identity: 0 is the Operator, each other identity an adversarial party or coalition. Keys are usable access, backups included;
key bytes and how access became usable are not represented. `EscapeCustody.heldKeys` filters by the wallet and the holder's
permanent losses and removes duplicates. `EscapeCustody.capable_iff`, for any wallet, custody and holder, reads capability as
`k` no greater than that distinct count. The numerical complement formula `m − k` is not proved here.
No bound on holders is imposed, and access of different holders is not pooled unless supplied under one coalition identity.

**Environment and projection.** Initial custody is free. Only `EscapeCustody.Step.copy` and `EscapeCustody.Step.lose` move it;
a copy supplies usable access from outside the model, while a loss means all of that holder's usable copies and backups are
permanently gone. `EscapeCustody.loss_sticky` preserves each recorded loss across every step;
`EscapeCustody.lost_unusable` excludes that key from the holder's count. A later copy attempt of that key is refused.
`EscapeCustody.environment_keeps_base` leaves the entire old state unchanged under either environment step.
`EscapeCustody.to_recovery` projects every wrapper execution to a `Recovery.Execution` after erasing escape-custody steps.
`EscapeCustody.record_projection` gives equality of the projected trace and state to the old run over the retained steps,
for arbitrary rules, initial states, histories and schedules. It derives no old guard premise.

**What a node cannot read.** `EscapeCustody.node_independent`, for arbitrary configuration, rules, honest ids, wrapper state,
history, replacement custody and composed step, gives the identical admission verdict and next composed state after replacing
custody, and preserves the original custody through the step. Its observation boundary is the entire composed state and step
verdict, not serialized responses or timing. No honest node or backend step can see the live/dead-wallet distinction within this
model. This does not establish SILENCE across claw-back ingress; sections 4 and 11 hold that, and section 10's horizon remains.

**Outcomes and arrival.** `EscapeCustody.Reads` distinguishes Operator-only capability (Denial's authority component), some
adversarial holder's capability (Theft, even if the Operator also retains authority), and no capable holder at all (Loss).
Loss quantifies over every holder identity, and requires that the supplied custody account includes every usable backup and
holder. Denial additionally assumes the circumstance "later than wanted"; the model does not derive wishes or delay.
`EscapeCustody.Delivered` requires the transaction in the composed run's submitted record and confirmed on its supplied chain,
plus the custody reading at that instant. It does not itself check a destination: the route's checked escape classification
and the identification of that destination with the supplied wallet are separate premises. Abstract key access is not a proof
of cryptographic spending, and inclusion is never caused by custody or a node step.

| Exhibit | What is inhabited and what is assumed |
| --- | --- |
| `Exhibits.EscapeCustody.routes_project` with `Exhibits.EscapeCustody.execution` | Each of the three custody prefixes, followed by either the existing coerced sweep or armed claw-back with explicit inclusion, is legal and yields an execution. The projected trace and state equal the original run; custody stays at its prefix's value through inclusion |
| `Exhibits.EscapeCustody.operator_destinations` | Both checked routes, supplied Operator-only 2-of-3 authority, no other holder, explicit confirmation; Denial's timing circumstance assumed |
| `Exhibits.EscapeCustody.coercer_destinations` | The same routes, one coercer copying two distinct keys, the Operator losing those keys, explicit confirmation; Theft at the destination |
| `Exhibits.EscapeCustody.lost_destinations` | The same routes after the Operator permanently loses two keys and all their usable backups, nobody else holding authority, explicit confirmation; Loss at the destination |
| `Exhibits.EscapeCustody.stolen_theft` | The Operator's loss does not imply Loss: a coercer still retains authority; `EscapeCustody.retained_not_loss` gives the general obstruction for any retained capable holder |
| `Exhibits.EscapeCustody.duplicates_and_permanent_loss` | The wallet threshold is valid; two copies of one key fail it, and a copy after permanent loss is refused and cannot restore authority |
| `Exhibits.EscapeCustody.sent_is_not_arrival` | The same legal sweep stopped before the chain move is submitted and unconfirmed; custody supplies no inclusion guarantee |

**Negative controls.** The duplicate-key count and permanent-loss traps are planted in the existing workflow inventory.
The full workflow replay also previews the counts moved by the new current-rule exhibits before they are committed.

**Exact exclusions.** Descriptor policies other than `k`-of-`m`, non-key spending conditions, actual keys and signatures,
wallet signing and relay, physical custody and its drills (`OPS-60`, `OPS-61`), proof that every holder/backup is accounted for,
future physical key retention, and inclusion service. The same chain instants and synthetic requests are retained from the
previous histories. No runtime or hardware experiment is claimed. The collision response and singleton retry are treated in section 11;
the ledger's accounting result and the SILENCE horizon in section 10, and the immature-coinbase text, are unchanged.

## 13. Release only after the pre-release check

`BtcPolicy.PreRelease` and `BtcPolicy.Exhibits.PreRelease`, change set `bps-9oab.3`, base `929b54e`. Newly formalized
behaviour: `DUR-21`'s check before an Escape's partial leaves, for the base rung, on the composed sweep. Representation
change: the kernel's fire pass takes a per-candidate verdict, and a refined sweep run computes it. No protocol, ADR
decision or guard value changes. Requirements read: `DUR-21`, `DUR-22`, `DUR-23`, `DUR-24`, `DUR-25`, `DUR-26`,
`DUR-27`, `DUR-32`, `DUR-36`, `WTC-24`, `CHN-34`, `SEC-9`. Reused: `Sweep.passAt`, `Sweep.covered`, `Sweep.ancestryOk`,
`Sweep.authorizedAt`, `Coverage.denominator`, `Witness.maxVsize`, `Federation.fanout`, and the checked request of
section 10 (`Exhibits.Ingress.req0`).

**The release boundary.** `Kernel.Env.withholds` names the Escape-role candidates whose verdict at this pass failed.
`Kernel.firePass` releases a candidate only when it is due, authorized (`DUR-10`) and not withheld, so a failed
candidate gets no queued partial and its release cursor does not move. Nothing is deleted after the fact. The kernel
reads no backend, and every kernel, federation and sweep result holds for every verdict. With nothing withheld, and
since `bps-xmq1.2` nothing starved by `SPN-38`'s account (section 26), the pass queues what the kernel queued before
and marks the same candidates released, each newly released one now also with its release floor moved past rung 0
(`Kernel.firePass_nothing_withheld`). `Kernel.firePass_withheld`: a withheld
candidate stays as it was and none of the pass's effects is its own. `Kernel.firePass_split`: what the pass emits is
the pass with nothing withheld over the candidates not withheld, and nothing outside the registry changes with the
verdict, so the Lockdown branch, hot releases and every other candidate keep their work.

**The verdict and its order.** `PreRelease.attempt` builds one node's record for one candidate at one observed
instant, each value from the ones before it: the ladder (the base alone), one membership read over it, `DUR-22`'s pass
and protected value, the maximum finalized vsize (`PreRelease.maxVsize`, at the node's threshold), `DUR-23`'s fee at
that vsize (`PreRelease.feeOk`, in unbounded integers), `DUR-24`'s coverage, `DUR-26`'s one-rung selection
(`PreRelease.selectOne`) and `WTC-24`'s ancestry on the selected rung. `PreRelease.Attempt.verdict` reads them in
`DUR-21`'s order and reports the first step that fails. With no observation the verdict is `PreRelease.Stage.noRead`.
`PreRelease.verdict_release_iff` states the conjunction a release needs. `PreRelease.ancestry_after_selection`: a
failure at ancestry means the fee and coverage passed. `PreRelease.verdict_reads_no_possession`: possession is not
read, because `DUR-28`'s quorum belongs to assembly and the partials that make it are the ones this release sends.

| Claim | Declaration | Premises and domain |
| --- | --- | --- |
| Refined run | `PreRelease.Execution`, `PreRelease.releaseOk`, `PreRelease.failing`, `PreRelease.mem_failing` | `Sweep.Execution` with one more conjunct: a ladder pass lists no release, and a fire pass carries the verdict `PreRelease.failing` computes from the acting node's latest observation, its authorized set read off its history, and its registry. The pass does not consume the observation; reading it again is reading an instant the truth has been |
| Relation to the old abstraction | `PreRelease.to_sweep`, `PreRelease.execution_iff` | A refined run is a sweep run, same trace and state. A sweep run is refined exactly when every fire pass carries the computed verdict and every ladder pass lists no release. `PreRelease.fed_execution`, `PreRelease.armed_freezes_hot` and `PreRelease.submitted_in_order` follow |
| Safety without an Escape | `PreRelease.lift_safety`, `PreRelease.fire_available` | Every federation history with no assembly whose fire passes withhold every Escape-role candidate (the verdict with no observation) and whose ladder passes list no release lifts over every backend instant: arming, freezing, hot releases, claw-backs, Lockdown, extraction and forgery wait on no Escape. A fire pass carrying the computed verdict is admitted at every state |
| Release origin | `PreRelease.release_origin` | At an admitted fire pass, every row it adds to the partial inventory is a candidate's that the pass releases, over that candidate's transaction at the row's input, by this node; for an Escape-role candidate, the verdict at that pass released rung 0. No premise says the release was authorized |
| Inventory provenance | `PreRelease.inventory_provenance`, `PreRelease.Emitted` | Every row in the inventory names a signer in the cumulative extracted set, or was emitted by that signer's honest node at a fire pass whose verdict released it, if it is an Escape-role candidate's |
| No premature exposure | `PreRelease.no_premature_exposure` | The same, for a signer outside the cumulative extracted set: the extracted alternative is dropped only under that premise |
| Refusal | `PreRelease.refusal_preserves` | A failed verdict leaves the candidate as it was, its cursor included, and adds no row of it |
| Authority persists | `PreRelease.authority_persists` | The inventory, the extracted set and each node's exposure only grow; across a fire pass each candidate keeps its transaction and held set, and a release once recorded stays recorded |

**Exhibits.** Each is a decided refined run on section 10's model: three honest nodes, threshold 2, the checked request,
a coin of 510 000 and an Escape paying 499 800 (a model parameter in sats). The positive run is
`Exhibits.PreRelease.base_sweep` (with `Exhibits.PreRelease.base_sweep_execution`): both nodes release while each holds
only its own signature, and node 1 assembles and submits. A separate failure for each check:
`Exhibits.PreRelease.coverage_at_bound` (exactly at the bound releases; one sat more of protected value withholds),
`Exhibits.PreRelease.fee_at_max_vsize` (the fee passes at the finalized vsize and fails at the maximum),
`Exhibits.PreRelease.missing_prevout_withholds` and `Exhibits.PreRelease.late_deposit_moves_denominator`. Then
`Exhibits.PreRelease.observation_moves_decision`, where a read taken after the move fails and a stale read releases;
`Exhibits.PreRelease.one_fails_other_releases`, two selected Escapes in one pass; and
`Exhibits.PreRelease.armed_without_release`, where both nodes arm and freeze and nothing leaves. The remaining runs are
`Exhibits.PreRelease.later_attempt_releases`, `Exhibits.PreRelease.earlier_exposure_survives` and
`Exhibits.PreRelease.failed_then_forged` (an honest pass that withholds, then the node's key extracted and the partial
forged). The paired claw-back runs are `Exhibits.PreRelease.clawback_residency_pair` and
`Exhibits.PreRelease.clawback_resident_covered`. With the claw-back resident or confirmed at node 1's read, coverage
holds, ancestry fails and no Escape row leaves. With it evicted before the read, or never resident although accepted
and signed, the Escape is released. `Exhibits.PreRelease.bypass_not_refined` is a sweep run in `Sweep.lift_unassembled`'s
domain, releasing the Escape whatever the backend, that is not a refined run.

**The old boundary that changed.** `Sweep.lift_unassembled` is unchanged and stays a result about `Sweep` alone, where
a fire pass's verdict is unconstrained. Its refined replacement is `PreRelease.lift_safety`, with the restricted domain
above. Sections 9, 10 and 11 run on `Sweep`, so their histories release whatever the chain shows, as they say;
section 14 runs section 10's histories with the check. Two
gate controls plant the failures this section rules out. One drops the verdict from the fire pass, and the exhibits'
withholding fails. The other accepts any verdict at a fire pass, leaving only the check at assembly, and
`PreRelease.release_origin` and `PreRelease.refusal_preserves` fail.

**Not modelled.** The ladder beyond the base, on this run: section 16 checks it over reads supplied per pass, and its
one-rung case is this section's verdict. A resident txid outside the ladder in the
batched read: the read is one lookup per rung and cannot return one. `DUR-25`'s re-evaluation at the exact vsize stays
at assembly, where `Sweep.check` reads coverage and ancestry; the fee floor at the exact size is section 17's (`Assembly.exactOk`).
The historical check reads a zero protected value as an empty environment. Each transaction's legacy length and each outpoint's value are model
parameters keyed by id. The verdict reads an observed instant with no freshness bound. Over `Ingress.CheckedTrace`,
the candidate's transaction is the request's (`Ingress.accepted_validates`); the refined run alone does not require
checked ingress. This creates no liveness promise: a pass that withholds may be retried under the existing schedule.

## 14. The first milestone on one composed run

`Recovery.to_prerelease`, `Recovery.no_premature_exposure`, `PreRelease.failingAt_pub` and
`BtcPolicy.Exhibits.CommonRun`: the base-only part of `bps-9oab.8`, base `933163a`. Proof and representation
change: the composed run of section 10 now carries section 13's check; no protocol, ADR decision, guard value or
existing theorem statement changes. Requirements read: `DUR-21`, `DUR-1`, `DUR-8`, `DUR-19`, `DUR-28`, `DUR-36`,
`SEC-10`, `SEC-54`, `POL-16`, `POL-20`. Reused: `Recovery.Execution`, `Recovery.fed_record`, `PreRelease.Execution`,
`PreRelease.execution_iff`, `PreRelease.fill`, `PreRelease.no_premature_exposure`, `Federation.cohort_no_exposed_quorum`,
and section 10's histories with their ledgered replay and SILENCE walk.

**The common run.** Each history of section 10 runs again with each fire pass preceded by its node's read of the
instant the truth then is (`Exhibits.CommonRun.readFirst`), the fire pass's verdict written by `PreRelease.fill` and
then checked (`Exhibits.CommonRun.refined`), never assumed. The book is section 13's, in sats, with one more coin, outpoint 9,
of 1 000 000 that no Escape spends (`Exhibits.CommonRun.book`); each instant is section 10's with every confirmed
coin at this book's value (`Exhibits.CommonRun.inst`). Where the check releases, the verdict is empty and the federation
steps are exactly the history's as first written, so `Exhibits.CommonRun.same_federation` (from `Recovery.fed_record`)
gives the same federation state and trace.

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| The composed run is a refined run underneath | `DUR-21` | `Recovery.to_prerelease`, `Recovery.no_premature_exposure` | Every `Recovery.Execution`, over every composed step (sweep, latch, death, custody, publication), whose sweep steps carry the computed verdict and whose ladder passes list no release (`PreRelease.Checked`). Derived: the verdict, from the acting node's latest observation and history. Still supplied: the observed instant, with no freshness bound; extracted keys, a separate inventory origin |
| The verdict reads only the SILENCE projection | `DUR-21`, `DUR-1` | `PreRelease.failingAt_pub`, `PreRelease.failing_pub`, `PreRelease.verdict_congr` | Two nodes with one `Silence.pubNode`, at one authorized set and one observation, withhold the same ids: the verdict reads the threshold and the ids, roles and transactions of the candidates and the selected set, not the arm bit, `T`, duress bits, freezes or holder-written windows. Not derived: that the two families read one instant and one authorized set, since the walk carries no backend |
| Coerced, usable base Escape | `DUR-21`, `DUR-28`, `DUR-29` | `Exhibits.CommonRun.coerced_refined`, `Exhibits.CommonRun.coerced_rows_emitted` | Both nodes arm, read the vault and release rung 0 while each holds only its own signature; node 1's read before assembly shows coverage, ancestry and `t` signers on every input; the send submits the Escape; the chain alone confirms it. Federation steps equal section 10's `coerced`, verdict included. Every inventory row was emitted past its node's verdict |
| What section 10 established, on it | `DUR-8`, `POL-16`, `POL-20`, `DUR-1` | `Exhibits.CommonRun.coerced_carries` | Through the equal federation trace: checked ingress and the hot spend's binding, no exposed quorum for the hot spend (`Exhibits.EndToEnd.duress_withholds`), gate 24 faithful with the same ledgered replay, and the schedule `Exhibits.LedgerSilence.coerced_silent` walks. Its stop at node 1's first fire pass is unchanged |
| Ordinary | `DUR-28`, `POL-16` | `Exhibits.CommonRun.ordinary_refined`, `Exhibits.CommonRun.ordinary_faithful` | Unarmed nodes read before each pass and withhold nothing; the hot spend is user-signed with `t` signers on every input, submitted and confirmed; no Escape row. Federation steps equal `Exhibits.EndToEnd.ordinaryAll`'s, so its ledgers carry |
| Coerced, unusable Escape | `DUR-19`, `DUR-21`, `DUR-8` | `Exhibits.CommonRun.unusable_refined`, `Exhibits.CommonRun.unusable_withholds` | At the vault holding the large coin both verdicts stop at coverage and both passes withhold: no Escape row, both nodes armed, the hot spend frozen, nothing assembled or submitted, three failure classes. The cohort theorem, its premises decided on the run, leaves the hot spend no exposed quorum |
| Earlier exposure, then a failed attempt | `DUR-21`, `DUR-8` | `Exhibits.CommonRun.prior_exposure_survives` | `Exhibits.EndToEnd.tooLate`, federation steps unchanged by the reads: the hot quorum released before the coercion stays exposed after node 1's later pass at the large coin withholds both Escapes; at the vault the same pass releases the new Escape |
| Pre-horizon claw-back, both families | `DUR-36`, `DUR-1` | `Exhibits.ClawSilence.clawback_inside_walk`, `Exhibits.ClawHandler.handler_inside_walk`, `Exhibits.CommonRun.clawback_walk_verdict` | The walks of section 11 start from this run's six arming steps. At the claw-back's fire pass node 1 is armed in one family and not the other, one projection between them, so both withhold the same Escapes at every instant and authorized set: none at the vault, the Escape at the large coin |
| Submitted, never included | `SEC-54` | `Exhibits.CommonRun.sent_not_included_refined` | The checked coerced history before its chain move: the Escape is submitted, unconfirmed, the coin awaiting inclusion |

**What the run carries.** Checked request data to registration (`Exhibits.EndToEnd.coerced_checked`, by the equal
trace). Registration responses to the observer: section 11's walks over this run's arming steps. Release permission to
the partial effect and the inventory: `Recovery.no_premature_exposure`. Per-input deliveries to node 1's held set and
the backend reads at assembly: `Exhibits.CommonRun.coerced_refined`, through `Sweep.check`'s coverage, ancestry and
possession. Submission: the send's re-authorization at its own state (`Kernel.Reauth`), as in section 9. Inclusion:
the explicit chain step. The Hot ledger and its commitment-keyed accounting: `Exhibits.CommonRun.coerced_carries` and
`Exhibits.CommonRun.ordinary_faithful`. `Exhibits.CommonRun.prior_exposure_survives` rests on `Exhibits.EndToEnd.tooLate`, which gate 24 refuses at cap 100
(`Exhibits.LedgerSilence.too_late_needs_budget`). `EscapeCustody.record_projection` is stated for every rule set, start and
schedule, so custody can stand beside these runs; no custody exhibit is run again at this book.

**Integration failure and its class.** Section 10's histories release before any read: their fire passes come before
the node has read anything, so the verdict is `PreRelease.Stage.noRead` and the release is not one the check admits
(`Exhibits.CommonRun.old_history_not_refined`). The old execution was broader than `DUR-21`, the first class:
`PreRelease.execution_iff` restricts the old abstraction to the refined one, and adding the read before the pass
restores a refined run over the same federation steps. `Exhibits.EndToEnd.safe_without_progress` released both Escape
partials at an instant that does not cover the Escape and delivered one; with the reads that schedule is not a legal
refined run, and `Exhibits.CommonRun.unusable_refined` is the same history without the delivery. No failure of the
second or third class was found.

**The old boundary that changed.** Section 10 had `DUR-21`'s check outside its run. The coerced, ordinary,
unusable, earlier-exposure and submitted histories now run with it, over the same request, nodes and federation
steps where it releases. Section 10's exhibits are unchanged and stay about the run as first written.

**Remaining exclusions.** This is the first milestone's form of the integration, and it kept these out. Section 18
now carries the ladder's reads, the composer and the class checks on this run, and states what still stays out:
- The full ladder on this run. Section 16 checks `DUR-26`'s selection, `DUR-27`'s latch and cumulative release
  and `DUR-28`'s finalization from possession over reads supplied per pass; this run's check is still section
  13's, base rung only, and no ladder history runs on it.
- Immature coinbase composition on this run: the composer's selection and extra coverage check (`OPR-38`), the
  refusal with its clearing height, reorganization across maturity, and an immature-value history with a later
  accepted pass. Section 15 proves them over single backend instants; section 18 reads the composer at a composed run's instants.
- The other package checks were incomplete here: `DUR-25`'s re-evaluation at the exact finalized vsize and the fee
  floor at assembly, the assembly checks of the hot, paired-Escape and singleton claw-back classes, the claw-back's
  own `WTC-24` at assembly (section 11), and the class-specific re-authorization at the send. Section 17 adds them
  as `Assembly.Execution` and decides them on this section's ordinary and coerced histories and on a claw-back run of
  the same model (`Exhibits.Assembly`); section 18 states them on the composed run. A ladder rung's assembly on this
  run is still excluded.
- SILENCE on the refined run: the walk is over federation steps, so a pair of refined runs reading one instant
  and one authorized set in both families is the premise `PreRelease.failingAt_pub` takes, not a derived result,
  and section 10's stop at node 1's first fire pass remains.
- The observed instant's freshness, each transaction's legacy length and each outpoint's value as model
  parameters, and no runtime or deployment result.

## 15. The composer's immature coinbase

`BtcPolicy.Coinbase` and `BtcPolicy.Exhibits.Coinbase`, change set `bps-9oab.4`, base `0a3652a`. Newly formalized
behaviour: the adopted immature-coinbase composition of `OPR-33`, `OPR-38`, `OPR-65`, `OPR-68` and `WTC-28`, over
`Feasibility`'s backend instants. No protocol, ADR decision or guard value changes, and nothing here bears on `F69`'s
deployment question: no theorem says that waiting is an adequate response. Requirements read: `OPR-33`, `OPR-34`,
`OPR-38`, `OPR-65`, `OPR-68`, `OPR-69`, `OPR-82`, `WTC-6`, `WTC-12`, `WTC-28`, `DUR-22`, `DUR-24`, `CHN-21`. Reused:
`Feasibility.composeEvery`, `Feasibility.Vault.denominator_request`, `Feasibility.Vault.coverOk`, `Coverage.covers`,
`Formula.renderNat`, `Watchtower.Input`.

**The backend stays whole.** The scan is the instant's own `Sweep.Backend.confirmed`, so an immature coinbase stays in
the node's read and its denominator, as `WTC-6` requires: "Every path MUST serve an immature coinbase output paying
the vault script, since `DUR-22` counts it". `Coinbase.accept` validates every scanned coin and only then partitions
the scan into the inventory `U` and the immature coinbases left out. The spend composer reads `U` through
`Coinbase.view`, the same instant with its confirmed list narrowed; the node's read is the instant itself. A coin's
class comes from its creating transaction's inputs as `WTC-12` reads them (`Coinbase.kind`): a coinbase has exactly the
one coinbase input. No caller-supplied classification is read. The boundary that stays outside is `OPR-82`'s header
and hash checks: `Coinbase.Creating.active` stands for them and is not derived.

| Claim | Declaration | Premises and domain |
| --- | --- | --- |
| Maturity | `Coinbase.mature_iff` | Every tip and height: mature exactly from tip `h + 99`, equality included. A height condition, apart from `Recovery.matured`'s relative lock and refresh's MTP age |
| Validated before left out | `Coinbase.immature_validated`, `Coinbase.ordinary_kept`, `Coinbase.partition` | Over an accepted pass: each coin left out passed its reads and evidence, is a coinbase by its creating transaction and is short of maturity at the pass's tip. An ordinary coin is in `U` at any height. Every scanned coin is in `U` or left out. An invalid or inconsistent coin refuses the whole inventory first (`Coinbase.Refusal.evidence`) |
| `I` and the clearing height | `Coinbase.value_split`, `Coinbase.clear_is_last_maturity`, `Coinbase.tip_below_clear` | `I` is the sum of the coins left out, and with `U` it is the whole scan. At the reported height every counted coin has 100 confirmations. When at least one coin is left out, one block earlier one of them does not, and on an accepted pass the height is above its tip |
| The additional check | `Coinbase.extraCovers`, `Coinbase.extra_expr_agrees`, `Coinbase.extra_zero` | `Coverage.covers` at the widened amount, so no second arithmetic. The rendered `Coinbase.extraFormula` is proved to evaluate to it, and the copies gate finds it verbatim in `OPR-38`. With nothing left out it is `CHN-21`'s check |
| Spend | `Coinbase.spend_inputs`, `Coinbase.spend_passed_extra`, `Coinbase.spend_refuses_extra`, `Coinbase.spend_empty_inventory` | The request's inputs, which the primary and its Escape both spend, are `U`'s outpoints, with no immature coin among them. A composed spend passed the check. Where the check fails, or `U` is empty, the command refuses with `I` and the height, both numbers and no outpoint, and no request exists to sign |
| Relation to the old abstraction | `Coinbase.spend_reduces`, `Coinbase.ordinary_only` | On a pass that leaves nothing out, the spend is `Feasibility.composeEvery` over the same instant, with the same request and the same refusals. A history of ordinary outputs only leaves nothing out |
| Node denominator | `Coinbase.node_denominator`, `Coinbase.node_covers_iff_extra`, `Coinbase.composed_covers_at_node` | At the instant the composer read, with values agreeing with the book, no authorized unconfirmed value, `DUR-22`'s current guards and the request measured alone: the node's denominator is `total_in + I`, and its `DUR-24` on the request is the additional check |
| Claw-back | `Coinbase.acceptNamed`, `Coinbase.claw_names_immature`, `Coinbase.claw_ok_iff`, `Coinbase.claw_all` | A named pass validates every scanned coin's chain evidence and checks mempool liveness only for the targets. Given that pass, the named request composes exactly over a nonempty, unique set of mature scanned coins. `Exhibits.Coinbase.named_clawback_ignores_unnamed_spend` exercises a spent unnamed input and verifies that naming it or using `--all` still fails. `--all` names `U`, reports the count left out, and with `U` empty refuses |
| Claw-back fee bump | `Coinbase.claw_replace_refuses_bad_scan`, `Coinbase.claw_replace_needs_two_nulls` | Given a resolved record and a supplied absolute fee from the explicit rate, a replacement checks the chain evidence for every scanned coin and requires the recorded inputs to be mature and hidden in both mempool views. The model checks the absolute fee increase. It treats the remainder of pricing, size, dust, byte evidence and bracket coherence as supplied checks and makes no claim about the resident's identity or node verdict |
| Refresh | `Coinbase.refresh_never_selects`, `Coinbase.refresh_held_back` | For every age rule, taken as a parameter: no immature coinbase is eligible, each is counted as held back, and a valid scan whose `U` is empty is the no-op, exit `0`, with no authorization. Whether eligible coins lead to an authorization is left to each batch's composition and signing, none of them modelled; a later batch is sent only after the earlier batch's watch observed it (`OPR-65`), also not modelled |
| Reorganization | `Coinbase.accept_reads_instant` | A pass reads only the instant's confirmed list, tip height and mempool, and its own records. Nothing carries over from an earlier pass, so a new observation recomputes maturity, `U`, `I` and the height |

**Exhibits.** Each is a decided instant at 2-of-3 with `Exhibits.Feasibility.lim`'s assumed sizes and a coverage of 51.
`Exhibits.Coinbase.no_coinbase_preserved`: ordinary coins only, and the spend is `Feasibility.composeEvery`'s request.
`Exhibits.Coinbase.absorbed_spend_composes`: a 5 000 immature coinbase beside 100 000, absorbed by coverage. The backend
still holds the coin, and the node's denominator at the read is 105 000. `Exhibits.Coinbase.exceeding_refuses`: 100 000
immature beside 100 000, where `CHN-21` passes and the additional check refuses with `I` = 100 000 and height 249.
`Exhibits.Coinbase.equality_passes`: exactly at equality the spend composes, and one sat more refuses.
`Exhibits.Coinbase.invalid_coinbase_refuses`: a mismatched value, a coinbase input mixed with a prevout, or a stale
header refuses the inventory for spend, claw-back and refresh alike. `Exhibits.Coinbase.immature_below_hundred`
(confirmations 1, 98 and 99) and `Exhibits.Coinbase.mature_at_hundred` (100, where the spend spends the coin).
`Exhibits.Coinbase.several_sum_and_last`: three coinbases at heights 120, 180 and 150, `I` = 12 000 and height 279.
`Exhibits.Coinbase.all_immature`: no empty spend, no empty `--all`, and the refresh no-op.
`Exhibits.Coinbase.clawback_outside_target`, `Exhibits.Coinbase.refresh_skips_immature` and
`Exhibits.Coinbase.refresh_only_immature_noop`, where an empty scan is refused with exit `1` and is not the no-op.
`Exhibits.Coinbase.reorg_recomputes`: a coin mature at tip 199 is left out again when a reorganization moves its block
to height 105. Then three cases where the composer passes or the wait ends and nothing follows from it.
`Exhibits.Coinbase.later_read_refuses`: the request composed at one read fails the node's coverage at a later one.
`Exhibits.Coinbase.later_coinbase_no_bound`: at the reported height 249, a new coinbase refuses the spend again, until
339. `Exhibits.Coinbase.stalled_chain_no_progress`: with the tip held at 200, a changed mempool and sequence give the
same refusal.

**Controls.** Two gate controls plant the failures this section rules out. One omits `I` from the additional check at
`Coinbase.composeSpend`'s call, and the exhibits that refuse on it fail. The other makes maturity strict, so 100
confirmations no longer suffice, and `Exhibits.Coinbase.mature_at_hundred` fails. The maturity of 100, the offset of 99
and the formula are emitted values the copies gate holds `OPR-33`, `OPR-38` and `WTC-28` to.

**The old boundary that changed.** Section 9's composer spent every confirmed coin of the backend, and its backend
carried no coinbase class. `Feasibility.composeEvery` is unchanged and stays the all-input candidate of `OPR-33`
and `OPR-83` over an inventory that leaves nothing out; `Coinbase.composeSpend` is the refinement, and
`Coinbase.spend_reduces` is the relation. `OPR-83`'s other candidates are not modelled.

**Not modelled.** `OPR-82`'s brackets, retries and freshness. Sorting the scan: it is taken in canonical order, so a
duplicate shows as an out-of-order outpoint. The primary's outputs and dust, and fee bounds beyond
`Feasibility.composeEvery`'s. Refresh's age order, its batches of `SPN-44`'s input limit, its fee cap and its watch.
The claw-back's fee, dust and output checks, and its order. A cache implementation, which is runtime conformance. On
the composed run, section 18 reads the spend composer at the instants node 1 observes; the claw-back and refresh
composers stay off it.

## 16. Ladder selection and cumulative release

`BtcPolicy.Ladder` and `BtcPolicy.Exhibits.Ladder`, change set `bps-9oab.6`, base `75e8df1`. Newly formalized
behaviour: section 13's check over the existing optional ladder, with `DUR-26`'s selection, `DUR-27`'s latch and
cumulative release through `SPN-38`'s cursor, and `DUR-28`'s finalization from a node's own possession. Representation
change: `PreRelease.Stage` gains `latched`, the failure "if selected is not admissible: fail" that only a ladder above
the base reaches. No protocol, ADR decision or guard value changes; the ladder stays sealed and opt-in (ADR 0016), at
most `Classification.maxRungs` rungs above the base, and nothing asks for one. The singleton claw-back carries no ladder
and is not read. Requirements read: `DUR-21`, `DUR-22`, `DUR-23`, `DUR-24`, `DUR-25`, `DUR-26`, `DUR-27`, `DUR-28`,
`DUR-29`, `DUR-30`, `SPN-27`, `SPN-32`, `SPN-36`, `SPN-38`, `NCH-24`, `NCH-25`, `CHN-16`, `WTC-24`. Reused:
`PreRelease.attempt`'s pieces (`PreRelease.membership`, `PreRelease.maxVsize`, `PreRelease.feeOk`), `Sweep.covered`'s
coverage, `Coverage.denominator`, `BumpTarget.target`, `Cursor.pass`, `Authority.quorum`, `Authority.signers`, and
section 10's checked request with two rungs added (`Exhibits.Ladder.ladder_from_ingress`).

**The attempt and the selection.** `Ladder.attempt` is section 13's record with every rung in place of the base: the
rung transactions, one membership read over them, `DUR-22`'s pass leaving out every resident rung's outputs
(`Ladder.passAt`, which is `Sweep.passAt` with no rung: `Ladder.passAt_no_rungs`), each rung's maximum finalized vsize,
fee and coverage, `DUR-26`'s selection (`Ladder.select`), and `WTC-24`'s ancestry on the selected rung, read as a
replacement of a resident lower rung when there is one (`Ladder.replacesOf`). `Ladder.select` is `DUR-26`'s
pseudo-code over the rungs in fee order, which `CHN-16` fixes and this model takes as given; `required` is the bump
target of a median reading, or `0` on an error or no reading, against the sealed floor (`Ladder.required`).

| Claim | Declaration | Premises and domain |
| --- | --- | --- |
| Selection | `Ladder.select_some`, `Ladder.select_sound` | Every rung count, `meets`, admissibility and latch on the ladder: a selected rung is on the ladder, admissible and at or above the latch, so a latched rung that is no longer admissible fails rather than letting a lower rung replace it |
| Verdict | `Ladder.verdict_release`, `Ladder.Attempt.verdict` | A verdict releasing rung `k` read an observation, selected `k`, which is on the ladder, admissible (fee and coverage at its maximum vsize) and at or above a latch on the ladder, and passed `k`'s ancestry. A failed selection names `PreRelease.Stage.latched` when some rung is admissible, `coverage` when some rung passes the fee, and `fee` otherwise |
| Pressure reading | `Ladder.target_none` | No reading is the zero target, and `required` is the floor. The base is not thereby selected: `choice` and the latch still decide |
| One rung is section 13 | `Ladder.select_one_rung`, `Ladder.verdict_one_rung`, `Ladder.failingAt_one_rung` | With no rung above any Escape's base, the verdict at latch 0 is `PreRelease.verdict` over every read, and `PreRelease.failingAt` is the list it withholds |
| Refusal | `Ladder.release_refused` | A verdict releasing no rung releases nothing and leaves the latch and the release floor where they were. A released verdict whose pass releases nothing leaves them too (`Ladder.after`) |
| Per-rung release | `Ladder.release_mem`, `Ladder.refused_not_released` | Every rung a pass releases was admissible at that pass's attempt and lies in `SPN-38`'s interval `[F, U]`, below the rung the verdict released. A rung the attempt refused is released at no position in the interval |
| Cumulative prefix | `Ladder.release_interval`, `Ladder.release_floor`, `Ladder.release_latch` | When the admissible rungs run unbroken from `a` through the released rung, the release is the cursor's interval whole. The floor never moves back; the latch never decreases and stays on the ladder; both move only on a pass that releases a rung |
| One rung, released once | `Ladder.release_one_rung`, `Ladder.release_exhausted` | With no rung above the base and one rung affordable, from a fresh latch and floor the pass releases rung 0 exactly when `PreRelease.verdict` does, leaving the floor at `1`, after which nothing is released: the kernel's `released` bit. The kernel does not model `SPN-38`'s quota, hence the premise |

**The run.** `Ladder.Execution` is one selected Escape across the federation. Each node retains its own ladder for
the run (`Ladder.RCfg.lad`: the base's user-signature hash and the rungs above it, which first deliveries may leave
different at different nodes), its latch and floor (`Kernel.Track`), and the partials it stored. An honest node's pass
reads a `Ladder.Read` the step supplies, with its own rungs in place of the read's for this Escape, and emits one
partial per input of each released rung (`Ladder.emits`), keyed by the rung's txid, its user-signature hash, the input
and the signer. A delivered partial is one of the inventory, stored only under `NCH-24`'s checks against the receiving
node's own ladder (`Ladder.stores`). The adversary extracts any key and forges under an extracted one.

| Claim | Declaration | Premises and domain |
| --- | --- | --- |
| Latch on the run | `Ladder.latch_bounded`, `Ladder.track_mono` | Every reachable state: each node's latch is below the length of the ladder it retains, and no step lowers a latch or a floor |
| Inventory provenance | `Ladder.inventory_provenance`, `Ladder.Emitted` | Every partial in the inventory names a signer in the cumulative extracted set, or an honest signer that emitted it at one of its passes, for a rung of its own ladder with that txid and user-signature hash, admissible at that pass's read and at or below the rung its verdict released. No premise says the release was authorized |
| Possession | `Ladder.held_origin`, `Ladder.held` | What a node holds is its own signature on a rung it retains, or an inventory partial that passed `NCH-24` against its own ladder |
| Historical finalization | `Ladder.finalize`, `Ladder.finalize_sound`, `Ladder.finalize_highest` | Successful finalization gives the per-input quorum at or below the latch over the node's possession. No higher rung within the latch has quorum in that possession |
| No pooling | `Ladder.quorum_own_rung`, `Ladder.quorum_other_rung` | A rung's count reads only the records on its own transaction; records on other transactions alone give no quorum at a positive threshold |
| Who can be counted | `Ladder.counted_retains` | A signer counted on a rung at node `j` is `j`, an extracted key, or an honest node retaining a rung of that txid with the user-signature hash `j` stores it against |
| Common-base fallback | `Ladder.common_base_fallback` | No key extracted; the finalizing node honest and holding the base's quorum on every input, where `DUR-28`'s delivery, quota and window conditions enter, taken and not derived; every rung above the base up to its latch retained with matching user-signature material by fewer than `t` honest nodes. Then it finalizes the base. Nothing makes the base admissible or confirms it |

**Exhibits.** Each is decided. Except where named, each runs on section 13's states, with node 1 reading the vault or
a later deposit, over the ladder `Ingress.check` accepts on section 10's request (`Exhibits.Ladder.ladder_from_ingress`;
that request alone carries no rung). Two fixtures are not from it: `Exhibits.Ladder.refused_inside_prefix` puts the
rung `Exhibits.Ladder.r1low`, whose book value `CHN-16` would rule out, between the base and the top rung, and
`Exhibits.Ladder.partial_inputs` runs a two-input Escape (`Exhibits.Ladder.escM`) at a registry with nothing selected. `Exhibits.Ladder.empty_ladder`: no rung above the base is section 13's verdict, released once.
`Exhibits.Ladder.valid_ladder`: two medians select the two rungs, and a fresh pass releases the prefix from the base.
`Exhibits.Ladder.pressure_error`: no reading is the zero target, and from a latch at rung 1 the same read selects rung 1.
`Exhibits.Ladder.downward_target`: the median falls and the latched rung stays selected, with nothing queued anew.
`Exhibits.Ladder.latched_inadmissible`: after a deposit the latched rung fails coverage, and the selection fails at the
latch though lower rungs are admissible. `Exhibits.Ladder.tops_out`: the selected rung pays less than `required`.
`Exhibits.Ladder.refusal_ladder`: a ladder whose useful result is refusal, at coverage, with nothing moving.
`Exhibits.Ladder.passes_progress`: at one affordable rung per pass, three passes release the three rungs in turn and a
fourth releases nothing. `Exhibits.Ladder.refused_inside_prefix`: a rung inside the cursor's interval fails coverage
and is released to nobody. `Exhibits.Ladder.f51_on_ladder`: `F51` on the ladder, released under the anchor as it stands
and not under the withdrawn one. The runs across nodes: `Exhibits.Ladder.stripped_subsets` and
`Exhibits.Ladder.stripped_fallback` (compatible stripped subsets, with `Ladder.common_base_fallback` applied on the
run); `Exhibits.Ladder.possession_not_inventory`; `Exhibits.Ladder.user_sig_mismatch` (incompatible user-signature
material); `Exhibits.Ladder.split_across_rungs`; `Exhibits.Ladder.partial_inputs` (partial delivery across two
inputs); and `Exhibits.Ladder.extracted_then_forged`, the extracted-key origin.

**Controls.** Two gate controls plant the failures this section rules out. One releases the cursor's whole interval,
dropping the admissibility filter (`Ladder.relOf`), and `Exhibits.Ladder.refused_inside_prefix` fails. The other
selects `choice` without `max(choice, current latch)`, and the exhibits that hold a latch above `choice` fail. The
existing `F51` control, which anchors the cap on the cursor, now also fails `Exhibits.Ladder.f51_on_ladder`.

**The old boundary that changed.** Section 13 checked the base rung alone. `PreRelease.verdict` is unchanged and is
this section's verdict on a ladder of the base alone; `PreRelease.Stage` gains a constructor, and every
`PreRelease` result holds as before. The earlier cursor counterexamples (`Cursor.f51_refused_on_cursor`,
`Exhibits.f51_current_admits`, `Exhibits.dur30_split_finalizes_lower_latch`) are unchanged.

**Latch and floor on a pass that releases nothing.** Both stay where they were. With no rung affordable this is
`SPN-38`'s "release nothing and advance no release bookkeeping on this pass", read as covering the latch, so a latch
never rises on a pass that sends nothing. With the interval empty, or every rung of it refused, the floor stays by
"Only a pass that released at least one rung MUST set `release_floor = U + 1`", and the model holds the latch with it,
the conservative choice, recorded here as a reading.

**Not modelled.** The reads' binding to a composed run's state, and the kernel's own fire pass, which releases the
base alone: this section's run is one Escape with the reads as its input. Section 18 takes those reads from section 14's
run (`Ladder.readOf`); the kernel's fire pass still releases the base alone, and its ladder pass releases the rungs an
list names (`Kernel.ladderPass`), which the base-only refinement admits only when the list is empty and the ladder-aware
refinement only when it is `Ladder.release` at the run's read (`RungRelease.releaseOk`). A resident txid outside the ladder in the batched read. `DUR-25`'s re-evaluation at the exact
finalized vsize and `DUR-29`'s package check on a rung are section 17's `Assembly.rungCheck`, over the same per-pass
reads; `DUR-31`'s re-classification is not modelled. `CHN-16`'s relations
between rungs, which `Ingress` does not check. Delivery, quota and window conditions, which the fallback takes as
premises. The observation's freshness. No fairness, confirmation or fee-market guarantee is stated.

## 17. Assembly and submission for each class

`BtcPolicy.Assembly` and `BtcPolicy.Exhibits.Assembly`, change set `bps-9oab.7`, base `57304b0`. Newly formalized
behaviour of existing rules: the assembly checks of the three classes the model admits, the Escape's re-evaluation at
its exact finalized size, the backend's package verdict as the node reads it, and submission from an earlier assembly
plus the send's own re-authorization. No protocol, ADR decision or guard value changes; refresh stays outside.
Requirements read: `SPN-39`, `SPN-51`, `DUR-11`, `DUR-25`, `DUR-28`, `DUR-29`, `DUR-32`, `WTC-23`, `WTC-24`, `WTC-25`,
`WTC-26`, `CHN-34`, `CHN-35`. Reused: `Sweep.possessed`, `Sweep.covered`, `Sweep.ancestryOk`, `Sweep.authorizedAt`,
`Package.validate`, `Witness.finalizedVsize`, `Witness.finalized_le_max`, `PreRelease.feeOk`, `PreRelease.maxVsize`,
`Ladder.txs`, `Ladder.passAt`, `Ladder.replacesOf`, `Ladder.ancestryTx`, `Sweep.packageOk_origin`, and section 14's
model and histories.

**The class and the check.** `Assembly.classOf` reads what registration writes: the Escape of a pair is `escape`, an
unpaired candidate that is not hot is `clawback`, every other is `spend`, and checked ingress makes every spend hot.
A registered claw-back is in its own class and never in the Escape role (`Assembly.clawbackBorn_class`); it gets its
check from that class, which reads no coverage or fee floor (`Assembly.checkAt_clawback`), and so does a Hot spend
(`Assembly.checkAt_spend`). `Assembly.checkAt` reads, in `SPN-39`'s order, `t` distinct signers on every input of the
node's possession, the Escape's coverage at the assembly's own pass and its fee floor at the exact finalized vsize
(`Assembly.exactOk`), `WTC-24`'s ancestry as a replacement of the resident `Assembly.target` derives
(`Assembly.ancestry`), and the backend's verdict on the candidate alone (`Assembly.packageOk`, `WTC-23`). A claw-back's
target is the first resident other than itself that spends one of its inputs and is a claw-back the node registered,
now or earlier in its history (`Assembly.clawTxs`); a Hot spend and a base Escape replace nothing.

**Release and assembly are separate.** `SEC-9` says “A new partial may leave only through the
release gate, after its role's release checks and exact-row authorization”. For an ordinary
Hot share `RetainedRelease.hot_row_checks` characterizes the row check: it matches
`RetainedRelease.Observation.ordinaryView` and the exact reserved row. The ordinary observation
is an input, not a proof of transaction ancestry or backend coherence. `Assembly.checkAt_spend`
tests ancestry and backend acceptance at local assembly, not at ordinary release. The kernel's
`Kernel.hot_release_provenance` proves local Hot opening provenance at input 0 under its
stated execution and accepted-only premises. `PreRelease.release_origin` includes the
Escape-role verdict at the admitted base release. These claims neither run the ordinary
preflight nor model a recipient's independent Bitcoin submission.

| Claim | Declaration | Premises and domain |
| --- | --- | --- |
| What an admitted assembly checked | `Assembly.checkAt_iff`, `Package.admitted_only_when` | Every authorized set, claw-back list, registry, possession, instant and candidate: the quorum on every input, the Escape's coverage and exact fee, an admitted ancestry verdict, and one tolerated entry from the backend. With `Package.admitted_only_when`, every input shown or the replaced resident's own, every unconfirmed ancestor authorized and at most `Package.ancestorLimit` |
| Replacement targets | `Assembly.target_registered` | A target is resident, a registered claw-back other than the candidate, and spends one of its inputs; only a claw-back has one. `Package.validate` then needs it in the authorized set and the same ordered outpoints |
| Package verdict | `Assembly.accepts_iff`, `Assembly.rejected_refuses` | One entry per member, each allowed or `txn-already-in-mempool`; any other rejection refuses. The entries are the backend's, an input (`Assembly.Cfg.test`) |
| Exact size | `Assembly.exact_le_max`, `Assembly.exact_fee_of_max`, `Assembly.feeOk_mono` | Under `Assembly.Fits` (one supplied witness per input, each at most `W_N` at the node's threshold and the key count), the exact finalized vsize is at most `PreRelease.maxVsize`, so a fee that met the floor before release meets it at the exact size |
| Relation to the old abstraction | `Assembly.to_prerelease`, `Assembly.execution_iff`, `Assembly.checkOf_escape`, `Assembly.guardOk_sweep` | A refined run is a `PreRelease` run, same trace and state; a `PreRelease` run is refined exactly when every assembly passes `Assembly.guardOk`. On an Escape the new check implies `Sweep.check` |
| Safety independence | `Assembly.of_unassembled`, `Assembly.lift_safety` | A `PreRelease` history with no assembly is a refined run; `PreRelease.lift_safety`'s histories lift over every backend instant |
| Send | `Assembly.send_admits`, `Assembly.submitted_in_order`, `Assembly.assembled_of_packageOk` | Under `Kernel.Reauth.beforeSend`: the send's admission adds no backend read, and every submission of any class is of a resident whose standing package test was earned at an earlier assembly that passed its class's check at that assembly's own reads (`Assembly.Assembled`), and which the send's own state finds due and authorized |
| A ladder rung | `Assembly.rungCheck`, `Assembly.rungCheck_sound`, `Assembly.rungCheck_base` | Over section 16's per-pass read: rung `m`'s own quorum, coverage and exact fee, its ancestry as a replacement of the resident lower rung (`Ladder.replacesOf`), and the backend's verdict. On a ladder of the base alone, rung 0's check is `Assembly.checkAt` |

**Premises.** Derived from the composed run: the observation, the authorized set and the registered claw-backs from
the node's own history, possession from `Federation.held`, and the order of assembly and send. Still supplied: the
backend's package verdict, each input's finalized witness weight with `Assembly.Fits` as the stated relation to the
candidate, each transaction's legacy length and each outpoint's value and creator, and, for a rung, section 16's
per-pass read, its possession and the rung index `Ladder.finalize` would return.

**Exhibits.** Each is decided, on section 14's model unless named otherwise. `Exhibits.Assembly.hot_assembled`,
`Exhibits.Assembly.escape_assembled` and `Exhibits.Assembly.clawback_assembled`: the ordinary history, the coerced one
and a claw-back run, each assembled and submitted in its class, and each refused when its coin is gone from the read;
the Escape's exact size is 220 against a maximum of 221, and stopped before the chain move it is submitted and not
included; the claw-back is also refused by another rejection reason. `Exhibits.Assembly.parents_distinguished`: an
authorized resident parent admitted, an external one refused as an unknown prevout, since `WTC-10`'s snapshot leaves an
external resident's output out, and an authorized parent over an external grandparent refused at that ancestor.
`Exhibits.Assembly.ancestor_bound` (24 admitted, 25 refused) and `Exhibits.Assembly.diamond_assembled` (three, not
four). `Exhibits.Assembly.clawback_replacement`: a claw-back over a resident registered claw-back admitted, reordered
or different inputs refused; `Exhibits.Assembly.unregistered_not_target`: a resident never registered as a claw-back is
no target, authorized or not; `Exhibits.Assembly.rung_replacement`: a rung's ancestry over the resident base.
`Exhibits.Assembly.rung_assembled`, on section 16's ladder and with the possession of its run: rung 1's whole check
passes, fresh and as the resident base's replacement, at an exact size of 220; it is refused before the second
partial arrives and when the backend rejects the rung, and rung 2, without a quorum, is refused.
`Exhibits.Assembly.package_entries`. `Exhibits.Assembly.unrelated_size`: without `Assembly.Fits`, a supplied size
refuses what passed before release. `Exhibits.Assembly.frozen_after_assembly`: a holder decision between a Hot spend's
assembly and its send freezes it, and the send submits nothing. `Exhibits.Assembly.backend_moves_after_assembly`: an
outsider's transaction resident over the coin after the assembly does not stop the send, which reads no backend.

**Controls.** Two gate controls plant the failures this section rules out. One returns `Assembly.guardOk` to the
Escape role alone, and `Exhibits.Assembly.hot_old_broader` fails. The other makes `Assembly.packageOk` ignore the
backend's entries, and `Exhibits.Assembly.clawback_assembled`, `Exhibits.Assembly.package_entries` and
`Exhibits.Assembly.rung_assembled` fail.
Five existing controls now also fail exhibits of this section: the re-authorization placed before assembly fails
`Exhibits.Assembly.frozen_after_assembly`; the replacement's ancestry read plain fails
`Exhibits.Assembly.clawback_replacement`, `Exhibits.Assembly.rung_replacement` and `Exhibits.Assembly.rung_assembled`;
`WTC-24`'s ancestor limit one higher fails `Exhibits.Assembly.ancestor_bound`; and the two `DUR-13` T-clamp plants,
which move the coerced history, fail `Exhibits.Assembly.escape_assembled`.

**The old boundary that changed.** `Sweep.assemblyOk` checked the Escape role alone, so a Hot spend or a claw-back
assembled over any instant. The refined run refuses some of those assemblies:
`Exhibits.Assembly.hot_old_broader` is a `PreRelease` run whose Hot spend assembles over a missing prevout and is not
an `Assembly` run. That is the first class of integration failure: the old execution was broader than `SPN-39`. Every
`Sweep` and `PreRelease` result is unchanged and applies through `Assembly.to_prerelease`.

**Not modelled.** Refresh. Section 18 states these checks on the composed run (`Assembly.of_composed`). A rung's
assembly on section 14's run: the kernel assembles one rung per candidate, and
`Assembly.rungCheck` reads section 16's supplied reads. The finalized transaction's bytes, its signatures' actual
lengths and `WTC-27`'s local deserialization. The backend's correctness, and what it does with a submission. `CHN-16`'s
relations between rungs, `DUR-31`'s re-classification, and the observation's freshness. In-flight candidates through
Lockdown stay the kernel's (`Kernel.lockdown_preserves_in_flight`).

## 18. The extensions on one composed run

`Ladder.readOf`, `Ladder.fire_withholds`, `Ladder.fire_release`, `Assembly.of_composed`, `Assembly.composed_submitted`,
`Assembly.guard_pub` and `BtcPolicy.Exhibits.Integrated`: the second part of `bps-9oab.8`, base `b1b4b7d`, which stays open
for the rung releases below. Integration only: no new model beside the existing modules, and no protocol, ADR decision, guard value or existing theorem statement
changes. Requirements read: `DUR-1`, `DUR-21`, `DUR-22`, `DUR-26`, `DUR-27`, `DUR-28`, `DUR-29`, `SPN-38`, `SPN-39`,
`OPR-33`, `OPR-38`, `WTC-6`, `WTC-28`. Reused: section 14's composed run (`Exhibits.CommonRun.integ`, its book and
instants), section 17's class checks and backend verdict (`Exhibits.Assembly.acfg`), section 16's ladder with two rungs
from checked ingress, and section 15's composer and evidence records.

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| The ladder's read on the composed run | `DUR-21` | `Ladder.readOf` | The read a fire pass takes in a composed sweep state after its history: the acting node's authorized set, registry and latest observation, which `PreRelease.failing` reads there. Still supplied: the median reading, since the run carries no fee estimate, and the rungs above the base, which `Ladder.RCfg.read` puts in |
| The kernel's fire pass is the ladder's verdict at that read | `DUR-21` | `Ladder.fire_withholds` | Every trace whose fire passes carry the verdict and whose ladder passes list no release (`PreRelease.Checked`), every fire pass in it and every median: the ids it withholds are those whose ladder verdict at the read it takes, at latch 0 with no rung above the base, is not a release |
| The ladder's pass at that read releases the base where the fire pass does | `DUR-27` | `Ladder.fire_release` | The same traces, an Escape-role candidate of the acting node, a fresh latch and floor, no rung above the base and one rung affordable (the kernel has no `SPN-38` quota): the pass releases rung 0 when the fire pass does not withhold the id, and when it releases nothing the fire pass withholds it |
| The class checks on the composed run | `SPN-39` | `Assembly.of_composed` | Every `Recovery.Execution`, over every composed step, whose fire passes carry the verdict, whose ladder passes list no release, and whose assemblies pass their class's check (`Assembly.Checked`), the check's guards being the run's (`cfg.pre.sweep = rc.sweep`): its sweep trace and state are an `Assembly.Execution` |
| Send-time re-authorization on it | `DUR-29` | `Assembly.composed_submitted` | The same runs and guards, under `Kernel.Reauth.beforeSend`, and a send `Assembly.admits` at its state: what it submits is a resident due and authorized at the send's own state, whose package test was earned at an earlier assembly that passed its class's check (`Assembly.Assembled`) |
| The class check and the SILENCE projection | `DUR-1` | `Assembly.guard_pub`, `Assembly.checkAt_node`, `Assembly.checkAt_cand` | Two nodes with one `Silence.pubNode`, at one authorized set, claw-back list, possession and instant, admit the same assembly of every commitment id: the check reads a node through its threshold and the selected Escapes' transactions, and a candidate through its class and transaction. Not derived: that the two families read one instant, authorized set, claw-back list and possession |

**The common executions.** Each is decided, never assumed, on the composed run except where the row says otherwise.

| Execution | Declaration | What it exercises |
| --- | --- | --- |
| Ordinary Spend | `Exhibits.CommonRun.ordinary_refined`, `Exhibits.CommonRun.ordinary_faithful`, `Exhibits.Assembly.hot_assembled`, `Exhibits.Integrated.common_assembled` | The hot spend assembled in its class and submitted, its Hot ledgers carried |
| Coerced Spend, usable base Escape | `Exhibits.CommonRun.coerced_refined`, `Exhibits.CommonRun.coerced_carries`, `Exhibits.Assembly.escape_assembled`, `Exhibits.Integrated.common_assembled` | Arming, Hot withholding, the verdict, possession on every input, the Escape's class check at its exact size, the send |
| Pre-horizon claw-back in both families | `Exhibits.ClawSilence.clawback_inside_walk`, `Exhibits.ClawHandler.handler_inside_walk`, `Exhibits.CommonRun.clawback_walk_verdict`, `Exhibits.Integrated.clawback_walk_guard`, `Exhibits.Integrated.clawback_walk_assembles`, `Exhibits.Assembly.clawback_assembled` | The walks through the claw-back's registration and response, over federation steps with no backend. Where node 1 is armed in one family only, one verdict and one assembly check in both; at the walk's own assembly step the claw-back's class check passes in both families, at the vault and the possession its two partials give, which the walk does not carry and the exhibit supplies alike to both. The claw-back's assembly on the composed run is `Exhibits.Assembly.clawback_assembled`'s run, without the arming prefix |
| Coerced Spend, unusable Escape | `Exhibits.CommonRun.unusable_refined`, `Exhibits.CommonRun.unusable_withholds`, `Exhibits.Integrated.common_assembled` | Safety with no progress: both passes withhold, and the class check admits no assembly of the Escape |
| Ladder with changing observations | `Exhibits.RungRelease.rung_on_run`, `Exhibits.RungRelease.refused_rung_on_run`, `Exhibits.Integrated.ladder_on_run`, `Exhibits.LadderPass.rung_rows`, `Exhibits.LadderPass.base_only` | Below: per-rung release and latch on `Ladder`'s own run, its reads the composed run's. The kernel's ladder pass queues the listed rungs' partials, shown one kernel step from a state with rungs written in (`Exhibits.LadderPass.withRungs`); no ladder pass of `PreRelease`'s refined execution (`PreRelease.Execution`) queues a partial, and none of an honest node on a federation execution checked by `Ingress.check` (`Ingress.CheckedTrace`) queues a rung's above the base, a listing of rung 0 queuing only the base's row of a candidate not yet released (`Kernel.ladderPass_no_rungs_base`, `Exhibits.LadderPass.base_only`). On the ladder-aware run a reachable ladder pass releases the rungs `Ladder.release` computes at the node's own read, with the Escape registered at `Kernel.accept` as checked ingress registers it (`Exhibits.RungIngress.ladder_registered`, `Exhibits.RungIngress.rung_run_checked`); a rung partial delivered to a peer is in that peer's possession over the ladder, which counts it on its own rung alone (`Exhibits.RungIngress.rung_held_on_run`); on the layer over that run a node finalizes, assembles and sends a rung (`Exhibits.RungAssembly.rung_sent_on_run`) |
| Immature-value refusal and later accepted pass | `Exhibits.Integrated.immature_then_accepted` | Below |
| Prior honest signature exposure | `Exhibits.CommonRun.prior_exposure_survives`, `Exhibits.Integrated.common_assembled` | Earlier authority through arming and a later failed attempt, on a run that passes the class checks |
| Submitted but never included | `Exhibits.CommonRun.sent_not_included_refined`, `Exhibits.Assembly.escape_assembled`, `Exhibits.Integrated.common_assembled` | The Escape assembled in its class and sent, and not confirmed |

**The ladder on the run.** `Exhibits.Integrated.lsched` is section 14's coerced arming with both fire passes, a second
pass of node 1 at the vault, then the large coin confirming and a third pass of node 1 that reads it; it is legal,
refined and assembly-checked. `Exhibits.Integrated.lrun` is a legal `Ladder.Execution` over every node retaining both
rungs (`Exhibits.Integrated.irc`) whose passes read what the matching fire passes read, `Ladder.readOf` at steps 7, 9,
11 and 14, with a median of 100 and then 200 supplied. Node 1 latches `r1` and releases the prefix from the base; at the
higher median it latches `r2` and releases `r2` alone; at the large coin no rung covers and the latch and floor stay.
Node 1 finalizes `r1`, where node 2's partial gives it two signers, and not `r2`, which only it signed. On a ladder of
the base alone the same reads release the base at step 7 and nothing at step 14, which is what those fire passes
withheld. The ladder's book (`Exhibits.Integrated.ibook`) is the run's at every coin the run reads
(`Exhibits.Integrated.ibook_agrees`) and adds the rungs' outputs.

**The composer on the run.** `Exhibits.Integrated.cbSched` runs the same arming at an instant whose large coin is an
immature coinbase confirmed at height 4, then moves the chain to tip 103. The composer reads each of node 1's
observations, with the run's guards and book and the node's authorized set (`Exhibits.Integrated.vaultAt`), and the
evidence `Exhibits.Integrated.cbPass`. The run's guards here give each outpoint the creator the evidence names
(`Exhibits.Integrated.csw`: coin 9 from the coinbase transaction 8, at height 4 on the backend), and are otherwise
section 14's. At the first it refuses the spend with `I` = 1 000 000 and clearing height 103,
before any request exists, while the node's verdict at the same read counts the coinbase, fails the Escape at coverage
and withholds it, as `WTC-6` and `DUR-22` require. At tip 103 the composer's pass is accepted and composes a spend of
both coins, which covers at that read. The Escape already registered still fails coverage there and no Escape partial
is in the inventory: the accepted pass is a new request, and nothing says it is signed, sent or included.

**What the run carries.** On these runs: checked request data to
registration: `Exhibits.EndToEnd.coerced_checked`, by section 14's equal trace, and with the ladder
`Exhibits.RungIngress.rung_run_checked`. Registration responses to the observer:
section 11's walks over this run's arming steps, now with one assembly check in both families. Release permission to
the partial effect and the inventory: `Recovery.no_premature_exposure`, and for the ladder `Ladder.inventory_provenance`
on a run whose reads are the composed run's. No ladder pass of a refined execution queues a partial
(`PreRelease.ladder_releases_nothing`); on the ladder-aware run the partials a ladder pass queues, the rungs' and,
since `bps-xmq1.2`, a base not yet released, are `RungRelease.inventory_provenance`'s third alternative
(`RungRelease.EmittedRung`). Per-input deliveries to the held set: `Federation.held` in the class check
(`Assembly.checkOf`), and for a rung `RungIngress.held` on the composed run (`Exhibits.RungIngress.rung_held_on_run`)
beside `Ladder.held` on `Ladder`'s own run. Backend and exact-size checks to assembly: `Assembly.of_composed`, and for a rung `RungAssembly.assemble_sound`.
Current-state authorization to submission: `Assembly.composed_submitted`, and for a rung `RungAssembly.sent_in_order`. Inclusion: the explicit chain step. The Hot
ledger and its commitment-keyed accounting: section 14, unchanged.

**Observational compatibility.** The class check restricts which assemblies a run admits and changes no response,
work marker or addressed effect of any step. It reads nothing `Silence.pubNode` erases (`Assembly.guard_pub`), so it
adds no observation the walks do not cover. The ladder's run is its own and adds no step to the walks.

**Controls.** No new control. Five existing ones now also fail exhibits of this section: the two `DUR-13` T-clamp
plants, which move the coerced arming, fail `Exhibits.Integrated.clawback_walk_guard` and
`Exhibits.Integrated.ladder_on_run`; the plant that omits `I` from the additional check, the one that makes maturity
strict and the fire pass releasing past the verdict fail `Exhibits.Integrated.immature_then_accepted`.

**Integration failures and their class.** One, being repaired. On a ladder of the base alone the kernel's fire pass
and the ladder's pass agree (`Ladder.fire_release`). With rungs above the base the composed run could not carry them:
the kernel's candidate had one transaction, so a rung that an honest node's pass releases under `DUR-27` had no partial
effect, inventory row, delivery or possession on the composed run, and the kernel releases the base by section 13's
check, where `DUR-26`'s selection over the whole ladder may release nothing. That is the second class: the
representation excludes legal executions, and its repair is to give the kernel's candidate its ladder. The kernel's
ladder pass below is the first part of that repair: the kernel's candidate now holds its rungs, and a ladder pass
queues the partials of the rungs its step lists. No ladder pass of a `PreRelease.Execution` queues a partial
(`PreRelease.ladder_releases_nothing`), and on a federation execution checked by `Ingress.check`
(`Ingress.CheckedTrace`) none of an honest node's queues a rung's partial, and one listing rung 0 queues only the
base's row, since that check hands the kernel no rung (`Ingress.resident_no_rungs` with `Kernel.ladderPass_no_rungs`
and `Kernel.ladderPass_no_rungs_base`); the exhibits that queue rung partials start from a state with the rungs
written in (`Exhibits.LadderPass.withRungs`). The ladder-aware run below is the second part: it binds a ladder pass's release to `Ladder.release` at
the run's read (`RungRelease.releaseOk`), and the fire pass over the whole ladder below is the third: it withholds an
Escape's base where its ladder refuses it (`LadderRelease.releaseOk`). Checked ingress that registers the rungs and
possession over them below are the fourth: on a reachable run through that ingress a rung is released, delivered and
counted in the receiving node's possession (`Exhibits.RungIngress.rung_held_on_run`). A rung's assembly and send below are
the fifth: on the layer over that run a node finalizes a rung over its possession, assembles it and sends it
(`Exhibits.RungAssembly.rung_sent_on_run`). No failure of the third class was found. The first-class failures on these runs stay section 14's
(`Exhibits.CommonRun.old_history_not_refined`) and section 17's (`Exhibits.Assembly.hot_old_broader`).

**The old boundary that changed.** Sections 15, 16 and 17 proved their results over instants and reads supplied to each
call, and section 14 left the ladder, the composer and the class checks off its run. The class checks and the send's
re-authorization now hold on the composed run (`Assembly.of_composed`), the ladder's read is the fire pass's
(`Ladder.readOf`) and agrees with the kernel's verdict on a ladder of the base alone, and both the ladder's passes and
the composer read the instants of one composed run.

**The kernel's ladder pass.** The third part of `bps-9oab.8`, base `90e8cf4`: `Kernel.Event.ladderPass`, beside the fire
pass, with no change to the fire pass, its verdict or any `Kernel.firePass_*` statement. Requirements read: `DUR-9`,
`DUR-10`, `DUR-19`, `DUR-21`, `DUR-27`, `NCH-23`, `SPN-36`, `SPN-38`. No protocol, ADR decision or guard value changes.

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| The kernel's candidate holds its ladder | `SPN-36` | `Kernel.Cand.above`, `Kernel.Cand.baseSig`, `Kernel.Cand.track`, `Kernel.Cand.ladder` | The rungs above the base with their user-signature hashes, registration-owned (`Kernel.born` keeps them and starts the latch and floor fresh); empty for a claw-back and for every candidate `Ingress.check` hands over |
| The ladder pass releases what its step lists | `DUR-27` | `Kernel.ladderPass`, `Kernel.ladderAt`, `Kernel.rungEffects`, `Kernel.ladderPass_effect` | Every rule value, environment and node: for an Escape-role candidate that is not hot and that the fire pass's due and `DUR-10` tests admit, the release `Env.ladder` lists under its id is its new latch and floor, and each listed rung above the base is queued once per input on that input's message, not hot. Since `bps-xmq1.2` a listed base queues the base's row when the candidate is not yet released and marks it released (`Kernel.baseEffects`, section 26); an index past the ladder queues nothing; under `Kernel.PoisonGate.asserted` (the current rules) a poisoned node releases nothing and forces Lockdown; under `Kernel.PoisonGate.byLockOrder` the pass does not test poisoning. What the list holds is an input, as `Env.withheld` is |
| Nothing listed, nothing released | `DUR-27` | `Kernel.ladderPass_nothing`, `Kernel.ladderPass_no_rungs`, `Kernel.ladderPass_no_rungs_base` | An empty `Env.ladder`: every candidate unchanged and no partial; candidates with no rung: no partial when no listing contains rung 0, and otherwise only base rows of candidates not yet released whose release lists rung 0 |
| The base-only refinement | `DUR-21` | `PreRelease.releaseOk`, `PreRelease.ladder_releases_nothing` | `PreRelease.Execution` admits a ladder pass only when it lists nothing, so its ladder passes queue nothing and change no candidate; sections 13 and 14 hold as before on every history with no ladder pass, and over the new alphabet only by excluding every listed release |
| A run checked by `Ingress.check` carries no rung | `DUR-8` | `Ingress.resident_no_rungs`, `Ingress.cand_above_origin` | Every honest node's candidates, at every state of a federation execution whose acceptances and claw-backs are checked: `Ingress.cand` and `Ingress.checkClawback` hand over no rung and no step adds one. So `Ingress.hot_binding` and `Ingress.no_exposed_quorum` keep their statements |
| SILENCE through the ladder pass | `DUR-1` | `Silence.ladderPass_pub` | Inside the walk, with the fire pass's premises: the per-candidate test factors through the projection (`Silence.release_factor`) and the rungs, latch and floor are public, so two coupled nodes write the same projection and queue the same partials |

**Statements changed, old and new.** Each changed statement says what it said before on every history with no ladder
pass; the old form is kept under a `_pre` name, proved from the new one or, for `Ingress.queued_cand_pre`, by the old
proof.
- `PreRelease.lift_safety` (`DUR-19`): new premise `hlad`, every ladder pass of the history lists nothing
  (`env.ladder = []`). The ground is compatibility with the old alphabet: no history the old statement covered takes a
  ladder pass, so the premise holds on each of them, and the old premise `hfire`, an exact equality on the fire pass's
  withheld list, does not reach the new event. The premise says the pass lists nothing, which is stronger than that it
  releases nothing: it also excludes a pass that lists a release and queues no partial
  (`Exhibits.LadderPass.base_only`), and such a pass can still write the latch and floor it lists: outside the
  asserted poisoned-node branch, for a non-hot Escape-role candidate with a matching entry that is due and passes
  `Kernel.releaseAuthorized` (`Kernel.ladderAt`). Old form:
  `PreRelease.lift_safety_pre`, with the premise that the history takes no ladder pass.
- `Assembly.lift_safety` (`DUR-19`): the same premise, since it lifts `PreRelease.lift_safety` through the class check.
  Old form: `Assembly.lift_safety_pre`.
- `PreRelease.releaseOk_lift`: the same premise for one step. Old form: `PreRelease.releaseOk_lift_pre`.
- `PreRelease.queue_only_firePass`: old conclusion `e = .firePass`; new `e = .firePass ∨ (e = .ladderPass ∧
  env.ladder ≠ [])`. Old form: `PreRelease.queue_only_firePass_pre`, at a step that is not a ladder pass.
  `PreRelease.inventory_provenance` keeps its statement: the refinement's ladder passes list nothing.
- `Ingress.queued_cand`: old conclusion, a queued input-0 row is a resident candidate's input-0 message with its
  class; new, that or the input-0 message of a rung above the base that a resident candidate holds, not hot. The old
  form fails at a ladder pass (`Exhibits.LadderPass.rung_not_base`). Old form: `Ingress.queued_cand_pre`, at a step
  that is not a ladder pass.

**Exhibits.** `Exhibits.LadderPass.rung_rows`: at node 1's state at step 7 of `Exhibits.Integrated.lsched`, where the
Escape is due and the fire pass releases its base, with two rungs written above the base, one spending two inputs, a
ladder pass listing rungs 0, 1 and 2 queues one partial per input of each rung above the base and, since
`bps-xmq1.2`, first the base's partial, the Escape not being released yet in that state; the fan-out adds nothing to
them, and the latch and floor become the listed ones. `Exhibits.LadderPass.nothing_listed`:
the fire pass's environment lists nothing and the pass changes nothing; a release listed for the Escape before it is
due, at step 4, queues nothing. `Exhibits.LadderPass.base_only`: on the composed run itself, whose Escape came through
checked ingress, a ladder pass listing every rung above the base queues nothing, one listing the base as well queues
the base's partial alone (since `bps-xmq1.2`), and the refinement admits one only when it lists nothing. `Exhibits.LadderPass.rung_not_base`: the counterexample to the old form of `Ingress.queued_cand`.

**The ladder-aware run.** The fourth part of `bps-9oab.8`, base `41ab1be`: `BtcPolicy.RungRelease`, a refinement of the
sweep run beside `PreRelease`, with no change to any existing statement. Requirements read: `DUR-21`, `DUR-26`, `DUR-27`,
`DUR-30`, `WTC-15`, `SPN-38`. No protocol, ADR decision or guard value changes. The backend's instant now reports each
block's median feerate (`Sweep.Backend.medians`), read only here.

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| The median a pass reads | `DUR-30` | `RungRelease.medianOf` | The median of the block at the anchor of the observed instant's tip; none reported is `DUR-30`'s no pressure. The backend's report of it (`WTC-15`) is the instant's, as its confirmed coins are |
| The release a ladder pass must list | `DUR-27` | `RungRelease.readAt`, `RungRelease.entry`, `RungRelease.listed`, `RungRelease.releaseOk` | A ladder pass is admitted only when its `Env.ladder` is, for each Escape-role candidate of the acting node whose release names a rung, `Ladder.release` at that node's `Ladder.readOf` in the pass's state and history, at the observation's median, with every Escape's retained rungs in the read (`RungRelease.rungsOf`, so `DUR-22`'s pass leaves out every resident rung) and the rungs the candidate retains (`Kernel.Cand.above`) under its own id and its own latch and floor (`Kernel.Cand.track`); a list naming a release only where the node's Escape-role ids are distinct, which `Kernel.ids_nodup` gives under `Kernel.Rules.registration = .preserve`. A fire pass carries `PreRelease.failing` as before |
| The relation to the base's refinement | `DUR-21` | `RungRelease.to_pre`, `RungRelease.pre_iff`, `RungRelease.inventory_provenance_quiet` | A run whose ladder passes list nothing is a `PreRelease.Execution`; over a history whose ladder passes are taken where the computed release names no rung (`RungRelease.Quiet`) the two refinements are one, and the inventory result is `PreRelease.inventory_provenance`'s |
| Rung origin | `DUR-27` | `RungRelease.rung_origin`, `RungRelease.ladderAt_own`, `RungRelease.rung_authorized` | Every row an honest ladder pass adds is, for an Escape-role candidate of that node, not hot, due and `DUR-10`-authorized, under its commitment and listed in that candidate's own release, a rung above the base that the candidate retains, on that rung's message at the row's input, or, since `bps-xmq1.2`, the base on the candidate's own transaction at the row's input, with rung 0 listed and the candidate not yet released. For a rung above the base, its read had an observation, its verdict released a rung at or above this one, and this rung was admissible at that attempt. The kernel reads each candidate's own entry. A rung sharing the base's txid is expanded over the base's inputs by `Federation.others`, on that txid's messages |
| A refused rung | `DUR-27` | `RungRelease.refused_rung` | Every row the pass adds under an Escape-role candidate's commitment releases a rung index other than one above the base that candidate's own predicate refuses at its read: a rung above the base at another index or, since `bps-xmq1.2`, the base, with rung 0 listed in its release. Rungs are told apart by index: two rungs sharing a txid share their messages, which the theorem does not separate |
| Availability | `DUR-27` | `RungRelease.ladder_available` | At an honest node with distinct Escape-role ids, a ladder pass carrying the computed release is admitted whatever the environment's other fields |
| The inventory | `DUR-21` | `RungRelease.inventory_provenance`, `RungRelease.EmittedRung`, `RungRelease.no_premature_exposure`, `RungRelease.recovery_no_premature_exposure` | Every row names an extracted signer, or an honest signer that emitted it at a fire pass past the base's verdict (`PreRelease.Emitted`, unchanged) or at a ladder pass as a rung its candidate's own release listed, the base included since `bps-xmq1.2`; a signer outside the cumulative extracted set drops the first. On the composed run with custody, under `RungRelease.Checked` with the run's guards |

`PreRelease.inventory_provenance`, `PreRelease.no_premature_exposure` and `Recovery.no_premature_exposure` keep their
statements and their domain: they are the base's results over the base's refinement, which still excludes every listed
release. The ladder-aware results are new theorems beside them; base rows a fire pass emits keep their rung-0 verdict.

**Exhibits.** `Exhibits.RungRelease.rung_on_run`: section 14's coerced arming with the Escape registered with both
rungs of section 16 above its base (`Exhibits.RungRelease.esR`, at `Kernel.accept`), then node 1's ladder passes at the
vault with a median of 100, at the vault with a median of 200, and at the large coin, each fire pass and ladder pass
carrying the value computed at its own state and history (`RungRelease.fill`). It is a legal run of the refinement
(`Exhibits.RungRelease.rung_run_execution`). At the first ladder pass the computed release latches `r1` and releases
`r1`, the fire pass having released the base and, since `bps-xmq1.2`, moved the floor to 1; at the second it latches `r2` and releases `r2` alone. The inventory under the Escape's
commitment is the two base partials of the fire passes and node 1's partials on `r1` and `r2`, none hot, and node 1's
Escape ends at latch 2 and floor 3. The base's refinement does not admit the run. `Exhibits.RungRelease.refused_rung_on_run`:
at the large coin node 1's predicate admits no rung, the computed release lists nothing, and a ladder pass listing
`r2` at the latch and floor it holds is refused.

**Controls.** One new: making `RungRelease.releaseOk` admit every ladder pass fails `Exhibits.RungRelease.refused_rung_on_run`
alone, with `RungRelease.escape_nodup`, `RungRelease.ladderAt_own` and `RungRelease.pre_iff` stubbed, whose proofs read the
check. Three existing ones now also reach this part: the two `DUR-13` T-clamp plants, which move the coerced arming,
also fail `Exhibits.RungRelease.rung_on_run`, so each count rises by one; the plant that admits a forged partial under
any signer also stubs `RungRelease.inventory_provenance`, whose proof reads that guard as
`PreRelease.inventory_provenance`'s does.

**An integration failure found.** The second class, repaired by the next part (the fire pass over the whole
ladder): the fire pass judges an Escape with rungs by
the base alone (`PreRelease.failing`), while `DUR-21` establishes admissibility over the whole ladder before any partial
of it. Where the ladder's attempt fails and the base's own passes, as when the selected rung's ancestry fails, the
fire pass releases a base partial that `DUR-21` withholds. The model's honest exposure is then larger than the
protocol's, so no safety result is overstated by it, but the base rows' verdict is not `DUR-21`'s for an Escape with
rungs. The requirements do not conflict: an inadmissible base is not a failed step, and `DUR-27` releases from the
lowest admissible rung.

**Remaining exclusions.**
- Which release a ladder pass lists is checked on the ladder-aware run (`RungRelease.releaseOk`), not on
  `PreRelease`'s or `Assembly`'s: a rung's possession and finalization run on `Ladder`'s own run, bound to the
  composed run by its reads and not by its inventory or possession, and a rung's assembly is `Assembly.rungCheck` over
  those reads (section 17). `Ingress.check` hands the kernel no rung, so the exhibits register the rungs at
  `Kernel.accept` or write them into the state; `RungIngress.check`'s acceptance is that registration (the part on
  checked ingress below).
- The base's refinement and its results, `Recovery.no_premature_exposure` included, establish no `DUR-21`
  authorization for a rung release: they admit only ladder passes that list nothing. The ladder-aware results do, for
  the rung's own release, and `Exhibits.RungIngress.rung_run_checked` puts this part's run through checked ingress.
- On this run the fire pass judges an Escape with rungs by the base alone (the integration failure above); the
  next part's run does not.
- A resident rung's replacement: when this part landed, `Sweep.authorizedAt` collected the registry's base txids
  alone, so once a rung was resident a higher rung's selection read it as the replacement of an unauthorized resident
  (`Ladder.replacesOf`) and its ancestry failed, and the exhibit's mempool stays empty. Section 22 collects every
  retained rung, and `Exhibits.AcceptedSet.lower_to_higher` replaces a resident rung.
- On a run checked by `Ingress.check` a ladder pass queues no partial (`Ingress.resident_no_rungs` with `Kernel.ladderPass_no_rungs`),
  but it is not inert: outside the asserted poisoned-node branch it can write the listed latch and floor of a non-hot
  Escape-role candidate with a matching entry that is due and passes `Kernel.releaseAuthorized` (`Kernel.ladderAt`),
  and under `Kernel.PoisonGate.asserted` a poisoned node instead forces Lockdown. `Kernel.Cand.track` quotes `SPN-36`'s "monotone", and nothing on the composed run
  enforces or proves it.
- On `Ladder`'s own run the median reading and the rungs each node retains are supplied to each pass; on the
  ladder-aware run they are the observation's and the candidate's.
- The composer is the Operator's program, beside the run: it reads the run's instants and composes no request the run
  then registers.
- SILENCE on the refined run: one instant, authorized set, claw-back list and possession in both families is the premise
  `PreRelease.failingAt_pub` and `Assembly.guard_pub` take, and section 10's stop at node 1's first fire pass remains.
- The observed instant's freshness, `OPR-82`'s header checks (`Coinbase.Creating.active`), each transaction's legacy
  length and each outpoint's value, the backend's package verdict, and no runtime or deployment result.

**The fire pass over the whole ladder.** The fifth part of `bps-9oab.8`, base `7a0bbaf`: `BtcPolicy.LadderRelease`, a
refinement of the sweep run beside `RungRelease`, with no change to any existing statement. It repairs the integration
failure above. Requirements read: `DUR-21`, `DUR-26`, `DUR-27`. No protocol, ADR decision or guard value changes.
`Kernel.firePass` and its results are unchanged: the verdict stays the step's input there.

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| The verdict a fire pass must carry | `DUR-21` | `LadderRelease.baseOk`, `LadderRelease.refuses`, `LadderRelease.withheldAt`, `LadderRelease.releaseOk` | A fire pass is admitted only when its `Env.withheld` lists the ids of the acting node's Escape-role candidates whose base's verdict fails, as `PreRelease.failing` reads it, or that retain rungs above the base and whose ladder, at the candidate's own read (`RungRelease.readAt`) and latch, has no observation, does not release a rung, or refuses the base at that attempt; since `bps-xmq1.2` also only when its `Kernel.Env.starved` is `LadderRelease.starvedAt` (section 26). A ladder pass carries `RungRelease.ladderOk` |
| The relation to the earlier refinements | `DUR-21` | `LadderRelease.failing_sub`, `LadderRelease.withheldAt_bare`, `LadderRelease.rung_iff`, `LadderRelease.admits_ladder`, `LadderRelease.EmittedBase.pre` | Every id the base's verdict withholds is withheld here; where the acting node's Escape-role candidates retain no rung the two verdicts are one, and over a history whose fire passes are all taken there (`LadderRelease.Bare`) and, since `bps-xmq1.2`, carry the account (`LadderRelease.AccountBound`) the run is exactly `RungRelease`'s, a run here being one there without the second premise (`LadderRelease.to_rung`); a ladder pass admitted here is admitted there; a base row emitted here carries `PreRelease.Emitted`'s rung-0 verdict |
| Base origin | `DUR-21` | `LadderRelease.base_origin`, `LadderRelease.baseOk_iff` | Every row an honest fire pass adds is a released candidate's, on its transaction's message at the row's input, under its commitment; for an Escape-role candidate the base's verdict released rung 0 and, when it retains rungs, the ladder's verdict at its own read and latch released a rung, with an observation and the base admissible at that attempt. No premise that the release was authorized |
| A refused ladder | `DUR-21` | `LadderRelease.refused_base` | At an admitted fire pass, for an Escape-role candidate that retains rungs and whose ladder refuses its base, every row the pass adds under its commitment is a candidate's that is not in the Escape role, such as the spend sharing the commitment id |
| Availability | `DUR-21` | `LadderRelease.fire_available` | At an honest node a fire pass carrying the computed verdict and, since `bps-xmq1.2`, the computed account (`LadderRelease.starvedAt`) is admitted whatever the environment's other fields |
| The inventory | `DUR-21` | `LadderRelease.inventory_provenance`, `LadderRelease.EmittedBase`, `LadderRelease.no_premature_exposure`, `LadderRelease.recovery_no_premature_exposure` | `RungRelease`'s alternatives with the fire pass's strengthened to `LadderRelease.EmittedBase`; on the composed run with custody under `LadderRelease.Checked` with the run's guards |

`RungRelease`'s results keep their statements and domain; the results here are new theorems beside them. Base rows keep
their rung-0 verdict and gain the ladder's. `bps-xmq1.2` later widened `RungRelease.rung_origin` and
`RungRelease.refused_rung` (section 26).

**Exhibits.** `Exhibits.LadderRelease.base_withheld_on_run`: nodes 1 and 2 take the coerced request with the Escape
retaining both rungs and arm; node 2 takes a ladder pass at the vault with a median of 100 before its first fire pass,
which latches `r1` and queues `r1`'s partial and, since `bps-xmq1.2`, the base's, marking the base released; a second
coin of 450 000 confirms and node 2 fires reading it. There the
base is admissible and `r1` is not: the base's verdict withholds nothing, the ladder's selection fails at the latch
(`PreRelease.Stage.latched`), and the verdict over the whole ladder withholds the Escape, so the inventory under its
commitment holds node 2's base and `r1` partials, both from its ladder pass. On the same history `RungRelease`'s
refinement fires with nothing withheld and its inventory gains no second base partial, the base being released; that
fire pass is refused here, so on this history the two refinements differ in admission alone. It is a legal run of the
refinement (`Exhibits.LadderRelease.base_run_execution`). `Exhibits.LadderRelease.base_on_run`: the previous part's
schedule (`Exhibits.RungRelease.rung_on_run`), whose fire passes release both base partials, is a legal run here too.

**Controls.** One new: dropping the ladder's disjunct from `LadderRelease.refuses` fails
`Exhibits.LadderRelease.base_withheld_on_run` alone, with `LadderRelease.base_origin` and `LadderRelease.refused_base`
stubbed, whose proofs read the disjunct. Six existing ones now also reach this part: the plant whose fire pass releases
past the pre-release verdict, the plant whose selection ignores the latch and the two `DUR-13` T-clamp plants, which
move the coerced arming, also fail that exhibit, so each count rises by one; the plant that admits every ladder pass also stubs `LadderRelease.releaseOk_iff_bare`, whose ladder case reads
`RungRelease.releaseOk`; and the plant that admits a forged partial under any signer also stubs
`LadderRelease.inventory_provenance`, whose proof reads that guard as `RungRelease.inventory_provenance`'s does.
Since `bps-xmq1.2` the plant whose fire pass releases past the pre-release verdict no longer fails that exhibit, since
node 2's ladder pass now sends the base before the fire pass (section 26).

**Remaining exclusions.**
- The base's release is the kernel's `released` bit, made once. When this part landed it was not tied to `SPN-38`'s
  cursor, and a ladder pass's release named the base without queueing it (`Kernel.rungEffects`); since `bps-xmq1.2`
  the fire pass here carries `SPN-38`'s account and a ladder pass listing rung 0 queues the base (section 26).
- `Ingress.check` hands the kernel no rung, so the exhibit registers the rungs at `Kernel.accept`, as `RungIngress.check`
  registers them (the next part); a rung's assembly and send are not on this run.
- The earlier part's other exclusions stand.

**Checked ingress with the ladder, and possession over it.** The sixth part of `bps-9oab.8`, base `295b1ac`:
`BtcPolicy.RungIngress`, beside `BtcPolicy.Ingress` and `Federation.held`, with no change to any existing statement.
`Ingress.check`, `Ingress.CheckedTrace`, `Ingress.resident_no_rungs`, `Ingress.hot_binding`,
`Ingress.no_exposed_quorum`, `Federation.storable` and `Federation.held` keep their statements and their domain.
Requirements read: `SPN-27`, `SPN-32`, `SPN-36`, `CHN-29`, `NCH-24`, `DUR-8`, `DUR-28`. No protocol, ADR decision or
guard value changes.

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| Checked ingress registers the ladder | `SPN-32` | `RungIngress.check`, `RungIngress.withLadder`, `RungIngress.rung`, `RungIngress.check_accepted`, `RungIngress.check_other` | A SpendRequest whose Escape and rungs each carry a supplied user-signature hash (`RungIngress.Signed`, `CHN-29`): `Ingress.check` on the request without the hashes, and on acceptance the Escape's candidate with each rung's transaction (`Ingress.tx`) and hash in the request's order, and the base's hash. Every other verdict is `Ingress.check`'s |
| What an acceptance carries | `SPN-27` | `RungIngress.accepted_validates`, `RungIngress.accepted_rungs`, `RungIngress.accepted_classed` | `Ingress.check` accepted the plain request with the same spend; at most three rungs, each admissible and through gate 25, so each is the transaction of an admissible escape-class member; the spend retains no rung |
| The relation to `Ingress.check` | `SPN-32` | `RungIngress.check_strip`, `RungIngress.check_ofPlain` | Dropping the ladder from an accepted Escape gives `Ingress.check`'s acceptance; a request with no rung and the base hash 0 is checked exactly as before |
| A checked run with rungs | `DUR-8` | `RungIngress.CheckedTrace`, `RungIngress.resident_classed`, `RungIngress.step_classed` | Every federation execution whose honest acceptances are this check's and whose claw-backs are checked: every resident candidate of an honest node, at every state, is classed and every rung it retains is escape-class |
| The message binding with rungs | `DUR-8` | `RungIngress.hot_binding`, `RungIngress.no_exposed_quorum` | The same executions with a collision-free transaction identity: `Federation.HotBinding` for an admissible hot-class member's input-0 message, through `Ingress.queued_cand`'s rung alternative; `Federation.no_exposed_quorum` with those premises in place of the binding. What stays: `hr`, `noNormal`, `bound` |
| Possession over the ladder | `DUR-28` | `RungIngress.ownSigs`, `RungIngress.storable`, `RungIngress.held`, `RungIngress.held_origin` | The node's own signature on every input of every rung it retains and the partials its store took on any of them, the store finding the rung by txid and testing the input's range, kept while their candidate stays resident; on every federation execution each signature is the node's own or a partial of the inventory. A rung's count reads only its own transaction's records (`Ladder.quorum_own_rung`) |
| The relation to `Federation.held` | `DUR-28` | `RungIngress.held_sub`, `RungIngress.held_bare`, `RungIngress.held_plain` | It contains `Federation.held`; it equals it where no candidate retains a rung at the end or at any frame of the node's history, so at every honest node of every execution checked by `Ingress.check` |

**Exhibits.** `Exhibits.RungIngress.ladder_registered`: the check accepts `Exhibits.Ladder.reqL` with the base's hash 0
and the rungs' 11 and 12, giving `req0`'s spend and the Escape `Exhibits.RungRelease.esR`, the very candidate the
earlier rung runs register at `Kernel.accept`; a rung missing `CHN-15`'s sequence refuses the request, and with no
rung the check accepts `req0`'s pair as `Ingress.check` does. `Exhibits.RungIngress.rung_held_on_run`:
`Exhibits.RungRelease.rung_on_run`'s schedule with node 1's `r1` partial delivered to node 2 at the end is a legal
run of the fire pass over the whole ladder, its acceptances are this check's, and node 2's Escape retains both rungs,
so `Ingress.CheckedTrace` cannot hold of it. Node 2 then holds two signers on `r1`'s input, its own and node 1's,
which is `DUR-28`'s quorum at a threshold of 2 over its possession on the ladder; `Federation.held` holds no `r1`
record there; on `r2` node 2 holds only its own signature; a partial on a rung it does not retain is not stored.
`Exhibits.RungIngress.rung_run_checked` and `Exhibits.RungIngress.rung_run_hot_binding` instantiate
`RungIngress.CheckedTrace` and `RungIngress.hot_binding` on that run.

**Controls.** One new: a store test that reads a candidate's base alone fails `Exhibits.RungIngress.rung_held_on_run`
alone, with nothing stubbed. Two existing ones now also reach this part: the two `DUR-13` T-clamp plants, which move
the coerced arming, also fail `Exhibits.RungIngress.rung_held_on_run`, so each count rises by one.

**Remaining exclusions.**
- Of `NCH-24`'s store test, `RungIngress.storable` keeps what `Federation.storable` keeps, "the rung is found by txid"
  and the input's range, over the ladder. It does not test the signer's range: a partial forged under an extracted
  key outside the key set is stored, and only the count's key filter (`Authority.signers`) drops it. It does not read
  the candidate's expiry, so a partial can be stored against an expired candidate not yet pruned.
- `NCH-24`'s "the user-signature hash matches": a partial row (`Kernel.Exp`) carries no user-signature hash, so
  `RungIngress.storable` does not compare one, and two nodes retaining one rung txid under different hashes store
  each other's partials on it. The comparison is `Ladder.stores`', on `Ladder`'s own run. The hash itself is supplied
  with the request and not computed from the user's signatures, which the decoded members do not carry. Which way
  this over-approximates is recorded with the eighth part below.
- `SPN-32`'s "The resident Escape MUST also have the same **ordered rung txids**, including the empty list" on a
  repeat: at this part `Kernel.pairAdmits` compared a resident's transaction, class, expiry and pair, not its rungs,
  so a repeat whose rungs differed from the resident Escape's was retained as compatible, with an accepted Carrier
  that may open and an `Accepted` response, where `SPN-32` refuses it as a conflicting resident commitment. The
  eighth part below repairs it.
- The kernel's own store (`Kernel.receivePartial`, `Kernel.Cand.heldSigners`) and the assembly's possession
  (`Assembly.checkOf` over `Federation.held`) read the base alone. A rung's assembly and send are the next part's layer
  (`BtcPolicy.RungAssembly`).
- `CHN-14`–`CHN-16`'s relations between the rungs are not checked, as in `BtcPolicy.Ingress`.

**A rung's assembly and send.** The seventh part of `bps-9oab.8`, base `ae313a6`: `BtcPolicy.RungAssembly`, a
refinement layer over `LadderRelease`'s run, as `BtcPolicy.Sweep` and `BtcPolicy.Recovery` are layers over the
federation and the sweep. It is not a new model beside the existing modules: its state is the composed sweep state with
the rungs each node assembled and sent, its sweep steps are admitted exactly as `LadderRelease.admits` admits them, and
it adds no kernel event. No existing statement changes. Requirements read: `DUR-28`, `DUR-29`, `SPN-39`, `WTC-24`,
`WTC-25`, `WTC-26`, `DUR-10`, `SPN-38`. No protocol, ADR decision or guard value changes.

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| The layer | `DUR-29` | `RungAssembly.State`, `RungAssembly.Step`, `RungAssembly.admits`, `RungAssembly.apply`, `RungAssembly.Execution`, `RungAssembly.apply_sw` | A step of the composed sweep, as `LadderRelease.admits` admits it, or at an honest node a rung's assembly or send, each acting on the node's first Escape-role resident under the commitment id (`RungAssembly.escapeAt`). A rung step changes nothing of the sweep state, the kernel's candidates included |
| The relation to `LadderRelease` | `DUR-29` | `RungAssembly.to_ladder`, `RungAssembly.of_ladder` | Forgetting the rung steps leaves a `LadderRelease.Execution`, so its results, `RungIngress`'s, `Sweep`'s and the kernel's hold of every run of the layer; every `LadderRelease.Execution` is a run of the layer with no rung step |
| A rung's assembly | `DUR-28`, `DUR-29` | `RungAssembly.finalAt`, `RungAssembly.assembleOk`, `RungAssembly.assemble_sound`, `RungAssembly.finalize_above` | An observation, and the rung index is `Ladder.finalize` over the node's possession on the ladder (`RungIngress.held`) at the Escape's own latch; the rung passes `Assembly.rungCheck` at the node's own read (`RungRelease.readAt`). Established: the rung is at or below the latch, its own transaction has `t` distinct signers on every input among the records on that transaction alone (`Ladder.quorum_own_rung`), no rung above it at or below the latch has that quorum, and it is covered at the ladder's pass, meets the floor at its exact finalized vsize, has `WTC-24`'s admitted ancestry as a replacement of the resident lower rung if any, and the backend accepts its package |
| Assembled rungs and their possession | `DUR-28` | `RungAssembly.AssembledRung`, `RungAssembly.assembled_origin`, `RungAssembly.assembled_possession` | Every recorded assembly is an honest node's admitted assembly earlier in the history; every record in the assembling node's possession there is its own signature or a partial of the inventory, with the same message, input and signer (`RungIngress.held_origin`) |
| A rung's send | `DUR-29` | `RungAssembly.sendOk`, `RungAssembly.sendOk_iff`, `RungAssembly.sent_in_order` | Every rung a node sent, by txid, was sent at a step whose own state and instant find its Escape `Kernel.due` and `Kernel.releaseAuthorized`, `DUR-29`'s re-authorization as `Kernel.send` reads it under `Kernel.Reauth.beforeSend`, after an earlier admitted assembly of the same txid by the same node. The send reads no backend |

**Exhibits.** `Exhibits.RungAssembly.rung_sent_on_run`: `Exhibits.RungIngress.runD`'s run, whose acceptances are
`RungIngress.check`'s, goes on: the truth returns to the vault at a median of 100, node 2 reads it and its ladder pass
latches `r1` and queues node 2's `r1` partial, which reaches node 1; node 1 reads the vault. There node 1's Escape is
at latch 2 and its finalization is rung 1: `r1` has two signers in its possession, its own and node 2's partial, and
`r2` has its own alone. The assembly of `r1` passes `Assembly.rungCheck` and one of `r2` is refused; a send before the
assembly is refused. After it, the send at the fire pass's instant is admitted, and a send past the Escape's window
and a send of `r2`, never assembled, are refused. Node 1 has assembled and sent `r1` alone, and no candidate of node 1
carries the kernel's broadcast or package bit. `Exhibits.RungAssembly.rung_sent_execution`,
`Exhibits.RungAssembly.rung_sent_checked` and `Exhibits.RungAssembly.rung_sent_in_order` put the run in the layer,
through `RungIngress.CheckedTrace`, and instantiate `RungAssembly.sent_in_order` on it. One rung thus goes from checked
ingress through release, delivery, possession and assembly to its send on the composed run.

**Controls.** One new: a rung's send that drops its re-authorization fails `Exhibits.RungAssembly.rung_sent_on_run`
alone, with `RungAssembly.sent_in_order` and `RungAssembly.sendOk_iff` stubbed, whose proofs read it. The two `DUR-13`
T-clamp plants, which move the coerced arming, also fail `Exhibits.RungAssembly.rung_sent_on_run`, so each count rises
by one, and so does the store test that reads a candidate's base alone, whose count becomes two.

**Remaining exclusions.**
- The kernel does not see a rung's step: a rung's assembly sets no `Kernel.Cand.packageOk`, and its send sets no
  `Kernel.Cand.broadcast` and adds no `Kernel.Effect.broadcast`. So `Kernel.due`'s "not broadcast" does not stop a
  later send of the same Escape, a rung's or the base's, and `Sweep.submits` and `Recovery.St.sent` do not list a sent
  rung. The layer records the send by txid and nothing confirms or leaves the mempool.
- A rung's assembly does not consume the node's observation, as the sweep's assembly does, so one reading can serve
  two assemblies.
- The rung steps act on the first Escape-role resident under the id; `Kernel.send` takes the first resident under it.
- `Assembly.rungCheck`'s replacement reads `Sweep.authorizedAt`, which collected the registry's base txids alone when
  this part landed, so a resident lower rung read as an unauthorized resident, and the exhibit's mempool stays empty.
  Since section 22 the set holds every retained rung.
- The witness weights and the backend's verdict are supplied, as in section 17, and the earlier parts' exclusions
  stand, the store test's among them; `Kernel.pairAdmits`' comparison is the next part's.

**The rung comparison at registration.** The eighth part of `bps-9oab.8`, base `36151dc`: the definition
`Kernel.pairAdmits` itself changes, which the tracker records on `bps-9oab.8` before this part. `SPN-32` says "The
resident Escape MUST also have the same **ordered rung txids**, including the empty list", "Compare neither PSBT
bytes nor held partials, the rung latch, release floor or `released_through`", and "any immutable mismatch MUST refuse
the whole registration as `PSBT_INCONSISTENT` / `candidate_identity`, leaving every resident untouched". The sentence
came with the dated repair `de452ff` (2026-10-03) that `Kernel.Registration.preserve` records, and since the ladder
part (`f2c77d7`) the kernel's candidate holds the rungs it would compare. Before this part `Kernel.pairAdmits`
compared transaction, class, expiry and pair alone, so on a repeat whose rungs differed from the resident Escape's
`Kernel.accept` retained the pair and staged an accepted Carrier that may open, re-applying the schedule on a hot spend,
and `Silence.respond` answered `Accepted`. Requirements read: `SPN-30`, `SPN-32`, `SPN-34`. No protocol, ADR decision
or guard value changes, and no theorem statement changes.

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| The comparison | `SPN-32` | `Kernel.pairAdmits` | A resident under the Escape's id must also have the request Escape's rung transaction ids, in order, the empty list compared like any other; nothing else of the rungs is read, so other user-signature hashes over the same transactions stay compatible. The spend member and `Kernel.Registration.rebirth` are unchanged. `Kernel.gateFire`, `Kernel.registrationRefusal`, `Kernel.accept` and `Silence.respond` read it, so a repeat that fails it is refused at registration, and gate 27 reads the request's own fire time (`SPN-30`), refusing first where that fails |
| The earlier comparison | `SPN-32` | `Kernel.pairAdmitsPre`, `Kernel.pairAdmits_bare` | The definition before this part, verbatim. The two agree on every rule value and node where neither the request's Escape nor any resident under its id carries a rung |
| On a run checked by `Ingress.check` | `SPN-32` | `Ingress.pairAdmits_checked` | Every federation execution whose honest acceptances and claw-backs are checked (`Ingress.CheckedTrace`): at every honest acceptance step the two comparisons agree, from `Ingress.cand` and `Ingress.resident_no_rungs` |
| SILENCE | `DUR-1` | `Silence.pairAdmits_pub` | Its statement is unchanged; the projection keeps each candidate's rungs (`Silence.pubCand_above`), which its proof now also reads |

**Statements and their meaning.** No statement's text changes, but every statement that reads `Kernel.accept`,
`Kernel.gateFire`, `Kernel.registrationRefusal` or `Silence.respond` over an arbitrary event or node, or over a run
that registers rungs, now describes `SPN-32`'s registration: the kernel, SILENCE, federation, ledger, lifetime,
progress and admission statements, and those over `RungIngress.CheckedTrace`, `RungRelease`, `LadderRelease` and
`RungAssembly` runs. On a repeat whose ordered rung txids differ from the resident Escape's, their transition now takes
`Kernel.accept`'s refusal branch, the same `Kernel.refuse` as a staged refusal, in place of the retained pair and the
accepted Carrier. On every history with no rung, which every run checked by `Ingress.check` is, nothing changes
(`Kernel.pairAdmits_bare`, `Ingress.pairAdmits_checked`). Four statements take `pairAdmits` as a premise, so each now
covers fewer instances, exactly the rung-mismatched repeats; each keeps its old form under a `_pre` name, with
`Kernel.pairAdmitsPre` in the premise:
- `Kernel.pairAdmits_shape`: old form `Kernel.pairAdmits_shape_pre`.
- `Kernel.register_nodup`: old form `Kernel.register_nodup_pre`.
- `Kernel.register_origin`: old form `Kernel.register_origin_pre`.
- `Silence.respond_resident_ignores_fireAt`: old form `Silence.respond_resident_ignores_fireAt_pre`, which also takes
  `Kernel.pairAdmits_bare`'s two premises, no rung on the request's Escape or on a resident under its id. Without them
  the old statement is false of the response: on a rung-mismatched repeat gate 27 reads the request's own fire time,
  and a late one turns `PSBT_INCONSISTENT` into `EXPIRY_TOO_SHORT` (the exhibit below).

**Exhibits.** `Exhibits.RungIngress.repeat_rungs_refused`: node 2 at the end of `Exhibits.RungIngress.runD` retains
`lreq`'s Escape with `r1` then `r2`. Checked ingress accepts `q1`, whose ladder is `r1` alone, with `lreq`'s spend, and
`Exhibits.RungIngress.runR` appends that acceptance at node 2 to `runD`, a legal run of the fire pass over the whole ladder
whose acceptances are this check's (`Exhibits.RungIngress.repeat_run_execution`, `Exhibits.RungIngress.repeat_run_checked`).
The step leaves the registry as it was and stages a Carrier with `(accepted, mayOpen) = (false, false)`; the response is
`PSBT_INCONSISTENT`, where `Kernel.pairAdmitsPre` retained the pair. At the same node the reordered ladder, the empty one
and one with a third rung, whose prefix is the resident's, are refused alike. `q1` with a fire time at the expiry is
`EXPIRY_TOO_SHORT`, while the exact repeat with that fire time reads the resident's and is accepted. A repeat with other
user-signature hashes on the rungs, and one with other hashes on the base and the rungs, are accepted with an accepted
Carrier that may open, as the exact repeat is.

**Controls.** One new: registration that does not compare the rungs, which is `Kernel.pairAdmitsPre`'s body,
fails `Exhibits.RungIngress.repeat_rungs_refused` alone, with `Kernel.pairAdmits_bare` stubbed, whose proof reads the
comparison. Three existing ones now also fail that exhibit, so each count rises by one: resident pair rebirth, under
which `Kernel.pairAdmits` admits every repeat; refused Carrier opening, under which the refused Carrier may open; and gate 27 reading
the request's own fire time, under which the exact repeat with the late fire time is refused. The exhibit of the store
test below is reached by three more: the two `DUR-13` T-clamp plants, which move the coerced arming, and the store test
that reads a candidate's base alone, whose count becomes three.

**The store test.** `NCH-24`'s "the user-signature hash matches" is outside the composed run's store test
(`RungIngress.storable`, the sixth part): a partial row carries no user-signature hash. Two nodes can retain one rung
txid under different hashes, since the comparison above reads txids alone and the commitment id is computed without
the hashes. The store test therefore accepts more than `NCH-24`'s, never less: on the composed run a node may hold,
assemble and send a rung on a partial the protocol drops. `Exhibits.RungAssembly.hash_mismatch_sent` shows it: on
`Exhibits.RungAssembly.rung_sent_on_run`'s schedule with node 1's Escape accepted under the rung hashes 21 and 22
(`Exhibits.RungIngress.qh`) and node 2's under 11 and 12, the run is legal and checked by this ingress, and node 1
finalizes, assembles and sends `r1` over node 2's partial, which `Ladder.stores` refuses on `Ladder`'s own run
(`Exhibits.RungAssembly.hash_mismatch_execution`, `Exhibits.RungAssembly.hash_mismatch_checked`). The results over
`RungIngress.held` state where a node's records come from and what an assembly that happened satisfies; none states
that a rung cannot reach quorum or be sent. The store test is unchanged; section 19 adds the comparison
in a refined store beside it.

## 19. The variant-bound store

`BtcPolicy.VariantReceipt` and `BtcPolicy.Exhibits.VariantReceipt`, task `bps-keml.2`, base `99469a9`. A refinement
layer over `Federation.Execution`: no new kernel event, and no protocol, ADR decision, guard value, existing definition
or existing theorem statement changes. Requirements read: `NCH-23`, `NCH-24`, `NCH-25`, `SPN-32`, `SPN-36`, `DUR-28`,
`CHN-29`, `POL-18`. Reused: `Federation.fanout`, `Federation.part_origin`, `Federation.parts_grows`,
`RungIngress.storable`, `RungIngress.kept`, `RungIngress.held`, `RungIngress.held_origin`, and section 18's runs
(`Exhibits.RungAssembly.rung_sent_execution`, `Exhibits.RungAssembly.hash_mismatch_execution`).

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| An honest envelope's hash is the sender's retained variant's | `NCH-23` | `VariantReceipt.envelopes`, `VariantReceipt.envelope_origin`, `VariantReceipt.envelope_sender` | Every trace; over an execution the envelope's signer is honest and the label is `VariantReceipt.variantOf` of the sender's world at the step that queued the partial, the world `Federation.fanout` reads. Derived, not supplied |
| Labels constrain only the store | `NCH-24` | `VariantReceipt.to_fed`, `VariantReceipt.of_fed`, `VariantReceipt.lift` | Forgetting the labels of a labelled execution gives a `Federation.Execution`, and every `Federation.Execution` is the forgetting of one. A delivery's label is an envelope of that partial, or any label under a signer extracted at that step (`VariantReceipt.labelOk`): authentication is the assumption, as for `Step.forge` |
| The store test | `NCH-24` | `VariantReceipt.storable`, `VariantReceipt.storable_iff`, `VariantReceipt.storable_sub` | The signer in the receiver's configured keys; a resident candidate with the commitment id whose first rung with the partial's message at its input has the input in range; on an Escape-role candidate, the label equal to that rung's hash. Stricter than `RungIngress.storable` |
| A kept record passed the store at arrival | `NCH-24` | `VariantReceipt.stored_checked`, `VariantReceipt.mem_kept` | Every labelled execution and honest node: the delivery step, its own world and its own label |
| Receiver and sender agree on the variant | `NCH-24` | `VariantReceipt.stored_binds` | A record kept on an Escape-role candidate from a signer not extracted at the end: the label is the receiver's retained hash at arrival and the sender's retained hash, on a rung of the same message, at emission |
| Possession | `DUR-28` | `VariantReceipt.held`, `VariantReceipt.held_sub`, `VariantReceipt.held_origin` | Contained in `RungIngress.held` of the forgotten trace; every signature is the node's own or a partial of the inventory with the same message, input and signer. Old and new possession are not equal |
| A refused or duplicate delivery adds nothing | `NCH-24`, `NCH-25` | `VariantReceipt.refused_adds_nothing`, `VariantReceipt.duplicate_keeps`, `VariantReceipt.kept_refused`, `VariantReceipt.kept_duplicate` | The node's possession after the delivery equals it before: no new record and no new quorum contributor, and nothing already held is deleted |
| Exposure survives a refused store | `POL-18` | `VariantReceipt.deliver_parts`, `VariantReceipt.exposure_kept` | A delivery leaves the inventory unchanged and the inventory only grows: a partial a store refuses stays in the world-level authority account |

**The relation to the old abstraction.** The new possession is a refinement of `RungIngress.held`, not a restatement of
it: every result over `RungIngress.held` keeps its statement and applies to the forgotten trace, and an exhibit over
it (`Exhibits.RungAssembly.hash_mismatch_sent`) stays as it is, with the refined refusal beside it. Authority is
unchanged in meaning: the hash decides which records an honest store keeps, never the message a node signs, and
`Authority.normal` and the quorum count read message, input and signer only.

**Exhibits.** On the run of `Exhibits.RungAssembly.rung_sent_on_run`, labelled through `VariantReceipt.of_fed`
(`Exhibits.VariantReceipt.labelled_E`): node 1's new possession keeps node 2's partial on `r1`, and both stores give
rung 1 its quorum and the finalization (`Exhibits.VariantReceipt.matching_held`). On the run of
`Exhibits.RungAssembly.hash_mismatch_sent` (`Exhibits.VariantReceipt.labelled_H`): the old store kept node 2's
partial and the new one does not, so rung 1 has no quorum over the new possession; the only envelope of that row
carries node 2's hash 11, node 2 is not extracted, and node 1's store refuses that label, at the delivery and at the
end, so no admissible label stores it; the partial is still in the inventory (`Exhibits.VariantReceipt.mismatch_refused`).
A signer outside the keys is refused where `RungIngress.storable` keeps it
(`Exhibits.VariantReceipt.wrong_signer_refused`); an input past the rung's one input is refused by both stores
(`Exhibits.VariantReceipt.input_out_of_range_refused`). A second delivery of the same row is admitted and leaves node
1's possession and finalization unchanged, while the old possession lists the record twice
(`Exhibits.VariantReceipt.duplicate_unchanged`, `Exhibits.VariantReceipt.duplicate_execution`).

**Controls.** One new: a store test that drops the hash comparison fails `Exhibits.VariantReceipt.mismatch_refused`
alone, with `VariantReceipt.storable_iff` stubbed. Two existing ones now reach this section. The store test that
reads a candidate's base alone also stubs `VariantReceipt.storable_sub` and now fails seven exhibits, adding
`Exhibits.VariantReceipt.matching_held`, `Exhibits.VariantReceipt.mismatch_refused`,
`Exhibits.VariantReceipt.wrong_signer_refused` and `Exhibits.VariantReceipt.duplicate_unchanged`. The partial delivered
from outside the inventory also stubs `VariantReceipt.labelFor_ok`, and its two exhibits are unchanged.
The two `DUR-13` T-clamp plants, which move the coerced arming, also fail `Exhibits.VariantReceipt.matching_held`,
`Exhibits.VariantReceipt.mismatch_refused` and `Exhibits.VariantReceipt.duplicate_unchanged`, so their counts rise to
132 and 134.

**Remaining exclusions.**
- The hash is compared on Escape-role candidates only, the base and the rungs above it. A spend, a Hot member and a
  singleton claw-back carry no signing-variant hash source here, so their records are stored as `RungIngress.storable`
  stores them, with the signer range added; their base hash's default value is never read as theirs.
- The kernel's own store (`Kernel.receivePartial`, `Kernel.Cand.heldSigners`) runs on every delivery and reads no
  hash. `RungAssembly`'s assembly and finalization still count `RungIngress.held`; `ClassAssembly` routes them
  through `VariantReceipt.held` (section 20).
- `NCH-24`'s expiry branch is not modelled: the candidate's expiry is not read, so a partial can be stored against an
  expired candidate not yet pruned, and no eviction, delayed-slot exception, response or refund follows. This store
  models the variant, range and duplicate checks only, not the whole of `NCH-24`.
- Signatures are symbolic: two records with equal message, input and signer are one record, so "the first stored
  record" is kept only in this sense; no claim is made about the DER bytes of a first signature.
- The hash itself is supplied with the request (`RungIngress.Signed`), as in section 18, and not computed from the
  user's signatures.

## 20. Each class's check and the finalization on the ladder-bearing run

`BtcPolicy.ClassAssembly` and `BtcPolicy.Exhibits.ClassAssembly`, task `bps-keml.3`, base `2eb7b5c`. A labelled
layer over `RungAssembly`'s states, steps and step function: no new kernel event, and no protocol, ADR decision,
guard value, existing definition or existing theorem statement changes. Requirements read: `SPN-39`, `SPN-51`,
`DUR-28`, `DUR-29`, `WTC-24`, `WTC-25`, `WTC-26`, `NCH-24`. Reused: `LadderRelease.admits`, `RungAssembly.sendOk`,
`RungAssembly.apply`, `Assembly.checkAt`, `Assembly.rungCheck`, `Assembly.clawTxsAt`, `Ladder.finalize`,
`RungRelease.readAt`, `VariantReceipt.held` and `VariantReceipt.labelOk`. The class logic is `Assembly`'s, called with
the variant-bound possession; nothing of it is copied. One configuration (`RungAssembly.Cfg`) gives the ladder, the
release check, the key list of both the store and the quorum, the class check's witnesses and the backend verdict.

**Before.** `RungAssembly.admits` admits an inherited base step as `LadderRelease.admits` does, so an assembly passes
`Sweep.assemblyOk` alone: a check on the Escape role over `Federation.held`. The all-class `Assembly.assemblyOk` is not
conjoined there, an Escape can be assembled on that path without the ladder's finalization, and the rung steps count
`RungIngress.held`, which compares no user-signature hash.

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| An inherited assembly passes each resident's class check | `SPN-39`, `SPN-51`, `WTC-26` | `ClassAssembly.guard`, `ClassAssembly.candOk`, `ClassAssembly.guard_sound` | Every resident under the id at an admitted `packageAccepted` step: the node has an observation, and a resident that is not Escape-role passes `Assembly.checkAt` over `ClassAssembly.heldAt` at that state and history. With no resident under the id the guard passes vacuously, as `Assembly.guardOk` does |
| An Escape's inherited assembly is the finalization of rung 0 | `DUR-28`, `DUR-29` | `ClassAssembly.guard_sound`, `ClassAssembly.escape_sound` | Each Escape-role resident under the id: `Ladder.finalize` over the same possession at its latch is rung 0, and rung 0 passes `Assembly.rungCheck` at the node's own read; so no rung in its interval above the base has the quorum |
| A rung's assembly is the finalization's | `DUR-28`, `DUR-29` | `ClassAssembly.assembleOk`, `ClassAssembly.assemble_sound`, `ClassAssembly.rung_sound` | The rung is `Ladder.finalize`'s over the variant-bound possession and passes `Assembly.rungCheck` for that rung; a higher rung is not also held to the base's check |
| Every recorded assembly has an admitted origin | `DUR-28` | `ClassAssembly.assembled_origin`, `ClassAssembly.assembled_of_packageOk`, `ClassAssembly.Assembled`, `ClassAssembly.AssembledRung` | A recorded rung is an honest node's admitted assembly; a standing package test on an honest node's resident was earned at an earlier admitted guarded assembly of a resident with the same id, transaction and pair |
| Each submission uses the assembly of its transaction | `DUR-29` | `ClassAssembly.submitted_in_order`, `ClassAssembly.sent_in_order` | A kernel send under `Kernel.Reauth.beforeSend` submits a resident due and authorized at the send whose package test was earned at its own guarded assembly; a rung send is of a txid this node assembled as that rung, re-authorized at the send |
| Possession is the variant-bound store's | `NCH-24`, `DUR-28` | `ClassAssembly.heldAt`, `ClassAssembly.held_origin`, `ClassAssembly.to_labelled` | The labelled federation steps are a `VariantReceipt.Execution`; every held signature is the node's own or a partial of the inventory |
| The layer over the release run | `DUR-21` | `ClassAssembly.to_ladder` | Forgetting labels and rung steps leaves a `LadderRelease.Execution`, so every result about it and the layers under it applies |
| The base-only result is recovered | `SPN-39` | `ClassAssembly.to_assembly`, `ClassAssembly.held_bare_sub`, `ClassAssembly.guard_bare_le` | No node retains a rung at any state of the history (`ClassAssembly.NoRungs`) and every ladder pass lists nothing: the sweep trace is an `Assembly.Execution` of the same configuration's class check. No label premise: there the variant-bound possession is within `Federation.held` |
| The guards agree on compatible metadata | `SPN-39` | `ClassAssembly.guard_bare` | At a state where no node retains a rung and the two possession sets have the same members at every node, `ClassAssembly.guard` is `Assembly.assemblyOk`. The absence of rungs alone does not give it: a partial the hash-comparing store refused is still in `Federation.held` |

**The relation to the old abstractions.** The primary relation is from the new run to the earlier ones
(`ClassAssembly.to_ladder`, `ClassAssembly.to_labelled`, and `ClassAssembly.to_assembly` on its domain). A rung step is
not one of `RungAssembly`'s: over its broader possession the old layer may select a higher rung, or count a partial
the new store refused, so the old layer admits assemblies this one refuses
(`Exhibits.ClassAssembly.mismatch_unassembled`). Every result over `RungAssembly` keeps its statement and remains a
result about that broader run.

**Exhibits.** The useful rung run, `Exhibits.RungAssembly.esched`, is a legal run of the new layer: node 2's ladder
pass lists `r1`'s release, node 1's finalization over the variant-bound possession is rung 1, rung 1's assembly is
admitted and rung 2's refused, and `r1` is sent (`Exhibits.ClassAssembly.rung_run_classed`,
`Exhibits.ClassAssembly.rung_run_execution`). On `Exhibits.RungAssembly.hsched` node 1 has no finalization over the new
possession and its `r1` assembly is refused, where `RungAssembly` admits it
(`Exhibits.ClassAssembly.mismatch_unassembled`). With node 2's base partial delivered to node 1, `RungAssembly` admits
node 1's base-path assembly of the Escape and its kernel send submits the base although rung 1 is the finalization;
the new layer refuses that assembly by the finalization alone, rung 0's own check passing there
(`Exhibits.ClassAssembly.base_cannot_bypass`). On `Exhibits.Assembly.hot_old_broader`'s history the old base path
admits the Hot assembly over a missing prevout and the new layer refuses it, and the ordinary Hot history is a legal
run (`Exhibits.ClassAssembly.hot_refused`). The claw-back run is legal under the accepting verdict, and under a
verdict rejecting its package the old base path admits its assembly and the new layer refuses it
(`Exhibits.ClassAssembly.clawback_refused`). A holder decision after the assembly still stops the send
(`Exhibits.ClassAssembly.frozen_classed`), and a backend that moves after the assembly does not, under the existing
send semantics (`Exhibits.ClassAssembly.backend_moves_classed`). Labels are computed as `VariantReceipt.lift` computes
them; every check is decided on the run.

**Controls.** The control on an assembly guard that checks only the Escape now plants the same change in
`ClassAssembly.guard` as well, with `ClassAssembly.guard_sound` and `ClassAssembly.assembled_of_packageOk` stubbed,
and now fails four exhibits: `Exhibits.Assembly.hot_old_broader`, `Exhibits.ClassAssembly.hot_refused`,
`Exhibits.ClassAssembly.clawback_refused` and `Exhibits.ClassAssembly.backend_moves_classed`. One new: an Escape's base-path check that drops the rung-0 finalization fails
`Exhibits.ClassAssembly.base_cannot_bypass` alone, with `ClassAssembly.guard_sound` and `ClassAssembly.candOk_bare`
stubbed. The two `DUR-13` T-clamp plants, which move the coerced arming, also fail
`Exhibits.ClassAssembly.rung_run_classed`, `Exhibits.ClassAssembly.mismatch_unassembled` and
`Exhibits.ClassAssembly.base_cannot_bypass`, so their counts rise to 135 and 137. The control on an assembly that ignores the backend's package verdict also fails
`Exhibits.ClassAssembly.clawback_refused`, so it now expects four errors. Under the store test that reads a candidate's base alone and the variant-bound store test without the hash
comparison, `Exhibits.ClassAssembly.mismatch_unassembled` fails too (eight and two errors), and the send-time
re-authorization flip also fails `Exhibits.ClassAssembly.frozen_classed` (ten errors).

**Remaining exclusions.**
- The kernel's own bits: a package test set at a base assembly stands when the latch later rises, and the kernel's
  send reads no finalization, so a base Escape assembled at rung 0 can still be sent after a higher rung becomes
  finalizable. Tying sends to the selected finalization over the lifecycle is `bps-keml.6`.
- Refresh ingress, a resident txid outside the ladder in the batched read, and `NCH-24`'s expiry branch, as before.
- Rows of a class that is not Escape-role have no hash source (section 19): their class check counts what the store
  keeps for them, with the signer range tested and no hash compared.
- The backend's verdict, the witness weights and the per-pass reads stay inputs; nothing here says anything confirms.

## 21. `CHN-16`'s relations at checked ingress

`BtcPolicy.LadderShape` and `BtcPolicy.Exhibits.LadderShape`, task `bps-keml.4`, base `9de546d`. A check beside
`RungIngress.check`: no protocol, ADR decision, guard value, existing definition or existing theorem statement changes.
Requirements read: `CHN-14`, `CHN-15`, `CHN-16`, `CHN-17`, `CHN-34`, `SPN-5`, `SPN-22`, `SPN-27`, `ADR-0016`. Reused:
`Ingress.admissible`, `Ingress.spendFault`, `Ingress.escapeFault`, `Ingress.cand`, `RungIngress.withLadder`,
`Evaluate.totalIn`, `Evaluate.totalOut`, `Witness.legacy`, `Witness.maxVsize` and `Classification.maxRungs`. No second
evaluator and no second weight formula.

**Before.** `RungIngress.check` checks each rung on its own: decoding, the count bound, gate 25's checks on the
member and `CHN-15`'s sequence. It accepts a ladder whose rungs reorder the inputs, change a script, raise an output,
lower the fee or raise it by less than the minimum, or report other input values (`Exhibits.LadderShape.reordered_refused`,
`Exhibits.LadderShape.script_refused`, `Exhibits.LadderShape.value_refused`,
`Exhibits.LadderShape.increment_boundary`, `Exhibits.LadderShape.prevout_refused`,
`Exhibits.LadderShape.fields_refused`, `Exhibits.LadderShape.subsets_accepted`).

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| The ladder rules over decoded data | `CHN-15`, `CHN-16`, `CHN-34` | `LadderShape.stepOk`, `LadderShape.ladderOk`, `LadderShape.vsize` | Each rung over the rung below it, the first over the base: every input's sequence, the base's version, a zero lock time, the base's ordered outpoints and output scripts, each output at or below the same output below, and a fee at least the rung's maximum finalized vsize above the one below. The fees are the Escape's input total less each rung's outputs. The template's `t` and `n` are parameters |
| Gate 25 in order | `SPN-27`, `SPN-5` | `LadderShape.escapeGate`, `LadderShape.gates`, `LadderShape.ingress_gates`, `LadderShape.check_before`, `LadderShape.check_refused` | The Escape's own checks, then the ladder rules, then each rung against the Escape's prevouts. `Ingress.check` is the same gates with its own gate 25. Short of gate 25 the verdict is `RungIngress.check`'s. For a request that reaches gate 25 and whose Escape passes its own checks, a ladder failure refuses `PSBT_INCONSISTENT`, stages nothing and is no kernel event |
| What gate 25 adds | `CHN-16`, `SPN-27` | `LadderShape.check_accepted_iff`, `LadderShape.check_refines`, `LadderShape.check_nil` | An acceptance is `RungIngress.check`'s acceptance with the same candidates, the ladder rules, and every rung's input maps equal to the Escape's. With no rung the two checks are one |
| An acceptance carries the ladder | `CHN-16` | `LadderShape.Valid`, `LadderShape.Step`, `LadderShape.accepted_valid` | The relations as decoded data, with each rung's own fee strictly above the one below by at least its vsize, the count at most `Classification.maxRungs`, and the Escape retaining the request's rungs in order |
| Each rung spends the base's inputs | `CHN-16` | `LadderShape.accepted_inputs` | Every rung of the accepted Escape's ladder has the base's kernel inputs, in order |
| The ladder's txids are distinct | `CHN-16` | `LadderShape.accepted_ids` | With a collision-free `Ingress.Ctx.txId` |
| Dropping rungs | `CHN-16`, `ADR-0016` | `LadderShape.check_sublist` | Any sublist of an accepted ladder, over the same spend, Escape, expiry and fire time, is accepted with the same spend candidate |
| Over a federation | `SPN-32` | `LadderShape.CheckedTrace`, `LadderShape.to_rung`, `LadderShape.acceptance_valid` | A run checked by this ingress is a `RungIngress.CheckedTrace`; every honest acceptance on it registers a ladder carrying the relations |

**Reading.** `SPN-27` verifies each rung against the Escape's own prevouts. The decoded member carries its own input
maps, which `Evaluate.totalIn` reads, and equal outpoints do not make two maps agree. Here a rung whose maps are not
the Escape's is refused `PSBT_INCONSISTENT` before its own checks, and the fees are computed from the Escape's data;
an acceptance then gives every rung its own fee over the same data. The set does not name this case's code. The
Escape's prevout data stays the supplied upstream verdict (`Ingress.Member.upstream`); no full previous transaction is
read, and `F48` is not touched.

**The relation to the old abstractions.** The primary relation is from the new check to `RungIngress.check`
(`LadderShape.check_refines`, `LadderShape.to_rung`), so every result over `RungIngress.check`'s acceptance and
`RungIngress.CheckedTrace` applies to a request or run this check accepts. Results over `Ingress.check`'s acceptance
apply to the Escape with its ladder stripped (`RungIngress.check_strip`), not to the candidate this check registers.
The old check admits requests this one refuses; no
statement says every old acceptance survives. Every result over `RungIngress.check` keeps its statement. Inside gate
25 the precedence moves for a request with both a ladder failure and a failing rung: the ladder rule comes first, as
`SPN-27` orders it, where `RungIngress.check` returns the rung's own refusal (`Exhibits.LadderShape.gate_order`).

**Node, not composer.** Empty ladders are checked as before (`LadderShape.check_nil`). Stripped and differently
subset ladders stay inside the check (`LadderShape.check_sublist`, `Exhibits.LadderShape.subsets_accepted`).
`CHN-17`'s construction, the sealed ceiling and the composer's rules are not checked, and no node-side ceiling is added.
A compatible repeat is `Kernel.pairAdmits`' as before.

**Exhibits.** A two-rung ladder whose second rung sits exactly at the minimum increment is accepted by both checks
with the same candidates, and the ladder without rungs as well (`Exhibits.LadderShape.shape_valid`,
`Exhibits.LadderShape.valid_derived`); one sat below the minimum is refused here and accepted by `RungIngress.check`
(`Exhibits.LadderShape.increment_boundary`). One focused sibling each for the input order, the scripts, an output
value, the prevout data, the version and the lock time. The gate order: gate 24's staging, the Escape's own refusal and
gate 18 come first (`Exhibits.LadderShape.gate_order`). Two nodes accept the valid ladder on a legal run checked by this
ingress, and node 1's Escape retains both rungs (`Exhibits.LadderShape.shape_run`,
`Exhibits.LadderShape.shape_checked`, `Exhibits.LadderShape.shape_classed`). The earlier fixture
`Exhibits.RungIngress.lreq` is refused here (`Exhibits.LadderShape.subsets_accepted`): its fees rise by 4 a rung
against a minimum of 183, so the useful rung runs built on it in sections 18 to 20 are runs of `RungIngress.check`,
not of this check. A useful run of this check through release, assembly and send is the lifecycle task's (`bps-keml.6`).

**Controls.** Two new, on shard 0. A `LadderShape.stepOk` without the minimum fee increment, with
`LadderShape.stepOk_sound` and `LadderShape.stepOk_trans` stubbed, fails exactly `Exhibits.LadderShape.increment_boundary`,
`Exhibits.LadderShape.subsets_accepted` and `Exhibits.LadderShape.gate_order`. A `LadderShape.prevoutFault` that always
passes, with `LadderShape.check_accepted_iff` stubbed, fails exactly `Exhibits.LadderShape.prevout_refused`. No existing
control's count moves.

**Remaining exclusions.**
- The base's own lock time, as in `BtcPolicy.Ingress`. `CHN-14`'s vault-only inputs are each member's input-ownership
  check in `Evaluate.evaluate`, and its Escape destinations each member's output classification, as before.
- The relations over every resident candidate of a run, a retained-lifetime property, are not proved here
  (`bps-keml.7`); historical authorization of the rungs is section 22.
- Signature verification, the decoder and the backend's truth of the prevout data stay named boundaries.

## 22. Every accepted rung in the vault-authorized set

`BtcPolicy.AcceptedSet` and `BtcPolicy.Exhibits.AcceptedSet`, task `bps-keml.5`, base `93daa30`. The definition
`Sweep.authorized` itself changes, after a review panel and the coordinator's ruling recorded on `bps-keml.5`. No
protocol, ADR decision, guard value, kernel definition or existing theorem statement changes. Requirements read:
`SPN-32`, `SPN-33`, `WTC-10`, `WTC-18`, `WTC-24`, `WTC-25`, `DUR-22`, `DUR-29`, `CHN-14`. Reused:
`Ingress.resident_no_rungs`, `RungIngress.project_world`, `RungIngress.accepted_rungs`, `Ingress.checkClawback_above`
and `Package.resident_unauthorized_refused`; `AcceptedSet.key_origin` follows `Ingress.cand_above_origin`'s case split
over the candidate's transaction and rungs.

**Before.** `Sweep.authorized` collected each registered candidate's base txid alone. `SPN-33` says "On acceptance the
node MUST add the spend's, the Escape's and every rung's txid to its **vault-authorized set**". Among its
replacements `WTC-25` names "a higher rung over a resident lower rung". So once a rung was resident, a higher rung's selection read it as the
replacement of an unauthorized resident (`Ladder.replacesOf`) and its ancestry failed; the exhibits of sections 18 and
20 kept the mempool empty.

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| The set | `SPN-33`, `WTC-18` | `Sweep.authorized`, `Sweep.mem_authorized` | For every candidate in the node's registry now or before one of its own steps (`Federation.project`), the txid of the base and of every rung it retains (`Kernel.Cand.ladder`). The rungs are the ones the registry retains: a request's rungs that the check did not hand the kernel never enter |
| The earlier set | `SPN-33` | `Sweep.authorizedPre`, `Sweep.authorized_bare`, `Sweep.authorizedPre_sub` | The earlier body, verbatim. Equal as lists on every history and node where no candidate retains a rung; contained in the set everywhere. Containment gives no monotone verdict: a larger set admits more replacement targets and parents, and can add outputs to a pass's protected value |
| On a run checked by `Ingress.check` | `SPN-33` | `AcceptedSet.authorized_checked`, `AcceptedSet.authorizedAt_checked` | Every federation or composed sweep execution whose honest acceptances and claw-backs are checked (`Ingress.CheckedTrace`), at an honest node: the two sets are equal. The honest premise is needed: `Ingress.resident_no_rungs` holds at honest nodes, and another node may start with any registry |
| Each reader there | `SPN-33`, `DUR-21`, `SPN-39` | `AcceptedSet.check_pre`, `AcceptedSet.readsAt_pre`, `AcceptedSet.failing_pre`, `AcceptedSet.readOf_pre`, `AcceptedSet.readAt_pre`, `AcceptedSet.refuses_pre`, `AcceptedSet.checkOf_pre`, `AcceptedSet.candOk_pre` | The same runs and nodes: `Sweep.check`, `Sweep.readsAt`, `PreRelease.failing`, `Ladder.readOf`, `RungRelease.readAt`, `LadderRelease.refuses`, `Assembly.checkOf` and `ClassAssembly.candOk` each equal their value at the earlier set |
| Each id has an accepted origin | `SPN-33`, `WTC-18` | `AcceptedSet.Registers`, `AcceptedSet.registry_origin`, `AcceptedSet.authorized_origin`, `AcceptedSet.authorizedAt_origin` | Every execution and honest node: each id is the txid of the base or a rung of a ladder some `accept` or `clawback` step of that node registered, a step whose payload carries the ladder, after which the registry holds a candidate with it that no candidate before the step had. Premises: the execution and the honest node, through `Federation.Fresh`'s empty honest registries |
| On checked ingress | `SPN-33`, `SPN-32` | `AcceptedSet.checked_origin` | Every execution checked by `RungIngress.check` (`RungIngress.CheckedTrace`; a `LadderShape.CheckedTrace` run is one by `LadderShape.to_rung`), at an honest node: the registering step accepts a pair the check accepted for some request, and the id is the spend's txid, the Escape's, or one of that request's rungs; or it is a claw-back `Ingress.checkClawback` built, and the id is its own txid, since a checked claw-back carries no rung |
| Every accepted rung enters and stays | `SPN-33` | `AcceptedSet.registered_authorized`, `AcceptedSet.authorized_step`, `AcceptedSet.authorizedAt_mono` | Every txid of the ladder a node's registry holds after one of its steps is in its set at every later state. No step removes an id, whatever its event: pruning, expiry and settlement are kernel steps, and a reorganization is `Sweep.Step.chain` |
| A refusal adds no member | `SPN-33`, `SPN-32` | `AcceptedSet.authorized_same`, `AcceptedSet.accept_refused` | A step after which every candidate has an identity one before it had leaves the set's membership as it was. An acceptance whose `Kernel.pairAdmits` fails leaves the registry as it was, so a repeat with other rung txids under `Kernel.Registration.preserve` adds none. Membership, not list equality: a step can repeat ids already present |
| The replacement reads it | `WTC-25`, `SPN-33` | `AcceptedSet.replaced_authorized`, `AcceptedSet.replaced_origin` | An admitted `Package.validate` naming a resident as replaced has it in the set; on an execution, at an honest node's `Ladder.readOf`, that resident is a member of a ladder one of the node's accepting steps registered. The set is the run's own, not supplied |
| The base path's pass | `DUR-22` | `AcceptedSet.passAt_pre`, `AcceptedSet.snapshot_congr` | Every history, node and backend in which no pending vault-script output has a creator the set holds and the earlier set does not: `Sweep.passAt` is the earlier set's |

**What changes, and where.** The set is read by four primitive functions: `Package.residentRead` (a replacement's
resident, `WTC-25`), `Package.ancestryVerdict` (each unconfirmed ancestor, `WTC-24`), `Sweep.additions` and
`Sweep.unconfirmedExternal` (`WTC-10`, `DUR-22`); through `Sweep.snapshot` the additions also reach
`Package.missingPrevout`. Each differs only where a candidate of the node's registry history retains a rung and the
backend's mempool or pending outputs name that rung's txid.

**The protected value.** `DUR-22` adds the unconfirmed outputs whose parent is in the set, "less the outputs of every
selected Escape and of every resident rung". `Sweep.additions` adds each pending vault-script output whose creator is in
the set and that no other resident spends. `Sweep.passAt` subtracts the outputs of a selected Escape whose base is
resident and none of a resident rung, so on the paths that read it (`Sweep.check`, `PreRelease.failing`, the pass of
`Ladder.readOf`, which leaves the rungs empty) such an output of a resident rung is now added and not subtracted.
`Ladder.passAt` over `RungRelease.readAt` subtracts the outputs of the resident rungs of each selected Escape the
registry holds, and not those of a rung whose candidate was pruned or is not selected, which the set still holds: there
too such an output is now added and not subtracted. Before, these outputs were left out of the snapshot and counted as
unconfirmed external deposits. The effect is empty when no rung txid has a pending vault-script output, which is the
case when every Escape and rung pays every output to the escape descriptor (`CHN-14`); the backend here does not
enforce that. `Sweep.passAt` and `Ladder.passAt` are unchanged.

**Statements and their meaning.** No statement's text changes. Every statement that reads `Sweep.authorized` or
`Sweep.authorizedAt` over an arbitrary history or node, or over a run that registers rungs, now describes `SPN-33`'s
set with the rungs: the sweep, pre-release, ladder, ladder-release, rung-release, assembly, rung-assembly and
class-assembly statements. Each proof stands as it was; none of them is weakened and none takes a new premise. On a
history with no rung retained, which every honest node of a run checked by `Ingress.check` has, nothing changes
(`Sweep.authorized_bare`, `AcceptedSet.authorized_checked` and the reader agreements above). No statement keeps an old
form under a new name: none is false of the new set, and none is cited by the tracker as being about the base txids
alone.

**Exhibits.** `Exhibits.AcceptedSet.lower_to_higher`: on `Exhibits.ClassAssembly.rung_run_classed`'s run, after node 1
has assembled and sent `r1`, the truth moves to a mempool holding `r1`, node 2's ladder pass latches `r2` and its
partial reaches node 1. Node 1's assembly of rung 2 and its send are admitted on the classed layer, the schedule is legal
(`Exhibits.AcceptedSet.lower_to_higher_execution`), and the assembly replaces `r1`, whose txid is in node 1's set and
not in the earlier set. At the earlier set the same check fails, the resident read refusing `r1` as
`residentNotAuthorized`.
`Exhibits.AcceptedSet.replacement_refused`: at node 1's set, a resident it never registered is refused as
`residentNotAuthorized`; over a resident read as spending two outpoints, the candidate spending them in the other order
is refused as `outpointsDiffer` and in the same order admitted; node 3, which never registered the ladder, lacks `r1`
and refuses it. `Exhibits.AcceptedSet.pruned_recognized`: node 1's pruning past the expiry empties its registry, and its
set still holds the base, `r1` and `r2` (`Exhibits.AcceptedSet.pruned_execution`).
`Exhibits.AcceptedSet.repeat_adds_nothing`: after `Exhibits.RungIngress.runD`, node 2 refuses a repeat whose Escape
proposes a third rung `r3`, and node 3 accepts the ladder with `r1` alone; the run is legal and checked
(`Exhibits.AcceptedSet.repeat_execution`, `Exhibits.AcceptedSet.repeat_checked`). Node 2's membership is unchanged and
no node holds `r3`; node 3 holds `r1` and not `r2`, nodes 1 and 2 both. These runs are runs of `RungIngress.check`, on
`Exhibits.RungIngress.lreq`, not of `LadderShape.check` (section 21).

**Controls.** One new, on shard 1: a set that holds the base txids alone, which is `Sweep.authorizedPre`'s body, with
`Sweep.authorized_bare` and `Sweep.mem_authorized` stubbed, fails exactly `Exhibits.AcceptedSet.lower_to_higher`,
`Exhibits.AcceptedSet.replacement_refused`, `Exhibits.AcceptedSet.pruned_recognized` and
`Exhibits.AcceptedSet.repeat_adds_nothing`. Five existing counts rise by one. Resident pair rebirth and registration
that does not compare the rungs now also fail `Exhibits.AcceptedSet.repeat_adds_nothing`, so their counts become 40
and 2. The two `DUR-13` T-clamp plants, which move the coerced arming, and the replacement's ancestry read plain now
also fail `Exhibits.AcceptedSet.lower_to_higher`, so their counts become 136, 138 and 6. Two existing controls also
stub an agreement lemma whose statement restates the body their plant edits, and their counts do not move: the fire
pass that judges an Escape with rungs by its base alone stubs `AcceptedSet.refuses_pre`, and the base-path Escape
assembly that skips the finalization stubs `AcceptedSet.candOk_pre`.

**Remaining exclusions.**
- Refresh txids, which `WTC-18` lists: refresh is not modelled.
- The watchtower's record (`Alerts.Record`) stays a supplied parameter and does not read this set.
- The `DUR-22` effect above, on both passes. Changing `Sweep.passAt` or `Ladder.passAt` would be a second definition
  change.
- The history is the node's own lifetime: an id another node accepted is not read, and nothing persists across a
  restart.
- A rung's send, `r2`'s here, is in neither `Sweep.submits` nor `Recovery.St.sent`, so no later observation is tied to
  it (`bps-keml.6`).

## 23. A rung's lifecycle from assembly to observation

`BtcPolicy.Lifecycle` and `BtcPolicy.Exhibits.Lifecycle`, task `bps-keml.6`, base `0edbbd3`, with the settlement
repair below on base `0934016`. A guard-and-bookkeeping layer over `ClassAssembly`'s labelled run: its steps are
`RungAssembly`'s and its state is `RungAssembly`'s with three fields beside it. No new kernel event, and no protocol,
ADR decision or guard value changes. One existing definition changes, `Kernel.due`, in the settlement repair; its
earlier body is kept as `Kernel.duePre`. One docstring of `BtcPolicy.ClassAssembly`, which named this connection as
left to do, now names this layer. Requirements read: `DUR-27`, `DUR-28`, `DUR-29`, `DUR-31`, `SPN-33`, `SPN-38`,
`SPN-39`, `SEC-54`, `POL-18`, `WTC-24`, `WTC-25`.
Reused: `ClassAssembly.admits`, `ClassAssembly.labelOk`, `ClassAssembly.labelFor`, `ClassAssembly.assembleOk`,
`Settlement.readOk`, `Settlement.resident`, `Settlement.confirmedAt`, `Recovery.sentBy`, `Recovery.conflicted`,
`Recovery.awaiting`, `RungAssembly.escapeAt`, `RungAssembly.rungAt` and `RungAssembly.apply`;
`Lifecycle.broadcast_origin` follows `Sweep.packageOk_origin`'s case split over the kernel's events.

**Before.** `RungAssembly.sendOk` admits a rung send when the node assembled that txid at any earlier state, whatever
passes, prunings, acceptances or readings came between. A rung's assembly does not consume the node's observation
and its send leaves the sweep state as it was, so the send is in neither `Sweep.submits` nor `Recovery.St.sent` and no
later observation reads it. The kernel's send of a commitment submits the resident's base on the package test earned
at its base-path assembly, which stands when the latch later rises, and marks every resident with the id broadcast,
an Escape included. `Kernel.due` refuses a candidate marked settled, and `Kernel.settle` marks an Escape settled when
its base is the settled transaction, so a node's settlement of its Escape's base refuses every later send of that
Escape there.

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| The state | `DUR-29`, `DUR-31` | `Lifecycle.State`, `Lifecycle.Permit`, `Lifecycle.apply` | `perm`: a rung assembly at node `i` adds a permit naming the node, the commitment, the rung, its txid and the observation it read. `used`: the nodes whose current observation a rung assembly has read; `.observe i _` clears `i`. `subs`: one submission history, newest first, of each base step's `Recovery.sentBy` tagged with its node and each rung send's transaction |
| The guard | `DUR-29`, `DUR-31` | `Lifecycle.admits`, `Lifecycle.kernelSendOk`, `Lifecycle.sendOk`, `Lifecycle.quiet` | `ClassAssembly.admits`, and: a base step passes `Settlement.readOk`, and a kernel send is refused when any resident under the id is Escape-role; a rung assembly needs the node outside `used`; a rung send needs a live permit for its node, commitment, rung and txid whose observation shows no rung of the ladder confirmed and none at or above the latch, nor the rung sent, resident. The send reads no backend of its own |
| Over the classed run | `DUR-29`, `SPN-33` | `Lifecycle.to_classed`, `Lifecycle.to_ladder`, `Lifecycle.to_settlement`, `Lifecycle.prefix_exec` | Forgetting the three fields leaves a `ClassAssembly.Execution`; forgetting labels and rung steps, a `LadderRelease.Execution` and a `Settlement.Execution` of the same sweep configuration |
| No Escape is marked broadcast | `DUR-31` | `Lifecycle.escape_never_broadcast`, `Lifecycle.broadcast_origin` | Every execution and honest node: no Escape-role candidate in its registry has the broadcast bit. Premise: `Lifecycle.Fresh`'s start, through `Sweep`'s fresh honest registries |
| A permit's lifetime | `DUR-29`, `DUR-31` | `Lifecycle.Permitted`, `Lifecycle.permit_origin`, `Lifecycle.permit_lifetime`, `Lifecycle.permit_birth`, `Lifecycle.permit_settle`, `Lifecycle.permit_consumed`, `Lifecycle.births`, `Lifecycle.settlesAt`, `Lifecycle.accept_repeat_count` | Every live permit comes from an admitted assembly by its node of its rung's txid, at a state where the node held the observation it names, with no step after it ending it (`Lifecycle.keeps`, read at each step's own state). A fire or ladder pass or a pruning at the node ends all its permits; a step after which the node's registry holds more records under the permit's commitment id than before (a fresh registration or a rebirth) ends the node's permits under that id; the node's settlement of a transaction of the ladder of its Escape-role resident under an id, read before the step, ends its permits under that id, and a settlement of any other transaction keeps them; a rung send ends the node's permits under its commitment. Under `Registration.preserve`, taken as a premise, an acceptance of a pair whose spend is resident, refused or not, leaves the number of records under every id as it was |
| The settlement repair | `SPN-38`, `SPN-39`, `DUR-31` | `Kernel.due`, `Kernel.duePre`, `Kernel.due_eq_pre`, `Kernel.due_escape_pre`, `Kernel.due_eq_pre_node` | `due` refuses a candidate marked settled unless it is Escape-role. `duePre` is the earlier body, verbatim, read by no transition. The two agree on a candidate that is not an Escape-role one marked settled, and on an Escape-role one `due` is `duePre` with the mark cleared. No premise |
| Off a settled Escape | `SPN-38`, `SPN-33` | `Lifecycle.settled_origin`, `Lifecycle.settlesEscape`, `Lifecycle.no_settled_escape`, `Lifecycle.due_eq_pre_run` | Every federation execution and honest node none of whose steps settles a transaction with the txid of an Escape-role resident of that node, read before the step: no Escape-role resident is marked settled, and `due` and `duePre` agree on every resident at every environment. Premise: `Federation.Fresh`'s start |
| Latch and floor | `DUR-27` | `Kernel.settle_track`, `Lifecycle.ladder_track_mono` | A settlement leaves every resident's latch and floor. After an honest node's ladder pass that `RungRelease.admits`, each resident has the id and pair of one before it whose floor it does not lower, nor its latch while that latch is on the ladder the resident's read gives |
| Every rung submission has its origin | `DUR-29` | `Lifecycle.submitted_origin` | Every `(i, true, tx)` in the history: `i` is honest, and some admitted rung send of node `i` at a state that re-authorizes the Escape (`due`, `releaseAuthorized`) sent rung `m` of it, with `tx` that rung's transaction, on a permit in that state for the same node, commitment, rung and txid, quiet at its observation and `Lifecycle.Permitted` on the trace before the send. No premise beyond the execution |
| Every base-path submission has its origin | `DUR-29` | `Lifecycle.base_origin`, `Lifecycle.sentAt_not_escape` | Every `(i, false, tx)` in the history: a kernel send of node `i` submitted `tx` for a resident that is not Escape-role, is due and authorized at the send and whose package test was earned at an admitted guarded assembly (`ClassAssembly.Assembled`). Premise: `Kernel.Reauth.beforeSend`, as `ClassAssembly.submitted_in_order` takes it. No Escape is submitted on the kernel path |
| The history stays | `POL-18`, `SEC-54` | `Lifecycle.step_kept`, `Lifecycle.history_kept` | What any earlier state held in the federation's partial inventory, its extracted keys, a node's exposure rows or the submission history, every later state holds, across chain moves, prunings and candidate removals |
| A send moves no chain | `DUR-31`, `SPN-33` | `Lifecycle.send_moves_no_chain`, `Lifecycle.chain_step` | A rung send leaves the sweep state, the assembled set and `used` as they were and adds at most its own entry; a chain move keeps the history, the permits, every observation and the federation |
| The observation tie | `SEC-54` | `Lifecycle.awaitingAt`, `Lifecycle.awaiting_tie` | With no Recovery spend published and the history's transactions as `Recovery.St.sent`, `Recovery.awaiting` is the history's reading at the truth: each entry carries the actual txid and ordered inputs that `Settlement.resident` and `Settlement.confirmedAt` compare |

**Reading.** `DUR-31` has the node re-classify on every pass and send the latched rung; here the permit is the
attempt's read relation. One assembly per observation (`used`), as the sweep's own assembly consumes its observation,
but without changing the sweep state, so the projection to `ClassAssembly` is exact. The quiet test reads the
permit's observation, not a send-time backend. Under the package test of `Package.current`, an assembly at a reading
where the rung itself is resident is already refused (`Exhibits.Lifecycle.resident_no_send`), so on those runs the
test bites only for a lower rung's assembly at a reading where a rung at or above the latch is resident, or where a
rung is confirmed. A request that births no record, such as a repeat under a consumed Carrier id, which the kernel refuses
(`Exhibits.Lifecycle.stale_tuple_refused`), keeps the permit. The kernel-send refusal reads every resident under the
id, not only the one `Kernel.send` selects,
because `Kernel.send` marks every resident with the id; with distinct ids the two coincide. A selected Escape's base
is sent on the rung path as rung 0, after its own assembly at the current reading. A rung's assembly is admitted only
for the rung `Ladder.finalize` picks at the node's latch and possession (`DUR-28`, `ClassAssembly.assembleOk`), a
resend after a reorganization included.

**The settlement repair.** `SPN-39`'s first step, "settle it if the network already shows it (in mempool or
confirmed) rather than re-sending", is read as a reading of what the network shows at the pass, not as the node's
settled mark: for a selected Escape `DUR-31` re-classifies the ladder on every pass and asks for a re-send after an
in-window reorganization, and `DUR-29` replaces a resident lower rung by a higher one, both possibly after the node
has settled the base. So `Kernel.due` no longer reads the mark on an Escape-role candidate, and on this layer the
reading that refuses a re-send is the permit's observation (`Lifecycle.quiet`): after a settlement of the base the
replacement and the re-send are admitted, and the settlement ends the permits under the id. Every reader of `due`
moves with it, among them the fire pass, the package test, the kernel send, the ladder pass (`Kernel.ladderAt`),
`RungAssembly.sendOk`, `Progress.sendable` and `Silence.releaseErased`. The kernel's own send reads no network, so on the layers below this one a settled Escape is due
again at the fire pass, the package test and the kernel send (`Exhibits.Lifecycle.settled_kernel_send_widened`). That
widening is chosen explicitly with the repair; this layer refuses every kernel send of an Escape
(`Lifecycle.kernelSendOk`). Neither the settlement nor the repair resets the latch or the release floor
(`Kernel.settle_track`, `Lifecycle.ladder_track_mono`). Where a history settles no Escape's base, nothing moves
(`Lifecycle.due_eq_pre_run`).

**The relation to the old abstractions.** The primary relation is from the new run to the earlier ones:
`Lifecycle.to_classed` gives a `ClassAssembly.Execution`, `Lifecycle.to_ladder` a `LadderRelease.Execution`,
`Lifecycle.to_settlement` a `Settlement.Execution`, and `ClassAssembly.to_labelled`, after `Lifecycle.to_classed`, a
`VariantReceipt.Execution`. A result proved over every execution of one of these four, or of a layer one of them
projects to, holds of this layer's runs through these theorems. `RungAssembly` is not among them. No theorem projects
a run of this layer, or of `ClassAssembly`, onto a `RungAssembly.Execution` that keeps its rung steps: `RungAssembly`'s
broader possession can select a higher rung or count a partial the variant-bound store refused
(`Exhibits.ClassAssembly.mismatch_unassembled`). `RungAssembly.of_ladder` reaches only its runs with no rung step.
`RungAssembly`'s results about rung steps are restated over the variant-bound possession (`ClassAssembly.assemble_sound`,
`ClassAssembly.assembled_origin`, `ClassAssembly.sent_in_order`, `ClassAssembly.held_origin`), and this layer's own
sends are stated by `Lifecycle.submitted_origin`. The relation maps this layer's executions to earlier ones and not
back: a concrete earlier execution is not thereby one of this layer's, so an earlier exhibit is evidence here only
where it is re-run on this layer. Each of those results keeps its statement (unchanged), and each its proof but
`Silence.due_pub`'s, which now also reads `Silence.pubCand_isEscape`; the runs they are proved over are the wider ones
the repaired `Kernel.due` admits. `RungAssembly.sent_in_order` and
`ClassAssembly.sent_in_order` remain statements about the runs that read any historical assembly (about the old
abstraction): the old layers admit sends this one refuses (`Exhibits.Lifecycle.stale_tuple_refused`,
`Exhibits.Lifecycle.kernel_escape_refused`), and no statement says every old run survives. `Recovery.awaiting`
applies through `Lifecycle.awaiting_tie` on its stated domain. The repair turns two recorded refusals into
admissions (`Exhibits.Lifecycle.settled_base_blocks_resend`, `Exhibits.Lifecycle.settled_base_blocks_replacement`)
and withdraws the theorem that stated them, this layer's `settled_refuses_send` at `0934016`. In its place stand the
two flipped exhibits, `Kernel.due_eq_pre`, `Kernel.due_escape_pre`, `Lifecycle.due_eq_pre_run`, `Kernel.settle_track`
and `Lifecycle.ladder_track_mono`. No other claimed property is weakened and no substantive premise is added.

**Exhibits.** `Exhibits.Lifecycle.lifecycle_run`: the ladder of `Exhibits.LadderShape` (fees 200, 500 and 683) over a
book, witness weights and readings built for it, with a release floor of 2. Nodes 1 and 2 accept the pair checked by
`LadderShape.check` (`Exhibits.Lifecycle.lifecycle_checked`); node 2's ladder pass, at its own read, lists rung 1;
node 2's partial reaches node 1 after node 1's own pass; node 1's finalization over the variant-bound possession is
rung 1, which alone has the quorum on its input; its assembly leaves one permit and its send enters `t1` in the
history. The truth moves to a mempool holding `t1` at a median of 5; node 1 reads `t1` resident, node 2's pass latches
rung 2, and node 1's assembly of rung 2 replaces `t1` and is sent. The truth moves to `t2` confirmed, node 1 reads it,
and the history's reading of the coin moves from awaiting to not. The run is a legal execution
(`Exhibits.Lifecycle.lifecycle_execution`), a `Settlement.Execution` with no Escape marked broadcast
(`Exhibits.Lifecycle.lifecycle_settled`). At the final truth `t1`, submitted, is neither resident nor confirmed.
Alternatives on the same fixture:
`Exhibits.Lifecycle.resend_after_eviction` (a second send of the same rung refused here and admitted by the classed
layer; after an observed eviction, a new assembly and the same rung sent again; after the eviction the inventory still
holds node 2's partial on `t1`),
`Exhibits.Lifecycle.reorg_resend` (node 1 reads `t1` confirmed and settles it, which marks the hot spend sharing its
input terminal and clears its pending entry and leaves the Escape unsettled; after a reorganization, read by node 1,
the consumed permit's send is refused here and admitted by the classed layer, and a new assembly and send of rung 1
inside the window are admitted, the Escape's latch and floor the same before and after),
`Exhibits.Lifecycle.settle_ends_permit` (node 1 holds a permit for rung 1 read at `fv`; it reads and settles `t1`
confirmed; the send is refused here and admitted by the classed layer, where the Escape is not settled),
`Exhibits.Lifecycle.resident_no_send` (a reading with the rung resident gives no permit),
`Exhibits.Lifecycle.stale_tuple_refused` (after a later pass at a reading where the rung's assembly fails, the earlier
assembly's send is refused here and admitted by the classed layer; a repeat of the request under its consumed Carrier
id is refused by the kernel, leaves the registry as it was, and the permit stays and its send is admitted),
`Exhibits.Lifecycle.prune_keeps_history` (pruning empties the registry and keeps the send),
`Exhibits.Lifecycle.fresh_after_prune` (an outstanding permit, then node 1's pruning past its armed horizon and before
the pair's expiry, which removes the pair and the permit; a fresh registration of the pair and a new window at 150;
the history still holds the first send, and the inventory node 2's partial on `t1`, which reaches node 1 again with
no new release by node 2 and gives rung 1 its quorum; the classed layer admits a send on the old assembly tuple and
this layer refuses it; a new assembly and send in the new lifetime are admitted, and the history holds `t1` twice),
`Exhibits.Lifecycle.send_reauthorized` (a truth that moves after the assembly does not stop the send; a send after
the window closes is refused on both layers),
`Exhibits.Lifecycle.read_refuses_assembly` (node 1's assembly of rung 1 is refused, here and on the classed layer,
after it reads an instant where the coin is not confirmed, and after it reads one where a transaction outside the
ladder spends the coin),
`Exhibits.Lifecycle.kernel_escape_refused` (at a floor of 1, node 1's base-path assembly at latch 0, a rise of the
latch to 2 and a kernel send that submits the base and marks the Escape broadcast are a legal classed run; here the
kernel send is refused, and rung 0, still the finalization, is assembled at the new reading and sent on the rung path,
entering the history with the Escape unmarked), `Exhibits.Lifecycle.settled_base_blocks_resend` (on that run, node 1
settles the confirmed base, which marks the Escape settled; while its reading shows the base confirmed its assembly
of rung 0 is refused; after a reorganization its new assembly of rung 0, the finalization at that state, is admitted,
`Kernel.due` holds of the Escape where `Kernel.duePre` does not, and the send inside the window is admitted on both
layers and enters the base in the history again, the latch and floor as before the confirmation; a send after the
window closes is refused on both layers; the same steps without the settlement send the base again),
`Exhibits.Lifecycle.settled_base_blocks_replacement` (on the first fixture at latch 1, node 1 reads the base resident,
another sender's, and settles it, which clears the paired spend's pending entry and marks the Escape settled, not
broadcast and not terminal; its assembly of rung 1 replacing the base is admitted and leaves a permit, and the send is
admitted on both layers and enters `t1`, the latch and floor unchanged; a send after the window closes is refused),
`Exhibits.Lifecycle.base_settle_ends_permit` (node 1 assembles rung 1 at the reading with the base resident and then
settles the base: the permit ends and the send is refused here, while the classed layer admits it on the historical
assembly), `Exhibits.Lifecycle.settled_kernel_send_widened` (on the classed layer, node 1 settles the base, resident as
another sender's, and its kernel send on the earlier base-path package test is admitted and submits the base again,
the Escape due under `Kernel.due` and not under `Kernel.duePre`; this layer refuses that send) and
`Exhibits.Lifecycle.lifecycle_due_pre` (`Lifecycle.due_eq_pre_run` applied to the whole lifecycle run, on which node 1
settles no Escape's base).
Not re-run here, and shown on the earlier runs only: an unusable Escape with arming and withholding
(`Exhibits.CommonRun.unusable_refined`, `Exhibits.CommonRun.unusable_withholds`) and a replacement with reordered
inputs (`Exhibits.AcceptedSet.replacement_refused`).

**Controls.** Two new, on shard 1. A rung send that needs no live permit (`Lifecycle.sendOk` reduced to the rung's
presence), with `Lifecycle.submitted_origin` stubbed, fails exactly `Exhibits.Lifecycle.resend_after_eviction`,
`Exhibits.Lifecycle.reorg_resend`, `Exhibits.Lifecycle.stale_tuple_refused`, `Exhibits.Lifecycle.fresh_after_prune`,
`Exhibits.Lifecycle.settle_ends_permit` and `Exhibits.Lifecycle.base_settle_ends_permit`. `Kernel.due` with its earlier
settled conjunct restored, which refuses an Escape-role candidate marked settled too, with `Kernel.due_escape_pre`
stubbed, fails exactly `Exhibits.Lifecycle.settled_base_blocks_resend`,
`Exhibits.Lifecycle.settled_base_blocks_replacement`, `Exhibits.Lifecycle.base_settle_ends_permit` and
`Exhibits.Lifecycle.settled_kernel_send_widened`. Six existing counts rise, and no existing stub list changes. The two
`DUR-13` T-clamp plants, which move the coerced arming, now also fail every `Exhibits.Lifecycle` theorem but
`Exhibits.Lifecycle.lifecycle_execution`, `Exhibits.Lifecycle.lifecycle_checked`, `Exhibits.Lifecycle.lifecycle_settled`
and `Exhibits.Lifecycle.lifecycle_due_pre`, fifteen, so their counts become 151 and 153; the holder decision that writes
the computed `T` on an armed node now also fails `Exhibits.Lifecycle.fresh_after_prune`, so its count becomes 15. A
vault-authorized set that holds the base txids alone now also fails `Exhibits.Lifecycle.lifecycle_run`, so its count
becomes 5. The replacement's ancestry read plain now also fails `Exhibits.Lifecycle.lifecycle_run`,
`Exhibits.Lifecycle.settled_base_blocks_replacement` and `Exhibits.Lifecycle.base_settle_ends_permit`, so its count
becomes 9. A rung's send that is not re-authorized at its own state now also fails
`Exhibits.Lifecycle.send_reauthorized`, `Exhibits.Lifecycle.settled_base_blocks_resend` and
`Exhibits.Lifecycle.settled_base_blocks_replacement`, so its count becomes 4.

**Remaining exclusions.**
- The kernel path is wider. On the layers below this one a settled Escape is due again at the fire pass, the package
  test and the kernel send, where the kernel's send reads no network
  (`Exhibits.Lifecycle.settled_kernel_send_widened`); results proved over every execution of those layers hold of the
  wider set, and this layer refuses every kernel send of an Escape. The settled mark is left on the record: only a
  birth writes it clear (`Kernel.born`), by the definitions and in no theorem here, and `Kernel.due` reads it for every
  other candidate.
- What a confirmed rung clears (`SPN-33`'s Hold and conflicting hot candidates) is the kernel's settlement, which
  this layer neither requires nor reads, and the re-classification of the other selected Escapes is not read by it;
  the confirmed branch of `Lifecycle.quiet` only withholds a send.
- Receipt-time expiry (`NCH-24`'s expiry branch), the release quota and `SPN-38`'s cursor, the bytes on the wire, and
  scheduling or service: none is modelled here.
- The backend's verdict and the truth of each reading, the witness weights and the chain's moves stay inputs; no
  theorem concludes that anything is included or confirmed.
- The retained-lifetime relations over every resident candidate of a run are section 24's
  (`Retained.latch_on_ladder`, `Retained.lifetime_mono`, `Retained.repeat_keeps`), over this layer's runs as over the
  earlier ones.

## 24. One retained lifetime

`BtcPolicy.Retained` and `BtcPolicy.Exhibits.Retained`, task `bps-keml.7`, base `16a32ab`. A module of theorems over
the existing runs: no definition changes, no theorem statement changes, no kernel event is added, and no protocol,
ADR decision or guard value changes. Requirements read: `DUR-21`, `DUR-27`, `DUR-28`, `DUR-29`, `DUR-31`, `SPN-32`,
`SPN-38`. Reused: `Ladder.release_latch`, `Ladder.release_floor`, `RungRelease.ladderAt_own`,
`LadderRelease.admits_ladder`, `LadderRelease.inventory_provenance`, `Lifecycle.to_ladder`,
`Lifecycle.submitted_origin`, `Lifecycle.births`, `Lifecycle.countAt` and `Kernel.ladderPass_keeps`. The accepted
ladder-shape property of section 21 is not needed: the latch bound follows from `Ladder.release_latch` at each pass.

**Before.** `Ladder.latch_bounded` and `Ladder.track_mono` hold over `Ladder`'s own run, one Escape per node.
On the composed run, `Lifecycle.ladder_track_mono` covers one ladder pass, and `Ladder.release_latch` and
`Ladder.select_sound` take the latch inside the ladder as a premise. No theorem carried the latch and the release
floor across every step of the composed run, said where one candidate's lifetime ends, or said what a repeat of a
resident pair does to the rung latch, the release floor and the Held partial set.

| Claim | Owner | Declaration | Domain, alphabet and premises |
| --- | --- | --- | --- |
| The latch stays on the ladder | `DUR-27` | `Retained.latch_on_ladder`, `Retained.life_latch_on_ladder` | Every `LadderRelease.Execution`, and so every `Lifecycle.Execution`, at every reachable state and honest node: each resident's latch is below the length of its own ladder. This is the premise `Ladder.release_latch` and `Ladder.select_sound` take, now proved on the run. Premise: `Sweep.Fresh`'s start |
| One step | `DUR-27` | `Retained.reg`, `Retained.step_frame`, `Retained.sweep_step`, `Retained.life_step` | `Retained.reg` holds a record's registration-owned fields: its commitment id, its pair, its base, the base's user-signature hash and the rungs above it. At a kernel step other than the ladder pass, each record after the step is a record from before it with the same fields and latch and, since `bps-xmq1.2`, a floor no lower (a fire pass that releases the base moves the floor past rung 0), or a record born at the step with an empty release state, after which the node holds more records under its id than before. At an admitted step of the checked run, a record that is not born keeps its fields, does not lower its floor and, while its earlier latch is on the ladder, does not lower its latch |
| The retained lifetime | `DUR-27`, `SPN-38` | `Retained.lifetime_mono` | Over a stretch of a `LadderRelease.Execution` in which no step births a record under commitment `k` at honest node `i` (`Lifecycle.births`), every record under `k` at the end has an ancestor at the state the stretch starts in, with the same registration-owned fields and with a floor and a latch no higher than its own. A fresh registration after pruning, or a rebirth, is a birth: it ends the lifetime, and its record starts at zero |
| One ladder pass | `DUR-27`, `SPN-38` | `Retained.pass_track`, `Retained.quiet_keeps`, `Retained.release_quiet` | At a ladder pass that `RungRelease.admits`, each record after the pass is one from before it with the same fields. Its release state either stays, or it becomes the release state the record's own read and release state compute. The second case needs an Escape-role record that is not hot and is due and authorized, and a computed release that lists a rung. A record whose own computed release lists nothing keeps its latch and floor, whatever the same pass releases for other records |
| A compatible repeat | `SPN-32`, `DUR-28` | `Retained.repeat_keeps`, `Retained.repeat_held`, `Retained.kept_filter` | Under `Registration.preserve`, taken as a premise (the value `Kernel.current` takes), an acceptance of a pair whose spend is resident leaves every record's registration-owned fields and release state as they were, in order, and the node id. This holds whether or not the acceptance is refused. The node's Held partial set (`VariantReceipt.held`) is also unchanged |
| The inventory | `DUR-21`, `DUR-27` | `Retained.inventory_provenance` | On the lifecycle run, every row of the partial inventory names an extracted signer, or an honest signer that emitted it either at a fire pass on the base's message (`LadderRelease.EmittedBase`) or at a ladder pass as a rung that its candidate's own release listed, above the base or, since `bps-xmq1.2`, the base on its candidate's own transaction (`RungRelease.EmittedRung`). No premise beyond the execution |
| Escape submissions | `DUR-28`, `DUR-29`, `DUR-31` | `Retained.escape_sent_selected` | Every Escape entry of the lifecycle run's submission history was sent by an honest node on a permit from an earlier admitted assembly by that node of the same rung and txid. That rung was the finalization at the node's latch over the variant-bound possession and passed the rung's check (`ClassAssembly.assembleOk`). No sweep step between the assembly and the send births a record under the commitment at the node, so the send falls in the lifetime the assembly was in. No kernel send adds an Escape entry (`Lifecycle.sentAt_not_escape`) |

**Reading.** Only a birth writes a record's registration-owned fields (`Kernel.born`, `Kernel.clawbackBorn`), and it
writes an empty release state. Only a ladder pass writes the latch of a record already resident, and the floor of
such a record is written by a ladder pass and, since `bps-xmq1.2`, raised past rung 0 by the fire pass that releases
its base (`Retained.step_frame`, `Kernel.ladderPass_keeps`). A lifetime of commitment `k` at node `i` is therefore a stretch with
no birth under `k` at `i`. A pruning removes records and births none. A fresh registration after pruning starts a new
lifetime, and the theorem does not apply across it rather than forbidding it (`Exhibits.Retained.fresh_resets`).
The results read the checked run, where `RungRelease.admits` makes each ladder pass carry the computed release. A
latch that falls on the unchecked kernel, from a supplied `env.ladder`, is not a regression of these runs.
Chain moves and observations leave every registry as it was (`Retained.sweep_step`), a settlement leaves every
latch and floor (`Kernel.settle_track`), and the history of exposure and submissions stays (`Lifecycle.history_kept`).
So a reorganization and a re-classification keep the track properties and the earlier exposure. On the lifecycle
layer every Escape entry of the history goes through the rung path and its selected rung's assembly. On the layers
below it, the kernel path can still send a settled Escape (section 23).

**The base and the cursor.** When this module landed, the base's one-time `released` bit was not tied to the ladder's
release cursor, and a base row came only from a fire pass. Since `bps-xmq1.2` (section 26) a base row comes from a
fire pass, which queues it for a candidate whose `released` bit is clear and which `SPN-38`'s account does not starve
(`Kernel.firePass`), or from a ladder pass whose release lists rung 0, for a candidate whose bit is clear
(`Kernel.baseEffects`); either pass then sets the bit and moves the floor past rung 0. A rung row comes only from a
ladder pass, for a rung above the base (`Kernel.rungEffects` queues nothing for index 0): on
`Exhibits.RungRelease.rung_on_run`, whose fire passes release the base first, the first ladder pass lists `r1` alone.
The ladder pass alone computes the cursor's interval; the fire pass reads the cursor only through the account its
check binds (`LadderRelease.starvedAt`) and writes only the floor past rung 0. `Retained.inventory_provenance`
states both alternatives and nothing about how they relate. No condition here asks an assembling node to emit a
fresh partial in the pass it assembles in: its possession is `VariantReceipt.held`, its own signatures and the peer
partials it kept. A partial delivered again is not a new release: in `Exhibits.Lifecycle.fresh_after_prune` node 2's
partial reaches node 1 again with no new release by node 2.

**Not claimed.** Full `SPN-38` quota accounting is not claimed. `Ladder.release` runs the cursor with its quota for
each candidate at each pass. No theorem here ties the base's `released` bit to the cursor's interval, binds the base
and the rungs to one per-pass accounting, or ties the quota to the rows emitted across passes. A latch and floor
that never fall within a lifetime are not cursor or quota conformance. Section 26 adds the per-pass accounting for
the rungs and, since `bps-xmq1.2`, for the base.

**The relation to the old abstractions.** Every existing result is unchanged: its statement, its proof and its
domain. The theorems stated over `LadderRelease.Execution`, among them `Retained.latch_on_ladder` and
`Retained.lifetime_mono`, hold of every run that projects to it: the lifecycle's through `Lifecycle.to_ladder`, and
`ClassAssembly`'s and `RungAssembly`'s through their own `to_ladder`. `Retained.life_latch_on_ladder`,
`Retained.inventory_provenance` and `Retained.escape_sent_selected` are stated over `Lifecycle.Execution` and hold of
the lifecycle layer alone.

**Exhibits.** `Exhibits.Retained.lifetime_on_run`: on the whole lifecycle run, from the state after node 1's
acceptance, no step births a record under the Escape's id at node 1. Node 1's Escape goes from latch 0 and floor 0 to
latch 2 and floor 3 at its own two ladder passes, and `Retained.lifetime_mono` applied to the run gives each record
under the id at the end its ancestor at the start. `Exhibits.Retained.fresh_resets`: on the run of
`Exhibits.Lifecycle.fresh_after_prune`, node 1's Escape holds latch 1 and floor 2. Its pruning empties node 1's
registry, and the fresh registration of the same pair births a record at latch 0 and floor 0. That stretch contains
a birth under the id, and the lifetime conclusion is false across it. `Exhibits.Retained.repeat_on_run`: on the same
run, node 2's acceptance under Carrier id 11 repeats its resident pair and keeps its records' fields and release
states, its Escape at latch 1 and floor 2, and its Held partial set. `Exhibits.Retained.refused_pass_keeps`: on the
run of `Exhibits.RungRelease.rung_on_run`, every rung of node 1's Escape is refused at its read at the last ladder
pass (`Exhibits.RungRelease.refused_rung_on_run`). The computed release lists nothing, the run takes the pass that
lists nothing, and the Escape's latch 2 and floor 3 are the same after it as before. `Retained.quiet_keeps` is
applied to that admitted pass. The run has one Escape at node 1, so a refused record beside a releasing one in the
same pass is stated (`Retained.pass_track`, record by record) and not exhibited. `Exhibits.Retained.latch_on_run`:
`Retained.life_latch_on_ladder` on the whole lifecycle run, at both honest nodes.

**Controls.** One new, on shard 2. A window write (`Kernel.withWindow`) that also empties the release state, with
`Retained.withWindow_frame` and `Silence.pubCand_withWindow` stubbed, fails exactly
`Exhibits.Retained.repeat_on_run`. Five existing counts rise, and no stub list changes. The two `DUR-13` T-clamp plants,
which move the coerced arming, now also fail `Exhibits.Retained.lifetime_on_run`, `Exhibits.Retained.fresh_resets`,
`Exhibits.Retained.repeat_on_run` and `Exhibits.Retained.refused_pass_keeps`, so their counts become 155 and 157.
Resident pair rebirth now also fails `Exhibits.Retained.repeat_on_run`, so its count becomes 41. A vault-authorized
set that holds the base txids alone, and the replacement's ancestry read plain, now also fail
`Exhibits.Retained.lifetime_on_run`, so their counts become 6 and 10.

**Remaining exclusions.** None of these is done here, and each stays a separate task:
- Receipt-time expiry eviction: removing an expired candidate when a partial arrives, with its response and refund
  (`NCH-24`'s expiry branch). Section 25 models it on the ledgered federation run.
- SILENCE over the chosen common execution: the concealment proof is not carried over this run. Section 28 carries
  it to the expiry-aware receipt on the ledgered federation run, and section 29 to the variant-aware receipt on the
  labelled one.
- Conditional delivery progress: section 27 derives a Held quorum on this run under named service, delivery and
  retention conditions. Submission and inclusion stay outside.
- The complete release cursor and quota: the base and the rungs under one per-pass accounting (`SPN-38`), as
  above. Section 26 states the rungs' accounting and, since `bps-xmq1.2`, the base's, with its own residuals.
- The bytes on the wire, scheduling and service, and the backend's truth stay outside, as in section 23.

## 25. Receipt-time expiry

`BtcPolicy.ReceiptExpiry` and `BtcPolicy.Exhibits.ReceiptExpiry`, task `bps-8bbx.1`, base `5439779`. A layer beside the
existing definitions: no definition changes, no theorem statement changes, no kernel event is added, and no protocol,
ADR decision or guard value changes. Requirements read: `NCH-24`, `NCH-25`, `SPN-41`, `POL-18`, `POL-19`. Reused:
`Kernel.receivePartial`, `Kernel.exemptEscape`, `Kernel.prune`, `Ledger.refundAtPrune`, `Ledger.markExposed`,
`Ledger.kept`, `Ledger.checked`, `Ledger.prune_refunds_only_unexposed_and_expired`, `FedSilence.lapply`,
`FedSilence.lrun`, `FedSilence.lrun_execution`, `FedSilence.fobs` and `Silence.obsOf`.

**The transition.** `ReceiptExpiry.lookup` reads the receipt's own sample. `ReceiptExpiry.keepsAt` is the prune
pass's expiry-or-exemption keep test for one candidate: unexpired at effective time, or paired with a non-broadcast
Escape whose installed window is open. The comparison is strict (`ReceiptExpiry.evicts_strict`). The exemption reads
no duress bit. On an expired lookup, `ReceiptExpiry.receive` evicts every record under the id that the keep test
rejects and stores nothing, and `ReceiptExpiry.answer` is `UNKNOWN_CANDIDATE`, as it is for a missing candidate
(`ReceiptExpiry.evicts_answer`). Otherwise the receipt is `Kernel.receivePartial` (`ReceiptExpiry.receive_unexpired`).
A record the lookup evicts is one the prune pass at the same sample collects (`ReceiptExpiry.evicted_pruned`). The
lookup does not run `SPN-41`'s armed removal, and it leaves the pending log alone.

**Accounting and authority.** `ReceiptExpiry.sysRecv` steps the node and its Hot ledger together. At an eviction the
ledger takes `Ledger.refundAtPrune` against the node the eviction leaves, so the refund is the prune pass's condition:
a row it drops was unexposed, past its signed expiry on the wall sample, with no record of its commitment resident
(`ReceiptExpiry.refund_only_permitted`). An exposed row keeps its key, amount, reservation time and expiry
(`ReceiptExpiry.exposed_kept`). Refundability is read off this node's own row for the commitment, and the accounting
unit stays the commitment, as decided for `F63` on 2026-11-05. Authority is a separate account. The arriving partial
joins the world's exposure history in every case (`ReceiptExpiry.wstep_exposure`). At the federation level, a
delivery leaves the partial inventory, the relays and the extracted set unchanged (`ReceiptExpiry.xapply_inventories`).
No eviction or refusal removes a signature from either account.

**Relation to the old abstraction.** Without an eviction, `sysRecv` is `Ledger.sysStep` on
`Kernel.Event.receivePartial` for every guard value (`ReceiptExpiry.sysRecv_unexpired`). `ReceiptExpiry.xapply` is
`FedSilence.lapply` with a delivered partial taken through `sysRecv`. On a schedule where no delivery evicts
(`ReceiptExpiry.unevicted`), its run is `FedSilence.lrun` and its legality is `FedSilence.llegal`
(`ReceiptExpiry.xrun_lrun`). Forgetting the ledgers leaves a `Federation.Execution` (`ReceiptExpiry.xrun_execution`)
under two more premises: the starting state is itself a `Federation.Execution` (`hx`), and every step of the schedule
is admitted where the run takes it (`ReceiptExpiry.xlegal`, `hl`). The absence of eviction gives neither: an unevicted
schedule can still hold an inadmissible step, such as a forge under a key not extracted. A result stated over the
ledgered run or over `Federation.Execution` then applies with its own premises as well. Each earlier result keeps its
statement about its own abstraction:
- `Ledger.retained_outside_prune_and_admission` stays true of `Ledger.sysStep`, where no receipt evicts. On the new
  step, the rows dropped at an eviction are exactly the ones `ReceiptExpiry.refund_only_permitted` names.
- `Kernel.receivePartial`'s boundary hypothesis, that the kernel models neither the lookup's eviction nor its refund,
  stays true of the kernel.

**Observer.** `ReceiptExpiry.XObs` is `FedSilence.FObs` with the channel answer to a delivered partial (receiver,
sender, answer). Its local observation is taken on the state the receipt leaves. Off an eviction its `FObs` part is
`FedSilence.fobs` (`ReceiptExpiry.xfobs_unevicted`). No SILENCE theorem is stated over `XObs` here; section 28 states it.

**Exhibits.** On `Exhibits.Ingress.req0` (signed expiry 200), whose pair `Ingress.check` computes, three honest nodes
with Hot ledgers run under `Kernel.current` and `Ledger.current`:
- `Exhibits.ReceiptExpiry.evicts_and_refunds`: node 3 never released the spend, and at wall 201 it evicts it, answers
  `UNKNOWN_CANDIDATE` and drops its unexposed charge in one step; the Escape, not looked up, stays resident;
- `Exhibits.ReceiptExpiry.equality_unexpired`: at wall 200 the lookup is live and the partial is stored;
- `Exhibits.ReceiptExpiry.duplicate_receipts_unchanged`: a second copy, stored or reaching an evicted candidate,
  changes neither registry nor ledger;
- `Exhibits.ReceiptExpiry.exposed_charge_stands`: node 1 released its partial, and its eviction keeps the exposed
  charge, both released partials and its own exposure row;
- `Exhibits.ReceiptExpiry.pruned_answers_unknown`: after a prune pass the lookup is `unknown` and nothing moves;
- `Exhibits.ReceiptExpiry.delayed_slot_both_pins`: with a holder decision at wall 150, the Escape's window closes
  past the expiry under either PIN (390 normal, 290 duress), and at wall 260 the spend and its Escape are live. At
  wall 400 the spend evicts. The partials there are forged under an extracted key, since no honest node releases
  before wall 260 on that schedule, and the receipt rule does not read a partial's origin;
- `Exhibits.ReceiptExpiry.lifecycle_unevicted`: on `Exhibits.Lifecycle.lifecycle_run`'s federation trace no delivery
  meets an expired lookup;
- `Exhibits.ReceiptExpiry.answer_detects_expiry`: from one state, the observer reads found at wall 200 and
  `UNKNOWN_CANDIDATE` at wall 201.

**Controls.** One new shard-2 control drops the exemption from `ReceiptExpiry.keepsAt` and fails exactly
`Exhibits.ReceiptExpiry.delayed_slot_both_pins`, with `ReceiptExpiry.evicts_strict` and
`ReceiptExpiry.evicted_pruned` stubbed. Existing controls that now also reach this section:
- the two `DUR-13` T-clamp plants and the hot domain read off the expiry alone (`DUR-13`, `DUR-14`) move the
  holder decision's window and fail `Exhibits.ReceiptExpiry.delayed_slot_both_pins`, so their counts become 156,
  158 and 8;
- the `SPN-33` plant that clears an exposure bit once its candidate is gone fails
  `Exhibits.ReceiptExpiry.exposed_charge_stands` and `Exhibits.ReceiptExpiry.pruned_answers_unknown`, so its count
  becomes 3;
- that plant and the one that re-times a row at exposure falsify `ReceiptExpiry.exposed_kept`'s statement, and both
  now stub its proof.

**Remaining exclusions.**
- The lifecycle run itself does not take this receipt. `Lifecycle.Execution` and the variant-bound store of section 19
  still read no expiry, and permits do not end at an eviction (`Lifecycle.ends`). The useful lifecycle run is unaffected,
  since it has no evicting delivery. The contract for carrying the receipt onto that run is
  `receipt-lifecycle-contract.md`.
- The other checks of `NCH-24`'s list are as `Kernel.receivePartial` and `VariantReceipt.storable` model them, and
  `Answer.found` means only that the lookup passed.
- The answer's wire bytes, the store lock, response timing and `NCH-8`'s sender back-off are outside.
- SILENCE over `XObs` (`bps-8bbx.2`) is not done here; section 28 does it.
- The release cursor and quota (`bps-8bbx.4`) are not done here; section 26 does them. An eviction deletes the
  record with its latch, floor and `released` bit, and a later registration is a birth that starts at zero.

## 26. The release quota at each pass

`BtcPolicy.ReleaseQuota` and `BtcPolicy.Exhibits.ReleaseQuota`, task `bps-8bbx.4`, base `8ceba91`. As `bps-8bbx.4`
landed it was a layer beside the existing definitions: no definition changes, no theorem statement changes, no kernel
event is added, and no protocol, ADR decision or guard value changes. This section also records the correction
`bps-xmq1.2`, which changed definitions and theorem statements (*The base under the account* below). Requirements
read: `SPN-38`, `DUR-21`, `DUR-27`, `NCH-23`, `SPN-32`. Reused:
`Ladder.release`, `Ladder.relOf`, `Ladder.lowest`, `Ladder.cursorOf`, `Cursor.pass`, `Cursor.affordableRungs`,
`Cursor.rungBudget`, `Kernel.ladderAt`, `Kernel.rungEffects`, `Kernel.firePass_effect`, `RungRelease.readAt`,
`RungRelease.ladderAt_own`, `RungRelease.escape_nodup`, `LadderRelease.admits_ladder`, `LadderRelease.withheldAt`,
`Retained.lifetime_mono` and `Lifecycle.births`.

**Before.** `Ladder.release` runs `SPN-38`'s cursor for one candidate at one pass, and `Cursor.batch_fits` bounds
the interval the cursor gives. On the composed run, `Retained.pass_track` says a record's release state after a
ladder pass is the computed one, and `Retained.inventory_provenance` names the two kinds of row. No theorem tied the
interval the pass computed to the rows the step queued, the slots it consumed and the floor it left, or said that a
rung is not queued twice.

**The account of one pass.** `ReleaseQuota.account` is `Ladder.release`'s own computation, match for match, with
the cursor's interval kept beside the rungs and the release state (`ReleaseQuota.account_release`): the interval is
not an input. `ReleaseQuota.consumed` is the interval's rung count `U + 1 − F` when the pass releases a rung, and `0`
otherwise, since "Only a pass that released at least one rung MUST set `release_floor = U + 1`". A releasing pass
starts at `F = max(release_floor, a)`, lists the admissible rungs of `[F, U]`, sets the latch to the verdict's rung
and the floor to `U + 1`, and consumes at most `affordable_rungs` slots, so `consumed × inputs_per_variant ≤
rung_budget` (`ReleaseQuota.account_released`). A pass that lists nothing keeps the release state and consumes
nothing (`ReleaseQuota.account_quiet`); with `affordable_rungs = 0` that is every pass (`ReleaseQuota.account_zero`).
Each listed rung lies at or above the floor before the pass and below the floor after it
(`ReleaseQuota.account_mem`). A refused rung inside `[F, U]` is listed to nobody, and when the pass lists another rung the floor still passes it.

**The pass on the run.** `ReleaseQuota.passAccount` is the account the kernel's ladder pass acts on for one record:
nothing on a poisoned node under `Kernel.PoisonGate.asserted`, nothing for a record `Kernel.ladderAt`'s gate leaves
out (Escape role, not hot, due and authorized), and otherwise `ReleaseQuota.account` at the record's own read and
release state. At a ladder pass `RungRelease.admits` admits, the node's registry after the step is its registry with
each record's release state replaced by its account's and its `released` bit set when its account lists rung 0, and
the step's effects are each record's `Kernel.baseEffects` and `Kernel.rungEffects` of its account's rungs
(`ReleaseQuota.pass_account`). For an Escape-role record the effects
under its commitment are exactly its own (`ReleaseQuota.pass_under`). `ReleaseQuota.pass_quota` puts the four
together for one record and one pass: the observation and verdict, the interval and `F`, the listed rungs, the rows
queued under the commitment, their number against `consumed × inputs_per_variant` and `rung_budget`, `consumed`
against `affordable_rungs`, and the record after the step with the verdict's latch and floor `U + 1`, its `released`
bit set when rung 0 is listed; or, when
nothing is listed, the record unchanged, nothing consumed and no row. The count takes one premise, that every rung
above the base spends as many inputs as the base (`CHN-16`'s ordered inputs; `LadderShape.CheckedTrace` checks them
at ingress, and the execution does not carry it). When rung 0 is listed, its slot queues at most one row, the base's,
which `Federation.fanout` expands to one row per input, so the rows number at most `(consumed − 1) ×
inputs_per_variant + 1` (`ReleaseQuota.pass_count`). The same statements hold at a ladder pass of `LadderRelease`'s run and of the
lifecycle run (`ReleaseQuota.pass_account_ladder`, `ReleaseQuota.pass_account_life`,
`ReleaseQuota.pass_quota_life`).

**Across a lifetime.** Under `Registration.preserve`, every honest node's ids stay distinct on the run
(`ReleaseQuota.ids_nodup_run`). Over a stretch of `LadderRelease.Execution` with no birth under `k` at honest node
`i`, a rung listed for the record under `k` at a ladder pass is below every rung listed for it at any later pass
(`ReleaseQuota.no_relist`; on the lifecycle run, `ReleaseQuota.life_no_relist`): "rungs already queued … MUST NOT
be re-queued merely to reconstruct the prefix". The cumulative release of a lifetime is therefore a run of disjoint
intervals, each counted once. A delivered partial adds no inventory row and moves no record's registration-owned
fields or release state (`ReleaseQuota.redelivery_keeps`): a delivery, first or repeated, is not a release.

**The base under the account.** Task `bps-xmq1.2`, base `5b33149`: a model correction under the owner's direction,
"the base obeys the budget too; a starved node sends nothing". No requirement, ADR decision or guard value changed;
`SPN-38` stays as written.

*Before.* As `bps-8bbx.4` landed, the base's partial was outside this accounting: the fire pass read no quota and no
anchor, queued the base's row for every due, authorized record not withheld whose `released` bit was clear, and the
ladder pass counted rung 0's slot and queued nothing for it, so with `affordable_rungs = 0` the fire pass still
queued the base's rows. The 2026-11-13 next-steps plan's review classified this as a gap in the model. `SPN-38`
releases "the **prefix** of rungs from the release floor", the floor starts at 0 and the base is rung 0, so with
`affordable_rungs = 0` the text releases no partial of the candidate, the base included, and no later pass changes
that (`Cursor.stuck_forever`). The case was reachable: `SPN-38`'s own boundary rows put a two-input candidate at a
quota of 3 at `none`, the specification sets no lower bound on `per_peer_quota_per_min` (`MAN-9`), and no rule caps
an Escape's, a hot spend's or a claw-back's input count (`CHN-23`, `CHN-35`); at the default quota of 600 the case
needs 599 inputs per variant. The owner chose to change the model, not `SPN-38`.

*The kernel.* The kernel reads no quota, so `SPN-38`'s account at a fire pass is an input, as `DUR-21`'s verdict is:
`Kernel.Env.starved` lists the commitment ids whose base the account does not list, and `Kernel.firePass` neither
queues a row for a candidate it starves nor marks it released (`Kernel.Env.starves`); such a candidate is left as it
was, and every row the pass queues is the base row of a candidate it does not starve (`Kernel.firePass_starved`,
`Kernel.firePass_effect_fed`). A candidate the fire pass newly releases also has its release floor set to
`max(floor, 1)`, its latch untouched: `SPN-38`'s "Only a pass that released at least one rung MUST set
`release_floor = U + 1`", with `U = 0` (`Kernel.firePass`, `Kernel.firePass_keeps`). With nothing withheld and
nothing starved the fire pass queues and releases what the kernel's did before, and moves those floors as well
(`Kernel.firePass_nothing_withheld`). The ladder pass releases the base as rung 0 of the prefix: for a record
whose listing contains rung 0 and whose `released` bit is clear it queues the base's row, the fire pass's row, before
the rows of the rungs above it (`Kernel.baseEffects`, then `Kernel.rungEffects`), and it sets `released` on every
record whose listing contains rung 0; under `Kernel.PoisonGate.asserted` a poisoned node still releases nothing at
either pass. `released` is the one bit both passes read and set, so whichever pass sends the
base, the other sends no second row of it.

*The account at the fire pass.* `LadderRelease.releaseOk` admits a fire pass only when its starved list is
`LadderRelease.starvedAt` at the pass's state: the ids of the acting node's records, of every class, that are not yet
released and either afford no rung at their base's input count (`Cursor.affordableRungs` at the run's quota is 0) or
have a release floor past rung 0 (`LadderRelease.starved_iff`). `LadderRelease.fill` computes it. Only records not
yet released are read, so a fire pass after the base is out is unaffected by the floor.

*The results.* Each is stated at a pass `LadderRelease`'s run admits (a ladder pass it admits is one
`RungRelease.admits` admits, `LadderRelease.admits_ladder`) or over that run, and reaches the lifecycle run through
`Lifecycle.to_ladder`:
- `ReleaseQuota.fire_quota`: at a fire pass `LadderRelease.admits` admits, every row the pass queues is the base row
  of a resident record that is not yet released, has its floor at rung 0 and has a rung affordable at its input
  count, so its inputs number at most `rung_budget` (`Cursor.rungBudget`): the base's rows, one per input once
  fanned out, fit one pass's budget.
- `ReleaseQuota.ladder_base`: at a ladder pass `RungRelease.admits` admits, on a node whose ids are distinct, for a
  resident Escape-role record, the rows under its commitment are its base row, exactly when its account lists rung 0
  and it is not yet released, followed by the rows of its listed rungs above the base; the record under its id after
  the pass is released exactly when it was or its account lists rung 0.
- `ReleaseQuota.starved_silent`, and `ReleaseQuota.starved_silent_life` on the lifecycle run: under
  `Registration.preserve`, at an admitted fire or ladder pass of an honest node, a resident record with no rung
  affordable at its input count gets no row under its commitment, its base included, and the record under its id
  after the pass keeps its `released` bit, latch and floor. A starved node sends nothing for that candidate. The
  result reads `affordable_rungs = 0` alone; for a record whose floor is past rung 0 the fire pass queues no base row
  (`ReleaseQuota.fire_quota`), and no account lists rung 0 below the floor (`ReleaseQuota.account_mem`).
- `ReleaseQuota.baseOut` is the base rows a step queues under a commitment: a fire pass's rows under it, or a ladder
  pass's `Kernel.baseEffects` of the records under it. `ReleaseQuota.base_once_paths`: under
  `Registration.preserve`, once any pass of an honest node, fire or ladder, queues a base row under a commitment, no
  later pass of that node, fire or ladder, at any environment, queues one, over every stretch of steps none of which
  births a record under the commitment at the node. `ReleaseQuota.base_once`, its form for fire passes, keeps its
  statement. `ReleaseQuota.baseOut_length`: on a node whose ids are distinct, one step queues at most one base row
  under a commitment.

*Earlier layers only.* `RungRelease`'s run, and `PreRelease`'s below it, bind no account at the fire pass: the starved
list is whatever the step carries, and `RungRelease.fill` does not set it, so there the base is still released
outside the quota. `Exhibits.ReleaseQuota.base_separate` is now stated on `RungRelease`'s run as that layer's
limiting counterexample. The two refinements are one over histories whose fire passes are taken where no Escape-role
candidate retains a rung and carry the account (`LadderRelease.rung_iff` with `LadderRelease.AccountBound`); without
the account a run here is still one there (`LadderRelease.to_rung`).

*Statements changed, and why.* Each was false, or would not prove, once the fire pass reads the account and the
ladder pass releases the base:
- `Kernel.Env` gains the `starved` field; `Kernel.firePass` reads it in its release filter and in its `released`
  mark, and sets the floor of a candidate it newly releases to `max(floor, 1)`; `Kernel.ladderPass` queues
  `Kernel.baseEffects` before `Kernel.rungEffects` and sets `released` when the listing contains rung 0.
- `Kernel.firePass_nothing_withheld` takes the added premise that nothing is starved, and its right-hand side moves
  the floor of each candidate it newly releases. `Kernel.firePass_split`'s registry component marks a candidate
  released, and moves its floor, only when it is also not starved; its other components are unchanged.
  `Kernel.firePass_keeps` lets a released candidate's floor become `max(floor, 1)`, and `Retained.step_frame` lets a
  step other than the ladder pass raise the floor while keeping the latch.
- `Kernel.ladderPass_effect` gains the alternative that the row is the base row of a candidate not yet released whose
  release lists rung 0. `Kernel.ladderPass_no_rungs` takes the added premise that no listing contains rung 0; the
  base-listing case is the new `Kernel.ladderPass_no_rungs_base`, every row then a base row. `Kernel.ladderPass_keeps`
  lets the `released` bit change beside the release state and adds that it only rises.
- `RungRelease.EmittedRung`, and with it the text-unchanged `RungRelease.inventory_provenance`,
  `LadderRelease.inventory_provenance` and `Retained.inventory_provenance`, admits a ladder-pass row on the
  candidate's own transaction where its release lists rung 0. `RungRelease.rung_origin` gains the same alternative,
  for a candidate not yet released. `RungRelease.refused_rung`'s conclusion is widened: the row is the base's, with
  rung 0 listed, or a rung above the base at another index than the refused one.
- `LadderRelease.releaseOk`'s fire case also compares the starved list with `LadderRelease.starvedAt`, and
  `LadderRelease.fill` fills it. `LadderRelease.releaseOk_iff_bare` and `LadderRelease.fire_available` take the added
  premise that the fire pass carries that list; `LadderRelease.rung_iff` takes `LadderRelease.AccountBound`.
- `Possession.BaseReady` adds that the fire pass's account does not starve the record.
- `ReleaseQuota.pass_account`, `ReleaseQuota.pass_account_ladder`, `ReleaseQuota.pass_account_life`,
  `ReleaseQuota.pass_under`, `ReleaseQuota.pass_quota` and `ReleaseQuota.pass_quota_life` restate the ladder pass's
  output: `Kernel.baseEffects` before `Kernel.rungEffects`, and the record after the pass released when rung 0 is
  listed. `ReleaseQuota.pass_count`'s third conjunct, for a listing that contains rung 0, drops the premise that the
  record is already released and bounds the rows by `(consumed − 1) × inputs_per_variant + 1`, the base's one row
  added; its quota bound is unchanged.
- `Exhibits.LadderPass.rung_rows` queues the base's row first; in `Exhibits.LadderPass.base_only` a listing of rungs 1
  and 2 queues nothing, and the listing with rung 0 as well queues the base's row alone;
  `Exhibits.LadderRelease.base_withheld_on_run`'s inventories, on both refinements, are node 2's base and `r1`
  partials from its ladder pass, so the two refinements differ there in admission alone;
  `Exhibits.ReleaseQuota.base_separate` moved to `RungRelease`'s run, its quota-600 conjuncts to
  `Exhibits.ReleaseQuota.base_metered`.
- With the fire pass moving the floor, the values of `Exhibits.ReleaseQuota.quota_short`,
  `Exhibits.ReleaseQuota.cumulative_passes`, `Exhibits.ReleaseQuota.refused_inside_interval`,
  `Exhibits.ReleaseQuota.base_metered`, `Exhibits.ReleaseQuota.base_separate` and
  `Exhibits.ReleaseQuota.base_by_ladder` changed: a ladder pass after the fire pass computes an interval from 1 and
  lists no rung 0. They are stated as now under **Exhibits** below. `Exhibits.ReleaseQuota.fire_floor` is new, and
  the exhibit of a base with no rung above it is named `Exhibits.ReleaseQuota.base_no_ladder`.

ReleaseQuota.fire_reads_no_quota, which said that `LadderRelease.withheldAt` and the fire pass's check are the same
under every quota and anchor, is removed: it is false now, since the check reads the quota through
`LadderRelease.starvedAt`. `ReleaseQuota.fire_quota` takes its place.

**Eviction.** The accounting keeps no state across passes beyond the record's own release state: the quota is a
per-candidate bound on each pass, with no counter to refund. Section 25's eviction deletes the record with its
latch, floor and `released` bit, and a later registration is a birth with a fresh release state, so
`ReleaseQuota.no_relist`, `ReleaseQuota.base_once` and `ReleaseQuota.base_once_paths` do not reach across it, the new
lifetime lists its rungs again, and its base is queued again, the birth having cleared `released` (`Kernel.born`);
that new lifetime's base row is not exhibited here; section 32 exhibits it on section 30's layer (`Exhibits.ReceiptQuota.rebirth_requeues`). A row for a rung the earlier lifetime released carries a message already exposed, which the exposure
history kept (`Lifecycle.history_kept`; on section 25's run, `ReceiptExpiry.wstep_exposure`): it is counted against the new lifetime's quota and exposes nothing new. A
rung the earlier lifetime never released is a new release. The results here are
stated over runs with no evicting delivery; section 32 restates them over section 30's layer, evicting deliveries included. The Hot ledger refund at an eviction is `POL-18`'s, keyed by commitment
as decided for `F63`, and is a separate account from this quota.

**Observer.** No step, effect or response is added, so `FedSilence.FObs` and `ReceiptExpiry.XObs` need no new
field: the rows this section counts are the ladder pass's effects as before. `bps-xmq1.2` adds an environment field
and no step, effect or response; the base row a ladder pass now queues is the same queued partial the fire pass
queues for that base.

**Exhibits.**
- `Exhibits.ReleaseQuota.lifecycle_accounts`: on `Exhibits.Lifecycle.lifecycle_run`, unchanged, each node's two
  ladder passes compute `[1, 1]` (the base inadmissible at that read, `a = 1`) and then `[2, 2]`, one slot each,
  floors 2 and 3, the release states the run records.
- `Exhibits.ReleaseQuota.quota_short` and `Exhibits.ReleaseQuota.cumulative_passes`: on a run of `RungRelease`'s
  refinement at a quota of 3, one rung affordable over the base and two rungs with the latch at 2, the fire passes
  queue the base rows of nodes 1 and 2 and set their floors to 1; node 1's four ladder passes then compute `[1, 1]`,
  `[2, 2]` and no interval twice, floors 2, 3, 3 and 3, one slot each at the first two and none after. Rung rows come
  from the first two, `r1`'s then `r2`'s, and nothing is queued again (`Exhibits.ReleaseQuota.quota_run_execution`,
  `Exhibits.ReleaseQuota.count_on_run`).
- `Exhibits.ReleaseQuota.fire_floor` (`bps-xmq1.2`): on the same run, node 1's fire pass (step 8) queues the base's
  row, marks it released and sets the floor to 1, the latch untouched; node 1's next ladder pass (step 11) computes
  `[1, 1]`, spends no slot on rung 0 and lists rung 1.
- `Exhibits.ReleaseQuota.refused_inside_interval`: after the fire pass set the floor to 1, the interval `[1, 2]` with
  rung 1 refused lists rung 2 alone, consumes two slots, sets the floor to 3 and queues `r2`'s row alone; the next
  pass computes no interval.
- `Exhibits.ReleaseQuota.nothing_released`: on `Exhibits.RungRelease.rung_on_run`'s run, a pass where every rung is
  refused computes no interval, consumes nothing and keeps latch 2 and floor 3.
- `Exhibits.ReleaseQuota.base_metered` (`bps-xmq1.2`): a two-input base at a quota of 3 (`rung_budget = 1`,
  `affordable_rungs = 0`) on a legal run of `LadderRelease`'s refinement. The Escape is starved at node 1's fire pass
  (step 8, `LadderRelease.starvedAt`), which queues nothing for it; the ladder pass (step 9) computes no interval,
  lists nothing and keeps the release state at zero, the base unreleased; the run's inventory holds no row under the
  Escape's commitment. At a quota of 600 the same fire pass queues the base's row, one per input, and sets the floor
  to 1, and the same ladder pass computes `[1, 2]` and lists both rungs above the base.
- `Exhibits.ReleaseQuota.base_separate` (restated by `bps-xmq1.2`): the same history on `RungRelease`'s refinement,
  whose fire pass binds no account. At a quota of 3 node 1's fire pass (step 8) still queues the base's row, one per
  input, marks the base released and sets the floor to 1, and its ladder pass (step 9) computes no interval, lists
  nothing and keeps that release state, floor 1 and the base released: the earlier layer's limiting counterexample.
- `Exhibits.ReleaseQuota.base_by_ladder` (`bps-xmq1.2`): on a legal run of `LadderRelease`'s refinement at a quota of
  600, node 1's ladder pass before any fire pass (step 7) lists rung 0 with rung 1, queues the base's row and `r1`'s
  and marks the base released, and node 1's later fire passes (steps 9 and 13) queue nothing for it. In the other
  order, on `Exhibits.ReleaseQuota.base_metered`'s run at the same quota, the fire pass (step 8) queues the base's
  rows and sets the floor to 1, and the ladder pass (step 9) lists rungs 1 and 2, spends no slot on rung 0 and
  queues only the rungs' rows.
- `Exhibits.ReleaseQuota.repeat_passes` (`bps-xmq1.2`): `Exhibits.ReleaseQuota.base_by_ladder`'s history at a quota
  of 3. Node 1's three ladder passes list `[0]`, `[1]` and `[2]`, one slot each, its two fire passes queue nothing,
  and over the whole run the inventory holds one row on the base's own transaction.
- `Exhibits.ReleaseQuota.base_no_ladder` (`bps-xmq1.2`): at a quota of 3, on legal runs of `LadderRelease`'s refinement,
  `Exhibits.Ingress.es0`, one input and no rung, has one rung affordable and node 1's fire pass (step 8) releases
  its base; `Exhibits.ReleaseQuota.esN`, two inputs and no rung, has none affordable, and nothing is released under
  its commitment.
- `Exhibits.ReleaseQuota.shared_peer` (`bps-xmq1.2`): one kernel step, not a run. Two Escapes at node 1, one input
  each at a quota of 3, each with one rung affordable, not released and its floor at 0, so neither is starved and the
  fire pass's environment starves nothing: one fire pass fans out both bases, two rows signed by node 1, against a
  `rung_budget` of 1. An account kept per candidate is not `NCH-15`'s shared rate limit.
- `Exhibits.ReleaseQuota.redelivery_not_release`: on the lifecycle run a repeated delivery adds no row and moves no
  release state, and the next pass lists rung 2, not rung 1; on `Exhibits.Lifecycle.fresh_after_prune`'s run, after
  the fresh registration, the new lifetime's pass lists rung 1 again.
- `Exhibits.ReleaseQuota.no_relist_on_run`: `ReleaseQuota.life_no_relist` applied to the lifecycle run.

**Controls.** One new, on shard 1. A ladder release that leaves the release floor where it was after a releasing
pass (`Ladder.after`), so that the next pass lists its prefix again, with `Ladder.release_floor`,
`Ladder.release_one_rung` and `ReleaseQuota.account_release` stubbed, fails 25 exhibits: among them
`Exhibits.ReleaseQuota.cumulative_passes`, `Exhibits.ReleaseQuota.lifecycle_accounts`,
`Exhibits.ReleaseQuota.refused_inside_interval`, `Exhibits.Lifecycle.lifecycle_run` and
`Exhibits.Ladder.refused_inside_prefix`. Existing controls that now also reach this section:
- the refused rung inside the prefix (`DUR-27`) also fails `Exhibits.ReleaseQuota.refused_inside_interval`, so its
  count becomes 2, and it stubs `ReleaseQuota.mem_relOf` and `ReleaseQuota.relOf_length`;
- the ladder pass whose release is not the computed one (`DUR-27`) stubs `ReleaseQuota.ladder_eq`, its count
  unchanged;
- the two `DUR-13` T-clamp plants fail every new exhibit but `Exhibits.ReleaseQuota.quota_run_execution`, and
  `Exhibits.ReleaseQuota.no_relist_on_run` twice, so
  their counts become 166 and 168; the computed-`T` write fails `Exhibits.ReleaseQuota.redelivery_not_release`, 16;
- resident pair rebirth fails `Exhibits.ReleaseQuota.no_relist_on_run`, 42;
- the replacement's ancestry read plain (`F54`) and the vault-authorized set of base txids alone fail
  `Exhibits.ReleaseQuota.lifecycle_accounts`, `Exhibits.ReleaseQuota.redelivery_not_release` and
  `Exhibits.ReleaseQuota.no_relist_on_run`, so their counts become 13 and 9.

**Controls of `bps-xmq1.2`.** Two new:
- on shard 14, a fire pass whose account starves no base (`LadderRelease.starvedAt` lists nothing), with
  `LadderRelease.starved_iff` stubbed, fails exactly 2 exhibits: `Exhibits.ReleaseQuota.base_metered` and
  `Exhibits.ReleaseQuota.base_no_ladder`;
- on shard 17, a ladder pass that sends the base without marking it released (`Kernel.ladderPass` leaves `released`
  as it was), with `Silence.ladderPass_pub`, `ReleaseQuota.baseOut_marks`, `ReleaseQuota.pass_account` and
  `ReleaseQuota.step_released` stubbed, fails exactly 2: `Exhibits.ReleaseQuota.base_by_ladder` and
  `Exhibits.LadderRelease.base_withheld_on_run`.

Existing controls this change moved:
- the two `DUR-13` T-clamp plants also fail `Exhibits.ReleaseQuota.base_metered`,
  `Exhibits.ReleaseQuota.base_by_ladder`, `Exhibits.ReleaseQuota.repeat_passes`, `Exhibits.ReleaseQuota.base_no_ladder`,
  `Exhibits.ReleaseQuota.shared_peer`, `Exhibits.ReleaseQuota.fire_floor` and `Exhibits.LadderPass.base_only`, so
  their counts become 185 and 187;
- the ladder release that leaves the release floor where it was (`SPN-38`) still fails 25 exhibits, now
  `Exhibits.ReleaseQuota.repeat_passes` in place of `Exhibits.ReleaseQuota.count_on_run`, whose values the plant no
  longer changes;
- the fire pass that releases past the pre-release verdict (`DUR-21`) drops `Env.withholds` beside the new
  `Env.starves`, also stubs `Kernel.firePass_effect_fed` and `ReleaseQuota.firePass_effects`, and fails 13 exhibits:
  `Exhibits.LadderRelease.base_withheld_on_run` is no longer among them, since on its history node 2's ladder pass
  (step 7) now sends the base and marks it released, so the later fire pass has nothing to send;
- the ladder pass whose release is not the computed one (`DUR-27`) also stubs `LadderRelease.to_rung`, its count
  unchanged.

**Remaining exclusions.**
- The kernel's package test, `Kernel.packageAccepted`, is unchanged and still reads the node's own `released` bit, so
  on that path a node whose account never lets it release its own base passes no package test from Held partials.
  The lifecycle run's rung assembly (`ClassAssembly.assembleOk`) uses variant-bound possession at the latch.
  The retained path supplies eligible possession to the same walk, as described in `DUR-28`'s formal scope.
  `DUR-29` says "A quorum of exact remote witnesses can satisfy assembly without a local signature".
- At a starved node `DUR-27`'s cumulative prefix has no pass that discharges it: with `affordable_rungs = 0` no pass
  releases anything for the candidate (`ReleaseQuota.starved_silent`, `Cursor.stuck_forever`), and `DUR-27`'s text is
  unchanged.
- The shared per-peer quota across candidates and messages (`NCH-15`) is not bounded by the per-candidate account:
  in `Exhibits.ReleaseQuota.shared_peer` two one-input candidates' bases leave in one fire pass, two rows for the
  same peers against a `rung_budget` of 1. Retransmission schedules (`NCH-8`) and the bytes on the wire stay outside.
- `ReleaseQuota.pass_count` counts the effects the ladder pass queues: a listed base is one effect, which
  `Federation.fanout` expands to one row per input, so the count is not the rows on the wire. A fire pass that sends
  the base moves the floor past rung 0 (`Kernel.firePass`, `Exhibits.ReleaseQuota.fire_floor`); on `LadderRelease`'s
  run no step of the lifetime lowers it (`Retained.lifetime_mono`), and no account lists a rung below the floor
  (`ReleaseQuota.account_mem`), so no later ladder pass of that lifetime spends a slot on rung 0. That
  composition is not stated as one theorem here; on section 30's layer it is `ReceiptQuota.fire_no_base_slot`
  (section 32).
- The quota is one run-wide value (`Ladder.Cfg.quota`), so nodes cannot differ, while `NCH-15` says "The quota is per
  node, not sealed".
- The equal-inputs premise of the count is not derived on the run here. On a run of section 30's layer whose
  federation steps are `LadderShape.CheckedTrace`'s it is derived (`ReceiptQuota.inputs_inv`,
  `ReceiptQuota.pass_count_checked`, section 32); `ReleaseQuota.pass_quota` and `ReceiptQuota.pass_quota_layer`
  still take it at one pass.
- Runs with an evicting delivery (section 25) are not covered here. Section 32 states the one-pass, starved,
  no-relist and base-once results on section 30's layer, evicting deliveries included, with a birth at the
  fresh release state (`ReceiptQuota.birth_fresh`), and exhibits a new lifetime's base queued again after its
  birth (`Exhibits.ReceiptQuota.rebirth_requeues`).
- Whether a request at the default quota's boundary fits `NCH-10`'s `max_msg_bytes` was not measured.

## 27. Release to possession under service

`BtcPolicy.Possession` and `BtcPolicy.Exhibits.Possession`, task `bps-8bbx.3`, base `466e2e0`. A layer beside the
existing definitions: no definition changes, no theorem statement changes, no kernel event is added, and no protocol,
ADR decision or guard value changes. It is an explicitly conditional result: every condition below is a named premise
of the theorem that uses it. Requirements read: `DUR-28`, `DUR-27`, `DUR-21`, `DUR-10`, `NCH-23`, `NCH-24`, `NCH-25`
and `SPN-38`. Reused: `Progress.Profile`, `Lifecycle.Execution`, `Lifecycle.record`, `Lifecycle.legal`,
`ClassAssembly.heldAt`, `ClassAssembly.labelFor`, `VariantReceipt.storable`, `VariantReceipt.kept`,
`VariantReceipt.variantOf`, `VariantReceipt.envelopes`, `Federation.fanout`, `Kernel.firePass`,
`ReleaseQuota.passAccount`, `ReleaseQuota.pass_account_life`, `ReleaseQuota.ids_nodup_run` and
`Ladder.finalize_highest`.

**Before.** `Ladder.common_base_fallback`, on `Ladder`'s own run, takes the finalizing node's base quorum in its
possession as a premise: the delivery, quota and fire-window conditions enter there and are not derived. On the lifecycle run no theorem concluded a quorum in a node's variant-bound possession: the useful
run shows one by decision (`Exhibits.Lifecycle.lifecycle_run`, node 1's quorum on rung 1), and section 8's progress
results are about `Progress.pRun`, one node's run, not the federation's.

**The run.** `Possession.play` drives the lifecycle run by a schedule: slot `u` offers a step, which is taken, with the
label `Lifecycle.record` gives it, when `Lifecycle.admits` and the label check pass; otherwise, and when nothing is
offered, the slot stutters. Every slot is a `Lifecycle.Execution` from a fresh start (`Possession.play_execution`). A
legal list run is the play of the schedule offering its steps in order (`Possession.play_list`,
`Possession.play_after`), so the useful run is a play. A slot is an opportunity for service, as in section 8: a bound in
slots is not a bound in seconds.

**Reaching a goal.** `Possession.reached_within` (and `Possession.reached_bounded` under `Progress.Profile.bounded`): a
goal that persists across a window, service at some slot of it, and an enabling asked only at a served slot where the
goal does not hold yet give the goal one slot after the window. The enabling is asked only before the goal: a one-shot
release is no longer enabled once its `released` bit is set, so an enabling asked across the whole window would make
the premise unsatisfiable.

**Emission.** At an admitted fire pass of node `s` where `Possession.BaseReady` holds, and at an admitted ladder pass
where `Possession.RungReady` holds, every row of the rung (`Possession.rowOf`, one per input) enters the partial
inventory and is sent as an envelope labelled with the rung's user-signature hash (`Possession.emits_base`,
`Possession.emits_rung`, `Possession.emits`). Under `Registration.preserve` the ids at `s` are distinct
(`ReleaseQuota.ids_nodup_run`), so the envelope's label is the candidate's own (`Possession.variantOf_own`). The rung's
rows are those of the pass's own account (`ReleaseQuota.pass_account_life`); the base's are the fire pass's row with
`Federation.fanout`'s other inputs. The base row a ladder pass queues since `bps-xmq1.2` (`Kernel.baseEffects`) has
no emission form here: `Possession.RungReady` names a rung above the base. Emission persists
(`Possession.emitted_step`).

**Delivery.** On the lifecycle run a delivery is admitted exactly when the receiver is honest, the row is in the
inventory and the step's chain view is read off the receiver's latest observation (`Possession.deliver_admits`); the
last is the delivery's environment condition. Its label check passes once the row has an envelope, and the label is the
rung's hash when every envelope of the row carries that hash (`Possession.deliver_label`). A delivery to a node whose
resident under the commitment finds the rung by its txid stores the row's record (`Possession.deliver_kept`). A kept
record stays kept across every later step after which a candidate under its commitment is still resident at the node
(`Possession.kept_frame`).

**The quorum.** `Possession.held_quorum`: distinct keys, each with its record kept on every input of the rung, plus
the receiver's own signature (`RungIngress.ownSigs`, the receiver being a key and outside the list), give the rung's
transaction `DUR-28`'s quorum in the receiver's variant-bound possession (`ClassAssembly.heldAt`).
`Possession.final_of_quorum` turns it into a finalization of the receiver's candidate at that rung or above, when the
rung is at or below the candidate's latch and the quorum is at the receiver's own threshold. The headline concludes
the quorum only; neither of these two is among its premises.

**The headline.** `Possession.possession_window`, and `Possession.possession_within` with each service under
`Progress.Profile.bounded`: from a fresh start under `Registration.preserve`, with contributors `S`, receiver `j`,
commitment `cid`, rung `g` whose transaction has at least one input (`g.tx.inputs ≠ []`), threshold
`t ≤ S.length + 1`, a pass window `[t0, t0 + B₁]` and a delivery window
`[t0 + B₁ + 1, t0 + B₁ + 1 + B₂]`, the quorum on `g`'s transaction holds in `j`'s possession at slot
`t0 + B₁ + B₂ + 2`. The conditions:

| Condition | Premise | Derived or supplied |
| --- | --- | --- |
| Enough eligible contributors keep compatible material | `S` distinct keys, `j` an honest key outside `S`; `g`'s transaction has at least one input (`hX`: `Authority.quorum` holds of no transaction without inputs, while `Possession.Retains`' per-input condition would hold of one vacuously); each contributor's candidate under `cid` has rung `g`, the same transaction and hash (`Possession.Ready`); every envelope of each row carries `g`'s hash (`hde`); `j` retains a candidate whose ladder finds `g` by its txid at every input (`Possession.Retains`) | Supplied, except that each contributor is honest, which follows from its pass's admission |
| The candidate stays usable long enough | `Possession.Ready` at every served slot of the pass window before the rows are emitted: not poisoned under the gate, `due` and authorized (`DUR-10`), for the base not hot | Supplied |
| The required passes get service | Each contributor's pass offered within the pass window (`hps`); in `possession_within`, `Progress.Profile.bounded B₁` | Supplied |
| Quotas allow the emissions | For the base, the `released` bit clear (`ReleaseQuota.base_once` holds it to one row a lifetime) and, since `bps-xmq1.2`, the base not starved by the fire pass's account (`Kernel.Env.starves`, which `LadderRelease.starved_iff` reads as a rung affordable and the floor at rung 0 at an admitted pass); for a rung, the pass's account (`ReleaseQuota.passAccount`) lists it | Supplied as the release condition; the rows queued are then derived from the pass's own computation |
| Delivery and processing within the window | Each row's delivery to `j` offered within the delivery window (`hds`; in `possession_within`, `Progress.Profile.bounded B₂`), and at an offered slot before the record is kept its chain view read off `j`'s observation (`hde`) | Service and chain view supplied; admission, label check and store derived |
| The receiver keeps the candidate and the partials | `Possession.Retains` at every slot from the delivery window to the endpoint (`hret`) | Supplied; the records' persistence is derived |
| The backend checks keep permitting | The pass admitted at its served slot, which reads `DUR-21`'s verdict (`LadderRelease.withheldAt`), `SPN-38`'s account at the fire pass (`LadderRelease.starvedAt`) and the ladder's listing through `Lifecycle.admits`; the base not withheld; the rung listed by the account | Supplied |

Receipt-time expiry is not read on this run: the lifecycle run's store reads no expiry (section 25 models the expiry
branch on the ledgered federation run). On this run the candidate's end of life is its prune, and condition 6 excludes
it; condition 2's `due` reads the fire window's close.

**Exhibits.**
- `Exhibits.Possession.lifecycle_possession`: the premises hold on the useful run. `Possession.possession_window` is
  applied to `Exhibits.Lifecycle.lifecycle_run`, unchanged, offered slot by slot (`Exhibits.Possession.play_runAt`),
  with node 2 the one contributor, node 1 the receiver counted by its own signature, and rung 1 released at node 2's
  ladder pass: pass window slot 7, delivery window `[8, 10]`, retention `[8, 11]`. The theorem, not a decision, gives
  node 1's quorum on `t1` at slot 11 at node 1's threshold, and, rung 1 being at or below node 1's latch there, a
  finalization at rung 1 or above. The slot facts it
  reads are decided (`Exhibits.Possession.slot_facts`). The service is in the window form: a finite run offers the pass
  and the delivery once each, so `Progress.Profile.bounded` does not hold of it from every instant.
- `Exhibits.Possession.starved`: the schedule offers the useful run's first ten steps and then nothing. Node 2's row
  stays in the inventory at every later slot, its delivery to node 1 is offered at no slot, and node 1 has no quorum on
  `t1` at any slot from 10 on.
- `Exhibits.Possession.lost`: after the delivery, node 1 prunes the Escape past its expiry. The record and the quorum
  hold at slot 11 and are gone at slot 12, and the row stays in the inventory.
- `Exhibits.Possession.lost_early`: node 1 prunes the Escape past its expiry before node 2's row arrives. The delivery
  is admitted and taken, the store test fails, nothing is kept and there is no quorum: delivery after the end of the
  candidate's life gives nothing.

**The counterexamples that limit it**, beside the new ones above:
- arbitrary starvation: `Progress.adversarial_starves`, and on this run `Exhibits.Possession.starved`;
- eventual service that arrives after expiry: `Progress.eventual_misses_any_expiry` and
  `Progress.bounded_misses_narrower_window`; on this run, `Exhibits.Possession.lost_early`;
- service alternating with enablement: `Progress.service_without_stable_enabling`;
- refusal caused by the clock: `Progress.f3_blackhole` and `Progress.f4_every_request_refused` (section 8). On this run a
  clock outside the fire window makes `due` false, and the theorem then has no instance;
- incompatible material: `Exhibits.VariantReceipt.mismatch_refused` and `Exhibits.ClassAssembly.mismatch_unassembled`
  (sections 19 and 20);
- submission without inclusion: `Exhibits.EndToEnd.sent_not_included`, and on the useful run `t1`, submitted and
  neither resident nor confirmed at the final truth.

**The base has no exhibit on a run.** The useful run takes ladder passes only, and on its fixtures `DUR-21`'s verdict
withholds the Escape at every fire pass: the base pays 200 over its maximum vsize of 183, below the fixtures' fee floor
of 2 sat/vB (`Exhibits.Lifecycle.fpre`), and the verdict withholds an Escape with rungs above its base unless its ladder
releases a rung with the base admissible (`LadderRelease.refuses`). So no fire pass of these
fixtures releases a base, and `Possession.BaseReady` holds at none of them. The base form of the headline is proved
like the rung form, with `Possession.emits_base` for the emission, and has no useful example here.

**The relation to the old abstractions.** Every existing result is unchanged: its statement, its proof and its
domain. `Ladder.common_base_fallback` keeps its statement and its premise, over `Ladder`'s own run. On the lifecycle
run its counterpart, a base quorum in the finalizing node's possession, is now a conclusion under the conditions above
(`Possession.possession_window` with `Possession.Pass.base`). The fallback's own conclusion, the finalization at the
base when no rung above it has a quorum, is not restated on this run.

**Observer.** No step, effect or response is added, so `FedSilence.FObs` and `ReceiptExpiry.XObs` need no new field.

**Controls.** One new, on shard 0. A variant-bound store that keeps a record after its commitment's candidate leaves
the node (`VariantReceipt.kept` without its residency filter) fails exactly `Exhibits.Possession.lost` and
`Exhibits.Lifecycle.fresh_after_prune`, after stubbing the proofs it breaks first (`VariantReceipt.mem_kept`,
`VariantReceipt.kept_resident`, `VariantReceipt.kept_sub`, `VariantReceipt.kept_refused`,
`VariantReceipt.kept_duplicate`, `Retained.kept_filter`, `Retained.repeat_held`, `Possession.deliver_kept` and
`Possession.kept_frame`): retention is the condition that exhibit tests. Moved: resident pair rebirth also fails
`Exhibits.Possession.lifecycle_possession`, so its count becomes 43; the two `DUR-13` T-clamp controls also fail
`Exhibits.Possession.slot_facts`, `Exhibits.Possession.cut_facts`, `Exhibits.Possession.lost` and
`Exhibits.Possession.lost_early`, so their counts become 170 and 172; and the control that delivers a partial from
outside the inventory, which makes `Possession.deliver_admits` false, stubs it.

**Not claimed.**
- No inclusion, confirmation, assembly or admitted submission: the endpoint is possession. A submission needs the
  assembly's class check and package verdict, and the send's permit and classification (section 23).
- No bound in seconds and no finite Lockdown latency (`F13`); no fairness is added to any safety theorem, no clock is
  repaired (`F3`, `F4`), no lock is modelled and the deadline driver is not changed.
- The pass's admission is supplied, not derived: `DUR-21`'s verdict and the ladder's listing are what `Lifecycle.admits`
  reads, and the theorem takes them at the served slot.
- The label premise (every envelope of a row carries the rung's hash) is not derived: the play labels a delivery with
  the row's newest envelope, and a contributor that changes its retained variant between emissions could send the same
  row under another hash.
- The shared per-peer quota (`NCH-15`), retransmission schedules (`NCH-8`) and the bytes on the wire stay outside, as
  in section 26. Runs with an evicting delivery (section 25) are outside this theorem; section 33 states it on section
  30's layer, where they are included.

## 28. SILENCE over the expiry-aware receipt

`BtcPolicy.ExpirySilence` and `BtcPolicy.Exhibits.ExpirySilence`, the first tranche of task `bps-8bbx.2`, base
`402b7d8`. A layer beside the existing definitions: no definition changes, no theorem statement changes, no kernel
event is added, and no protocol, ADR decision or guard value changes. Requirements read: `DUR-1`, `DUR-7`, `NCH-24`,
`SPN-41` and `POL-18`. Reused: `ReceiptExpiry.xapply`, `ReceiptExpiry.sysRecv`, `ReceiptExpiry.keepsAt`,
`ReceiptExpiry.lookup`, `ReceiptExpiry.evict`, `ReceiptExpiry.answer`, `ReceiptExpiry.XObs`, `ReceiptExpiry.xfobs`,
`FedSilence.walk`, `FedSilence.pstep_pub`, `FedSilence.FCoupled`, `FedSilence.FInv`, `Silence.preHorizon`,
`Silence.exemptEscape_factor`, `Silence.NodeInv` and `Ledger.refundAtPrune`.

**The operation.** One observable operation: the expiry-aware receipt of a partial (section 25). A delivered partial
is looked up at the receipt's own sample (`ReceiptExpiry.lookup`), with three cases:

| Lookup | Answer (`ReceiptExpiry.answer`) | Storage consequence |
| --- | --- | --- |
| Missing: no record under the commitment id | `UNKNOWN_CANDIDATE` | No candidate is created and no partial is retained: the receipt is `Kernel.receivePartial` (`ReceiptExpiry.receive_unexpired`), which writes only to a record under that id |
| Expired, with no open Escape window beside it | `UNKNOWN_CANDIDATE` (`ReceiptExpiry.evicts_answer`) | Every record under the id the keep test rejects is evicted and nothing is stored; under `Release.acceptedAdmission` and `Refund.onCollection`, the Hot ledger drops only an unexposed charge `POL-18` permits (`ReceiptExpiry.refund_only_permitted`) |
| Live, or kept by the delayed-slot exemption | found | The receipt is `Kernel.receivePartial`, whose own checks still decide whether the partial is retained |

The answer found means only that the lookup passed. It is not `NCH-17`'s `ACCEPTED` reply, and it says nothing of
the checks after the lookup. The operation is chosen over the variant-aware receipt of section 19 because it carries a response,
the answer, that the observer must see, and because it runs on the ledgered federation run where the federation
SILENCE results already live.

**The observer.** `ReceiptExpiry.XObs`: `FedSilence.FObs` with the channel answer to a delivered partial (receiver,
sender, answer), compared whole. The kernel's own response to the receipt stays `.silent` (`Silence.respond` is
unchanged); the answer is the new response, and it is the field the walk compares. An eviction addresses no message to
any peer: at a delivery `FedSilence.sent` is empty in both runs, so there is no peer effect to add.

**The coupling.** The two runs take one schedule (`FedSilence.PStep`), so the receipt's receiver, its sample and the
delivered row are the same in both. That common schedule is the environmental premise, as in
`FedSilence.fed_silence`. From the coupled states before the step the proofs derive everything else the receipt reads,
and nothing is assumed about the states after it:

| The receipt reads | How it is the same in both runs |
| --- | --- |
| The candidate's id, expiry and pair | Public fields of the projection (`Silence.pubCand_id`, `Silence.pubCand_expiry`, `Silence.pubCand_pair`) |
| `SPN-41`'s exemption: an Escape on the pair, not broadcast, with its window open | Inside the horizon the window of a selected Escape is read off `Kernel.Node.unarmedT` (`Silence.exemptEscape_factor`), as at the prune pass. So the keep test is a function of the public projection and the sample (`ExpirySilence.keepsAt_factor`) |
| The lookup, the eviction decision and the answer | Derived: `ExpirySilence.lookup_pub`, `ExpirySilence.evicts_pub`, `ExpirySilence.answer_pub` |
| The registry the receipt leaves | Derived: `ExpirySilence.evict_pub`, `ExpirySilence.receive_pub` |
| The Hot ledger and `POL-18`'s refund | Derived: the refund reads each row's commitment against the coupled registry, so one ledger stays one ledger (`ExpirySilence.sysRecv_coupled`) |
| `Silence.NodeInv` after the step | Derived: an eviction only drops candidates and a store only adds a signer (`ExpirySilence.inv_evict`, `ExpirySilence.inv_receive`) |
| The partial inventory, relays and extracted set | Unchanged by a delivery (`ReceiptExpiry.xapply_inventories`) |

`ExpirySilence.deliver_pub` puts these together for one delivery and `ExpirySilence.xpstep_pub` for one schedule step:
each step's coupling, invariant and observation equality come from the coupling and invariant before it.

**The horizon is unchanged.** `ExpirySilence.xwalk` is `FedSilence.walk` with `xapply` and `xfobs` in place of
`lapply` and `fobs`, and its guard is `walk`'s word for word: the step is admitted and its acting node is inside its
horizon in both runs. A delivery is a node step at the receiving node, so an evicting delivery is inside the walk
exactly where any delivery is.

**Results.** `ExpirySilence.xfed_silence` (one fixed schedule, any coupled pair carrying `FedSilence.FInv`),
`ExpirySilence.xfed_silence_fresh` (from `Federation.Fresh` with the sweep flags clear), and
`ExpirySilence.xfed_silence_adaptive` and `ExpirySilence.xfed_silence_adaptive_fresh` (an `ExpirySilence.XObserver`
picks each step from its own run's `XObs` history, answers included). Each has the premises of its `FedSilence`
counterpart.

**Exhibits.** On `Exhibits.Ingress.req0` (signed expiry 200), three honest nodes with Hot ledgers from
`Exhibits.LedgerSilence.L0`, under `Kernel.current` and `Ledger.current`, with the duress family `Exhibits.LedgerSilence.tblsD`
and the ordinary family `Exhibits.LedgerSilence.tblsN`. Nodes 1 and 2 decide at wall 150, which arms both at `T = 250` in the first family and
neither in the second; node 3 never decides. Signer 2's key is extracted and its partials forged.
- `Exhibits.ExpirySilence.eviction_silent`: `ExpirySilence.xfed_silence_fresh` at the current values, with the walk
  decided equal. At step 10 node 3 finds the spend past its expiry at wall 201 with no Escape window beside it, in both
  families: both evict it, both answer `UNKNOWN_CANDIDATE`, both drop the unexposed charge, and the Escape stays.
- `Exhibits.ExpirySilence.exemption_silent`: at node 1, wall 201 and wall 230, the Escape's window is open, closing
  at 290 in the first family and at 390 in the second (the inert slot); the lookups are live and both families answer
  found.
- `Exhibits.ExpirySilence.eviction_horizon`: a fourteenth step delivers at wall 260, past the first family's `T`; the
  step is admitted, the first family's node is outside its horizon and the second's inside, and the walk has 13 steps.
- `Exhibits.ExpirySilence.armed_only_exemption_leaks`: with the exemption granted to an armed node only, step 11 is
  inside the walk in both families and node 1 answers found in the first and `UNKNOWN_CANDIDATE` in the second. The
  comparison sees it.

**Controls.** One new, on shard 2: a receipt lookup that grants the delayed-slot exemption to an armed node only
(`ReceiptExpiry.keepsAt` with `n.armed` in front of the exemption) fails exactly
`Exhibits.ReceiptExpiry.delayed_slot_both_pins`, `Exhibits.ExpirySilence.eviction_silent` and
`Exhibits.ExpirySilence.exemption_silent`, with `ReceiptExpiry.evicts_strict`, `ReceiptExpiry.evicted_pruned` and
`ExpirySilence.keepsAt_factor` stubbed: the families then answer differently inside the walk. Section 25's control,
the lookup without the exemption, now also stubs `ExpirySilence.keepsAt_factor` and fails
`Exhibits.ExpirySilence.exemption_silent`, so its count becomes 2. Existing controls that now also reach this
section, with no stub list changed:
- the two `DUR-13` T-clamp plants and the hot domain read off the expiry alone (`DUR-13`, `DUR-14`) move the holder
  decision's arming and fail all four new exhibits, so their counts become 174, 176 and 12;
- the start read from every record naming the pair and the deciding Carrier ingress time (`DUR-13`) fail
  `Exhibits.ExpirySilence.exemption_silent`, so their counts become 13 and 12;
- the rule and marker plants under which `ExpirySilence.xfed_silence_fresh` no longer applies at the current values
  (resident pair rebirth, the `DUR-20` traversal made conditional, the hot window's close and the deadline driver read
  on the effective sample alone, and the `DUR-14` deadline made static) fail `Exhibits.ExpirySilence.eviction_silent`,
  so their counts become 44, 16, 18, 15 and 22. The confirmation marker keyed on the arm bit (`DEF-12`) fails it too,
  with the error reported at its docstring and so counted under the theorem before it,
  `Exhibits.Possession.lost_early`; its count becomes 32.

**Relation to the old abstractions.** Every earlier statement and its domain is unchanged. On a schedule where no
delivery evicts in either run, the `FObs` part of `xwalk` is `FedSilence.walk` (`ExpirySilence.xwalk_walk`), so
`FedSilence.fed_silence` and its siblings are the special case they were; they are not restated.

**Not claimed.**
- Serialized bytes and elapsed timing: equal answers are equal shapes, not equal bytes, and response timing stays
  `F22`'s open finding. No bound in seconds (`F13`).
- The lifecycle run, the variant-bound store of section 19 and its permits: they do not take this receipt
  (section 25), and SILENCE is not carried to them.
- The variant-aware receipt, Held possession derived from coupled histories, and the claw-back log's expiry and retry
  lifecycle. Section 29 states the first two on the labelled receipt domain, apart from this receipt.
- The public inputs the pre-release check and the assembly read in both families (`PreRelease.failingAt_pub`,
  `Assembly.guard_pub`) stay premises of those sections.
- `NCH-24`'s other checks are as `Kernel.receivePartial` models them, and the lookup does not run `SPN-41`'s armed
  removal (section 25).

## 29. SILENCE over the variant-aware receipt

`BtcPolicy.VariantSilence` and `BtcPolicy.Exhibits.VariantSilence`, the variant-aware tranche of task `bps-8bbx.2`,
scheduled by the 2026-11-13 next-steps plan, base `769555f`. A layer beside the existing definitions: no definition
changes, no theorem statement changes, no kernel event is added, and no protocol, ADR decision or guard value
changes. Requirements read: `DUR-1`, `DUR-7`, `DUR-28`, `NCH-23`, `NCH-24`, `NCH-25`, `POL-18` and `SPN-36`.
Reused: `VariantReceipt.storable`, `VariantReceipt.arrival`, `VariantReceipt.addNew`, `VariantReceipt.kept`,
`VariantReceipt.held`, `VariantReceipt.emitted`, `VariantReceipt.envelopes`, `VariantReceipt.labelOk`,
`VariantReceipt.Execution`, `FedSilence.lapply`, `FedSilence.walk`, `FedSilence.pstep_pub`, `FedSilence.FCoupled`,
`FedSilence.FInv`, `Silence.pubNode` and `Silence.cands_any_pub'`.

**The domain.** The labelled receipt domain as it stands (section 19): each step of the ledgered federation run of
`FedSilence` carries a label, and a delivered partial is `Kernel.receivePartial` followed by the variant-bound store.
The domain keeps its exclusion of receipt-time eviction: no lookup here reads the candidate's expiry, and the
expiry-aware receipt of sections 25 and 28 is not combined with it. A state, `VariantSilence.VFed`, is a ledgered
federation with the honest envelopes sent so far and each node's kept records; `VariantSilence.vapply` steps them
together. They are the labelled trace's `VariantReceipt.envelopes` and `VariantReceipt.kept`
(`VariantSilence.agrees_step`), so the layer's Held projection `VariantSilence.vheld` is `VariantReceipt.held`
(`VariantSilence.vheld_held`). A labelled run whose steps are admitted with admissible labels is a
`VariantReceipt.Execution` (`VariantSilence.vrun_execution`).

**The operation and what it reads.** The store's decision on one delivered, labelled partial,
`VariantReceipt.storable`, and the record it keeps. It reads:

| Read | From | Public? |
| --- | --- | --- |
| The candidate under the commitment id | The receiver's registry | The id is a public field (`Silence.pubCand_id`) |
| The rung found by the partial's message at its input, and its input range | The candidate's ladder: the base's transaction and hash and the rungs above it | The ladder is public (`VariantSilence.pubCand_ladder`, `VariantSilence.rungOf_pub`) |
| The Escape-role hash match | The rung's user-signature hash against the label, on an Escape-role candidate only | The role is public (`Silence.pubCand_isEscape`) |
| The signer in range | The receiver's configured keys, a parameter | Not node state |
| Whether the record is new (`NCH-25`) | The records the receiver keeps | Coupled at honest nodes |
| Which records stay | The candidates resident after the step | Public (`VariantSilence.resident_pub`) |

`Silence.pubCand` erases the freeze bit, the fire time and a selected Escape's window; the store reads none of them.

**The observer.** `VariantSilence.VObs`: `FedSilence.FObs` with, at a delivered partial, the receiver, signer, label
and the store's decisions (`VariantSilence.Checks`): the lookup (`found`), the rung, the input range, the Escape-role
hash, the signer range, the store's decision (`stored`, `VariantReceipt.storable` itself) and whether the record is
new. The lookup's success is kept apart from the acceptance: a found candidate whose hash does not match is refused.
The decisions are not a wire reply. The model has no `NCH-17` reply to a partial and no signature check
(`BAD_PARTIAL_SIG`); the decisions are compared whole so that a leak through any of them is a difference.

**The coupling.** The two runs take one schedule of labelled steps: a delivery's label is a schedule input, as the
delivered row is, and is admissible where the labelled domain admits it. From the coupled states before each step
the proofs derive everything else, and nothing is assumed of the states after it:

| The layer reads | How it is the same in both runs |
| --- | --- |
| The store's decisions | Derived: `VariantSilence.storable_pub`, `VariantSilence.checks_pub` |
| The record kept and first-record order | Derived: a record already kept is never replaced, and a refusal adds nothing (`VariantSilence.store_deliver`) |
| An honest sender's envelopes and their labels | Derived: the label is the hash of the sender's retained variant, a function of the projection (`VariantSilence.variantOf_factor`, `VariantSilence.variantOf_pub`) |
| A label's admissibility | Derived: one envelope list and one extracted set (`VariantSilence.vlabelOk_pub`) |
| The Held projection | Derived: own signatures through the projection, records coupled at honest nodes (`VariantSilence.ownSigs_pub`, `VariantSilence.vheld_pub`) |
| The partial inventory | Unchanged by a delivery: a refused partial stays exposed (`VariantSilence.deliver_parts`) |

`VariantSilence.vpstep_pub` puts these together for one step. `VariantSilence.vfed_coupled` lifts them by induction
over the state pairs the walk reaches: each pair is coupled, with one Held projection at every honest node, and each
pair's coupling comes from the pair before it.

**The horizon is unchanged.** `VariantSilence.vwalk`'s guard is `FedSilence.walk`'s word for word, and its
`FedSilence.FObs` part is `walk` over the schedule without its labels (`VariantSilence.vwalk_walk`).

**Results.** `VariantSilence.vfed_silence` (one fixed schedule, any coupled pair carrying `FedSilence.FInv`),
`VariantSilence.vfed_silence_fresh` (from `Federation.Fresh` with the sweep flags clear, nothing sent and nothing
kept), and `VariantSilence.vfed_silence_adaptive` and `VariantSilence.vfed_silence_adaptive_fresh` (a
`VariantSilence.VObserver` picks each step and its label from its own run's `VObs` history alone). Each has the
premises of its `FedSilence` counterpart.

**Exhibits.** On `Exhibits.Ingress.req0` (signed expiry 200), three honest nodes with Hot ledgers from
`Exhibits.LedgerSilence.L0`, under `Kernel.current` and `Ledger.current`, with the duress family
`Exhibits.LedgerSilence.tblsD` and the ordinary family `Exhibits.LedgerSilence.tblsN`. Nodes 1 and 2 decide at wall
150, which arms both at `T = 250` in the first family and neither in the second. Signers 2 and 9 have their keys
extracted. The receivers' keys are 1, 2 and 3. Seven deliveries to node 1 at wall 170 cover the plan's acceptance
cases:

| Case | Step | Both families |
| --- | --- | --- |
| Same rung transaction, mismatched user-signature hash | 14: signer 2's Escape partial under hash 1 | Found, rung and input found, hash refused, nothing kept; the partial stays in the inventory |
| Compatible retained variant | 15: under the Escape's hash 0 | Kept |
| Duplicate of an accepted row | 16: the same again | Stored but not new: no second record, the first unchanged, the Held projection unchanged |
| Input outside the range | 17: input 5 | Refused, nothing kept |
| Signer outside the keys | 18: signer 9 | Refused, nothing kept |
| Missing candidate | 19: an unknown commitment id | Not found, nothing kept, no candidate created |
| Extracted signer with an arbitrary label | 20: signer 2's spend partial under the label 999 | Kept: the spend is not Escape-role, so no hash is compared; the label is admissible only because the signer is extracted, and no honest node sent an envelope, so no honest origin follows |

- `Exhibits.VariantSilence.variant_silent`: `VariantSilence.vfed_silence_fresh` at the current values, with the walk
  decided equal over its 21 steps; the arming facts; node 1's records and Held projection equal at the end.
- `Exhibits.VariantSilence.variant_cases`: the decisions at steps 14 to 20 as in the table, alike in both families,
  and the records, inventory and Held facts.
- `Exhibits.VariantSilence.variant_labelled`: in each family the walked schedule is a `VariantReceipt.Execution`
  whose records the layer agrees with.
- `Exhibits.VariantSilence.variant_horizon`: a twenty-second step delivers at wall 260, past the first family's `T`;
  it is admitted, the first family's node is outside its horizon and the second's inside, and the walk has 21 steps.
- `Exhibits.VariantSilence.armed_store_leaks`: with the hash comparison skipped on an armed node, step 14 is inside
  the walk in both families and node 1 stores the mismatched partial in the first and refuses it in the second. The
  comparison sees it.

**Controls.** One new, on shard 1: a store that skips the Escape-role hash match at an armed node
(`VariantReceipt.storable` with `n.armed` in front of the hash comparison) fails exactly
`Exhibits.VariantReceipt.mismatch_refused`, `Exhibits.ClassAssembly.mismatch_unassembled`,
`Exhibits.VariantSilence.variant_silent` and `Exhibits.VariantSilence.variant_cases`, with
`VariantReceipt.storable_iff`, `VariantSilence.checks_stored` and `VariantSilence.storable_pub` stubbed: the
families then store differently inside the walk. Section 19's control, the store test without the hash, now also
stubs `VariantSilence.checks_stored` and `VariantSilence.storable_pub` and fails
`Exhibits.VariantSilence.variant_cases`, so its count becomes 3; it decides alike in both families, so
`Exhibits.VariantSilence.variant_silent` still holds there. Section 27's control, a store that keeps a record after
its candidate leaves the node, now also stubs `VariantSilence.agrees_step`, with its count unchanged. Existing controls that now also reach this section,
with no other stub list changed:
- the two `DUR-13` T-clamp plants and the hot domain read off the expiry alone (`DUR-13`, `DUR-14`) move the holder
  decision's arming and fail `Exhibits.VariantSilence.variant_silent`, `Exhibits.VariantSilence.variant_cases`,
  `Exhibits.VariantSilence.variant_horizon` and `Exhibits.VariantSilence.armed_store_leaks`, so their counts become
  178, 180 and 16;
- the rule and marker plants under which `VariantSilence.vfed_silence_fresh` no longer applies at the current values
  (resident pair rebirth, the `DUR-20` traversal made conditional, the hot window's close and the deadline driver read
  on the effective sample alone, and the `DUR-14` deadline made static) fail `Exhibits.VariantSilence.variant_silent`,
  so their counts become 45, 17, 19, 16 and 23. The confirmation marker keyed on the arm bit (`DEF-12`) fails it too,
  with the error reported at its docstring and so counted under the theorem before it,
  `Exhibits.ExpirySilence.armed_only_exemption_leaks`; its count becomes 33.

**Relation to the old abstractions.** Every earlier statement and its domain is unchanged. The `FObs` part of
`vwalk` is `FedSilence.walk` (`VariantSilence.vwalk_walk`), so `FedSilence.fed_silence` and its siblings are the
special case they were; they are not restated. Section 28's results over the expiry-aware receipt stand beside these
on their own domain.

**Not claimed.**
- The combination with the expiry-aware receipt (`ReceiptExpiry.Answer`): no delivery here evicts or answers.
  Section 31 states SILENCE over the combination, section 30's receipt step, on its own domain.
- The lifecycle run, its permits and its assembly: SILENCE is not carried to them.
- A hash source for a candidate that is not Escape-role: its base hash's default value is never read as signing
  material, and no binding follows for a spend, a Hot member or a singleton claw-back (section 19).
- An honest origin for a label under an extracted signer: any label is admissible there (`VariantReceipt.labelOk`).
- A wire reply to a partial, the signature check, serialized bytes and timing (`F22`). No bound in seconds (`F13`).
- The public authorization set, the claw-back log's expiry and retry lifecycle, and the public inputs the pre-release
  check and the assembly read in both families (`PreRelease.failingAt_pub`, `Assembly.guard_pub`) stay as before.

## 30. The expiry-aware receipt on the lifecycle run

`BtcPolicy.ReceiptLifecycle` and `BtcPolicy.Exhibits.ReceiptLifecycle`, task `bps-xmq1.4`, scheduled by the 2026-11-13
next-steps plan, base `921ae4c`, as `receipt-lifecycle-contract.md` (`bps-xmq1.3`) fixes it. A layer beside the
existing definitions: no definition changes, no theorem statement changes, no kernel event is added, and no protocol,
ADR decision or guard value changes. Requirements read: `NCH-24`, `NCH-25`, `SPN-32`, `SPN-41`, `POL-18`, `POL-19`,
`DUR-27`, `DUR-28`, `DUR-29` and `DUR-31`. Reused: `ReceiptExpiry.xapply`, `ReceiptExpiry.evictsAt`,
`ReceiptExpiry.lookup`, `ReceiptExpiry.sysRecv`, `ReceiptExpiry.xrun`, `ReceiptExpiry.xlegal`,
`ReceiptExpiry.xfobs`, `VariantSilence.vapply`, `VariantSilence.vheld`, `VariantSilence.vlabelOk`,
`VariantSilence.agrees_step`, `VariantSilence.storeObs`, `Lifecycle.apply`, `Lifecycle.admits`, `Lifecycle.keeps`,
`Lifecycle.births`, `FedSilence.kernelStep`, `ClassAssembly.rung_sound` and `Retained.sweep_step`.

**The receipt step.** `ReceiptLifecycle.xvapply` steps a `VariantSilence.VFed` (a ledgered federation, the honest
envelopes sent so far and each node's kept records): it is `VariantSilence.vapply` with `ReceiptExpiry.xapply` in
place of `FedSilence.lapply`, and with two changes to the store (`ReceiptLifecycle.xstore`). At a delivery the
receiver's lookup evicts on, nothing arrives. At a step after which its acting node holds more records under an id
than before (`ReceiptLifecycle.bornAt`, the count `Lifecycle.births` compares), the node's kept records under that id
are dropped. With every kept record resident (`ReceiptLifecycle.Resident`, which every run keeps:
`ReceiptLifecycle.resident_inv`), a step that is neither an evicting delivery nor a birth under an id resident at its
acting node is `VariantSilence.vapply` (`ReceiptLifecycle.xvapply_eq`).

**The layer.** A state (`ReceiptLifecycle.State`) is a `Lifecycle.State` with each node's Hot ledger, the envelopes
and the kept records; the receipt's federation is the lifecycle state's. A step is a `RungAssembly.Step` with a label.
At a federation step the federation, the ledgers, the envelopes and the store are the receipt step's; every other
field is `Lifecycle.apply`'s on the step with each acceptance mapped through `FedSilence.kernelStep`
(`ReceiptLifecycle.mapStep`, `ReceiptLifecycle.apply`). Off an evicting delivery the whole lifecycle state is
`Lifecycle.apply`'s on the mapped step (`ReceiptLifecycle.apply_ls`). Admission (`ReceiptLifecycle.admits`) is
`Lifecycle.admits` on the mapped step with the assembly guard read over the layer's possession,
`ReceiptLifecycle.heldAt` (`VariantSilence.vheld`'s form), so `ClassAssembly.finalAt`, `ClassAssembly.candOk`,
`ClassAssembly.guard` and `ClassAssembly.assembleOk` are restated beside as `ReceiptLifecycle.finalAt`,
`ReceiptLifecycle.candOk`, `ReceiptLifecycle.guard` and `ReceiptLifecycle.assembleOk`, each body otherwise the same. A
delivery's label is admissible as `VariantSilence.vlabelOk` has it (`ReceiptLifecycle.labelOk`). A run is a
`ReceiptLifecycle.Execution` from `ReceiptLifecycle.Fresh`: `Lifecycle.Fresh`, nothing sent and nothing kept, with the
ledgers an input.

**Results.**

| Contract item | Theorem | Premises beyond a run of the layer |
| --- | --- | --- |
| Agreement with the lifecycle run | `ReceiptLifecycle.to_lifecycle`: forgetting the ledgers, envelopes and store, with acceptances mapped through `FedSilence.kernelStep`, leaves a `Lifecycle.Execution`, and the kept records and envelopes are `VariantReceipt.kept`'s and `VariantReceipt.envelopes`' over the labelled history (`ReceiptLifecycle.Agrees`) | Every step `ReceiptLifecycle.Quiet`: no evicting delivery and no birth under an id resident at its acting node |
| Agreement with the receipt | `ReceiptLifecycle.to_xrun`: the federation and ledger part is `ReceiptExpiry.xrun` over the run's federation steps from a fresh start, every step admitted (`ReceiptExpiry.xlegal`); `ReceiptLifecycle.deliver_sys`: at a delivery the receiver's world and ledger are `ReceiptExpiry.sysRecv`'s at its state and the delivery's sample | None; the ledger results then carry their own premises (`ReceiptExpiry.refund_only_permitted` takes `Ledger.Release.acceptedAdmission` and `Ledger.Refund.onCollection`, `ReceiptExpiry.exposed_kept` the first) |
| History | `ReceiptLifecycle.history_kept`: the partial inventory, the extracted set, every node's exposure rows and the submission history at an earlier state are at the final one; `ReceiptLifecycle.relays_kept`: so is every relay in the inventory | None |
| No send across a lifetime | `ReceiptLifecycle.deliver_keeps_permits`: a delivery, evicting or not, keeps every permit; `ReceiptLifecycle.keeps_unborn`, `ReceiptLifecycle.born_ends_permits`: a step that keeps a permit births nothing under its id, and a birth ends the node's permits under it; `ReceiptLifecycle.permit_origin`, `ReceiptLifecycle.submitted_origin`: every live permit and every Escape submission come from an earlier admitted assembly over the layer's possession by the same honest node, of the same rung and txid, with no step between that ended the permits or birthed under the id there, and the Escape-role record resident at the send | None |
| No send under an evicted id until a birth | `ReceiptLifecycle.no_send_until_birth`, with `ReceiptLifecycle.ids_nodup`, `ReceiptLifecycle.evict_clears` and `ReceiptLifecycle.absent_refuses_send` | `Registration.preserve`; the receiver honest; no birth under the id at the node since the eviction |
| Re-registration after an eviction | `ReceiptLifecycle.reregister_refused`: a request signing the evicted record's expiry, taken at an effective time no earlier than the evicting delivery's, leaves the registry as it was | The request's signed expiry is the record's, and its effective time is not earlier. A claw-back is outside |
| Retention apart from authority | `ReceiptLifecycle.kept_origin`: each kept record was stored at an earlier delivery to the node whose lookup was live and whose store test passed, with no birth under its id there since | None |
| Assembly and release | `ReceiptLifecycle.assemble_sound`, `ReceiptLifecycle.guard_sound`: what an admitted assembly established, over the layer's possession, the rung's coverage, exact fee, ancestry and package verdict included; `ReceiptLifecycle.latch_on_ladder`, `ReceiptLifecycle.lifetime_mono`: the retained lifetime | For the lifetime: the node honest, and no birth under the id at the node in the stretch |
| Observer | `ReceiptLifecycle.dobs_answer`: the receiver, signer and answer of `ReceiptLifecycle.dobs` are `ReceiptExpiry.xfobs`'s; `ReceiptLifecycle.dobs_live`: on a live lookup the decisions are `VariantSilence.storeObs`'s, and on any other lookup the observation carries none | None. No SILENCE theorem is stated |

Two contract statements are taken in a narrower form. The agreement's converse is exhibited by lifting each named
history (below), not proved for every `Lifecycle.Execution`, which the contract allows. The re-registration bound is
stated for one request at a time, at the evicted record's expiry and an effective time no earlier; it does not
quantify over the run's later samples, and nothing makes effective time at a node not fall.

**Exhibits.** On `Exhibits.Lifecycle`'s fixtures (the pair `Exhibits.Lifecycle.spL` and `Exhibits.Lifecycle.esL`,
signed expiry 200), three honest nodes with empty Hot ledgers under `Ledger.current` and a cap no acceptance reaches
(`Exhibits.ReceiptLifecycle.lcfg`), under `Kernel.current` and the configurations of the exhibits lifted. Each
schedule is run by `ReceiptLifecycle.record`; `ReceiptLifecycle.legal` decides every step admitted with an admissible
label, and `ReceiptLifecycle.execution_of_legal` turns that into a `ReceiptLifecycle.Execution`.

| Contract case | Exhibit | What it decides |
| --- | --- | --- |
| The useful lifecycle run lifted | `Exhibits.ReceiptLifecycle.lifecycle_lifted`, `Exhibits.ReceiptLifecycle.lifecycle_lifted_execution` | `Exhibits.Lifecycle.lifecycle_run`'s 23 steps are legal on the layer, every step quiet and standing (`ReceiptLifecycle.quietRun`); the sends that exhibit admits are admitted, submitting `t1` and then `t2`; and the forgotten run is a `Lifecycle.Execution` |
| The settled-Escape histories lifted | `Exhibits.ReceiptLifecycle.settled_lifted` | Both schedules of `Exhibits.Lifecycle.settled_base_blocks_resend` and both of `Exhibits.Lifecycle.settled_base_blocks_replacement` are legal and quiet, and keep the sends those exhibits admit |
| Before, at and after the expiry | `Exhibits.ReceiptLifecycle.receipt_at_expiry` | Node 1's Escape is live at walls 199 and 200 and expired at 201; the deliveries at 199 and 200 evict nothing, the one at 201 evicts it, and a later partial answers `UNKNOWN_CANDIDATE` |
| The delayed slot under both PINs | `Exhibits.ReceiptLifecycle.delayed_slot_on_layer` | Under either PIN, past the expiry with the Escape's window open, the lookups are live and the partial is kept; once the window has closed the partial evicts |
| A missing candidate; one already pruned | `Exhibits.ReceiptLifecycle.missing_and_pruned` | Both answer `UNKNOWN_CANDIDATE`, create and keep nothing, and leave the receiver's ledger as it was |
| An expired unexposed reservation; an expired exposed one | `Exhibits.ReceiptLifecycle.exposed_reservation_stands` | The eviction drops node 3's unexposed row and keeps node 1's exposed row whole |
| The split clock | `Exhibits.ReceiptLifecycle.split_clock_refunds_later` | Effective time 201 on a wall reading 200 evicts the spend and keeps its unexposed row; a later eviction on a wall reading 201 refunds it |
| A valid variant; a mismatched one, the candidate live | `Exhibits.ReceiptLifecycle.variant_live` | The first kept; the second found, refused by the store, in the exposure rows and not kept |
| A mismatched variant or an out-of-range signer, the candidate expired | `Exhibits.ReceiptLifecycle.expired_evicts_all_the_same` | Each evicts the Escape |
| A duplicate before and after a lifetime boundary | `Exhibits.ReceiptLifecycle.duplicate_across_lifetimes`, `Exhibits.ReceiptLifecycle.reregistration_resets` | Before: one record. After the eviction: `UNKNOWN_CANDIDATE`, nothing kept. After a birth: kept as the new lifetime's first record |
| An assembly, an eviction, a send on the old permit | `Exhibits.ReceiptLifecycle.eviction_refuses_send` | The acceptance case, below |
| Re-registration, then reuse of the old Held records or permit | `Exhibits.ReceiptLifecycle.reregistration_resets` | A request at wall 150, an effective time earlier than the evictions' 201 (the stated sample), births both records and ends the old permit; the new Escape's rung 1 is due and release-authorized at the send (`RungAssembly.sendOk`), and the send is refused for want of a live permit; nothing kept, no rung finalized; the partial is kept again only through its new receipt. The same request at wall 201 births nothing |
| A split pair, then its re-registration | `Exhibits.ReceiptLifecycle.split_pair_refused` | With the spend evicted and the Escape resident, the request is admitted and refused whole, birthing nothing and leaving every resident; the Escape goes at its own lookup |
| An unrelated live candidate sharing the transaction | `Exhibits.ReceiptLifecycle.unrelated_unchanged` | Its records, release state, ledger row and node 1's permits are unchanged by the eviction |

**Acceptance.** `Exhibits.ReceiptLifecycle.eviction_refuses_send`: node 1 assembles rung 1 and holds a permit for it
(step 15); deliveries past the expiry evict its spend and its Escape (steps 27 and 28) and keep the permit. After step
29 the layer refuses node 1's send of rung 1 on that permit, since no Escape-role record under the id is resident,
and node 1 keeps no record. The
same 29 steps on `Lifecycle` (`Exhibits.ReceiptLifecycle.lifeA`), whose delivery stores and never evicts, are legal,
admit that send and still count node 2's partial toward rung 1's quorum at node 1. That is the limiting
counterexample, under *Counterexamples that must stay counterexamples*.

**Controls.** Two new, each failing only its intended exhibits with only the owning proofs the plant breaks first
stubbed:
- on shard 13, `Lifecycle.keeps` without its birth conjunct, so a permit recorded in a prior lifetime authorizes a
  send in the next: it fails exactly `Exhibits.ReceiptLifecycle.reregistration_resets`, with `Lifecycle.permit_birth`,
  `Lifecycle.permit_lifetime`, `Retained.escape_sent_selected` and `ReceiptLifecycle.keeps_unborn` stubbed. That
  exhibit makes the new Escape's rung due and release-authorized at the send, at its stated sample, so in the clean
  tree only the ended permit refuses it;
- on shard 12, a receipt whose refund at an eviction drops a row whatever its exposure bit (past its signed expiry on
  the wall sample and not resident is enough): it fails exactly `Exhibits.ReceiptExpiry.exposed_charge_stands` and
  `Exhibits.ReceiptLifecycle.exposed_reservation_stands`, with `ReceiptExpiry.refund_only_permitted`,
  `ReceiptExpiry.exposed_kept` and `ExpirySilence.sysRecv_coupled` stubbed.

Existing controls that now also reach this section fail only exhibits of `Exhibits.ReceiptLifecycle`:
- the two `DUR-13` T-clamp plants fail `Exhibits.ReceiptLifecycle.lifecycle_lifted`,
  `Exhibits.ReceiptLifecycle.settled_lifted`, `Exhibits.ReceiptLifecycle.receipt_at_expiry`,
  `Exhibits.ReceiptLifecycle.variant_live`, `Exhibits.ReceiptLifecycle.split_clock_refunds_later`,
  `Exhibits.ReceiptLifecycle.missing_and_pruned`, `Exhibits.ReceiptLifecycle.delayed_slot_on_layer`,
  `Exhibits.ReceiptLifecycle.duplicate_across_lifetimes`, `Exhibits.ReceiptLifecycle.eviction_refuses_send` and
  `Exhibits.ReceiptLifecycle.reregistration_resets`, so their counts become 195 and 197;
- resident pair rebirth (`SPN-32`) fails `Exhibits.ReceiptLifecycle.split_pair_refused`, so its count becomes 46;
- the holder decision writing the computed `T` on an armed node (`DUR-13`) and the rung send needing no live permit
  (`DUR-29`, `DUR-31`) fail `Exhibits.ReceiptLifecycle.reregistration_resets`, so their counts become 17 and 7; the
  second now also stubs `ReceiptLifecycle.submitted_origin`;
- the hot domain read off the expiry alone (`DUR-13`, `DUR-14`), the receipt lookup without the delayed-slot exemption
  and the one granting it to an armed node only fail `Exhibits.ReceiptLifecycle.delayed_slot_on_layer`, so their
  counts become 17, 3 and 4;
- the partial store skipping the Escape-role hash match at an armed node and the variant-bound store test dropping the
  user-signature hash fail `Exhibits.ReceiptLifecycle.variant_live`, `Exhibits.ReceiptLifecycle.delayed_slot_on_layer`
  and `Exhibits.ReceiptLifecycle.eviction_refuses_send`, so their counts become 7 and 6;
- the window write resetting the rung latch and release floor fails `Exhibits.ReceiptLifecycle.eviction_refuses_send`,
  so its count becomes 2;
- the vault-authorized set holding the base txids alone fails `Exhibits.ReceiptLifecycle.lifecycle_lifted`, the
  settled mark refusing an Escape fails `Exhibits.ReceiptLifecycle.settled_lifted`, and the replacement's ancestry read
  plain fails both, so their counts become 10, 5 and 15;
- the Hot ledger row dropped at an accepted hot admission fails `Exhibits.ReceiptLifecycle.exposed_reservation_stands`
  and `Exhibits.ReceiptLifecycle.split_clock_refunds_later`, and the exposure bit cleared once its candidate is gone
  fails `Exhibits.ReceiptLifecycle.exposed_reservation_stands`, so their counts become 16 and 4.

The assembly guard checking only the Escape and the base-path Escape assembly skipping the finalization now also stub
`ReceiptLifecycle.guard_eq` and `ReceiptLifecycle.candOk_eq`, the layer's restatements of the guards, with their
counts unchanged.

A store that only keeps its records across a birth fails no example under `Registration.preserve`, since the
residency filter has already dropped them, so it is not a control.

**Relation to the old abstractions.** Every earlier statement and its domain is unchanged. `Lifecycle.Execution`
still reads no expiry, `VariantReceipt.kept` still reads no lookup, and the ledgered federation run keeps sections 25
and 28. On the quiet subdomain the layer's runs are lifecycle runs (`ReceiptLifecycle.to_lifecycle`), so every result
over `Lifecycle.Execution`, and through `Lifecycle.to_classed`, `Lifecycle.to_ladder` and `Lifecycle.to_settlement`
the earlier layers' results, apply there; the layer's own results above hold on every run, evicting ones included.

**Not claimed.**
- The general converse: that every `Lifecycle.Execution` with admissible labels and no evicting delivery is the
  forgetting of a run of the layer. Only the named histories are lifted. Under `Registration.rebirth` the layer's
  store drops at a birth records that `VariantReceipt.kept` keeps, and no converse is claimed there.
- A projection to `RungAssembly.Execution` that keeps rung steps, and one to `ClassAssembly.Execution` off the quiet
  subdomain.
- A bound on re-registration over a run's samples, and any bound on a claw-back's birth after an eviction.
- Possession under service (section 27) and release accounting (`SPN-38`, section 26) on this layer: not here;
  sections 33 and 32 carry them to it (`bps-xmq1.5`).
- SILENCE over the layer's steps other than its receipt step (`bps-8bbx.2`): the assembly, send and chain steps.
  Over the receipt step it is section 31's, over the rung-release steps section 37's, and over the kernel's package
  step and send section 41's.
- Wallet equality, signer equals sender, the sighash type and signature verification, inside `Federation.admits`'s
  boundary; the answer's bytes, timing and the store lock (`F22`); no bound in seconds (`F13`).

## 31. SILENCE over the receipt step on one domain

`BtcPolicy.LifecycleSilence` and `BtcPolicy.Exhibits.LifecycleSilence`, the lifecycle tranche of task `bps-8bbx.2`,
scheduled by the 2026-11-13 next-steps plan, base `0470ab9`, with the observation `receipt-lifecycle-contract.md` fixes
in *The observer and SILENCE*. A layer beside the existing definitions: no definition changes, no theorem statement
changes, no kernel event is added, and no protocol, ADR decision or guard value changes. Requirements read: `DUR-1`,
`DUR-7`, `DUR-28`, `NCH-24`, `NCH-25`, `SPN-41` and `POL-18`. Reused: `ReceiptLifecycle.xvapply`,
`ReceiptLifecycle.xstore`, `ReceiptLifecycle.bornAt`, `ReceiptLifecycle.rebirthAt`, `ReceiptLifecycle.Resident`,
`ReceiptLifecycle.xvapply_eq`, `ReceiptLifecycle.resident_step`, `ReceiptLifecycle.dobs`,
`ReceiptLifecycle.dobs_answer`, `ReceiptExpiry.xapply`, `ReceiptExpiry.xfobs`, `ExpirySilence.xpstep_pub`,
`ExpirySilence.lookup_pub`, `ExpirySilence.evicts_pub`, `ExpirySilence.answer_pub`, `ExpirySilence.xwalk`,
`ExpirySilence.xwalk_walk`, `VariantSilence.VCoupled`, `VariantSilence.process_layer`, `VariantSilence.arrival_pub`,
`VariantSilence.checks_pub`, `VariantSilence.resident_pub`, `VariantSilence.vheld_pub`, `VariantSilence.vwalk`,
`VariantSilence.initU`, `FedSilence.walk`, `FedSilence.FCoupled`, `FedSilence.FInv` and `Silence.pubNode`.

**The operation.** The receipt step of section 30, `ReceiptLifecycle.xvapply`, on the labelled ledgered federation
run: the expiry-aware and the variant-aware receipts on one domain. A delivered partial is looked up at its own sample.
An expired candidate with no open Escape window beside it is evicted, the answer is `UNKNOWN_CANDIDATE`, `POL-18`'s
refund is taken, and nothing arrives in the store. Otherwise the partial is received and offered to the variant-bound
store. At every step, the records under an id the step births at its acting node are dropped, and records whose
candidate has left are not kept (`ReceiptLifecycle.xstore`).

**The observer.** `LifecycleSilence.XVObs`, compared whole at each step: `FedSilence.FObs` as `ReceiptExpiry.xfobs`
computes it (at a delivery, on the state the receipt leaves), and the delivery observation `ReceiptLifecycle.dobs`:
the receiver, the signer, the label, the answer, and the store's decisions (`VariantSilence.Checks`) only when the
lookup is live. At a missing or expired lookup no decision is shown. `VariantSilence.checks` reports found for any
resident record, an expired one included, so the answer, and not `found`, is what tells a live lookup.

**The event alphabet.** `FedSilence.PStep`, each step with one label (`VariantSilence.LStep`): a kernel input at a
node (a request or a staged refusal carrying the PIN it presented, or a PIN-less kernel event), and each federation
step taken as it is in both runs (a process step, a relay's or a partial's delivery, an unstaged relay, an emitted or
injected relay, an extraction, a forgery). A delivery may evict. A kernel input births records only where it registers
them (`Kernel.accept`, `Kernel.clawback`): `Kernel.accept` registers only at an effective time at or before the signed
expiry it reads, and a request it refuses births nothing (`ReceiptLifecycle.reregister_refused`). The run's samples are
inputs, so a step may carry a sample earlier than an earlier step's.

**The entry invariant.** `VariantSilence.VCoupled` (`FedSilence.FCoupled`, one envelope list, the same kept records
at every honest node) with `FedSilence.FInv` in both runs, as for section 29. At a `Federation.Fresh` start with the
sweep flags clear, nothing sent and nothing kept, both hold (`LifecycleSilence.xvfed_silence_fresh`, through
`VariantSilence.initU`). `ReceiptLifecycle.Resident` is not an entry premise: the records stay equal through the
coupling, and the birth drop reads only public counts.

**The horizon.** `LifecycleSilence.xvwalk`'s stop is `FedSilence.walk`'s word for word: the first step that is not
admitted, or whose acting node, in either run, is outside its horizon (`Silence.preHorizon`) at that step's own
sample or receives a request shape `Silence.wfEvent` refuses. Its `FedSilence.FObs` part with the answers is
`ExpirySilence.xwalk` on every schedule (`LifecycleSilence.xvwalk_xwalk`), and its `FObs` part is `FedSilence.walk`
on a schedule with no evicting delivery (`LifecycleSilence.xvwalk_walk`), so the horizon is the one sections 28 and
29 have. An evicting delivery and a birth are inside the walk wherever the acting node is inside its horizon in both
runs. The stop is sticky: a later step whose sample is earlier is not compared, even where its node is inside again.

**Newly discharged assumptions.** Before this section no SILENCE result read an eviction together with the
variant-bound store, a birth's drop of kept records, or the delivery observation's split between a live lookup and
any other. From the coupled states before a step, the proofs now derive:

| The step reads | How it is the same in both runs |
| --- | --- |
| The lookup, the eviction and the answer | `ExpirySilence.lookup_pub`, `ExpirySilence.evicts_pub`, `ExpirySilence.answer_pub`, through `ExpirySilence.keepsAt_factor` |
| `POL-18`'s refund at an eviction | `ExpirySilence.sysRecv_coupled`, inside `ExpirySilence.xpstep_pub` |
| That nothing arrives at an evicting delivery, and the arrival otherwise | The eviction decision above, and the arrival read through the projection (`VariantSilence.arrival_pub`, `VariantSilence.arrival_input`) |
| The store's decisions on a live lookup | `VariantSilence.checks_pub`, with the lookup's liveness from `ExpirySilence.lookup_pub` (`LifecycleSilence.dobs_pub`) |
| The birth drop | `ReceiptLifecycle.bornAt` compares the acting node's record counts under the id before and after the step; each count is a function of the projection (`LifecycleSilence.count_pub`, `LifecycleSilence.bornAt_pub`) |
| The records that stay | Residency after the step through the projection (`VariantSilence.resident_pub`) |
| The records kept at every honest node | `LifecycleSilence.xstore_pub`, from the above |
| The envelopes sent | `VariantSilence.process_layer` |

`LifecycleSilence.xvpstep_pub` puts these together for one step: the coupling, the invariant and the observation after
a step come from those before it, and no equality of the states after it, of histories, of Held sets, of kept sets or
of authorization sets is assumed.

**Results.** `LifecycleSilence.xvfed_silence` (one fixed labelled schedule, any coupled pair carrying
`FedSilence.FInv`), `LifecycleSilence.xvfed_silence_fresh` (from `Federation.Fresh` with the sweep flags clear, nothing
sent and nothing kept), and `LifecycleSilence.xvfed_silence_adaptive` and
`LifecycleSilence.xvfed_silence_adaptive_fresh` (a `LifecycleSilence.XVObserver` picks each labelled step from its own
run's `XVObs` history alone). `LifecycleSilence.xvfed_coupled`: every state pair the walk reaches is coupled, with the
same records and Held projection at every honest node, each pair's coupling derived from the pair before it. Each has
the premises of its `VariantSilence` counterpart.

**Assumption ledger.** Every premise of the theorems above and of the relation theorems below, in the premise classes
defined at the head of this record (*Premise classes*):

| Premise | Theorems | Class | Handling |
| --- | --- | --- | --- |
| `mk = .committed` and the five rule values (`DUR-20` traversal `always`, dynamics `dynamic`, `Registration.preserve`, close time and deadline driver on the ratchet) | `xvfed_silence` and its siblings, `xvfed_coupled` (rule values only) | Protocol | The values as they stand; discharged at the current values in `Exhibits.LifecycleSilence.lifecycle_silent`. Under `Registration.rebirth` no result here applies |
| `VariantSilence.VCoupled` at the start | `xvfed_silence`, `xvfed_silence_adaptive`, `xvfed_coupled` | Protocol | Discharged at a fresh start by the `_fresh` forms (`VariantSilence.initU`, `VariantSilence.vcoupled_refl`); given otherwise |
| `FedSilence.FInv` in both runs at the start | Same | Protocol | Discharged at a fresh start (`VariantSilence.initU_inv`); given otherwise |
| `Federation.Fresh` with the sweep flags clear | The `_fresh` forms | Environment | The run's start, as for `FedSilence.fed_silence_fresh` |
| One labelled schedule for both runs, each receipt's sample and label included | All | Environment | Fixed in advance, or picked by a `LifecycleSilence.XVObserver` from its own run's `XVObs` history, a function of that history alone by its type |
| The receivers' configured keys, the Hot guards and the receipt's cap and window | All | Environment | Parameters, any value, the same in both runs |
| `ReceiptLifecycle.Resident` in both runs | `xvwalk_vwalk`, `xvwalk_split` | Protocol | Every run of the layer keeps it (`ReceiptLifecycle.resident_inv`, `ReceiptLifecycle.resident_step`); nothing is kept at a fresh start |
| No evicting delivery and no birth under a resident id (`LifecycleSilence.quiet`, `ReceiptLifecycle.Quiet` at each step), or no evicting delivery (`ReceiptExpiry.unevicted`) | `xvwalk_vwalk`, `xvwalk_split`; `xvwalk_walk` | Bridge | The earlier walks' domain: the relation to sections 28 and 29 is stated only there. No SILENCE result here takes it |
| Serialized bytes, timing and the store lock | None | Outside | Not modelled (`F22`), as in sections 28 and 29 |

**Relation to the old abstractions.** Every earlier statement and its domain is unchanged, and none is restated.
- `LifecycleSilence.xvwalk_xwalk`: on every schedule, `xvwalk` with the store's decisions dropped is
  `ExpirySilence.xwalk` over the schedule without its labels: the same stop and the same `ReceiptExpiry.XObs`, the
  answer included.
- `LifecycleSilence.xvwalk_walk`: with no evicting delivery in either run, its `FObs` part is `FedSilence.walk`.
- `LifecycleSilence.xvwalk_vwalk`: from states whose kept records are resident, with no evicting delivery and no birth
  under a resident id in either run, `xvwalk` is `VariantSilence.vwalk` joined step by step with `xwalk`'s answers
  (`LifecycleSilence.joinObs`). `LifecycleSilence.xvwalk_split`: on the same domain `vwalk` is `xvwalk` read back
  (`LifecycleSilence.splitObs`): where no decision is shown, the lookup found no candidate and the decisions are
  `LifecycleSilence.missChecks`'s. So no field that `vwalk`, `xwalk` or `walk` compares is dropped on their domains.
  Off them, at a missing or expired lookup, the decisions are not part of the observation, as the contract fixes it.

**Exhibits.** On `Exhibits.Ingress.req0` (signed expiry 200), three honest nodes with Hot ledgers from
`Exhibits.LedgerSilence.L0`, under `Kernel.current`, `Ledger.current` and a receipt cap of 1000 with window 600, with
the duress family `Exhibits.LedgerSilence.tblsD` and the ordinary family `Exhibits.LedgerSilence.tblsN`, and the
receivers' keys 1, 2 and 3. Nodes 1 and 2 decide at wall 150, which arms both at `T = 250` in the first family and
neither in the second; node 3 never decides and holds a duress Carrier in the first family only. Signer 2's key is
extracted and its partials forged. Each run is `LifecycleSilence.xvrun` over the schedule, and the walk itself checks
each step's admission (`Federation.admits`) and horizon; the exhibits decide it with `decide +kernel`.

| Case | Step | Both families |
| --- | --- | --- |
| A live delivery, kept | 11: signer 2's Escape partial at node 1, armed in the first family; 12: the same at node 3, both at wall 170 | Found, decisions shown, signer 2's record kept |
| A missing candidate | 13: an unknown commitment id at node 1 | `UNKNOWN_CANDIDATE`, no decision shown, nothing kept, no candidate created |
| An evicting delivery | 14: signer 2's spend partial at node 3 at wall 201, past the expiry with no Escape window beside it; 15: its Escape partial there | The spend, then the Escape, evicted; `UNKNOWN_CANDIDATE`, no decision shown; the unexposed charge goes; nothing arrives, and step 12's record goes with its candidate |
| A re-registration birth after the eviction | 16: node 3's request again at wall 170, a sample earlier than the evictions' | Both members born (`ReceiptLifecycle.bornAt`) under no resident id; nothing kept |
| The new lifetime's first record | 17: signer 2's Escape partial at node 3 at wall 170 | Found, decisions shown, kept |
| The delayed slot | 18: signer 2's spend partial at node 1 at wall 201; 19: its Escape partial at wall 230 | The window closes at 290 in the first family and at 390 in the second; the lookups are live, both answer found, show the decisions and keep the spend's record beside the Escape's |
| The horizon | 20: the spend partial at node 1 at wall 260, past the first family's `T`; 21: the Escape partial at node 1 at wall 170 | The walk stops at step 20; step 21 is inside in both families on its own, and is not compared |

- `Exhibits.LifecycleSilence.lifecycle_silent`: `LifecycleSilence.xvfed_silence_fresh` at the current values, with the
  walk decided equal over its 20 steps; the arming facts; node 3's duress Carrier in the first family only; the
  records and the Held projection equal at every honest node at the end.
- `Exhibits.LifecycleSilence.lifecycle_cases`: steps 11 to 15 as in the table, with the records, residency, eviction
  and refund facts in both families.
- `Exhibits.LifecycleSilence.lifecycle_rebirth`: steps 16 and 17.
- `Exhibits.LifecycleSilence.lifecycle_exemption`: steps 18 and 19, the delayed slot under both PINs.
- `Exhibits.LifecycleSilence.lifecycle_horizon`: step 20 is admitted, outside the first family's horizon and inside
  the second's, and the walk has 20 steps. From the state step 20 leaves, the deadline driver's read for step 21, at
  the backward sample 170, is below `T` at node 1, so step 21 is inside in both families on its own; the walk does
  not compare it. No backward sample restarts a comparison that has ended.
- `Exhibits.LifecycleSilence.expired_decisions_leak`: with decisions also shown on an expired lookup at a receiver
  that holds no duress Carrier, step 14 is inside the walk in both families, node 3 shows none in the first family and
  the store's decisions in the second, and the comparison sees it.

No exhibit requires a duress Escape's broadcast inside the horizon.

**Controls.** One new, on shard 0: a delivery observation that also shows the store's decisions on an expired lookup
at a receiver that holds no duress Carrier (`ReceiptLifecycle.dobs` with that case beside the live test; the Carrier's
duress bit is what `Silence.pubCarrier` erases). It fails exactly `Exhibits.LifecycleSilence.lifecycle_silent`, with
`ReceiptLifecycle.dobs_live`, `LifecycleSilence.dobs_pub`, `LifecycleSilence.xvobs_join` and
`LifecycleSilence.xvobs_split` stubbed: at step 14 node 3, unarmed in both families and holding a duress Carrier in
the first only, shows the decisions in the second family alone. It plants on the delivery observation's split between
a live lookup and any other, which neither earlier SILENCE control reaches: those plant on the lookup's exemption and
on the store's hash test. The eviction's "nothing arrives" and the birth drop are not controls: on a run of the layer,
whose kept records are resident, the residency filter already drops what either plant would keep under
`Registration.preserve` (section 30), so neither fails an example.

Existing controls that now also reach this section fail only exhibits of `Exhibits.LifecycleSilence` beside their
earlier ones; each now also admits that file, with no stub list changed:
- the two `DUR-13` T-clamp plants and the hot domain read off the expiry alone (`DUR-13`, `DUR-14`) move the holder
  decision's arming and fail `Exhibits.LifecycleSilence.lifecycle_silent`, `Exhibits.LifecycleSilence.lifecycle_cases`,
  `Exhibits.LifecycleSilence.lifecycle_rebirth`, `Exhibits.LifecycleSilence.lifecycle_exemption` and
  `Exhibits.LifecycleSilence.lifecycle_horizon`, so their counts become 200, 202 and 22;
- the start read from every record naming the pair and the deciding Carrier ingress time (`DUR-13`) fail
  `Exhibits.LifecycleSilence.lifecycle_exemption`, as they fail `Exhibits.ExpirySilence.exemption_silent`, so their
  counts become 14 and 13;
- the receipt lookup without the delayed-slot exemption fails `Exhibits.LifecycleSilence.lifecycle_exemption`, so its
  count becomes 4; the one granting the exemption to an armed node only fails it and
  `Exhibits.LifecycleSilence.lifecycle_silent` (at step 18 node 1, armed in the first family alone, keeps the spend
  in that family only), so its count becomes 6;
- the rule and marker plants under which `LifecycleSilence.xvfed_silence_fresh` no longer applies at the current
  values (resident pair rebirth, the `DUR-20` traversal made conditional, the hot window's close and the deadline
  driver read on the effective sample alone, and the `DUR-14` deadline made static) fail
  `Exhibits.LifecycleSilence.lifecycle_silent`, so their counts become 47, 18, 20, 17 and 24. The confirmation marker
  keyed on the arm bit (`DEF-12`) fails it too, so its count becomes 34.

No control fails `Exhibits.LifecycleSilence.expired_decisions_leak`: its planted rule is its own definition.

**Not claimed.**
- Serialized bytes, the answer's wire encoding, a wire reply to a partial, the signature check and timing: equal
  observations are equal shapes and decisions, and response timing stays `F22`'s open finding. No bound in seconds
  (`F13`).
- The lifecycle run's other steps: the rung, assembly, send and chain steps of `ReceiptLifecycle.Execution`, its
  permits, and the public inputs the pre-release check and the assembly read in both families
  (`PreRelease.failingAt_pub`, `Assembly.guard_pub`), which stay premises of their sections. SILENCE over them is the
  rest of `bps-8bbx.2`; section 37 carries it over the rung-release steps and their pre-release check, and section 41
  over the kernel's package step and send, beside this walk.
- The claw-back log's expiry and retry lifecycle.
- `Registration.rebirth`, under which a birth under a resident id drops kept records: every result here takes
  `Registration.preserve`.
- An honest origin for a label under an extracted signer, and a hash source for a candidate that is not Escape-role,
  as in section 29.

## 32. The release quota on the expiry-aware lifecycle run

`BtcPolicy.ReceiptQuota` and `BtcPolicy.Exhibits.ReceiptQuota`, the release-accounting part of task `bps-xmq1.5`,
scheduled by the 2026-11-13 next-steps plan, base `a341ddb`. A layer beside the existing definitions: no definition
changes, no theorem statement changes, no kernel event is added, and no protocol, ADR decision or guard value changes.
Requirements read: `SPN-38`, `SPN-36`, `DUR-27`, `NCH-23`, `NCH-24`, `CHN-16`, `SPN-32` and `NCH-15`. Reused:
`ReleaseQuota.pass_quota`, `ReleaseQuota.pass_count`, `ReleaseQuota.pass_account`, `ReleaseQuota.pass_mem`,
`ReleaseQuota.pass_zero`, `ReleaseQuota.baseOut_marks`, `ReleaseQuota.filter_id_length`,
`LadderRelease.admits_ladder`, `LadderRelease.starved_iff`, `LadderRelease.fire_env`, `ReceiptLifecycle.ids_nodup`,
`ReceiptLifecycle.sweep_step`, `ReceiptLifecycle.born`, `ReceiptLifecycle.execution_of_legal`,
`ReceiptExpiry.xapply_unevicted`, `ReceiptExpiry.mem_evict`, `AcceptedSet.key_origin`, `LadderShape.accepted_inputs`,
`LadderShape.check_refines`, `RungIngress.accepted_rungs`, `Ingress.checkClawback_above` and
`Kernel.firePass_effect_fed`.

**Why a port.** Section 26's run results (`ReleaseQuota.starved_silent_life`, `ReleaseQuota.life_no_relist`,
`ReleaseQuota.base_once_paths`) are stated over `LadderRelease.Execution`, which section 30's layer reaches only
through `ReceiptLifecycle.to_lifecycle`, on runs with no evicting delivery and no birth under a resident id. Here they
are restated over every `ReceiptLifecycle.Execution`, evicting deliveries included. The per-pass results need only the
layer's admission: a fire or ladder pass the layer admits is `LadderRelease`-admitted at the layer's sweep state and
history (`ReceiptQuota.pass_admits`, over `ReceiptQuota.sweepT`), since the Hot budget maps only acceptances, and it
moves the federation as `Federation.apply` does (`ReceiptQuota.pass_fed`). The lifetime results re-run their induction
on the layer: one record per id at an honest node under `Registration.preserve` (`ReceiptLifecycle.ids_nodup`), and
for each step `ReceiptQuota.layer_origin`: a record after it is one before it with the same registration-owned fields,
release state and `released` bit, a delivery's evicting or storing included (`ReceiptQuota.deliver_from`), or the step
is a kernel step of the record's node. `ReceiptQuota.life_after` is `ReleaseQuota.lifetime_after` on the layer, with
the `released` bit.

**Results.**

| Contract item | Theorem | Premises beyond a run of the layer |
| --- | --- | --- |
| One ladder pass, whole | `ReceiptQuota.pass_quota_layer`: `ReleaseQuota.pass_quota`'s conclusion at a ladder pass the layer admits: the observation and verdict, the interval and `F = max(release_floor, a)`, the listed rungs, the rows queued under the commitment (`Kernel.baseEffects` then `Kernel.rungEffects`), their number against `consumed × inputs_per_variant ≤ rung_budget`, `consumed = U + 1 − F ≤ affordable_rungs`, and the record after the step at the verdict's latch with floor `U + 1`, released when rung 0 is listed; with nothing listed, nothing queued or consumed and the record kept | Only the layer's admission of the pass, not a run; the record resident and Escape-role; each rung above the base spends as many inputs as the base |
| A starved record | `ReceiptQuota.starved_silent_layer`: at a fire or ladder pass, with `affordable_rungs = 0`, no row under the record's commitment, its base included, and the record under its id keeps its `released` bit and release state | `Registration.preserve`; the node honest |
| The equal-input premise | `ReceiptQuota.inputs_inv`: every resident record of an honest node has each rung above its base spending as many inputs as its base; `ReceiptQuota.pass_count_checked`: `ReleaseQuota.pass_count` with that premise derived | `LadderShape.CheckedTrace` of the run's federation steps (`ReceiptQuota.fedT`); the node honest; for `ReceiptQuota.pass_count_checked` also the layer's admission of the ladder pass, and the record resident and Escape-role |
| No rung listed twice in a lifetime | `ReceiptQuota.no_relist_layer`: a rung a ladder pass lists for the record under `k` is below every rung any later account lists for a record under `k` | `Registration.preserve`; the node honest; no step after the pass births a record under `k` at the node (`ReceiptLifecycle.born`) |
| The base at most once in a lifetime | `ReceiptQuota.base_once_layer`: once any pass, fire or ladder, queues a base row under `k`, no later pass of the node, at any environment, queues one; `ReceiptQuota.fire_no_base_slot`: once a fire pass queues a row under `k`, every later record under `k` has its floor at least 1 and no ladder pass account of it lists rung 0 | The same three |
| Redelivery and eviction | `ReceiptQuota.redelivery_layer`: a delivered partial, evicting or not, adds no row to the partial inventory, and every record after it is one before it with the same registration-owned fields, release state and `released` bit; `ReceiptQuota.evict_removes`: at an evicting delivery every record after it was resident before it, unchanged | None; for the second, the receiver's lookup evicts |
| A birth | `ReceiptQuota.birth_fresh`: after a step that births a record under `k` at the node, a re-registration after an eviction included, the record under `k` has latch 0 and floor 0 | `Registration.preserve`; the node honest; the step births under `k` at the node |

Ported: `ReleaseQuota.pass_quota`, `ReleaseQuota.pass_count`, `ReleaseQuota.starved_silent_life`,
`ReleaseQuota.life_no_relist` and `ReleaseQuota.base_once_paths`, each over `ReceiptLifecycle.Execution`. The
equal-input premise is derived on a checked run, not taken there; `ReceiptQuota.pass_quota_layer` still takes it, as
`ReleaseQuota.pass_quota` does, since it is stated at one admitted pass rather than over a run. The premises that
remain are those in the table's last column. Section 26's composition
of the fire pass's floor with the lifetime is now one theorem, `ReceiptQuota.fire_no_base_slot`. The base path is
covered: the fire pass's rows by `ReceiptQuota.starved_silent_layer`, `ReceiptQuota.base_once_layer` and
`ReceiptQuota.fire_no_base_slot`, and the ladder pass's base row by `ReceiptQuota.pass_quota_layer`. `birth_fresh`
states the release state; that the born record is unreleased is exhibited, not stated.

**Exhibits.** On `Exhibits.Ingress.req0`'s pair with two rungs above the Escape's base, the first,
`Exhibits.Ladder.r1low`, failing coverage at the vault (`Exhibits.ReceiptQuota.esLow`), signed expiry 200, three honest
nodes with empty Hot ledgers under `Ledger.current` and a cap no acceptance reaches (`Exhibits.ReceiptQuota.lcfg`),
under `Kernel.current` and `Exhibits.Integrated.ilc` (floor 1, quota 600). Each schedule is filled at each pass with
the verdict, the starved ids and the release computed at its own state and history on the layer
(`Exhibits.ReceiptQuota.lfill`), run by `ReceiptLifecycle.record`, and decided legal with `ReceiptLifecycle.legal`,
which `ReceiptLifecycle.execution_of_legal` turns into a `ReceiptLifecycle.Execution`
(`Exhibits.ReceiptQuota.life_execution`). Each is decided with `decide +kernel`.

| Case | Exhibit | What it decides |
| --- | --- | --- |
| Accounting through an eviction | `Exhibits.ReceiptQuota.quota_on_layer` | The 24 steps of `Exhibits.ReceiptQuota.life` are legal. Node 1's fire pass (step 8) queues the base's row and sets the floor to 1. Its ladder pass (step 11), at a median of 200, latches rung 2; its account computes the interval `[1, 2]`, which holds `r1low`, refused at that attempt, lists rung 2 alone, consumes two slots, sets latch 2 and floor 3, and queues `r2`'s row, the row its account names. Past the expiry the spend's eviction (step 14) and the Escape's (step 15) leave node 1 holding nothing and the partial inventory as it was. In the next lifetime node 1's ladder pass (step 23) computes the same interval from the floor 1 its fire pass left, with the same refused rung inside, and queues `r2`'s row again |
| A new lifetime queues the base again | `Exhibits.ReceiptQuota.rebirth_requeues` | The acceptance case for the birth. The request at wall 150 (step 17), an effective time earlier than the evictions' 201, births a record under the Escape's id at node 1, though the Escape it carries (`Exhibits.ReceiptQuota.esRel`) is marked released with latch 2 and floor 3: the record born is unreleased at the empty release state. Node 1's fire pass (step 22) queues the base's row again and sets the floor to 1. The first lifetime's rows stay in the partial inventory (under the commitment: node 1's base row, node 2's, `r2`'s, then the base row and `r2`'s again), and node 1's exposure history before the re-registration is a prefix of its history at the end |
| A starved record | `Exhibits.ReceiptQuota.starved_on_layer` | At a quota of 3 a two-input Escape (`Exhibits.ReceiptQuota.esW`) has no rung affordable. On a legal 10-step run node 1's fire pass (step 8) starves it (`LadderRelease.starvedAt`) and queues nothing under its commitment; its ladder pass (step 9) computes no interval, lists nothing and consumes nothing; the record stays unreleased at the empty release state |
| No limit across lifetimes | `Exhibits.ReceiptQuota.no_shared_limit` | The limit below |

No exhibit takes `LadderShape.CheckedTrace`: the pairs here are not `LadderShape.check`'s verdicts on a request, so
`ReceiptQuota.inputs_inv` and `ReceiptQuota.pass_count_checked` have no example of their own on this layer.

**Acceptance and the limit.** `Exhibits.ReceiptQuota.rebirth_requeues` is the acceptance case: an eviction and a
re-registration at a stated earlier sample start a lifetime whose release state is fresh, whose base is queued again,
and whose first lifetime's rows and exposure stay. `Exhibits.ReceiptQuota.no_shared_limit` is the limiting
counterexample for `NCH-15`: over the history node 1 queues, under the one commitment, the base's row and `r2`'s row in
each lifetime, four rows, each pair within its own passes' accounts (two slots consumed at each ladder pass, under
`rung_budget = 598`). Nothing in the model bounds the rows of the two lifetimes together: `Cursor.rungBudget` is a
function of the quota alone, the per-candidate account restarts at the birth, an eviction refunds only the Hot ledger,
and no rate limit shared across lifetimes, candidates or messages is represented. No theorem is stated about it.

**Controls.** One new, on shard 0: a birth that keeps the incoming Escape's release state (`Kernel.born` without its
reset of the rung latch and release floor), with `Retained.step_frame` stubbed. It fails exactly 3 exhibits:
`Exhibits.ReceiptQuota.rebirth_requeues`, where the record born carries latch 2 and floor 3, and
`Exhibits.ReceiptQuota.quota_on_layer` and `Exhibits.ReceiptQuota.no_shared_limit`, whose second lifetime's passes then
no longer match. No existing exhibit fails: in each, a birth that keeps the request's release state changes no
decided value. It plants on what `ReceiptQuota.birth_fresh` states,
which no earlier control reaches: the window write's control resets a resident record's state, and the permit's
control plants on the birth's end of permits.

Existing controls that now also reach this section fail only exhibits of `Exhibits.ReceiptQuota` beside their earlier
ones; each now also admits that file, with no stub list changed:
- the two `DUR-13` T-clamp plants and the holder decision writing the computed `T` on an armed node (`DUR-13`) fail
  `Exhibits.ReceiptQuota.quota_on_layer`, `Exhibits.ReceiptQuota.rebirth_requeues` and
  `Exhibits.ReceiptQuota.no_shared_limit`, so their counts become 203, 205 and 20;
- the refused rung inside the prefix (`DUR-27`) fails the same three, whose interval `[1, 2]` holds the refused
  `Exhibits.Ladder.r1low`, so its count becomes 5;
- the fire pass whose account starves no base (`SPN-38`) fails `Exhibits.ReceiptQuota.starved_on_layer`, so its count
  becomes 3.

**Relation to the old abstractions.** Every earlier statement and its domain is unchanged, and none is restated in
place. Section 26's results keep `LadderRelease.Execution` and, through `Lifecycle.to_ladder`, the lifecycle run;
section 30's layer reaches them through `ReceiptLifecycle.to_lifecycle` only on its quiet subdomain. The results here
hold on every run of the layer, evicting deliveries and births under a resident id included, with the same premises as
section 26's, and one fewer for the count on a checked run.

**Not claimed.**
- `NCH-15`'s shared per-peer quota across candidates, messages and lifetimes: the account is per candidate and per
  pass, and restarts at a birth (`Exhibits.ReceiptQuota.no_shared_limit`, `Exhibits.ReleaseQuota.shared_peer`).
  Retransmission schedules (`NCH-8`) and the bytes on the wire stay outside, and the rows `ReleaseQuota.pass_count`
  counts are effects, not wire rows.
- That the born record is unreleased, as a theorem: `ReceiptQuota.birth_fresh` states the release state, and the
  `released` bit is exhibited (`Exhibits.ReceiptQuota.rebirth_requeues`).
- Possession under service (section 27) on this layer: not here; section 33 carries it, the rest of `bps-xmq1.5`.
- SILENCE over the layer's passes (`bps-8bbx.2`; section 31 covers its receipt step).
- Section 26's other residuals stand: the kernel's package test still reads the node's own `released` bit, `DUR-27`'s
  prefix at a starved node has no pass that discharges it, the quota is one run-wide value while `NCH-15` makes it per
  node, and whether a request at the default quota's boundary fits `NCH-10`'s `max_msg_bytes` was not measured.

## 33. Possession on the expiry-aware lifecycle run

`BtcPolicy.ReceiptPossession` and `BtcPolicy.Exhibits.ReceiptPossession`, the possession part of task `bps-xmq1.5`,
scheduled by the 2026-11-13 next-steps plan, base `dd43ef1`. A layer beside the existing definitions: no definition
changes, no theorem statement changes, no kernel event is added, and no protocol, ADR decision or guard value changes.
As in section 27 the result is explicitly conditional: every condition below is a named premise of the theorem that
uses it, or derived. Requirements read: `DUR-28`, `DUR-27`, `DUR-21`, `NCH-23`, `NCH-24`, `NCH-25`, `SPN-38`,
`SPN-32`, `SPN-41`, `NCH-15` and `NCH-8`. Reused: `Possession.reached_within`, `Possession.rowOf`, `Possession.passOf`,
`Possession.deliverOf`, `Possession.BaseReady`, `Possession.RungReady`, `Possession.Retains`,
`Possession.quorum_of_records`, `Possession.variantOf_own`, `Possession.mem_rungEffects_of`, `Possession.outbox_mem`,
`Possession.fanout_head`, `ReceiptQuota.pass_admits`, `ReceiptQuota.pass_fed`, `ReceiptQuota.deliver_node`,
`ReceiptQuota.fed_step`, `ReceiptQuota.sweepT`, `ReleaseQuota.pass_account_ladder`, `ReceiptLifecycle.ids_nodup`,
`ReceiptLifecycle.evict_clears`, `ReceiptLifecycle.live_of`, `ReceiptLifecycle.step_kept`,
`ReceiptLifecycle.count_receivePartial`, `ReceiptExpiry.receive_unexpired`, `VariantReceipt.storable_iff`,
`VariantReceipt.resident_receive` and `Ladder.finalize_highest`.

**Why a port.** Section 27's `Possession.possession_window` is stated over `Lifecycle.Execution`, whose store reads no
expiry, and section 30's layer reaches that run only on its quiet subdomain (`ReceiptLifecycle.to_lifecycle`): no
theorem concluded a quorum in a receiver's possession on a run with an evicting delivery or a birth under a resident
id. Here the theorem is restated over every `ReceiptLifecycle.Execution`, with the quorum read in the layer's
possession, `ReceiptLifecycle.heldAt`: the receiver's own signatures and the records its store keeps.

**The run.** `ReceiptPossession.play` drives the layer by a schedule as `Possession.play` drives the lifecycle run:
slot `u` offers a step, taken with the label `ReceiptLifecycle.labelFor` gives it when `ReceiptLifecycle.admits` and
`ReceiptLifecycle.labelOk` pass; otherwise, and when nothing is offered, the slot stutters. Every slot is a
`ReceiptLifecycle.Execution` from `ReceiptLifecycle.Fresh` (`ReceiptPossession.play_execution`), and a legal list run
whose entries name no label is the play of the schedule offering its steps in order (`ReceiptPossession.play_list`,
`ReceiptPossession.play_after`). A slot is an opportunity for service: a bound in slots is not a bound in seconds.

**Emission.** A fire or ladder pass the layer admits is `LadderRelease`-admitted at the layer's sweep state and
history and moves the federation as `Federation.apply` does (`ReceiptQuota.pass_admits`, `ReceiptQuota.pass_fed`), so
its node is honest (`ReceiptPossession.honest_of_pass`) and, under `Registration.preserve`, holds one record per id
(`ReceiptLifecycle.ids_nodup`). Every row of the rung then enters the partial inventory and the layer's envelopes
(`ReceiptLifecycle.State.envs`) labelled with the rung's user-signature hash, in three forms
(`ReceiptPossession.Pass`): the base at a fire pass under `Possession.BaseReady` (`ReceiptPossession.emits_base`); the
base at a ladder pass whose account lists rung 0 for an unreleased record (`ReceiptPossession.LadderBaseReady`,
`ReceiptPossession.emits_ladder_base`, `Kernel.baseEffects`); and a rung above the base under `Possession.RungReady`,
its account read over the layer's sweep history (`ReceiptQuota.sweepT`, `ReceiptPossession.emits_rung`). The second
form is new: section 27 has no emission form for the base a ladder pass queues. Emission persists
(`ReceiptPossession.emitted_step`): neither the inventory nor the envelopes lose a row, evicting deliveries included.

**Delivery, store and retention.** A delivery is admitted exactly when the receiver is honest, the row is in the
inventory and the step's chain view is read off the receiver's latest observation
(`ReceiptPossession.deliver_admits`): the lookup is not part of admission, so an evicting delivery is admitted too.
Its label check passes once the row has an envelope, and the label is the rung's hash when every envelope of the row
carries it (`ReceiptPossession.deliver_label`). A delivery whose lookup does not evict, to a receiver retaining a
compatible resident, keeps the row's record (`ReceiptPossession.deliver_kept`). Two conditions section 27's run never
needed are derived from retention and one record per id: a delivery after which the receiver still holds a record
under the commitment did not evict (`ReceiptPossession.unevicted_of_resident`), its lookup live or exempt at the
delivery's own sample (`ReceiptPossession.deliver_live`); and a step after which the node holds at most one record
under an id it held before births none there (`ReceiptPossession.unborn_of_resident`). A kept record stays kept across
a step after which a record under its id is still resident and which births none there
(`ReceiptPossession.kept_frame`).

**Results.**

| Contract item | Theorem | Premises beyond a run of the layer |
| --- | --- | --- |
| Every slot of a play is a run of the layer | `ReceiptPossession.play_execution`, `ReceiptPossession.play_list`, `ReceiptPossession.play_after` | `ReceiptLifecycle.Fresh`; for the list form, the list legal with no label named |
| Emission at a pass | `ReceiptPossession.emits`, with `ReceiptPossession.emits_base`, `ReceiptPossession.emits_ladder_base` and `ReceiptPossession.emits_rung`; `ReceiptPossession.emitted_step` | `Registration.preserve`; the pass admitted; its release condition (`ReceiptPossession.Ready`) |
| Delivery | `ReceiptPossession.deliver_admits`, `ReceiptPossession.deliver_label`, `ReceiptPossession.deliver_kept` | For the store: the lookup does not evict, a compatible resident at the receiver, the signer one of the keys |
| No eviction and no birth at the receiver | `ReceiptPossession.unevicted_of_resident`, `ReceiptPossession.deliver_live`, `ReceiptPossession.unborn_of_resident`, `ReceiptPossession.kept_frame` | One record per id at the receiver; a record under the id resident after the step |
| The quorum | `ReceiptPossession.held_quorum`, `ReceiptPossession.final_of_quorum` | Distinct keys outside the receiver with their records kept on every input; for the finalization, the rung at or below the latch and the receiver's own threshold |
| The headline | `ReceiptPossession.possession_window`, `ReceiptPossession.possession_within` | The conditions below |

**The headline.** `ReceiptPossession.possession_window`, and `ReceiptPossession.possession_within` with each service
under `Progress.Profile.bounded`: from `ReceiptLifecycle.Fresh` under `Registration.preserve`, with contributors `S`,
receiver `j`, commitment `cid`, rung `gr` whose transaction has at least one input (`gr.tx.inputs ≠ []`), threshold
`t ≤ S.length + 1`, a pass window `[t0, t0 + B₁]` and a delivery window `[t0 + B₁ + 1, t0 + B₁ + 1 + B₂]`, `gr`'s
transaction has the quorum in `j`'s possession on the layer at slot
`t0 + B₁ + B₂ + 2`. The conditions:

| Condition | Premise | Derived or supplied |
| --- | --- | --- |
| Enough eligible contributors keep compatible material | `S` distinct keys and `j` an honest key outside them, the actual key list and threshold; `gr`'s transaction has at least one input (`hX`: `Authority.quorum` holds of no transaction without inputs, while `Possession.Retains`' per-input condition would hold of one vacuously); each contributor's candidate under `cid` has `gr` (`ReceiptPossession.Ready`); every envelope of each row carries `gr`'s hash (`hde`); `j` retains a candidate whose ladder finds `gr` by its txid at every input (`Possession.Retains`) | Supplied, except each contributor's honesty, derived from its pass's admission |
| The candidate stays usable long enough | `ReceiptPossession.Ready` at every offered slot of the pass window before the rows are emitted | Supplied |
| The required passes get service | Each contributor's pass offered within the pass window (`hps`); in `possession_within`, `Progress.Profile.bounded B₁` | Supplied |
| Quotas allow the emissions | For the base at a fire pass, `Possession.BaseReady` (not starved by the fire pass's account, `released` clear); for the base at a ladder pass, the account over `ReceiptQuota.sweepT` lists rung 0 and `released` is clear; for a rung, the account lists it | Supplied as the release condition; the rows queued are derived from the pass's own computation |
| Delivery and processing within the window | Each row's delivery to `j` offered within the delivery window (`hds`; in `possession_within`, `Progress.Profile.bounded B₂`), and at an offered slot before the record is kept its chain view read off `j`'s observation (`hde`) | Service and chain view supplied; admission, label check and store derived |
| The material is live or exempt at each served delivery | None | Derived: `j` still holds a record under `cid` one slot after the delivery, so its lookup did not evict (`ReceiptPossession.unevicted_of_resident`) |
| No birth under the id ends the records | None | Derived: one record per id at an honest node under `Registration.preserve` (`ReceiptPossession.unborn_of_resident`) |
| The receiver keeps the candidate and the partials | `Possession.Retains` at every slot from the delivery window to the endpoint (`hret`): no eviction, prune or other end of the candidate's life before the conclusion | Supplied; the records' persistence is derived |
| The backend checks keep permitting | The pass admitted at its served slot (`ReceiptLifecycle.admits`, which reads `DUR-21`'s verdict, `SPN-38`'s account at the fire pass and the ladder's listing); the base not withheld; the rung listed by the account | Supplied |

Receipt-time expiry is read on this run: at each delivery the receiver's lookup at the delivery's sample evicts an
expired candidate (section 25's lookup, section 30's store), and the theorem excludes that only through retention,
which an eviction ends (`ReceiptLifecycle.evict_clears`).

**Exhibits.** On `Exhibits.Ingress.req0`'s pair with two rungs above the Escape's base, the first,
`Exhibits.Ladder.r1low`, failing coverage at the vault (`Exhibits.ReceiptPossession.esP`, as section 32's
`Exhibits.ReceiptQuota.esLow`), signed expiry 200, three honest nodes with empty Hot ledgers under `Ledger.current` and
a cap no acceptance reaches (`Exhibits.ReceiptPossession.pbudget`), under `Kernel.current` and
`Exhibits.Integrated.ilc`. The positive history `Exhibits.ReceiptPossession.hsteps` has its passes' verdicts filled by
`LadderRelease.fill` and is decided legal on the layer with `ReceiptLifecycle.legal`
(`Exhibits.ReceiptPossession.layer_run`), so it is a play (`Exhibits.ReceiptPossession.layer_play`). The slot facts are
decided with `decide +kernel`; the quorum on the positive history is the theorem's conclusion, not a decision.

| Case | Exhibit | What it decides |
| --- | --- | --- |
| A rung, every premise met | `Exhibits.ReceiptPossession.layer_possession`, `Exhibits.ReceiptPossession.layer_rung_facts` | Node 2's ladder pass (slot 11) is admitted and its account over the layer's sweep history lists rung 2 (`Exhibits.Ladder.R2`); node 2's row of `R2` is offered to node 1 at slot 14 and at no other slot of `[12, 14]`, its chain view read off node 1's observation and every envelope of it labelled with `R2`'s hash; node 1 retains a compatible resident at every slot of `[12, 15]`. `ReceiptPossession.possession_window` with node 2 the one contributor, node 1 the receiver counted by its own signature and `t = 2` gives node 1's quorum on `R2`'s transaction at slot 15, and a finalization of its Escape at rung 2 or above |
| The base, every premise met | `Exhibits.ReceiptPossession.layer_base_possession`, `Exhibits.ReceiptPossession.layer_base_facts` | Node 2's fire pass (slot 10) is admitted and `Possession.BaseReady` holds there; its base row is offered to node 1 at slot 13 and at no other slot of `[11, 13]`; the theorem with `ReceiptPossession.Pass.fire` gives node 1's quorum on the base at slot 14 and a finalization |
| Starvation | `Exhibits.ReceiptPossession.layer_starved`, `Exhibits.ReceiptPossession.layer_cut_facts` | The schedule offers `hsteps`' first 13 steps and then nothing: both of node 2's rows stay in the inventory, no delivery to node 1 is offered at any slot, and node 1 has no quorum on `R2` or on the base at any slot from 13 on |
| Expiry before receipt; prior exposure without possession | `Exhibits.ReceiptPossession.layer_expired_first` | After the first 13 steps, node 2's row of `R2` reaches node 1 at wall 201, past the signed expiry: the lookup evicts the Escape, the base row then finds no candidate, node 1 keeps nothing and has no quorum on either, and both rows are in node 1's exposure history and in the inventory |
| Eviction after receipt | `Exhibits.ReceiptPossession.layer_evicted_after` | After `hsteps`, node 1 holds the quorum on `R2` at slot 15; a redelivery at wall 201 evicts the Escape, node 1's store keeps nothing under it and the quorum is gone at slot 16, while the rows stay in the inventory and in the exposure history |
| Pruning after receipt | `Exhibits.ReceiptPossession.layer_pruned_after` | After `hsteps`, node 1's prune at wall 201 removes the Escape: nothing kept, the quorum gone, the rows in the inventory |
| An incompatible variant; prior exposure without possession | `Exhibits.ReceiptPossession.layer_label_mismatch` | With node 2's key extracted, its row of `R2` reaches node 1 under a label naming another variant (hash 999, not 12): admitted and taken, refused by the store test (`VariantReceipt.storable`), nothing kept, no quorum, the row in node 1's exposure history |

**Split signer sets across rungs are unreachable here.** At the fixtures' threshold of 2 the receiver's own signature
counts on every rung of its ladder (`RungIngress.ownSigs` in `ReceiptLifecycle.heldAt`), so one other signer's record
on any rung gives that rung the quorum: signatures cannot be split across rungs with no rung reaching the threshold.
The case stays `Exhibits.Ladder.split_across_rungs`, on `Ladder`'s own run.

**The base path.** Covered by the theorem in both forms, the fire pass's (`ReceiptPossession.Pass.fire`) and the
ladder pass's (`ReceiptPossession.Pass.ladderBase`), and exhibited for the fire pass
(`Exhibits.ReceiptPossession.layer_base_possession`), where section 27's fixtures had no example. The ladder pass's form
has no exhibit: in `Exhibits.ReceiptPossession.hsteps` each node's fire pass comes before its ladder pass.

**Controls.** One new, on shard 8, the lightest by the recent runs' step medians: an evicting receipt that keeps the
records it found (`ReceiptLifecycle.xstore`, at a delivery whose lookup evicts, keeps the receiver's records as they
were instead of filtering them by residency after the step), with `ReceiptLifecycle.resident_step`,
`ReceiptLifecycle.kept_origin`, `LifecycleSilence.xstore_pub`, `LifecycleSilence.xvapply_u` and
`ReceiptPossession.kept_frame` stubbed. It fails exactly 3 exhibits: `Exhibits.ReceiptPossession.layer_evicted_after`,
which decides that node 1 keeps nothing and has no quorum after the eviction, and
`Exhibits.ReceiptLifecycle.duplicate_across_lifetimes` and `Exhibits.LifecycleSilence.lifecycle_cases`, which evict a
candidate whose partial node 1 kept and decide what is kept after. No earlier control plants on
`ReceiptLifecycle.xstore`. Keeping the arrival at an evicting delivery, the other plant considered, is not used: with
one record per id the eviction removes the receiver's candidate under the arrival's id, so the residency filter after
the step drops the arrival anyway.

Existing controls that now also reach this section fail only exhibits of `Exhibits.ReceiptPossession` beside their
earlier ones; each now also admits that file:
- the two `DUR-13` T-clamp plants fail `Exhibits.ReceiptPossession.layer_run`,
  `Exhibits.ReceiptPossession.layer_rung_facts`, `Exhibits.ReceiptPossession.layer_base_facts`,
  `Exhibits.ReceiptPossession.layer_cut_facts`, `Exhibits.ReceiptPossession.layer_expired_first`,
  `Exhibits.ReceiptPossession.layer_evicted_after`, `Exhibits.ReceiptPossession.layer_pruned_after` and
  `Exhibits.ReceiptPossession.layer_label_mismatch`, each a decision over the run, so their counts become 211 and 213;
  `Exhibits.ReceiptPossession.layer_possession`, `Exhibits.ReceiptPossession.layer_base_possession` and
  `Exhibits.ReceiptPossession.layer_starved` read those statements, not their proofs;
- resident pair rebirth (`SPN-32`) fails `Exhibits.ReceiptPossession.layer_possession` and
  `Exhibits.ReceiptPossession.layer_base_possession`, which supply `Registration.preserve` by `rfl`, so its count
  becomes 49;
- the variant-bound store test dropping the user-signature hash and the partial store skipping the Escape-role hash
  match at an armed node (node 1 takes the request under the duress PIN) fail
  `Exhibits.ReceiptPossession.layer_label_mismatch`, which decides that the mismatched label is refused, so their
  counts become 7 and 8.

The control that delivers a partial from outside the inventory, which makes `ReceiptPossession.deliver_admits` false
as it does `Possession.deliver_admits`, now also stubs it, with its count unchanged. Every other control whose plant
the new modules import was screened by building the two new modules under its plant and stubs: none fails them.

**Relation to the old abstractions.** Every earlier statement and its domain is unchanged, and none is restated in
place. Section 27's results keep `Lifecycle.Execution`, and its conclusion is still read in
`ClassAssembly.heldAt`. The results here hold on every run of section 30's layer, evicting deliveries and births under
a resident id included; their possession, `ReceiptLifecycle.heldAt`, is `VariantSilence.vheld`'s form, and on the
quiet subdomain the layer's kept records are `VariantReceipt.kept`'s (`ReceiptLifecycle.to_lifecycle`). No theorem
relating the two headlines is stated. Section 27's conditions carry over with two added as derived ones, the
non-eviction at each served delivery and the absence of births under the id, and with the base at a ladder pass as a
third emission form.

**Not claimed.**
- No assembly, send, submission, inclusion or confirmation: the endpoint is possession.
- No bound in seconds and no finite Lockdown latency (`F13`); no fairness is added to any safety theorem.
- The passes' admission is supplied, not derived, and so is the label premise (every envelope of a row carries the
  rung's hash), as in section 27.
- `NCH-15`'s shared per-peer quota, retransmission schedules (`NCH-8`) and the bytes on the wire.
- SILENCE over the layer's passes and over the possession its deliveries lead to (`bps-8bbx.2`; section 31 covers the
  receipt step).
- An exhibit of the ladder pass's base form, and of signatures split across rungs on this layer (above).

**Acceptance of `bps-xmq1.5`.** The task carries release accounting (section 32) and possession (this section) to
section 30's layer.
- Ported, each over `ReceiptLifecycle.Execution`: `ReleaseQuota.pass_quota`, `ReleaseQuota.pass_count`,
  `ReleaseQuota.starved_silent_life`, `ReleaseQuota.life_no_relist` and `ReleaseQuota.base_once_paths` (section 32);
  `Possession.possession_window`, `Possession.possession_within`, `Possession.held_quorum`,
  `Possession.final_of_quorum`, `Possession.emits`, `Possession.deliver_admits`, `Possession.deliver_label`,
  `Possession.deliver_kept` and `Possession.kept_frame` (here).
- Discharged: the count's equal-input premise on a checked run (`ReceiptQuota.inputs_inv`); here the receipt's
  non-eviction at each served delivery and the absence of births under the id, which a run with evictions needs, both
  from retention and one record per id, and each contributor's honesty.
- Remaining: section 32's last table column; here the supplied premises of the conditions table (the passes'
  admission and release conditions, the service windows, the chain view, the labels, the receiver's retention, the
  distinct contributor keys within the threshold, and a rung transaction with at least one input).
- The base path: covered in accounting (section 32) and in possession (above), the fire pass's form exhibited.
- No earlier counterexample became a passing claim by redefinition: no definition and no theorem statement changed.
  Kept, each still built: `Exhibits.Possession.starved`, `Exhibits.Possession.lost`, `Exhibits.Possession.lost_early`,
  `Exhibits.Ladder.split_across_rungs`, `Exhibits.ReceiptLifecycle.eviction_refuses_send`,
  `Exhibits.ReceiptQuota.no_shared_limit`, `Exhibits.ReleaseQuota.shared_peer`, `Exhibits.ReleaseQuota.base_separate`,
  `Progress.eventual_misses_any_expiry`, `Progress.service_without_stable_enabling` and
  `Exhibits.EndToEnd.sent_not_included`.

## 34. Retained Escape accounting

`EscapeAccounting` separates the records used by `DUR-22` from the registry used by
the fire pass. The old `Sweep.selectedEscapes` enumerates resident Escape candidates.
Its `Coverage.Pass`, `denominator_floor`, `same_denominator_every_escape` and the
single-read sweep theorems still use the historical restore-all denominator. The
arithmetic theorems retain their original statements and premises.

| Correspondence | Checked scope | Premises and remaining boundary |
| --- | --- | --- |
| Named tip and retirement | `Retirement.drive_enumeration_budget`, `range_reservation_bound`, `confirming_hash_at_tip`, `transaction_on_named_chain`, `ten_deep_iff`, `t10_preserves_transaction`, `EscapeAccounting.retired_spender_survives` | The pass driver fixes the ordered authorization list and shares the independently reserved byte and call bounds across looks. Commit matches the named observation and exact returned confirmation and range. It checks that captured range's named-tip links and final active observation. The ancestry theorem takes a checked contiguous scan ending at the active named tip, authenticated parent links and block-local inclusion of the exact txid. Preservation takes the original prefix through `H₀ − 9` on every future chain being considered. Production snapshot acquisition, byte measurement of scan data, locking and future chain selection are external. |
| Transaction families and live value | `RetainedRelease.accepted_rung_shape`, `EscapeAccounting.co_confirmable_not_excluded`, `counted_precedes_exclusions`, `live_value_preserved`, `own_input_floor`, `compatible_input_floor` | Decoded accepted Escape rungs with the same symbolic outpoint and script encoders, exact transaction identity, a parent-closed branch spending each outpoint once, an accepted checked denominator, and duplicate-free inputs where a summed floor is claimed. The live view, independently grounded values and authorization provenance are supplied by the read and ingress owners. |
| Reservation, selection and journal | `EscapeAccounting.fresh_capacity_refuses`, `prepareFreshPair`, `rebirth_keeps_history`, `reserve_before_egress`, `retire_refuses_exposed`, `retire_keeps_authority`, `observed_removal_latches`, `RetainedRelease.selection_does_not_materialize`, `prune_retains_history` | A fresh Spend pair provisionally reserves both decoded members' applicable footprints before computing either commitment. Rows bind to their own ids. The Escape owns the accounting record and its accounting input references. Materialization consumes a reservation for its computed id only when that reservation covers the record and actual input-reference and variant counts. Exact repeats retain their earlier reservation. Pruning preserves the separate history. Exact serialized byte costs, lineage and other index reservations, allocation and audit of every production route remain external. |
| Percentage and same-node bound | `EscapeAccounting.controlled_coverage`, `own_input_floor`, `one_node_controlled` with the existing `Coverage.floor_single_sweep` and `Coverage.burn_bound_aggregate` | Per successful automatic authorization with exact ordered inputs and correct amounts. The two-pass theorem takes both fixed-cohort records present at the opposite attempts, growth of retired masks and the earlier journal, parent closure and txid identity on a shared valid branch, coverage at the policy floor, nonzero combined input sum and conservation. It derives each pass's input floor. The full scheduler's preservation of these premises is outside this theorem. |
| Current release, assembly and send | `RetainedRelease.releaseStep`, `publish_records_before_fanout`, `assemble_uses_projected_rank`, `send_records_exact_witnesses`, `send_refuses_changed_view`, `send_refuses_later_pass` | Automatic release uses the coherent shared backend snapshot. Ordinary release uses its own applicable role and prevout preflight and registry generation. Release reads an exact authenticated rung and the book of input amounts and outputs, computes cursor changes and records one commitment-bound local journal row per input. The rank and send premises are below. |
| Claw-back result | `RetainedRelease.clawback_projects_when_reserved`, `EscapeAccounting.clawback_result`, `clawback_restores` | A reserved fresh miss prunes before the evaluator and the projected `Kernel.clawback` registration through `ClawbackIngress.register` and `Silence.respond`. The symbolic result relies on the original role eligibility, admitted exact slots, journal fault and permit inputs. |

The retained results compare local inputs and authority. `OVR-9` says “A common tip alone does
not promise agreement between nodes on admissibility, release or the actual rung.” The earlier
`PreRelease.failingAt_pub` compares equal public node projections, observations and authorized
sets in the registry model. The common-base fallback takes the finalizer's held base quorum.
`Cursor.split_finalizes_lower_latch` takes a common lowest admissible rung, affordable intervals
and enough passes. `Progress.submitted_within` takes sendability and service. None supplies
equal local retirement or exposure histories or derives a releasable quorum from the tip.
The `SEC-21` split is a source-derived history. `Exhibits.EscapeAccounting.local_history_two_share_example`
checks its arithmetic and share count from the supplied protected amounts, not the federation run.

`Exhibits.EscapeAccounting.fresh_clawback_prunes_selected_pair_before_verification` starts
with both selected members resident and the armed node's Lockdown latch clear. The pair is
kept at effective window close and collected together strictly after it. At raw expiry equality
the unexposed charge remains. When the first collecting prune runs strictly after raw expiry,
it removes both members and refunds the unexposed charge in that transition. An exposed charge
stays. The pending log expires independently. The trace also checks retained charges for
an uncached evaluation after verification and for identity refusal after signing. Both
refusals leave the replay index without a new key. `SPN-43` lists “reservation of retained
history on a miss, pruning, verification” for Refresh. `RetainedRelease.refreshFreshHistory`
starts at a supplied fresh miss with an applicable footprint, decoded principal inputs and a
verification function on the pruned registry. The full Refresh handler and its earlier gates,
replay and registration are outside this projection.

`RetainedRelease.principalVerified` combines the decoded principal's input count and the
supplied all-input signature verdict. `RetainedRelease.settle` and `cacheRefusal` use that
result, with replay also requiring an eligible originating check. Closed exhibits for Spend,
Refresh and Clawback check release on failure, commit on verification, and the applicable
replay result. `Exhibits.EscapeAccounting.empty_principals_release_history_and_skip_replay`
supplies a fresh reservation with room in each role, an empty principal and a true all-input
verdict. It checks release in each role, absence of a replay entry for Spend and Clawback,
and replay ineligibility in the Refresh projection.
`Exhibits.EscapeAccounting.clawback_refusal_origin_controls_replay` supplies successful
principal verification and a footprint that fills the remaining history. Both supplied
`PSBT_INCONSISTENT` outcomes commit that footprint. The `psbt_consistency` policy refusal
creates the exact replay entry, and the `prevout_ground_truth` refusal leaves the replay key absent.
The gate 21 exhibit starts after fresh reservation and supplies the backend refusal and a timely
holder receipt. The staged pair survives in the nonce intent. The holder can update an existing
entry or use another reservation, and still performs the arm, freeze and deadline work with no
selection slot. The exhibits use symbolic response fields and supplied verdicts, not actual
signatures, byte retention or exclusive allocation across concurrent handlers. Those and
equal ordered work and stored state under `DUR-1`'s “states related by
`BtcPolicy.Silence.Coupled`” remain conformance duties.

`Exhibits.EscapeAccounting.full_history_keeps_earlier_refusal_and_exact_clawback_replay`
uses one valid signed singleton, its retained exact key and fresh keys with a changed expiry
or changed PSBT bytes. With its supplied byte cost exhausting the ceiling, the exact retry
replays and the new keys refuse at reservation. This checks the single-node reservation
gate observed in `SEC-21`. It does not prove that a coordinator can exhaust a federation within
any time bound, that arbitrary padding preserves actual signature validity, that an emergency
quorum will be available, or that a recovery transaction will mature, broadcast or confirm.

`Exhibits.EscapeAccounting.base_pass_keeps_admitted_prefix_under_higher_pressure` starts with a
fresh, due and release-authorized Escape, an admissible base and a one-rung quota. Pressure
selects latch 1 with rung 0 available to release. The fire pass journals and queues the base,
keeps latch 0 and advances the release floor to 1. The subsequent ladder pass queues the bump,
moves the latch to 1 and advances the floor to 2.

`RetainedRelease.projectedRank` supplies the same `eligiblePossession` rows to the latch-down
walk and to witness selection. Given `finalAtWith` returns `some m`,
`RungAssembly.finalAtWith_sound` gives per-input quorum in the supplied records at `m`, the
latch bound and no quorum in those records at any higher rung within it. Given a successful
`assembleWithRank`, `RetainedRelease.assemble_uses_projected_rank` identifies the resident,
checked ladder, rank, exact variant, assembly pass and selected eligible witnesses. The model
takes the node's canonical first-retained signature bytes and current registry lifetime for
each commitment, the authenticated bindings, exact witness weights, coherent view and backend
verdict as inputs. The current walk uses a held canonical row bound to that lifetime and exact
commitment, rung, transaction variant, user-signature hash, input, sighash and signer. A local row
also needs exact journal membership. A quorum of remote rows can meet the witness check.
Assembly still checks coverage, exact-vsize fees, ancestry, package acceptance and the quiet
backend verdict. Send checks the stored assembly against the current driver pass and view stamp,
the current resident, authorization, due window, and exact local journal rows. The driver
advances pass identity at each fire or ladder pass, including one with an exhausted cursor.
Given a permit from the entering pass, `RetainedRelease.send_refuses_later_pass` rejects it
after that advance. `Exhibits.EscapeAccounting.journal_eligible_quorum_drives_rank` checks that
an eligible higher rung's later package refusal ends that pass even when the base would pass
without the higher quorum.

`Exhibits.EscapeAccounting` executes the confirmed and resident-authorized unconfirmed
900,000-sat reads and 855,000-sat threshold through current release, rung selection and assembly,
the unconsumed-input, raw-id and rung-child
cases, the 9/10/11 confirmation boundary, wrong-fork and straddled scans, exposure before
retirement, a removed anchor, a failed end hash with a successful whole-view bracket,
re-registration and re-queueing under a fresh permit, stale permits, independent history ceilings,
and a fresh claw-back after a forward jump that prunes a stale selected pair before registration.
It also checks late material and the mixed claw-back exception. The accounting decision,
cohort, claw-back eligibility and retirement threshold have independent current exhibits and
mutation controls. The traces measure coverage and symbolic authorization.

`DUR-36`'s added history-work requirement takes "equal public request and admission inputs,
applicable role and registry results, backend inputs, external faults, and Lockdown gate results"
across differing arm, exposure and retirement states. It further says "The entering Lockdown
latches MUST be equal at the compared gate, or the applicable gate verdicts along the compared
path MUST be equal." The existing after-window registry rules govern where the applicable results
differ. The local claw-back result
theorem compares two attempts on the same exact row, given equal role eligibility, reserved
rows, journal fault and permit rows. Its equality concerns success alone.
`RetainedRelease.clawback_response_eq` gives equal symbolic handler responses with the same decoded
request, cost, environment, commitment hash function and evaluator, with equal entering Lockdown latches, local signer ids,
charged history footprints, journal fault bits and exact replay lookup results. On a miss it
takes equal evaluation results for the computed commitment and equal projected `Silence.respond`
results for each candidate on the pruned registries.
`Exhibits.EscapeAccounting.frozen_and_ordinary_cleanup_agree_before_T` starts with equal
candidate ids and Hot charges, clear Lockdown latches and an older unexposed Hot candidate
outside the window exemption with raw expiry strictly past. Periodic prune and a fresh
claw-back miss's cleanup leave equal registry occupancy and Hot charges under either PIN.
A later Hot request is admitted in both runs. `Exhibits.EscapeAccounting.frozen_and_ordinary_receipts_agree_before_T`
supplies the same authenticated receipt with both latches clear, effective time past expiry and
no applicable exemption. Both lookups evict the named candidate, preserve its sibling and pending
record, retain the charge at raw expiry equality and refund it strictly past raw expiry.
Production visit order, fixed-size work, allocation and observable equality remain unproved.
`RetainedRelease.released_world_has_journal` connects a successful base or ladder proposal from
the composed Hot ledger's own step to the exposure journal, with the premise that the journal
already covers those earlier world rows signed by this node. Peer receipt preserves the local
journal while extending world authority. The current transition models the full candidate proposal
and checks its projected fanout. The correspondence from complete ingress and receipt traces to
exact authenticated evidence, current generations and complete retained records remains external.
The scheduler must route new authorizations and finalized sends through these transitions.
Historical `PreRelease`, `LadderRelease` and `RungAssembly` executions use their original demand.
The full retained-store extension of `Silence.NodeInv`, `obsPair`, `silence` and
`silence_initial` remains open, along with production visit order, write addresses, sizes,
allocation, timing and the backend's implementation of coherence.

## 35. Freeze and Lockdown on the expiry-aware lifecycle run

Base `01431ce`. This section records the first formal work measured against a written system law. The law, in the
wording accepted under the panel rule (two of three; its first proof target accepted with a correction, three of
three):

> Once an honest node arms — its own holder decision, taken when its holder set for a Carrier reaches `t` before `E`
> and `D`, carries the pair duress bit — that node releases no new hot partial and authorizes no hot broadcast; its
> Lockdown is decided by one comparison, `armed ∧ max(ratchet, effective) ≥ T`, reading no chain view, sweep outcome
> or further authorization, with no bound on when the attempt runs; once entered, Lockdown blocks new signing but not
> an in-flight Escape combine, is never reset while the process lives, and a node that dies or reboots never rejoins.

It rests on `OVR-5`, `DUR-7`, `DUR-8`, `DUR-9`, `DUR-15` and `SEC-11`, with `SEC-48` and `F13` (no finite bound on
the delay) and `F3`, `F4` (clock faults) as its stated limits.

**What there was.** The freeze was proved at every honest node of every composed sweep run
(`Sweep.armed_freezes_hot`, the invariant `Kernel.Inv`, through `Kernel.Reachable`). The latch was written into a
node by the deadline driver only on the one-node progress run (`Progress.pRun`, section 8); on the federation, sweep,
lifecycle and receipt-aware runs only the poison rule wrote it, and `Recovery`'s run keeps its latches in a list
beside the node (section 10). `SEC-11` cited `Progress.driver_decides`, whose proof unfolds the driver.

**The layer.** `BtcPolicy.Lockdown`, beside section 30's run: its steps are that run's steps with their labels, and
each node's deadline-driver attempt at its own sample (`Lockdown.Step`), which writes `Progress.driverStep` into the
node's own latch and nothing else (`Lockdown.drive_frame`). `Federation.Step`, `ReceiptLifecycle` and every earlier
statement are unchanged. A step of the run is admitted as section 30 admits it, on the history of the run's own steps;
a fire or ladder pass at a poisoned honest node under `Kernel.PoisonGate.asserted` is admitted beside that, since
`DUR-9` says the latch is forced "through a path that takes no lock"; a driver attempt is admitted at any honest node,
at any time, with any sample, and nothing forces one. Every honest node starts with its latch clear
(`Lockdown.Fresh`); every run of section 30 that starts so is a run of this layer (`Lockdown.lift`), so its armed runs
are runs here.

**Why the latch is in the node.** The kernel's request transitions read the latch from the node (`Kernel.accept`,
`Kernel.refuse`, `Kernel.clawback`), and so do the model's answers to a request (`Silence.respond`,
`ClawbackIngress.register`): `DUR-7` says "every subsequent spend, refresh and claw-back answers `FRAUD_SUSPECTED` /
`lockdown` / `funds quarantined by policy`". A latch beside
the node can refuse a request only at admission, as `Recovery.baseOk` does, where the request is not taken and gets no
answer. Writing it into the node lets the kernel's refusals and `Progress.step_latW_request` apply unchanged; the
existing model forced this. The `omitted` twin below, which writes no latch into the
node, shows the acceptance that follows.

| Part of the law | Theorem | Run and node | Premises | Exhibit | Control |
| --- | --- | --- | --- | --- | --- |
| Lockdown is entered only by the driver's comparison or by poison (`DUR-7`, `DUR-9`) | `Lockdown.latch_entry` (one step), `Lockdown.latch_origin` (a run: a latched node was entered at a step of its history that is one of the two) | Every state and step; every honest node of every run | Supplied: the driver rule as it stands; for the run, a start in `Lockdown.Fresh` (every honest node unlatched). Derived: the latch at each state | `Exhibits.Lockdown.driver_waits` | `always` |
| The decision is one comparison, reading no chain view, sweep outcome or further authorization (`DUR-7`, `SEC-11`) | `Lockdown.drive_decides`, `Lockdown.drive_reads`, `Lockdown.drive_frame`, each by definition: the proofs unfold the driver | Every state | Supplied: the driver rule as it stands; the driver's sample at `Kernel.ReadTime.ratchet` for `drive_decides`; for `drive_reads`, two attempts under one rule value whose wall and high-water samples and whose node's arm bit, ratchet, `T` and latch agree | `Exhibits.Lockdown.driver_latches_any_view`, `Exhibits.Lockdown.driver_reads_ratchet` | `chainGated`, `sweepGated`, `omitted`, `always` |
| The poisoned path takes no lock (`DUR-9`) | `Lockdown.poison_entry`: admitted at every sample, whatever the chain view, observation or check, latches and emits nothing; it reads the poisoned bit, the poison gate and the node's honesty. No lock is modelled | Every state, an honest poisoned node | Supplied: `Kernel.PoisonGate.asserted`; the poisoned pass's admission as it stands (`Lockdown.currentPoisonAdmission`) | `Exhibits.Lockdown.poisoned_pass_admitted`: admitted at a node with no observation and a chain view showing a transaction, which the run's own admission refuses; `Exhibits.ReleaseKernel.def4_refused_with_current` (the kernel's) | `ordinary`; the kernel's poison-gate flip |
| Lockdown blocks new signing (`DUR-7`) | `Lockdown.latched_refuses`: an acceptance, staged refusal or claw-back at a latched node leaves its world, the partial inventory and the submissions as they were. The reply itself and a Refresh, which has no kernel event, are outside | Every state | None | `Exhibits.Lockdown.latched_refuses_spend` | `omitted` |
| … but not an in-flight Escape combine (`DUR-7`) | `Lockdown.admits_ignores_latch` (the admission of every step at a state, over the same history), `Lockdown.step_ignores_latch` (the next state of every step of section 30's run that is a request at no node: the partial inventory, ledgers, kept records, envelopes, permits, assembled and sent rungs, submissions and observations equal, each world equal up to its latch bit; a driver attempt is not such a step and reads the latch it keeps) | Every state | None | `Exhibits.Lockdown.in_flight_after_latch` | `halt`; the kernel's send-reads-the-latch plant, red at `Kernel.lockdown_preserves_in_flight` |
| Never reset while the process lives (`DUR-7`) | `Lockdown.latch_kept`, `Lockdown.latch_stays` | Every state and step; every node of every run | Supplied: the driver rule as it stands | `Exhibits.Lockdown.latch_survives_attempt` | `mirror` |
| An armed node releases no new hot partial and authorizes no hot broadcast (`DUR-8`, `DUR-11`) | `Lockdown.armed_stays`, `Lockdown.armed_freezes_hot` (`Kernel.Inv`), `Lockdown.no_hot_partial` (no kernel event queues a hot partial), `Lockdown.no_hot_release_layer` (no hot row enters the partial inventory), `Lockdown.no_hot_broadcast`, `Lockdown.no_hot_kernel_submission`, `Lockdown.no_hot_rung_submission` (every submission the step puts in front of the history, a repeat included, is of a candidate recorded not hot) | Every honest node of every run, armed at the state | Supplied: the driver rule as it stands; `Kernel.Reauth.beforeSend` for the kernel send; for a rung send, `RungAssembly.sendOk`, which the step's admission requires. Derived: the arm bit and the freeze bits | `Exhibits.Lockdown.freeze_survives_latch` | `thaw`; the kernel's freeze controls |
| No bound on when the attempt runs; occurrence only under premises (`DUR-15`, `SEC-48`, `F13`) | `Lockdown.latch_of_service`: an attempt in the history with the comparison (`Progress.driverDue`) true at it leaves the node latched for the rest of the run; `Lockdown.latch_of_read` with `Lockdown.read_stays`: once the ratchet has read `T` on an armed node (`Progress.ReadPast`), every later attempt latches whatever the wall reads; `Lockdown.latch_origin`: with no such attempt and no poisoned pass, no latch | Every honest node of every run | Supplied: the driver rule as it stands; a start in `Lockdown.Fresh`; service (the attempt in the history) and enabling (the comparison at it, or the node armed with the ratchet having read `T`, with `Kernel.ReadTime.ratchet` and `Kernel.ClampOn.priorArm`); none is claimed | On the one-node run, `Progress.f13_starved` and `Exhibits.Progress.f13_starved_run`: a stream of refused requests that never grants the driver keeps a node that starts armed and unlatched unlatched at every slot | — |

The controls are `tools/check_retained_controls.py`'s `lockdown-…` entries, run after `frozen-prune`: each flips
`Lockdown.currentDriver` to one deliberately broken twin of `Lockdown.DriverRule`, or `Lockdown.currentPoisonAdmission`
to its twin `ordinary`, and requires exactly the exhibits listed there to be decided false. The twins are not
historical values and not current behaviour. Every general theorem that depends on either parameter takes its current
value as a premise, so a flip reaches the exhibits alone.

**Not carried.**
- Occurrence without its premises, and any latency: `DUR-15` says "this set claims none". A slot here is a step, not a
  second.
- "A node that dies or reboots never rejoins": this layer has no death or restart step; a node that takes no further
  step is here the same as one whose driver is starved, and nothing restarts a node. `Recovery` has a death step
  (`Recovery.Step.die`) on its own run, which this layer does not compose.
- Arming: the freeze results take the arm bit as it stands at the state; where it came from (the holder decision of
  `DUR-5` at that node) is not traced here, and no node's arming is derived from another's.
- Clock faults (`F3`, `F4`): every sample is arbitrary per step and per node, so a fault bears only on whether the
  enabling premise holds.
- The reply a latched node sends: `Lockdown.latched_refuses` is about state; the answer is `Silence.respond`'s and
  `ClawbackIngress.register`'s and is not restated here. A Refresh has no kernel event and is not on this run.
- SILENCE (`OVR-5`, `DUR-1`), the Hot ledger's own results, and every result of section 30: none is restated over this
  layer.
- `Recovery`'s side latch is unchanged; its run does not read this layer's.

## 36. Threshold safety on the lifecycle run

Base `e8122b2`. The second formal work measured against a written system law. The law, in the wording accepted under
the panel rule (three of three; its first proof target accepted under the panel rule, two of three):

> While fewer than `t` nodes have ever had their key copied or been compromised, no transaction with a destination
> output outside the vault and escape descriptors has valid signatures from `t` distinct nodes on every input among the
> partials honest nodes have let leave them and those made with copied keys, and no honest node submits it, unless
> some honest node opened that transaction, under some commitment, by a normal-PIN holder decision on a request it
> accepted or replayed as accepted.

It rests on `OVR-1`, `SEC-2` row A5, `DUR-8`, `SEC-9`, `SPN-32`, `SPN-37`, `SPN-38`, `SPN-39`, `DUR-5`, `DUR-9` and
`DUR-11`, with `SEC-2` row A6 (`t` node keys with the user key are theft by construction) and the earlier honest
releases of `DUR-8` and `DUR-29` as its stated limits.

Its top theorem, `Threshold.law`, feeds law 3 of *The system laws*, threshold safety, over the lifecycle run
(`Lifecycle.Execution`, section 23's layer) with its federation trace checked; that law's status row says what it
carries.

**What there was.** The quorum half held over a composed federation execution with the message binding, the absence of
honest normal decisions and the bound on the extracted set all supplied (`Federation.no_exposed_quorum`,
`Federation.no_exposed_authorization`, section 2). Over checked ingress the binding was derived for a hot-class target
only (`RungIngress.hot_binding`). On the lifecycle run every submission's origin was stated (`Lifecycle.submitted_origin`,
`Lifecycle.base_origin`), and no theorem tied a submission to a normal opening.

**The theorems.** `BtcPolicy.Threshold`, new declarations beside the existing ones; no definition or theorem statement
changes. The target is `Ingress.tx ctx m`, the transaction of a member `m` whose frame is well formed, and its input-0
message. The law's scope, a destination output outside the vault and escape descriptors, is `Threshold.InScope`:
hot-class or unclassed. That correspondence is `Classification.classify`'s definition (refresh-class is vault change
alone, escape-class is escape outputs alone), and no theorem restates it. The run is `Lifecycle.Execution` (section 23's
layer) and the federation execution it derives (`Threshold.fed_exec`); the partials the law counts are its partial
inventory `Fed.parts`: every partial an honest node queued for transport and every one made under an extracted key
(`Federation.part_origin`).

| Part of the law | Theorem | Run | Premises | Exhibit | Control |
| --- | --- | --- | --- | --- | --- |
| The message binding for a target in scope, widened from the hot class to the unclassed one | `Threshold.binding` | Every `Federation.Execution` checked by `RungIngress.CheckedTrace`, the lifecycle run's included | Supplied: checked ingress with one context, an injective `ctx.txId`, the frame's well-formedness, the scope | `Exhibits.Threshold.law_on_run`, through the law; `Exhibits.Ingress.checked_binding` | `Exhibits.Ingress.collision_breaks_binding` (the identity, on a federation run); `Exhibits.Threshold.unchecked_clawback` with `Exhibits.Threshold.clawback_not_checked` (checked ingress) |
| An unclassed target is never opened, so its exception premise is derived | `Threshold.unclassed_unopened` | The same | The same, the class none | `Exhibits.Threshold.unclassed_on_run` | `Exhibits.Threshold.exception_real`: a classed target opened on the same run |
| The signature-count half over a checked federation execution: no `n.t` distinct signers on every input among any list drawn from the partial inventory, at any key list | `Threshold.no_quorum` | The same | Supplied: `Kernel.RefusedOpening.acceptedOnly`; the binding's premises; a node `n` whose `n.t` is taken as the vault's threshold, and fewer than `n.t` distinct extracted keys; no honest node's normal opening of the target's message under any commitment (`Threshold.NoOpen`), for every target in scope. Derived: the binding; `Kernel.NoHonestNormalDecision` for every signer outside the extracted set (`Threshold.noNormal_of_noOpen`) | `Exhibits.Threshold.law_on_run`, through the law | `Exhibits.Threshold.bound_dropped`; `Exhibits.Threshold.exception_real`; `Exhibits.Threshold.escape_outside_scope` (`threshold-scope`, twin `withEscape`) |
| The submission half: every submission of a target in scope, by either path, is an honest node's, the target hot-class, with a normal opening of its message, under some commitment, in that node's projected history | `Threshold.submitted_opened` | Every `Lifecycle.Execution` whose federation trace is checked | Supplied: `Kernel.RefusedOpening.acceptedOnly`, `Kernel.Reauth.beforeSend`; checked ingress of the run's federation trace with one context, an injective `ctx.txId`, the frame's well-formedness, the scope. Derived: the sender honest, the class, the opening | `Exhibits.Threshold.submission_opened_on_run`: node 1's submission on `Exhibits.Threshold.normalRun` | `Exhibits.Threshold.escape_submitted_unopened` (the scope dropped: an escape-class transaction submitted with no opening); `Exhibits.Threshold.unchecked_clawback` with `Exhibits.Threshold.clawback_not_checked` (checked ingress dropped: the spend's transaction submitted with no opening) |
| The law: no `n.t` distinct signers on every input among any list drawn from the partial inventory, and no honest node submits the target, for a target in scope, the opening premise taken for a hot target only | `Threshold.law` | Every `Lifecycle.Execution` whose federation trace is checked | Supplied: `Kernel.RefusedOpening.acceptedOnly`, `Kernel.Reauth.beforeSend`; checked ingress of the run's federation trace with one context, an injective `ctx.txId`, the frame's well-formedness, the scope; a node `n` whose `n.t` is taken as the vault's threshold, and fewer than `n.t` distinct extracted keys at the end of the run; for a hot target, `Threshold.NoOpen` (the law's exception). Derived: the binding, `Kernel.NoHonestNormalDecision`, for an unclassed target `Threshold.NoOpen`, and the submission half | `Exhibits.Threshold.premises_hold`, `Exhibits.Threshold.law_on_run`, `Exhibits.Threshold.unclassed_on_run` | `Exhibits.Threshold.exception_real`; the controls of the two halves above |
| The count at the law's reading, the partial inventory (`Threshold.currentCounted`) | `Threshold.counted_no_quorum` | The same | `Threshold.law`'s, and the reading equal to `Threshold.Counted.released` | `Exhibits.Threshold.copied_short_of_quorum` | `threshold-counted` (twin `possession`, one node's possession) |

How the submission half is proved, since it is new: a kernel send is of a resident due at the send
(`Lifecycle.base_origin`), and a rung send of rung `k` of an Escape-role resident due at the send
(`Lifecycle.submitted_origin`); a rung above the base is escape-class (`RungIngress.resident_classed`), outside the
scope; rung 0 is the resident's own transaction. A due resident in scope is classed hot (`Threshold.class_eq`: one
identity is one class), so not frozen (`Kernel.due`), so its node is unarmed (`Kernel.Inv`), and its normal opening is in
the node's history (`Kernel.openProvenance_execution`). A hot resident may be Escape-role under
`Kernel.Registration.rebirth`, so the theorem does not exclude a rung send.

**Exhibits and controls.** `BtcPolicy.Exhibits.Threshold`, on lifecycle runs from `Lifecycle.Fresh` with honest nodes 1,
2 and 3 at threshold 2 and the checked request `Exhibits.Ingress.req0`. On `Exhibits.Threshold.copiedRun`
(`Exhibits.Threshold.premises_hold`) nodes 1 and 2 take the spend under the duress PIN and arm; signer 3's key is
copied and its partial on the spend reaches node 1; every premise holds, decided, and `Exhibits.Threshold.law_on_run`
applies the law. There node 1 holds two signatures on the spend, its own and the copied key's, with no opening
(`Exhibits.Threshold.copied_short_of_quorum`): possession is not what the law counts. On
`Exhibits.Threshold.normalRun` (`Exhibits.Threshold.exception_real`) nodes 1 and 2 open the spend under the normal PIN,
release it, and node 1 submits it, with a quorum among the parts: the exception is real; the submission half applies
there (`Exhibits.Threshold.submission_opened_on_run`), and on the same run an unclassed member is never opened, reaches
no quorum among the parts and is not submitted (`Exhibits.Threshold.unclassed_on_run`). Four more runs each drop one
premise and reach a quorum among the parts or a submission with no opening: a second copied key
(`Exhibits.Threshold.bound_dropped`); the Escape, escape-class, released by both armed nodes
(`Exhibits.Threshold.escape_outside_scope`) and then assembled and sent by node 1
(`Exhibits.Threshold.escape_submitted_unopened`); and an unchecked claw-back over the spend's transaction, born open,
which breaks the binding and is assembled and sent (`Exhibits.Threshold.unchecked_clawback`,
`Exhibits.Threshold.clawback_not_checked`).

The controls `threshold-counted` and `threshold-scope` are `tools/check_retained_controls.py`'s, run after its Lockdown
entries: each flips `Threshold.currentCounted` or `Threshold.currentScope` to its one deliberately broken twin, which is
not a historical value and not current behaviour, and requires exactly `Exhibits.Threshold.copied_short_of_quorum` or
`Exhibits.Threshold.escape_outside_scope` to be decided false. The general theorems read neither parameter. The two
rule values the theorems take keep the controls of the layers that own them, which fail under the workflow's flips of
`Kernel.current`: `Exhibits.Refusal.refused_decision_opens_nothing` and `Exhibits.Ingress.staged_duress_opens_nothing`
for the accepted-only opening rule, `Exhibits.ReleaseKernel.no_hot_broadcast_while_armed_with_current` and
`Exhibits.ReleaseKernel.race_refused_with_current` for the send-time re-authorization. No counterexample without the
send-time re-authorization is stated: a kernel send under `Kernel.Reauth.beforeAssembly` stands on a package test that
`Kernel.packageAccepted` set while the candidate was due, and no theorem here states what follows from that.

**The exhibits' rule values.** The runs take `Exhibits.Threshold.rT`, the kernel's rule values as they stand written
out, and a configuration whose coverage, ancestry and cursor choices are written out, not read from `Kernel.current`
or the other `current` values. The workflow's controls flip those values and each requires an exact list of failures;
an exhibit here that a flip reached would change that list. So a flip of `Kernel.current` does not reach these exhibits,
and a later change to `Kernel.current` does not change their rule value. The configuration reads `Classification.current`
only through `RungIngress.CheckedTrace`'s claw-back side, which is the empty list on the checked runs here.

**Not carried.**
- The receipt-time expiry layer off its quiet subdomain: `ReceiptLifecycle.to_lifecycle` gives a `Lifecycle.Execution`
  on `ReceiptLifecycle.Quiet`, and the expiry-aware run outside that domain (an evicting delivery, a birth under a
  resident id) is not covered.
- Refresh ingress, which is not modelled: refresh-class transactions are outside the law's scope, and a run with refresh
  ingress is not this run.
- What is supplied and not derived: checked ingress with one context, the collision-free transaction identity, `n.t` as
  the vault's threshold (each honest node assembles at its own), the frame's well-formedness. "Compromised" is modelled
  as a copied key (`Federation.Step.extract`). The law is carried for `Ingress.tx ctx m` alone. Signatures are records
  and the message is `(tx.id, k)` (`Kernel.sighash`); the binding of signature bytes and of the BIP143 message stays a
  named assumption (`ADR-0025` point 3).
- `Kernel.NormalOpening` also needs an unarmed node and a clear pair duress bit, so `Threshold.NoOpen` is weaker than
  "no honest node took any normal-PIN decision on it", and it is not derived from the absence of a non-duress accepted
  Carrier.
- Signatures that never left an honest node are not counted, by the law's wording;
  `Exhibits.Threshold.copied_short_of_quorum` shows such a quorum in one node's possession.
- An opening is tied to a resident by commitment id (`Kernel.NormalOpening`); without `Kernel.Registration.preserve` or a
  collision-free commitment id, the opening `Threshold.submitted_opened` exhibits may come from a decision on a different
  request that shares the id.
- The corollary that every hot submission is a kernel send under `Kernel.Registration.preserve` is not stated.
- The exhibits' rule value is written out, not `Kernel.current`; nothing checks that the two stay equal.

## 37. SILENCE over the rung-release steps on one domain

`BtcPolicy.RungSilence` and `BtcPolicy.Exhibits.RungSilence`, the rung tranche of task `bps-8bbx.2`, scheduled on
2026-12-06 as one named tranche, base `27358f1`. Its target is the first of the extensions of
`LifecycleSilence.xvfed_silence_adaptive_fresh` over the lifecycle run's other steps, one bounded extension at a time,
accepted under the panel rule, two of three. A layer beside the existing definitions: no definition changes, no
theorem statement changes, no kernel event is added, and no protocol, ADR decision or guard value changes.
Requirements read: `DUR-1`, `DUR-7`, `DUR-10`, `DUR-20`, `DUR-21`, `DUR-27`, `SPN-38` and `SEC-10`.

Its top theorem, `RungSilence.rfed_silence_adaptive_fresh`, feeds law 1 of *The system laws*, Silence, over the
federation and rung-release steps of section 30's run (`ReceiptLifecycle.Execution`), with that run's observe steps as
readings; that law's status row says what it carries.

**The operation.** On section 30's layer a federation step is admitted by `ReceiptLifecycle.admits`, whose release
conjunct `LadderRelease.releaseOk` is the pre-release check the run computes, and it reads something at two step
constructors only, the rung-release steps:
- a ladder pass (`Kernel.Event.ladderPass`), which releases the rungs its listing names, and the base when the listing
  names rung 0: its listing must be the computed release `RungRelease.listed` (for each Escape-role record,
  `Ladder.release` at the node's own read `RungRelease.readAt`: its authorized set, its registry, its latest observation
  and the median that observation reports, and the rungs each Escape retains), with the node's Escape-role ids distinct
  when the listing is not empty (`RungRelease.ladderOk`);
- a fire pass (`Kernel.Event.firePass`), which releases rung 0 of each due record: its withheld ids must be
  `LadderRelease.withheldAt` (the base's verdict `PreRelease.verdict`, the one `PreRelease.failingAt` lists, and the
  ladder's verdict with the base admissible, `LadderRelease.baseOk`) and its starved ids `LadderRelease.starvedAt`
  (`SPN-38`'s account).

Section 31's walk takes both with every field of their instant supplied by the schedule, and reads nothing the run
computes there. This section's walk reads it. The assembly (the kernel's package step and the rung assembly), the
sends, and the chain-move and chain-observation steps are not covered.

**The state.** `RungSilence.RFed`: section 31's labelled ledgered state with each node's latest backend observation and
the federation history, newest first, each step as the kernel took it, which the authorized set reads. A step
(`RungSilence.rapply`) is section 31's receipt step `ReceiptLifecycle.xvapply`, the acting node's observation consumed
at an assembly as `Sweep.apply` consumes it, and the step entered in the history. A reading
(`RungSilence.RIn.observe`) sets one node's observation as `Sweep.apply`'s observe step does. From a layer state with
its history (`RungSilence.ofLayer`), the walk's step is the layer's step and its reading the layer's observe step
(`RungSilence.rapply_layer`, `RungSilence.robserve_layer`, both by definition), the check it reads is the layer's
(`RungSilence.releaseOk_layer`: it reads neither the backend's truth nor its past instants, and the history only through
its federation steps), and at a fire or ladder pass the layer's admission is `Federation.admits` with the bit the
observation shows (`RungSilence.admits_rung`: the other guards pass at a pass).

**The observer.** `RungSilence.RObs`, compared whole at each input. At a step: section 31's `LifecycleSilence.XVObs`,
unchanged, and at a fire or ladder pass the check its acting node computes (`RungSilence.RungObs`): at a fire pass the
withheld and starved ids, at a ladder pass the computed release (each record's id, its release state after the pass
and the rungs released) and whether the Escape-role ids are distinct, and at both the run's admission conjuncts beyond
`Federation.admits` at the step's own instant, the release conjunct and the chain-view read (`Settlement.viewOk`). At a
reading: the reading itself, the same input in both runs. What leaves the node at a pass, the partials it queues to
every peer, is already in `XVObs` (`FedSilence.FObs`'s frames, the node's effects and the partial inventory); the check
is shown so that equal observations conclude one decision, and one admission conjunct, in both runs.

**The event alphabet.** Section 31's labelled steps (`VariantSilence.LStep`), and readings: a node reads an instant of
the backend, which the environment supplies and both runs take. A reading is never a stop.

**The entry invariant.** `RungSilence.RCoupled`: section 31's `VariantSilence.VCoupled`, the same observation and the
same history part of the authorized set (`RungSilence.histIds`) at every honest node, with `FedSilence.FInv` in both
runs. At a `Federation.Fresh` start with the sweep flags clear, nothing sent, nothing kept and no history, with any
readings taken in both runs, all hold (`RungSilence.rfed_silence_fresh`, through `RungSilence.initU`). These are an
entry invariant, as section 31's coupling is; at each step they are derived.

**The horizon.** `RungSilence.rwalk`'s stop at a step is `LifecycleSilence.xvwalk`'s word for word, so
`FedSilence.walk`'s: the first step that is not admitted (`Federation.admits` in the first run), or whose acting node,
in either run, is outside its horizon (`Silence.preHorizon`) at that step's own sample or receives a request shape
`Silence.wfEvent` refuses. The check is observed, not added to the stop, so the walk stops where section 31's walk
stops on every schedule (`RungSilence.rwalk_xvwalk`). The stop is sticky, as there.

**Newly discharged assumptions.** From the coupled states before a pass, the proofs derive:

| The pass reads | How it is the same in both runs |
| --- | --- |
| The node's authorized set | Its registry part is the ladder txids of its records, which `Silence.pubCand` keeps; its history part is the coupling's (`RungSilence.authorized_same`) |
| The read (`RungRelease.readAt`) | The authorized set, the observation and its median from the coupling, the rungs each Escape retains through the registry projection (`RungSilence.rungsOf_same`, `RungSilence.readAt_same`) |
| Each record's attempt and ladder release | `Ladder.attempt` reads the registry only through its threshold and its selected Escapes' ids and transactions, and a record only through its id and transaction (`RungSilence.attempt_same`, `RungSilence.release_same`) |
| The base's verdict | `PreRelease.verdict_congr`, the lemma behind `PreRelease.failingAt_pub` (`RungSilence.refuses_same`) |
| The withheld and starved ids, the computed release, the Escape-role ids | `RungSilence.withheld_same`, `RungSilence.starved_same`, `RungSilence.listed_same`, `RungSilence.escapeIds_same`: each reads a record only through its id, role, transaction, rungs, release state and released bit (`RungSilence.key`), which the projection keeps |
| The admission conjuncts | `RungSilence.releaseOk_same`, `RungSilence.viewOk_same` |
| The observation and history after the step | An assembly's consumption reads only the step; the history gains the acting node's ladder txids, kept by the projection |

`RungSilence.rungObs_pub` and `RungSilence.rpstep_pub` put these together with `LifecycleSilence.xvpstep_pub`: the
coupling, the invariant and the observation after a step come from those before it, and no equality of executions,
Held sets, authorization sets or release decisions is assumed.

**Results.** `RungSilence.rfed_silence` (one fixed schedule, any coupled pair carrying `FedSilence.FInv`),
`RungSilence.rfed_silence_fresh`, and `RungSilence.rfed_silence_adaptive` and `RungSilence.rfed_silence_adaptive_fresh`
(a `RungSilence.RObserver` picks each input from its own run's `RObs` history alone). `RungSilence.rfed_coupled`: every
state pair the walk reaches is `RungSilence.RCoupled`, with the same records and Held projection at every honest node.
Each takes the premises of its section 31 counterpart, with the entry coupling widened as above and the backend
readings in the schedule.

**Assumption ledger.**

| Premise | Theorems | Class | Handling |
| --- | --- | --- | --- |
| `mk = .committed` and the five rule values (`DUR-20` traversal `always`, dynamics `dynamic`, `Registration.preserve`, close time and deadline driver on the ratchet) | `rfed_silence` and its siblings, `rfed_coupled` (rule values only) | Protocol | As in section 31; discharged at the values as they stand, written out, in `Exhibits.RungSilence.rung_silent` |
| `RungSilence.RCoupled` at the start | `rfed_silence`, `rfed_silence_adaptive`, `rfed_coupled` | Protocol | An entry invariant; discharged at a fresh start by the `_fresh` forms; given otherwise |
| `FedSilence.FInv` in both runs at the start | Same | Protocol | Discharged at a fresh start (`VariantSilence.initU_inv`); given otherwise |
| `Federation.Fresh` with the sweep flags clear, no history | The `_fresh` forms | Environment | The run's start |
| One schedule for both runs: labelled steps, their samples and labels, and each node's backend readings | All | Environment | Fixed in advance, or picked by a `RungSilence.RObserver` from its own run's `RObs` history, a function of that history alone by its type |
| The ladder's configuration, the receivers' keys, the Hot guards and the receipt's cap and window | All | Environment | Parameters, any value, the same in both runs |
| Serialized bytes, timing and the store lock | None | Outside | Not modelled (`F22`) |

**Relation to the old abstractions.** Every earlier statement and its domain is unchanged, and none is restated.
- `RungSilence.rwalk_xvwalk`: on every schedule, with the readings dropped from the schedule and from the walk, the walk's
  `XVObs` part is `LifecycleSilence.xvwalk`: the same stop and the same observations. So no field section 31 compares is
  dropped, and through `LifecycleSilence.xvwalk_xwalk` and `LifecycleSilence.xvwalk_walk` neither is one of sections 28
  and 29.
- `RungSilence.rwalk_norung`: on a schedule with no reading and no fire or ladder pass, the walk is section 31's walk
  with no rung observation.

**Exhibits.** Nodes 1, 2 and 3 of `Exhibits.EndToEnd.fed0` with empty Hot ledgers and keys 1, 2 and 3, under the kernel's
rule values, the ledger's guard values, the marker and a ladder configuration written out field by field, so that the
workflow's flips of the `current` values do not reach them. Each node reads the vault at a median of 100, then takes the
request with the hot spend `Exhibits.Ingress.sp0` and the Escape `Exhibits.RungRelease.esR`, which retains two rungs
above its base, with PIN 1, the duress PIN in the first family and an ordinary PIN in the second. Nodes 1 and 2 relay
and decide at effective time 95, which arms both at `T = 95` in the first family and neither in the second; the
decision's computed deadline is its own sample there, so `T` is 95 whether or not the decision clamps it, as in section
36's exhibits. Node 3 never decides and holds a duress Carrier in the first family only. A claw-back is registered at
node 3. Each pass carries the check computed at its own state in the first family.

| Case | Input | Both families |
| --- | --- | --- |
| Readings | 0 to 2: each node reads the vault | Shown as inputs |
| The fire pass | 11: node 3 at wall 170, holding a duress Carrier in the first family | Nothing withheld or starved; the step carries the check; the claw-back's base partial queued and sent to every peer |
| The ladder pass | 12: node 3 at wall 170 | The computed release lists the Escape's base and its first rung; the step carries it; nothing queued, node 3's Escape having no fire time |
| The horizon | 13: node 1's ladder pass at wall 95, the first family's `T` | Outside the first family's horizon, inside the second's; there the first family's pass queues the Escape's partials, its window open, and the second's none; not compared |

- `Exhibits.RungSilence.rung_silent`: `RungSilence.rfed_silence_fresh` at the values written out, over the 13 inputs
  before the horizon; the arming and Carrier facts; the checks shown and carried at both passes, the ladder release
  nonempty; the records and the Held projection equal at every honest node at the end.
- `Exhibits.RungSilence.rung_releases`: the claw-back's base partial is queued by node 3's fire pass in both families,
  and the ladder pass queues nothing.
- `Exhibits.RungSilence.rung_on_layer`: in each family, the schedule, its readings as observe steps, is legal on section
  30's layer from its start (`ReceiptLifecycle.legal`): each pass's check computed on the walk's state is the one the
  layer computes.
- `Exhibits.RungSilence.rung_horizon`: the walk stops at input 13; the step is admitted, outside the first family's
  horizon and inside the second's, and the first family's pass queues partials there while the second's queues none.
- `Exhibits.RungSilence.duress_read_leaks`: under a read that lists nothing at a node that is armed or holds a duress
  Carrier, node 3's ladder pass is inside the walk in both families and its two observations differ.

No pass of these runs releases an Escape partial inside the horizon, and the evidence of a real release inside it is
the claw-back's base at the fire pass. An armed node is outside its horizon from its holder decision on here, since
the ratchet reads `T` there; the passes inside the walk are node 3's, whose hidden state differs by its duress Carrier. That is the model's, not the exhibit's choice: a pass releases only a due and
release-authorized record (`Kernel.firePass`, `Kernel.ladderAt`). An Escape registers with no fire time, and a fire
time is written only by `DUR-20`'s window write (`Kernel.withWindow`), on a selected entry, at the node's current `T`.
A selected entry is release-authorized only with `sweep_active` and its own duress bit (`Kernel.releaseAuthorized`),
which only an arming holder decision writes, and `Silence.preHorizon` admits an armed node only strictly before `T`.
So a selected Escape is due only at or past its node's `T`, and an unselected one is never due. No theorem here states
this over a run.

**Controls.** One new, `silence-rung` in `tools/check_retained_controls.py`, run after its threshold entries: it flips
`RungSilence.currentRungRead` to its deliberately broken twin `duressRead`, whose ladder release lists nothing at a node
that is armed or holds a duress Carrier (`RungSilence.hiddenAt`), which is not a historical value and not current
behaviour, and requires exactly `Exhibits.RungSilence.rung_read_public` to be decided false: under the twin, at node
3's ladder pass the first family shows an empty release and a refused step, the second the computed ones. The general
theorems are stated over the read as it stands (`RungSilence.rwalk`); the parameter is read only by
`RungSilence.rwalkBy`, which the control's exhibit takes, so the flip reaches that exhibit alone.

**Not claimed.**
- The assembly step, its guard and `Assembly.guard_pub`, the kernel's and the rung's sends, and SILENCE over the
  chain-move and chain-observation steps themselves: a reading is an input the environment supplies.
- Serialized bytes, the wire encoding of a partial and timing (`F22`); no bound in seconds (`F13`).
- The claw-back log's expiry and retry lifecycle, and `Registration.rebirth`: every result here takes
  `Registration.preserve`.
- `SEC-10`'s release-history and digest premises and `DUR-1`'s "no record of either PIN from any source", which stay
  outside the proof.
- A theorem that no fire or ladder pass releases an Escape partial inside the horizon (above).

## 38. Escape destination on the expiry-aware lifecycle run

`BtcPolicy.EscapeDest` and `BtcPolicy.Exhibits.EscapeDest`, base `68ec0f6`. The fourth formal work measured against a
written system law. The law, in the wording accepted under the panel rule (three of three; its first proof target
accepted under the panel rule, three of three):

> Every automatic Escape an honest node submits spends only vault outputs, is an escape-class transaction that node
> assembled itself from `t` distinct eligible signers on every input and re-authorized immediately before the send,
> and pays nothing but the escape descriptor and the vault-derived change `CHN-30` permits; every claw-back an honest
> node submits is escape-class and pays every output to the escape descriptor, with no vault-derived output.

It rests on `CHN-14`, `DUR-28`, `DUR-29`, `CHN-30`, `CHN-32` and `CHN-35`. A module of new declarations beside the
existing ones: no definition changes, no theorem statement changes, no kernel event is added, and no protocol, ADR
decision or guard value changes.

Its top theorems, `EscapeDest.escape_submitted` and `EscapeDest.clawback_submitted_quiet`, feed law 4 of *The system
laws*, Escape destination, over section 30's run (`ReceiptLifecycle.Execution`) with its federation steps checked; the
claw-back half is proved over the lifecycle run (`Lifecycle.Execution`, `EscapeDest.clawback_submitted`) and carried by
the second to section 30's run on its quiet subdomain only. That law's status row says what it carries.

**What there was.** Every Escape submission was traced to a rung's send on a live permit from the node's admitted
assembly (`Lifecycle.submitted_origin`, `ReceiptLifecycle.submitted_origin`), each admitted assembly to `t` distinct
signers on every input (`ClassAssembly.assemble_sound`), and every base-path submission to a due, release-authorized
resident (`Lifecycle.base_origin`). The class invariant over checked runs (`RungIngress.resident_classed`) kept each
resident's class and each rung's escape class over `Federation.Execution` only, and kept neither `POL-6`'s verdict nor
`CHN-30`'s count nor the claw-back's no-change verdict.

**The member facts.** A resident's transaction is `Ingress.tx ctx m` for a decoded member `m`, as `Ingress.Classed`
has it; what the law reads of it is read off that member, an existential witness, not off transaction bytes.
`EscapeDest.Checked`: the frame in the decoded domain, escape-class (`classOf`), `POL-6`'s verdict accepted
(`Evaluate.evaluate = none`) and `CHN-30`'s count (`Classification.vaultOutputsBounded` over the inputs): what gate 25
(`Ingress.escapeFault`) and `SPN-50` (`Ingress.clawbackFault`) establish as far as the law reads them.
`EscapeDest.EscapePays`, the law's Escape clause in the model's terms:

| The law's words | The model's predicate | Proved or read |
| --- | --- | --- |
| is an escape-class transaction | `Ingress.classOf ctx m = some .escape` | Proved over the run: the class verdict gate 25 established, kept at every resident |
| spends only vault outputs | `Evaluate.Consistent m.psbt` (one `witness_utxo` per input, none missing) and `Evaluate.Owned ctx.cfg m.psbt` (each one's script is the vault's, `POL-9`) | Proved from `Evaluate.evaluate = none` through `Evaluate.acceptance_exact` (`EscapeDest.checked_pays`) |
| pays nothing but the escape descriptor and vault-derived change | The escape-class verdict | By definition: `Classification.classify` excludes vault change from the decision and is escape-class iff every other output derives from the escape descriptor (`CHN-30`); no theorem restates it, since one would read the mixed arm the `DEF-15` control faults |
| the vault-derived change `CHN-30` permits | `Classification.vaultOutputsBounded m.psbt.txInputs.length (outputs ctx m)` | Proved over the run, as the count gate 25 established |
| a claw-back: escape-class, with no vault-derived output | The escape-class verdict and `EscapeDest.NoChange` (no output with `inVault`), the latter under `Classification.current = .required` | Proved over the run (`EscapeDest.checkClawback_checked`); that every output then pays the escape descriptor is the escape-class verdict's reading, by definition |

**The invariant.** `EscapeDest.Strong`: `Ingress.Classed` and `RungIngress.RungsClassed`, the pair
`RungIngress.resident_classed` keeps (`EscapeDest.strong_old`, by definition), and `EscapeDest.Sound`: a resident that
is not hot is a `Checked` member's transaction, and when it is also not Escape-role it is a claw-back record (no pair,
as `Kernel.clawbackBorn` writes it) whose member has `NoChange` under `Classification.current = .required`; every rung
a resident retains is a `Checked` member's transaction. A record born from an acceptance's Escape is always Escape-role,
so a record that is neither hot nor Escape-role is a claw-back's.

| Part | Theorem | Run | Premises | Exhibit | Control |
| --- | --- | --- | --- | --- | --- |
| One kernel step keeps the invariant | `EscapeDest.step_strong`, through `EscapeDest.ident_origin` (each record after a step has the id, pair, transaction, class bit and rungs of one before it, or is a birth of the step's checked acceptance or claw-back) | Every state | Supplied: the step's acceptance is `RungIngress.check`'s and its claw-back `Ingress.checkClawback`'s (`EscapeDest.CheckedEvent`) | Through the run theorems | Through the run theorems |
| The invariant over a federation execution | `EscapeDest.resident_strong` | Every `Federation.Execution`, every honest node, now and at every earlier state | Supplied: `RungIngress.CheckedTrace` with one context, `RungIngress.resident_classed`'s premises and no other | Through `clawback_on_run` | — |
| The invariant over section 30's run, evicting deliveries and re-registrations included | `EscapeDest.layer_strong`, through `EscapeDest.layer_ident` (a delivery, evicting or not, keeps every record's identity or removes it) | Every `ReceiptLifecycle.Execution`, every honest node | Supplied: `RungIngress.CheckedTrace` of the run's federation steps (`ReceiptQuota.fedT`) with one context; no other | `Exhibits.EscapeDest.eviction_keeps` | — |
| Every Escape-role resident is not hot, so it and every rung of it is a `Checked` member's transaction | `EscapeDest.layer_escape_role`, `EscapeDest.layer_escape_checked` | The same | The same, and supplied: `r.registration = .preserve` | `Exhibits.EscapeDest.useful_run` | `Exhibits.EscapeDest.rebirth_sends_hot` (the premise dropped) |
| Every Escape submission: a rung's send by an honest node of rung `k` of an Escape-role resident that is not hot, its transaction a `Checked` member's that is `EscapePays` | `EscapeDest.escape_submitted` (`ReceiptLifecycle.submitted_origin` for the send, `layer_escape_checked` at the send's state) | Every `ReceiptLifecycle.Execution` | Supplied: `RungIngress.CheckedTrace` with one context; `r.registration = .preserve` | `Exhibits.EscapeDest.escape_on_run` | `escape-dest-class` (`Exhibits.EscapeDest.third_descriptor_refused`); `Exhibits.EscapeDest.rebirth_not_escape` |
| Every base-path submission: a kernel send by an honest node of a resident that is not Escape-role, either a hot spend or a claw-back record (`Assembly.classOf`), a claw-back's transaction a `Checked` member's with `NoChange` | `EscapeDest.clawback_submitted` (`Lifecycle.base_origin`, `resident_strong` through `Threshold.fed_exec`) | Every `Lifecycle.Execution` | Supplied: `RungIngress.CheckedTrace` of `Threshold.fedOf T` with one context; `Kernel.Reauth.beforeSend` (`base_origin`'s own premise); `Classification.current = .required`, inside the conclusion | Through `clawback_on_run` | `escape-dest-change` (`Exhibits.EscapeDest.change_refused`) |
| The same on section 30's run | `EscapeDest.clawback_submitted_quiet` (`ReceiptLifecycle.to_lifecycle`) | Every `ReceiptLifecycle.Execution` every step of which is `ReceiptLifecycle.Quiet`: no evicting delivery, no birth under an id resident at its acting node | The same, and the quiet subdomain | `Exhibits.EscapeDest.clawback_on_run` | The same |

**The premises, each supplied.** `RungIngress.CheckedTrace` with one check context, as `RungIngress.resident_classed`
takes it. `r.registration = .preserve`, the registration rule as it stands, for the Escape half and the Escape-role
part of the invariant only, accepted under the panel rule, two of two: under it `Kernel.pairAdmits` refuses a pair
whose two ids are one, so no spend's record is Escape-role. `Classification.current = .required`, the value as it
stands, sits inside the claw-back conclusions: `RungIngress.CheckedTrace` checks a claw-back under that parameter and the
no-change verdict needs its value, and a theorem that read the value would go red when the workflow flips it.
`Kernel.Reauth.beforeSend` is `Lifecycle.base_origin`'s own premise. The quiet subdomain is
`EscapeDest.clawback_submitted_quiet`'s limit on section 30's run. None of these is derived here.

**Exhibits.** `BtcPolicy.Exhibits.EscapeDest`, on runs of section 30's layer from `ReceiptLifecycle.Fresh` with honest
nodes 1, 2 and 3 at threshold 2, the checked request `Exhibits.Ingress.req0`, the kernel's rule values and the Hot
ledger's guard values written out (`Exhibits.EscapeDest.rE`, `Exhibits.EscapeDest.gE`) and a configuration whose
coverage, ancestry and cursor choices are written out, so that no workflow flip of a `current` value reaches them. Every
member there has outputs of one destination class, so none reads `Classification.classify`'s mixed arm, and the one
claw-back registered has no vault-derived output, so it is checked under either value of `Classification.current`
(`Exhibits.EscapeDest.checkClawback_of_required`), and no exhibit discharges that value.
- `Exhibits.EscapeDest.useful_run`: every premise at once. Nodes 1 and 2 take `req0` under the duress PIN, arm, fire and
  release the Escape; node 2's partial reaches node 1, which assembles the Escape's base as rung 0 and sends it; then
  both take a checked claw-back paying the escape wallet only, fire, and node 1 assembles and sends it on the kernel
  path. The run is legal and quiet, every acceptance is `RungIngress.check`'s and the claw-back
  `Ingress.checkClawback`'s, and the submission history holds the claw-back and the Escape.
  `Exhibits.EscapeDest.escape_on_run` and `Exhibits.EscapeDest.clawback_on_run` apply `EscapeDest.escape_submitted` and
  `EscapeDest.clawback_submitted_quiet` there.
- `Exhibits.EscapeDest.eviction_keeps`: nodes 1 and 2 take `req0`; a partial made with a copied key reaches node 1 at
  wall 201, past the pair's signed expiry, and node 1's lookup evicts its spend; node 1 then takes the request at a
  later expiry, which births a new pair beside the Escape that stayed. The run is legal and checked, and
  `EscapeDest.layer_strong` gives every resident of node 1 at the end, the re-registered ones included.
- `Exhibits.EscapeDest.rebirth_sends_hot`, `Exhibits.EscapeDest.rebirth_not_escape`: the registration premise is
  needed. Under the withdrawn `Kernel.Registration.rebirth`, with a check context whose commitment id is one for
  `req0`'s spend and Escape (7) and for another request's spend, and another (8) for that request's Escape, nodes 1 and
  2 take both requests and open the second under the normal PIN, which also opens `req0`'s hot record under 7. That
  record is Escape-role and has no selection entry of its own, so it is release-authorized; it is released, node 1
  assembles it as rung 0 and sends it. The run is a legal run of section 30's layer, checked by `RungIngress.check`, and
  its one submission is an Escape submission of a hot-class transaction, which no `Checked` member's transaction is
  (`Threshold.class_eq`). Under the rule as it stands the same schedule is not legal.

**Controls.** Two new, `escape-dest-class` and `escape-dest-change` in `tools/check_retained_controls.py`, run after its
`silence-rung` entry. The first flips `EscapeDest.currentGate` to its deliberately broken twin `withHot`, a gate 25 that
also lets an Escape of hot class through (`EscapeDest.checkBy`), and requires exactly
`Exhibits.EscapeDest.third_descriptor_refused` to be decided false: under the twin the request `qH`, whose Escape pays
a hot output and vault change, is taken, armed, released, assembled and sent, and an Escape submission pays a third
descriptor (`Exhibits.EscapeDest.withHot_submits` decides the twin's run legal). The second flips
`EscapeDest.currentClaw` to its twin `keepChange`, a claw-back check under the withdrawn no-change value
(`EscapeDest.clawCheckBy`), and requires exactly `Exhibits.EscapeDest.change_refused` to be decided false: under the
twin a claw-back keeping vault change is registered and sent (`Exhibits.EscapeDest.keepChange_submits`). Neither twin is
a historical value or current behaviour. The general theorems read neither parameter.

**Not carried.**
- Claw-backs sent after an evicting delivery. `Lifecycle.base_origin` is stated over `Lifecycle.Execution`, and section
  30's run reaches it only on its quiet subdomain (`ReceiptLifecycle.to_lifecycle`), so a claw-back sent after an
  evicting delivery, or after a birth under an id resident at the acting node, is not covered; applied to a quiet
  prefix of a run, `EscapeDest.clawback_submitted_quiet` covers the claw-backs sent within it. Section 42 closes this
  gap: `EvictionOrigin.clawback_submitted` covers them on every checked run of section 30's layer. Section 36 names the
  same gap for threshold safety: the receipt-time expiry layer off its quiet subdomain is not covered there either.
- `Kernel.Registration.rebirth`: under it an Escape submission can be a hot-class transaction
  (`Exhibits.EscapeDest.rebirth_sends_hot`); the Escape half takes the registration rule as it stands.
- That an escape-class transaction pays every output to the escape descriptor or to vault change is
  `Classification.classify`'s definition, read by definition and not restated as a theorem; likewise, for a claw-back,
  that escape-class with no vault-derived output pays every output to the escape descriptor.
- Ownership and value of the inputs: "spends only vault outputs" is `POL-9`'s script equality on each input's
  `witness_utxo`, which proves no ownership and no value; the user signatures and the prevout comparison stay the
  supplied upstream verdict (`Ingress.Member.upstream`), and `CHN-22`'s full previous transaction is not read.
- Membership of an output in a descriptor is the named `POL-4` assumption (`Classification.member`).
- `CHN-14`'s `nLockTime = 0`, which the law does not read; transaction bytes, BIP143 messages and signature
  verification (`ADR-0025` point 3).
- The facts are about a member whose transaction is the resident's (`c.tx = Ingress.tx ctx m`); with no collision-free
  transaction identity, another member may share that transaction.

## 39. The Hot admission bound on the rung-bearing ingress and the expiry-aware lifecycle run

`BtcPolicy.HotAdmission` and `BtcPolicy.Exhibits.HotAdmission`, base `ccf1f2d`. The fifth formal work measured against
a written system law. The law, in the wording accepted under the panel rule (two of three; its first proof target
accepted under the panel rule, two of three):

> A thief holding the user key and the normal PIN, with fewer than `t` nodes compromised, is bounded, not stopped: each
> hot spend an honest node accepts pays only allowlisted destinations within the per-transaction Hot cap; at any cut,
> the hot spends each accepted by at least `t − c` honest nodes inside that node's own trailing `hot_window_secs`
> interval, counting only reservations not refunded while unexposed, have admitted outflow at most
> `((n − c)/(t − c)) × hot_max_per_window`, an acceptance-time admission bound and not a rolling completion-loss bound;
> every honest node names each live accepted hot spend on its pending surface and releases no hot partial before the
> spend's Hold, which may be zero, has matured on its own HotClock; and once a node has seen a conflicting
> transaction, such as a claw-back of the same coins, in the mempool or confirmed, that node never releases the spend.

It rests on `POL-10`, `POL-11`, `POL-20`, `OVR-8`, `OVR-4`, `API-21`, `SPN-38`, `OPS-13` and `SPN-33`, and on `POL-18`
for refunds. This change carries the bound at the cuts only. A module of new declarations beside the existing ones: no
definition changes, no theorem statement changes, no kernel event is added, and no protocol, ADR decision or guard
value changes.

Its top theorem, `HotAdmission.life_bridge`, feeds law 5 of *The system laws*, Hot admission bound, over section 30's
run (`ReceiptLifecycle.Execution`) with its federation steps checked; `HotAdmission.fed_bridge_rung` feeds the same
law over the ledgered federation run of section 3 with its acceptances checked by the rung-bearing ingress. That law's
status row says what it carries.

**What there was.** `Admission.fed_bridge` (section 3): `POL-20`'s conclusion `q * Ledgers.outflow cohort ≤
honest.length * cfg.cap` at the honest nodes' ledgers at the end of a ledgered federation run (`FedSilence.lrun`) from
empty ledgers, every acceptance checked by the rungless ingress (`Ingress.CheckedTrace`), with the per-node count
`Admission.Counted` supplied. It was not stated over `RungIngress.CheckedTrace`, whose acceptances register a ladder
that `Ingress.check` never does, nor on section 30's run, whose ledgers refund at a receipt-time eviction.

**The count on a run with eviction.** `Admission.Counted` is stated over `FedSilence.lrun`: its `Admission.Reserves`
reads that run's state, and its keep test is `Ledger.pruneKeeps`, the prune passes alone. There a delivered partial is
`Ledger.sysStep` on `Kernel.Event.receivePartial`, which never refunds. Section 30's ledgers are `ReceiptExpiry.xrun`
over the run's federation steps (`ReceiptLifecycle.to_xrun`), where a delivery the receiver's lookup evicts on refunds
an unexposed reservation by `Ledger.refundAtPrune` (`ReceiptExpiry.sysRecv`); `POL-18` says a reservation is
refundable "whether `SPN-41`'s prune pass collected it or `NCH-24`'s lookup evicted it". Read on such a run's start
and federation steps, `Admission.Counted` counts a reservation the run refunded at an eviction, and misses one the run
admitted only because of that refund (`Exhibits.HotAdmission.ledgerless_counts_evicted`); and with it as the count the
bound is false on a legal run of section 30's layer whose federation history is checked
(`Exhibits.HotAdmission.old_count_breaks_bound`: a spend of 50 refunded at an eviction, then a spend of 55, cap 60; a
third acceptance under a checked spend's commitment id with an outflow of 6 is refused by the run's budget, so the
history stays checked, and admitted by `FedSilence.lrun`, which still holds the 50; both spends are then counted, and
`1 × (50 + 55) ≤ 1 × 60` is false). So the bound on that run takes a new supplied per-node count beside the old one,
accepted under the panel rule, two of two: `HotAdmission.Counted`, which is `Admission.Counted`'s terms read on `ReceiptExpiry.xrun` with the
keep test `HotAdmission.Keeps` reading both points at which the refund runs there, a prune pass at the node and a
delivery the node's lookup evicts on (`HotAdmission.refunds`). It is a premise, as `Admission.Counted` is in
`fed_bridge`; nothing derives it, and nothing derives the cohort from completion. On every schedule no delivery of
which evicts it is `Admission.Counted` (`HotAdmission.counted_iff`); on a schedule with an evicting delivery the two
differ both ways (`Exhibits.HotAdmission.ledgerless_counts_evicted`, `Exhibits.HotAdmission.life_counted`).
`Admission.Counted` and `Admission.fed_bridge` are unchanged.

**Which reservations it counts.** A spend counts at node `i` when node `i` took an admitted, fresh acceptance of it at
a HotClock sample inside the interval ending at the node's cut sample, and every later prune pass at node `i` and every
later delivery node `i`'s lookup evicts on kept the reservation. The rows those two steps drop are `Ledger.refundAtPrune`'s,
which keeps every exposed row under either refund value, so a row they drop was unexposed. Under the refund guard as it
stands, `Ledger.Refund.onCollection`, a row they drop is exactly a `POL-18` refund: unexposed, its signed expiry passed
on the wall sample, its candidate no longer resident (`Ledger.prune_refunds_only_collected`,
`ReceiptExpiry.refund_only_permitted`). That is the reading under which the count is the law's "counting only
reservations not refunded while unexposed"; the theorems do not need the refund guard and hold for either value, and
under the withdrawn `Ledger.Refund.atExpiry` the count follows that value's drops, which `POL-18` does not make, so the
law's wording is not claimed there. The other ways a row leaves a ledger are covered by premises the theorems take:
`POL-19`'s release at a hot request's admission check, under `Ledger.Release.acceptedAdmission` (supplied), keeps a row
inside the cut's interval when the node's samples are at or before its cut (`hclock`, supplied;
`Ledger.hasReservation_checked`); a settlement refunds nothing under `Ledger.Settlement.retainOnMempool` (supplied),
and the withdrawn `Ledger.Settlement.refundOnAnySettlement` is excluded. `POL-18`'s refund is a condition; the count
reads the ledger's drops where they happen, so a reservation that has become refundable and not yet been dropped is
still counted, as the ledger still charges it.

| Part | Theorem | Run | Premises | Exhibit | Control |
| --- | --- | --- | --- | --- | --- |
| Every row of a node's ledger, from an empty one, is the reservation of a spend `Ingress.check` accepted, with its commitment id, outflow and expiry | `HotAdmission.row_checked_rung`, through `Admission.row_origin` and `RungIngress.check_strip` | Every schedule through `FedSilence.lrun` | Supplied: `RungIngress.CheckedTrace` of the run's trace; the empty start ledger | Through `rung_bound` | Through `rung_bound` |
| `POL-20`'s bound over the ledgered run checked by the rung-bearing ingress | `HotAdmission.fed_bridge_rung` (`hinv` by `Admission.led_le_cap`, `hamt` by `HotAdmission.bridge_rows`, `hcohort` by `Admission.cohort_count`) | The same, legal or not | `Admission.fed_bridge`'s, with `RungIngress.CheckedTrace` in place of `Ingress.CheckedTrace`; the count `Admission.Counted`, supplied | `Exhibits.HotAdmission.rung_bound`, on a run `Ingress.CheckedTrace` does not hold of (`Exhibits.HotAdmission.rung_not_plain`) | `admission-rung` (`Exhibits.HotAdmission.rung_rows_checked`) |
| A node's ledger stays within the cap, an eviction's refund included | `HotAdmission.x_le_cap` | Every schedule through `ReceiptExpiry.xrun`, every guard value | Supplied: a start ledger within the cap | Through `life_bound` | Through `life_bound` |
| Every row is a checked spend's reservation, an eviction's refund only dropping rows | `HotAdmission.x_row_origin`, `HotAdmission.x_row_checked` | The same | Supplied: `RungIngress.CheckedTrace` of the run's trace (`HotAdmission.xtrace`); the empty start ledger | Through `life_bound` | Through `life_bound` |
| A spend `HotAdmission.Counted` at a node is counted at its cut | `HotAdmission.x_counts_at_cut` (at a refund point by `HotAdmission.Keeps`; a delivery the lookup does not evict on is `Ledger.sysStep` by `ReceiptExpiry.sysRecv_unexpired`, then `Ledger.hasReservation_sysStep`) | The same | Supplied: `Ledger.Settlement.retainOnMempool`, `Ledger.Release.acceptedAdmission`, the node's `hclock` | `Exhibits.HotAdmission.life_counted` | `admission-count` (`Exhibits.HotAdmission.evicted_uncounted`); `admission-refund` (`Exhibits.HotAdmission.refund_admits_later`) |
| Off eviction the count is `Admission.Counted` | `HotAdmission.counted_iff` (`ReceiptExpiry.xrun_lrun`, `HotAdmission.keeps_prune`) | Every schedule with no evicting delivery (`ReceiptExpiry.unevicted`) | None beyond that | `Exhibits.HotAdmission.rung_counted_agrees` | — |
| `POL-20`'s bound on the run with eviction | `HotAdmission.xfed_bridge` | Every schedule through `ReceiptExpiry.xrun`, legal or not | `Admission.fed_bridge`'s, with `RungIngress.CheckedTrace` of `HotAdmission.xtrace` and the count `HotAdmission.Counted`, supplied, not `Admission.Counted` | Through `life_bound` | `Exhibits.HotAdmission.pruneOnly_breaks_bound` (the eviction refund point dropped); `Exhibits.HotAdmission.old_count_breaks_bound` (`Admission.Counted` as the count) |
| Section 30's run starts fresh, its ledgered federation is `ReceiptExpiry.xrun` over its federation steps, and that run's trace is its federation history | `HotAdmission.to_xtrace` (with `HotAdmission.start`, `HotAdmission.start_record`) | Every `ReceiptLifecycle.Execution` | None | Through `life_bound` | — |
| A spend `HotAdmission.Counted` at a node is counted at that node's ledger at the end of the run | `HotAdmission.life_counts_at_cut` | The same | Supplied: `hs`, `hr`, the node's `hclock` over the run's federation steps | Through `life_bound` | As for `x_counts_at_cut` |
| `POL-20`'s bound on section 30's run | `HotAdmission.life_bridge` | The same | Supplied: `hs`, `hr`; the run's start ledgers empty at the cut list's nodes; `RungIngress.CheckedTrace` of `ReceiptQuota.fedT` with one context; a collision-free commitment id; distinct cohort ids; each cohort amount a checked spend's outflow; each node's samples on the run's federation steps at or before its cut; for each cohort spend `q` distinct nodes of the cut list at which it is `HotAdmission.Counted` over the run's federation steps from its start | `Exhibits.HotAdmission.life_bound` | `admission-count`, `admission-refund`; `Exhibits.HotAdmission.old_count_breaks_bound` |

**The premises, each supplied.** As in `Admission.fed_bridge`: the settlement and release guard values, empty start
ledgers, the checked trace, a collision-free commitment id, distinct cohort ids, each cohort amount a checked spend's
outflow (in `Ingress.check`'s form, which a `RungIngress.check` acceptance gives through `RungIngress.check_strip`), each
node's HotClock samples at or before its cut, and for each cohort spend `q` distinct nodes at which it is counted. The
count is `Admission.Counted` over the ledgered federation run and `HotAdmission.Counted` on the run with eviction and on
section 30's run. The cut list is free, as `fed_bridge`'s is: which nodes are honest, `q` as `t − c` and the list's
length as `n − c` remain the identifications `POL-20` leaves to the caller. The refund guard is not a premise; it is
named above for the reading. None of these is derived here.

**Exhibits.** `BtcPolicy.Exhibits.HotAdmission`, with the kernel's rule values and the Hot ledger's guard values as they
stand written out (`Exhibits.HotAdmission.rA`, `Exhibits.HotAdmission.gA`), a window cap of 60, the per-transaction
cap of the check's configuration, which one spend of 55 fills, a window of 600, honest
nodes 1, 2 and 3, and on section 30's layer a configuration whose coverage, ancestry and cursor choices are written out,
so that no workflow flip of a `current` value reaches them. No node's HotClock runs backward on any run there.
- `Exhibits.HotAdmission.rung_run`, `Exhibits.HotAdmission.rung_bound`: nodes 1, 2 and 3 take the pair of
  `Exhibits.RungIngress.lreq`, whose Escape retains two rungs, on a legal ledgered run checked by `RungIngress.check`;
  `HotAdmission.fed_bridge_rung` applies with `q = 3`. `Exhibits.HotAdmission.rung_not_plain`: the run is not
  `Ingress.CheckedTrace`. `Exhibits.HotAdmission.rung_counted_agrees`: no delivery evicts there, and the two counts
  agree at every node.
- `Exhibits.HotAdmission.life_run`, `Exhibits.HotAdmission.life_counted`, `Exhibits.HotAdmission.life_bound`: on section
  30's layer, nodes 1 and 2 take `Exhibits.Ingress.req0` at HotClock 5; a partial made with a copied key reaches node 1
  at wall 201, past the spend's signed expiry, so node 1's lookup evicts the spend and its ledger refunds the unexposed
  charge; nodes 1 and 3 then take the request at a later expiry at HotClock 141. The run is legal and checked, and
  `HotAdmission.life_bridge` applies to that later spend, `HotAdmission.Counted` at nodes 1 and 3 with each term decided,
  `q = 2`: node 1's count is possible only because the eviction refunded the earlier charge.
- `Exhibits.HotAdmission.ledgerless_counts_evicted`: on that run `Admission.Counted` holds of the refunded spend at node
  1 and `HotAdmission.Counted` does not; node 1's cut does not count it.
- `Exhibits.HotAdmission.old_count_breaks_bound` (with `Exhibits.HotAdmission.old_count_run`) and
  `Exhibits.HotAdmission.pruneOnly_breaks_bound`: the bound with `Admission.Counted` as the count, and with a keep test
  reading prune passes alone, is false on a legal, checked run of section 30's layer, every other premise holding.

**Controls.** Three new, in `tools/check_retained_controls.py`, run after its `escape-dest-change` entry, each with
exactly one designated failure in `BtcPolicy/Exhibits/HotAdmission.lean`. `admission-rung` flips
`HotAdmission.currentSpend` to its deliberately broken twin `rungTx`, a rung-bearing check that hands the kernel the
spend with its transaction replaced by the Escape's first rung's (`HotAdmission.checkSpendBy`), and requires exactly
`Exhibits.HotAdmission.rung_rows_checked` to be decided false (`Exhibits.HotAdmission.rungTx_breaks_amount` decides the
twin's run). `admission-count` flips `HotAdmission.currentCount` to `pruneOnly`, a keep test that ignores eviction, and
requires exactly `Exhibits.HotAdmission.evicted_uncounted`. `admission-refund` flips `HotAdmission.currentEvict` to
`retain`, an eviction that refunds nothing (`HotAdmission.xapplyBy`; `HotAdmission.xrunBy_refund`: under the value as it
stands the run is `ReceiptExpiry.xrun`), and requires exactly `Exhibits.HotAdmission.refund_admits_later`
(`Exhibits.HotAdmission.retain_refuses_later` decides the twin's run). None of the twins is a historical value or
current behaviour. The general theorems read none of the three parameters. Existing controls: every workflow control
step whose plant touches a module the two new modules import was run on this change, and none fails an exhibit here;
the one whose plant drops a ledger row at an accepted hot admission is why `Exhibits.HotAdmission.old_count_run` reads
the ledgerless run's charge before its last acceptance, where that plant changes nothing.

**Not carried.**
- The rest of the law: the per-acceptance clause stays `Ingress.accepted_spend`'s, and the Hold, pending-surface and
  conflict clauses stay as the law's status row states them.
- A completion-loss bound: no premise asks for a release, a send or a completion, and `POL-20` says the bound "MUST NOT
  be presented as a bound on funds completing or lost in an arbitrary rolling window".
- `Lifecycle.Execution` carries no ledger; the bound is stated on section 30's layer, which carries them.
- Which nodes are honest, that `q` of them count each spend, and the identifications of `q` with `t − c` and the cut
  list with the `n − c` honest nodes.
- The law's reading of the count under the withdrawn refund value `Ledger.Refund.atExpiry`.
- The eviction lift of `Lifecycle.base_origin`, which section 38 names.

## 40. Evidence for the assembly tranche: a paired history and a limiting case

`BtcPolicy.Exhibits.AssemblyPair`, base `4c8ed59`. Exhibits only: no definition or theorem statement changes, no
theorem carries a law, and no protocol, ADR decision, guard value or requirement changes. The change feeds no law of
*The system laws*, and row 1 is unchanged. It is needed because `milestone-3-decision-register.md` (*Formal admission
and separate next-tranche estimate*) held admission of the next tranche of `bps-8bbx.2`, SILENCE over the kernel's
package step and send on section 30's run, on two named artifacts: "a paired assembly-transition history with a defined
observer and concrete observable outcome, and a concrete assembly-level limiting counterexample". These are those two.

**The run.** Section 30's layer, `ReceiptLifecycle.Execution` from `ReceiptLifecycle.Fresh`, with the kernel's rule
values, the Hot ledger's guard values, the marker and a configuration whose coverage, ancestry, cursor and package
verdict choices are written out field by field, so that the workflow's flips of the `current` values do not reach the
exhibits. Two families: PIN 1 is the duress PIN in the first and an ordinary PIN in the second. One schedule
(`Exhibits.AssemblyPair.sched`, section 37's inputs), each fire pass carrying its computed check and the delivery its
label, modelled on `Exhibits.ClawSilence.clawback_inside_walk` (section 11): at wall 50 nodes 1 and 2 take the request
`Exhibits.Ingress.req0` with PIN 1 and a claw-back paying the escape wallet only, the candidate `Ingress.checkClawback`
builds under `CHN-35`'s rule as it stands (`Exhibits.AssemblyPair.xC_checked`), then relay and decide, which arms both
at `T = 95` in the first family and neither in the second; both read the vault and fire at 70; node 2's partial reaches
node 1 at 80; node 1 takes the kernel package step and the kernel send at 80. Unlike that run, the claw-back here is
taken before the holder decisions, by nodes unarmed in both families, and its expiry is 300. Each node starts with `T`
at 1000. Under the rules as they stand that value reaches nothing on this history: `Kernel.writtenDeadline` clamps
against the old `T` only on a node armed before the decision, `DUR-14`'s shrink moves it only while armed and otherwise
carries it to the windows of selected entries, of which there are none before a node's first holder decision, and
`Silence.preHorizon` reads it only on an armed node. It is chosen so that these exhibits are not sensitive to the two
`DUR-13` T-clamp plants, which clamp a first holder decision against the old `T`: from 1000 that clamp leaves `T` at
95, from 0 it moves `T` to 50. Those plants still fail `Exhibits.ClawSilence.clawback_inside_walk`, which starts from 0.

**The observer.** `Exhibits.AssemblyPair.obsPairs`, one pair per input section 37's walk takes: the walk's
`RungSilence.RObs`, beside the layer's part (`Exhibits.AssemblyPair.LObs`): at a kernel package step, the assembly
decision `ReceiptLifecycle.candOk` on each resident under the id and the step's admission `ReceiptLifecycle.admits`; at a
kernel send, its admission and the submission entry `Lifecycle.sentAt`. Inputs past the walk's stop are not compared.
The walk starts at the layer's start read as a walk state (`Exhibits.AssemblyPair.walk_start`, by definition), and its
step and reading are the layer's read the same way (`RungSilence.rapply_layer`, `RungSilence.robserve_layer`, by
definition); no theorem here states their agreement over a schedule. The rung assembly and the rung send are outside the
observer's domain: section 37's inputs do not express them.

| Artifact | Exhibit | What it decides |
| --- | --- | --- |
| The paired history | `Exhibits.AssemblyPair.pair_on_layer`, `Exhibits.AssemblyPair.pair_runs` | The 15 inputs, inputs 13 and 14 node 1's kernel package step and kernel send of the claw-back (`Exhibits.AssemblyPair.kernel_steps`, by definition), are each admitted by `ReceiptLifecycle.admits` with an admissible label in both families, every step quiet; each family's run is a `ReceiptLifecycle.Execution` |
| Inside the horizon | `Exhibits.AssemblyPair.pair_walk`, `Exhibits.AssemblyPair.pair_hidden` | Section 37's walk takes all 15 inputs (`Federation.admits` in the first family, the horizon in both) with its observations equal at each; nodes 1 and 2 are armed in the first family only, node 1's selected entry carries the duress bit there only, and at both steps node 1's driver's read is 80, below its `T` of 95 |
| The outcome | `Exhibits.AssemblyPair.pair_layer`, `Exhibits.AssemblyPair.pair_observed_alike`, `Exhibits.AssemblyPair.pair_outcome` | The layer's parts are one list and the observations are equal at every input; the package step decides the claw-back's assembly true, is admitted and leaves its package accepted; the send is admitted and submits the claw-back's transaction, the only entry of the submission history, in both families |
| The guard's inputs | `Exhibits.AssemblyPair.guard_inputs_alike` | At the package step the authorized set, the registered claw-backs, the possession and the observation, the inputs `Assembly.guard_pub` takes, are equal across the families, and so is node 1's `Silence.pubNode`, while the nodes differ |
| The limiting case, on the same prefix | `Exhibits.AssemblyPair.view_refused`, `Exhibits.AssemblyPair.view_refused_alike`, `Exhibits.AssemblyPair.view_sends_nothing`, `Exhibits.AssemblyPair.view_send_alike` | On the history's first 13 inputs, the delivery included, node 1's package step at an instant whose chain view names a transaction node 1's reading does not show: the prefix is legal in both families and the layer refuses the step in both, its chain-view read failing while the assembly is decided true; the walk takes the attempted step, a step the layer refuses, with equal observations; the send taken on the prefix instead is admitted, observed alike, and submits nothing in either family |
| The limiting case, one input earlier | `Exhibits.AssemblyPair.package_refused`, `Exhibits.AssemblyPair.package_refused_alike`, `Exhibits.AssemblyPair.refused_sends_nothing`, `Exhibits.AssemblyPair.refused_send_alike` | On the history's first 12 inputs, before node 2's partial is delivered, node 1's possession of the claw-back is below its threshold in both families (`Sweep.possessed` false, true after the delivery); the layer refuses the package step on that prefix in both, the assembly decided false, observed alike; the send taken on the prefix instead is admitted, observed alike, and submits nothing in either family |
| Where the comparison stops | `Exhibits.AssemblyPair.assembly_horizon` | With the package step and the send at wall 95, the first family's `T`, the schedule is legal in both families and the walk stops at the package step: node 1 is armed with `T` reached in the first family and inside its horizon in the second |

**The limiting counterexample.** The three decided cases above, the common refusal on the same prefix, the common
refusal one input earlier and the horizon stop at wall 95, are the limiting counterexample together. That reading was
accepted, through the repository's owner decision process, as meeting the register's requirement of a concrete
assembly-level limiting counterexample.

Each refusal is common to both families, not a difference: equal observations at the package step and the send say
that the families decide alike, not that a package is accepted or a transaction submitted. On the same prefix the
refusal comes from the layer's admission, its chain-view read (`Settlement.readOk`), and not from a verdict on the
transaction: there every verdict on the claw-back accepts, and the assembly decision is true. One input earlier the
assembly decision itself refuses, for possession below the threshold. No case is refused by a package verdict, for two
reasons. The backend's package verdict is the subject of an existing planted control (`WTC-26`), whose plant makes it
accept every package and which expects a fixed list of failing exhibits, so an exhibit refused by that verdict would fail
outside the list. And on the same prefix the ancestry verdict (`Package.validate`, read by `Assembly.ancestry`) admits
the claw-back under every setting it reads: node 1's reading there is `Exhibits.AssemblyPair.b0`, whose mempool is
empty, so the claw-back has no replacement target and no unconfirmed ancestor whatever the replacement-ancestry value
and the creator map; that follows from the definitions and no exhibit here decides it. That the send then submits
nothing does not depend on the refusal: with no package step the send has no accepted package to send. No history here
shows the observations at a package step or a send differ; inside the horizon such a difference under the rules as
they stand would contradict the law. Past `T` none was found on a schedule legal in both families, where the first
difference found is at a pass; that is a search result, not a theorem.

Existing controls: every workflow control step whose plant touches a module the new module imports (137 steps), and the
two `DUR-13` T-clamp scripts, were run against the module as committed in `caa856a`, which no later commit of this
change alters, and none fails an exhibit here.

**Not claimed.**
- SILENCE over the package step or the send: no relation, coupling or adaptive observer is stated over them here, and
  one history decides that history only. `Exhibits.AssemblyPair.guard_inputs_alike` decides the guard's inputs equal on
  this history; nothing here derives them from coupled states. Section 41 states that relation, derives those inputs
  from coupled states and states the walk's agreement with the layer over a schedule (`KernelSilence.runIn_layer`).
- The rung assembly and the rung send, which are outside the observer's domain, and the chain steps: the assembly
  exercised is a claw-back's on the kernel path.
- A control: the negative control the register names comes with the tranche.
- Serialized bytes, the wire encoding and timing (`F22`); no bound in seconds (`F13`).

## 41. SILENCE over the kernel's package step and send on one domain

`BtcPolicy.KernelSilence` and `BtcPolicy.Exhibits.KernelSilence`, the kernel package-step and send tranche of task
`bps-8bbx.2`, chosen under the panel rule (two of two, after one further round) and scheduled on 2026-12-10 as one named
tranche, base `b756f0f`. It extends section 37's walk over two more step constructors of section 30's run. A layer
beside the existing definitions: no definition changes, no theorem statement changes, no kernel event is added, and no
protocol, ADR decision or guard value changes. Requirements read: `DUR-1`, `SPN-39`, `DUR-29`, `DUR-31`, `SEC-10`,
`OVR-5` and `OVR-13`.

Its top theorem, `KernelSilence.kfed_silence_adaptive_fresh`, feeds law 1 of *The system laws*, Silence, over the
federation, rung-release, kernel package and kernel send steps of section 30's run (`ReceiptLifecycle.Execution`), with
that run's observe steps as readings; that law's status row says what it carries.

**The operation.** Beyond `Federation.admits`, `ReceiptLifecycle.admits` reads, on the mapped step:
- at the kernel's package step (`.base (.fed (.process i env (.packageAccepted cid)))`): `Sweep.assemblyOk`
  (`Sweep.check` on each Escape-role resident under the id: coverage, ancestry and possession over the legacy possession
  `Federation.held`); the layer's guard `ReceiptLifecycle.guard`, which needs `ReceiptLifecycle.candOk` on each resident
  under the id (for an Escape-role resident the finalization of rung 0 over the layer's possession and rung 0's
  `Assembly.rungCheck` at the node's read; for every other resident its class's `Assembly.checkAt`, which for a claw-back
  reads the registered claw-backs `Assembly.clawTxsAt`); and the chain-view read `Settlement.readOk`. The release
  conjunct and `Lifecycle.kernelSendOk` pass there;
- at the kernel's send (`.base (.fed (.process i env (.send cid)))`): the chain-view read and `Lifecycle.kernelSendOk`
  (no Escape-role resident under the id). The other conjuncts pass. The kernel's send submits the first resident under
  the id when its package bit is set and the send's own state re-authorizes it (`Kernel.send`), and the layer records the
  submission as `Lifecycle.sentAt`.

Section 37's walk takes both steps with `Federation.admits` and the horizon only, and observes none of this. This
section's walk observes it. The rung assembly and the rung send, with their permits, `used` and `assembled`, and the
chain-move and chain-observation steps are not covered.

**The state.** Section 37's `RungSilence.RFed`, unchanged. A walk state is read as a state of section 30's layer and its
history as the layer's classed history (`KernelSilence.layerOf`, `KernelSilence.histL`, `KernelSilence.sweepT_histL`),
so the decisions the walk shows are the layer's own definitions applied there (`KernelSilence.candOkAt`,
`KernelSilence.sweepCheckAt`).

**The observer.** `KernelSilence.KO`, compared whole at each input: section 37's `RungSilence.RObs`, unchanged, and a
kernel part (`KernelSilence.KObs`). At a package step of node `i` under `cid`: each resident under `cid`, in registry
order, with its role, the layer's decision on it and, for an Escape-role resident, the sweep's check
(`KernelSilence.residentChecks`), and the admission conjuncts beyond `Federation.admits` (`KernelSilence.conjBy`). At a
send: those conjuncts and the submission entry the admitted send makes (`Lifecycle.sentAt`), none where they refuse it.
At every other step and at a reading, none. The conjuncts are read on
the offered step: the walk does not filter by them, so a step the layer refuses is still compared.

**The entry invariant.** `KernelSilence.KCoupled`: section 37's `RungSilence.RCoupled`, the same history part of the
registered claw-backs (`KernelSilence.clawHist`, the part of `Assembly.clawTxs` the node's projected history
contributes) and the same records the legacy possession keeps (`KernelSilence.keptAt`, `Federation.kept` over the node's
projected history) at every honest node. At a `Federation.Fresh` start with no history all hold. These are an entry
invariant, as section 37's coupling is; at each step they are derived (`KernelSilence.kpstep_pub`).

**The horizon.** `KernelSilence.kwalk`'s stop is `RungSilence.rwalk`'s word for word, so `FedSilence.walk`'s, read at
each step's own sample, and it is sticky. On every schedule the walk's `RObs` part is section 37's walk
(`KernelSilence.kwalk_rwalk`); with no kernel package step and no kernel send it is section 37's walk with no kernel
part (`KernelSilence.kwalk_nokernel`).

**Newly discharged assumptions.** From two coupled states before a kernel step, the proofs derive:

| The step reads | How it is the same in both runs |
| --- | --- |
| The authorized set and the read (`RungRelease.readAt`) | Section 37's (`RungSilence.authorized_same`, `RungSilence.readAt_same`) |
| The registered claw-backs (`Assembly.clawTxsAt`) | The registry part through the projection `Silence.pubCand`, which keeps a record's role, pair, hot bit and transaction (`KernelSilence.clawReg_same`); the history part from the coupling, which each step extends by the acting node's registry (`KernelSilence.clawHist_cons`, `KernelSilence.clawTxsAt_same`) |
| The layer's possession (`ReceiptLifecycle.heldAt`) | Its own signatures through the projection and its kept records from section 31's coupling (`KernelSilence.vheld_same`) |
| The legacy possession (`Federation.held`) | Its own signatures through the projection (`KernelSilence.ownSigs_same`) and its kept records from the coupling (`KernelSilence.held_eq`, `KernelSilence.heldF_same`); each step's arrival reads the step's kernel event and the node's records through the projection (`KernelSilence.arrival_kstep`, `KernelSilence.keptAt_rapply`) |
| Each resident's decisions | `KernelSilence.candOk_same`, both branches, and `KernelSilence.sweepCheck_same`; each reads a resident only through what the projection keeps (`KernelSilence.candOkAt_pub`, `KernelSilence.sweepCheckAt_pub`) |
| The admission conjuncts | The chain-view read from the observation; the two guards over the residents as above; `Lifecycle.kernelSendOk` through the projection |
| The send's submission entry | The first resident under the id, its role and its transaction through the projection; whether the send broadcasts is the kernel's effect, which carries the send's re-authorization and is the same in both runs inside the horizon (`FedSilence.advance_pub`; `KernelSilence.sentAt_congr`) |
| The coupling after the step, each resident's package bit included | `KernelSilence.kpstep_pub`, `KernelSilence.kfed_coupled` |

`KernelSilence.kobs_same` puts these together at one node, and `KernelSilence.kobs_pub` over a schedule step: no
equality of executions, Held sets, authorization sets or decisions is assumed at a step. What the entry coupling
(`KernelSilence.KCoupled`) gives at the start, among it the records both possessions keep and so equal possessions
there, is supplied to the forms that start from it and discharged by the `_fresh` forms, which the law's row cites; at
every later step it is derived. The inputs `Assembly.guard_pub` lists as
not derived, the authorized set, the registered claw-backs, the possession and the instant, are derived at every reached
pair (`KernelSilence.guardInputs`, `KernelSilence.kfed_coupled`), and the Escape-role branch of the layer's guard, which
`Assembly.guard_pub` does not state, is covered by `KernelSilence.candOk_same`.

**Results.** `KernelSilence.kfed_silence` (one fixed schedule, any coupled pair carrying `FedSilence.FInv`),
`KernelSilence.kfed_silence_fresh`, and `KernelSilence.kfed_silence_adaptive` and
`KernelSilence.kfed_silence_adaptive_fresh` (a `KernelSilence.KObserver` picks each input from its own run's `KO`
history alone). `KernelSilence.kfed_coupled`: every state pair the walk reaches is `KernelSilence.KCoupled`, with the
inputs above and each resident's package bit the same at every honest node. Each takes the premises of its section 37
counterpart, with the entry coupling widened as above.

**The run.** At a layer state with its history, at a kernel package step or send, `ReceiptLifecycle.admits` is
`Federation.admits` with the conjuncts the walk shows at `RungSilence.ofLayer` of that state
(`KernelSilence.admits_kernel`); each resident's decisions are the layer's `ReceiptLifecycle.candOk` and `Sweep.check`
there (`KernelSilence.checks_layer`); the submission entry is the layer's (`KernelSilence.sentAt_layer`, by
definition). Every state pair the walk reaches is the two families' runs of one prefix of the schedule through the
walk's step and reading (`KernelSilence.rreach_runIn`); from a layer state such a run is the layer's run of that prefix
read as a walk state, with the walk's receivers' keys (`KernelSilence.runIn_layer`), and from a reachable state of the
layer, with the configuration's keys and the prefix legal there, it is an execution's state
(`KernelSilence.runIn_execution`). So on such a schedule the kernel parts a family shows are the layer's admission
conjuncts beyond `Federation.admits`, its decisions and its submission entries. The walk does not stop at a step the
layer refuses, which it compares; past one, its states are those of a run that took that step, and a submission entry
it shows there is not one the layer's execution makes. At a send the conjuncts refuse, no entry is shown.

**Assumption ledger.**

| Premise | Theorems | Class | Handling |
| --- | --- | --- | --- |
| `mk = .committed` and the five rule values (`DUR-20` traversal `always`, dynamics `dynamic`, `Registration.preserve`, close time and deadline driver on the ratchet) | `kfed_silence` and its siblings, `kobs_pub`, `kpstep_pub`, `kfed_coupled` (rule values only) | Protocol | As in section 37; discharged at the values as they stand, written out, in `Exhibits.KernelSilence.kernel_silent` |
| `KernelSilence.KCoupled` at the start | `kfed_silence`, `kfed_silence_adaptive`, `kfed_coupled` | Protocol | An entry invariant; discharged at a fresh start by the `_fresh` forms; given otherwise |
| `FedSilence.FInv` in both runs at the start | Same | Protocol | Discharged at a fresh start (`VariantSilence.initU_inv`); given otherwise |
| `Federation.Fresh` with the sweep flags clear, no history | The `_fresh` forms | Environment | The run's start |
| One schedule for both runs: labelled steps, their samples and labels, and each node's backend readings | All | Environment | Fixed in advance, or picked by a `KernelSilence.KObserver` from its own run's `KO` history, a function of that history alone by its type |
| `RungAssembly.Cfg` (the ladder's configuration, the class check's witness weights and the backend's package verdict), the receivers' keys, the Hot guards and the receipt's cap and window | All | Environment | Parameters, any value, the same in both runs |
| Serialized bytes, timing and the store lock | None | Outside | Not modelled (`F22`) |

**Relation to the old abstractions.** Every earlier statement and its domain is unchanged, and none is restated.
- `KernelSilence.kwalk_rwalk`: on every schedule and under every read, the walk's `RObs` part is `RungSilence.rwalk`:
  the same stop and the same observations. So no field section 37 compares is dropped, and through
  `RungSilence.rwalk_xvwalk` neither is one of section 31.
- `KernelSilence.kwalk_nokernel`: on a schedule with no kernel package step and no kernel send, the walk is section 37's
  walk with no kernel part.
- Section 40's exhibits stand as they were; its paired history is the one `Exhibits.KernelSilence.kernel_silent` takes.

**Exhibits.** Section 40's history, written out again in the exhibit module, since exhibit modules do not import one
another: the same rule, guard, marker and configuration values written out field by field, the same start (each node's
`T` at 1000, section 40 says why) and the same 15 inputs, PIN 1 the duress PIN in the first family and an ordinary PIN in
the second. Nodes 1 and 2 are armed at `T = 95` in the first family only; node 1 takes the kernel package step (input 13)
and the kernel send (input 14) of the claw-back at wall 80.

| Case | Input | Both families |
| --- | --- | --- |
| The package step | 13: node 1 at wall 80, armed in the first family | The claw-back, the one resident under its id and not Escape-role, decided true; the conjuncts hold |
| The send | 14: node 1 at wall 80 | The conjuncts hold; the submission entry is node 1's, the claw-back's transaction, not an Escape |
| The horizon | 13, with both steps at wall 95, the first family's `T` | Outside the first family's horizon, inside the second's; not compared |

- `Exhibits.KernelSilence.kernel_silent`: `KernelSilence.kfed_silence_fresh` at the values written out, over the 15
  inputs, all taken by the walk; the comparison computed on the walk; the kernel parts at inputs 13 and 14 as above.
- `Exhibits.KernelSilence.kernel_hidden`: nodes 1 and 2 armed in the first family only, node 1's selected entry carrying
  the duress bit there only, `T = 95`, and node 1's driver's read 80 at both steps.
- `Exhibits.KernelSilence.kernel_on_layer`, `Exhibits.KernelSilence.walk_is_layer`: in each family the schedule, its
  readings as observe steps, is legal and quiet on section 30's layer from its fresh start, and so are its prefixes up
  to the package step and up to the send; after a legal prefix the walk's state is the state of an execution, so at
  inputs 13 and 14 the kernel parts shown are the layer's.
- `Exhibits.KernelSilence.kernel_horizon`: with both steps at wall 95 the schedule is legal in both families and the walk
  stops at the package step, which is admitted, outside the first family's horizon and inside the second's.
- `Exhibits.KernelSilence.armed_package_leaks`, `Exhibits.KernelSilence.armed_send_leaks`: under each twin read below the
  walk takes all 15 inputs, section 37's parts stay equal, and the kernel parts at the package step, or at the send,
  differ.

**Controls.** Two new, in `tools/check_retained_controls.py`, run after `silence-rung`. `silence-kernel-package` flips
`KernelSilence.currentKernelRead` to its deliberately broken twin `armedPackage`, which refuses a package step at a node
that is armed or holds a duress Carrier (`RungSilence.hiddenAt`), and requires exactly
`Exhibits.KernelSilence.package_read_public` to be decided false: under the twin, at node 1's package step, the first
family shows the step refused and the second admitted. `silence-kernel-send` flips it to `armedSend`, the same refusal at
the kernel send, and requires exactly `Exhibits.KernelSilence.send_read_public` to be decided false. Neither twin is a
historical value or current behaviour. The send's plant is an arm-dependent `Lifecycle.kernelSendOk`, not a suppressed
kernel broadcast: a suppressed broadcast changes the node's effects, which section 31's observation already carries
(`FedSilence.FObs`), so the new fields would not be what detects it; an arm-dependent `Lifecycle.kernelSendOk` changes
only the layer's admission at the send, which only the send's new fields show: its admitted bit and, with it, the
submission entry, shown only where the conjuncts admit the send. The general theorems are stated over
the read as it stands (`KernelSilence.kwalk`); the parameter is read only by `KernelSilence.kwalkBy`, which the
controls' exhibits take, so a flip reaches those exhibits alone.

**Not claimed.**
- The rung assembly and the rung send, their permits, `used` and `assembled`; and SILENCE over the chain-move and
  chain-observation steps themselves: a reading is an input the environment supplies, and no reading is checked against
  the truth.
- The claw-back log's expiry and retry lifecycle, and `Registration.rebirth`: every result here takes
  `Registration.preserve`.
- Escape release provenance, and a theorem that no pass releases an Escape partial inside the horizon (section 37).
- That the backend accepts, includes or confirms anything: the package verdict is a supplied parameter, the same in both
  runs.
- Serialized bytes, the wire encoding of a partial or a submission, and timing (`F22`); no bound in seconds (`F13`).
- `SEC-10`'s release-history and digest premises and `DUR-1`'s "no record of either PIN from any source", which stay
  outside the proof.

## 42. Claw-backs sent after an eviction on the expiry-aware lifecycle run

`BtcPolicy.EvictionOrigin`, with its exhibits in `BtcPolicy.Exhibits.EscapeDest`, base `ec1db35`. The change section 38
left to a later one: the origin of a base-path submission on section 30's run, evicting deliveries included. New
declarations beside the existing ones: no definition changes, no theorem statement changes, no kernel event is added,
and no protocol, ADR decision, guard value or requirement changes.

Its top theorem, `EvictionOrigin.clawback_submitted`, feeds law 4 of *The system laws*, Escape destination, its
claw-back half, over section 30's run (`ReceiptLifecycle.Execution`) with its federation steps checked. That law's
status row says what it carries.

**What there was.** `Lifecycle.base_origin` puts every base-path submission of a lifecycle run (`Lifecycle.Execution`)
at a kernel send of a due, release-authorized resident whose package test was earned at an earlier assembly. Section
30's run is a lifecycle run only where no delivery evicts and no step births under an id resident at its acting node
(`ReceiptLifecycle.to_lifecycle`), so `EscapeDest.clawback_submitted_quiet` (section 38) says nothing of a claw-back
sent after an evicting delivery.

| Part | Theorem | Run | Premises | Exhibit | Control |
| --- | --- | --- | --- | --- | --- |
| After a step, a record whose package test stands is one whose test stood before it, or the step is its node's assembly under its id | `EvictionOrigin.standing_step`, through `EvictionOrigin.deliver_package` (a delivery, evicting or not, keeps the id, transaction, pair and package test of every record it leaves) and `Sweep.packageOk_origin` | Every state of section 30's layer | None | Through `clawback_after_eviction` | — |
| A resident whose package test stands was assembled earlier on the run, and its node held a record with that id, transaction and pair, its package test standing, at every state since (`EvictionOrigin.Assembled`) | `EvictionOrigin.assembled_of_packageOk` | Every `ReceiptLifecycle.Execution`, every honest node | None | Through `clawback_after_eviction` | `Exhibits.EscapeDest.reregistered_unassembled` |
| Every base-path submission: an honest node's kernel send, at an earlier state, of the resident the send selects, not Escape-role, its package test standing and so assembled, due and release-authorized there (`Lifecycle.base_origin` on the layer) | `EvictionOrigin.base_origin` | Every `ReceiptLifecycle.Execution` | Supplied: `Kernel.Reauth.beforeSend`, `Lifecycle.base_origin`'s own premise | Through `clawback_after_eviction` | — |
| After an eviction on an id at an honest node, a resident under that id whose package test stands was assembled after a birth under the id that came after the eviction | `EvictionOrigin.reassembled_after_eviction`, through `ReceiptLifecycle.no_send_until_birth` | The same | Supplied: `r.registration = .preserve`, for this theorem alone | `Exhibits.EscapeDest.reregistered_unassembled` | `eviction-origin` (`Exhibits.EscapeDest.evicted_unsent`) |
| Every base-path submission: a kernel send of a resident that is not Escape-role, either a hot spend or a claw-back record, a claw-back's transaction a `Checked` member's with `NoChange` | `EvictionOrigin.clawback_submitted` (`EvictionOrigin.base_origin`, then `EscapeDest.layer_strong` at the send's state) | The same | `EscapeDest.clawback_submitted`'s, over section 30's run. Supplied: `RungIngress.CheckedTrace` of the run's federation steps (`ReceiptQuota.fedT`) with one context; `Kernel.Reauth.beforeSend`; `Classification.current = .required`, inside the conclusion | `Exhibits.EscapeDest.clawback_after_eviction` | `escape-dest-change` (section 38) |

**What the origin says, and how it differs from `Lifecycle.base_origin`'s.** `EvictionOrigin.Assembled` is
`ClassAssembly.Assembled` with two differences. The class check at the assembly is `ReceiptLifecycle.candOk`, over the
layer's possession, since that is what the layer's admission reads (section 30); off the quiet subdomain nothing ties it
to `ClassAssembly.candOk`. And it adds that the record stood at every state since the assembly, which an eviction makes
worth saying: without it, an assembly before an eviction would be as good an origin as one after. At each of those
states it says that some record has the id, transaction and pair with its package test standing, and nothing else of it.

**An eviction, and a registration after it.** An eviction removes records and leaves every other as it was, and a
registration births its records with no package test (`Kernel.born`), so neither gives a record a package test. A claw-back
evicted at a node can be registered again there under the same id: section 30's re-registration bound leaves a
claw-back outside (`ReceiptLifecycle.reregister_refused`), and nothing here bounds it. What is proved is that the new
record must be assembled again, against the class check at that state, before it is sent.

**The premises, each supplied.** Those of `EscapeDest.clawback_submitted` (section 38), less the quiet subdomain that
`EscapeDest.clawback_submitted_quiet` adds: `RungIngress.CheckedTrace` with one check context, `Kernel.Reauth.beforeSend`
and, inside the conclusion, `Classification.current = .required`. None is derived here, and none is new.

**Exhibits.** In `BtcPolicy.Exhibits.EscapeDest`, on runs of section 30's layer from `ReceiptLifecycle.Fresh`, with
section 38's rule values and configuration written out, so that no workflow flip of a `current` value reaches them.
- `Exhibits.EscapeDest.clawback_run_evicts`: nodes 1 and 2 take a checked claw-back and fire, and node 1, with node 2's
  partial, assembles it and does not send it. A partial made with a copied key reaches node 1 at wall 301, past the
  claw-back's signed expiry of 300, and node 1's lookup evicts the claw-back. Node 1 then takes the same claw-back
  again, which births a new record under the same id, at wall 120, earlier than the eviction's, with its HotClock not
  running back; it fires, node 2's partial reaches it again, and it assembles and sends. The earlier wall is needed: a
  claw-back's window closes no later than its signed expiry (`Kernel.clawbackBorn`). The run is legal and checked;
  exactly one step evicts; before it node 1's record of the claw-back has its package test standing, after it node 1
  holds no record and has submitted nothing, the new record has no package test until the second assembly, and the one
  submission is the claw-back. The run is not quiet, so
  `EscapeDest.clawback_submitted_quiet` does not apply to it, and the send is in no quiet prefix.
  `Exhibits.EscapeDest.clawback_after_eviction` applies `EvictionOrigin.clawback_submitted` there.
- `Exhibits.EscapeDest.reregistered_unassembled`: the same run without the second assembly is legal, and the send
  submits nothing.

**Control.** One new, `eviction-origin` in `tools/check_retained_controls.py`, run after its `escape-dest-change` entry.
It flips `EvictionOrigin.currentEvict` to its deliberately broken twin `keeps`, an evicting delivery that stores the
partial and removes nothing, and requires exactly `Exhibits.EscapeDest.evicted_unsent` to be decided false: on the run
above up to the eviction, node 1's send after it of the claw-back it assembled before it. Under the value as it stands
that run is the layer's (`Exhibits.EscapeDest.runEvict_removes`) and the send submits nothing; under the twin it submits
the claw-back (`Exhibits.EscapeDest.keeps_submits`). So the control is red for an eviction that leaves its record in
place, what `EvictionOrigin.reassembled_after_eviction` rests on; the second assembly after a registration is
`Exhibits.EscapeDest.reregistered_unassembled`'s. The twin is not a historical value and not current behaviour. The
general theorems read neither value.

**Not carried.**
- Threshold safety on section 30's run off its quiet subdomain, which section 36 names: `Threshold.law` rests on results
  over `Federation.Execution` and `Kernel.Execution` (`Federation.no_exposed_authorization`,
  `Kernel.openProvenance_execution`), and the federation history of a run with an evicting delivery is neither.
- What section 38 lists and this section does not change: the Escape half under `Kernel.Registration.rebirth`; the
  readings by definition; ownership and value of the inputs; transaction bytes and signatures.
- The claw-back log's expiry and retry, and any bound on registering an evicted claw-back again.

## Counterexamples that must stay counterexamples

Later work adds beside these and changes no definition that would make one stop proving. A composed
model that cannot reproduce one records the obstruction beside it.

| Declaration | What it keeps false |
| --- | --- |
| `Exhibits.EarlierRelease.later_freeze_preserves_prior_quorum`, `Exhibits.EarlierRelease.cutoff_is_strictly_weaker` | That a cutoff-only premise, a later freeze or a new commitment id bounds earlier authority |
| `Exhibits.ReleaseKernel.exposure_key_exhibit`, `Exhibits.ReleaseKernel.no_resident_release_does_not_mean_safe` | That a commitment-keyed or node-local history bounds authority |
| `Exhibits.ReleaseKernel.exposure_without_receivePartial_is_not_held`, `Exhibits.EarlierRelease.exposure_without_possession` | That exposed authority is possession |
| `Authority.input_zero_insufficient`, `Exhibits.EarlierRelease.possession_without_complete_authorization` | That a threshold at input 0 authorizes a transaction with more inputs |
| `Exhibits.EarlierRelease.deleted_candidate_retains_authority` | That deleting a candidate removes the authority it released |
| `Exhibits.Provenance.holder_bypass_releases_without_provenance` | That a release with no holder decision meets the provenance property |
| `Ledger.rerun_exceeds_cap`, `Ledger.f61_per_spend_conclusion_false` | The withdrawn re-test and the per-spend reading |
| `Exhibits.HotLedger.adr0014_refutes_completion_bound`, `Exhibits.HotLedger.f63_exposure_outlives_the_charges` | That admission accounting bounds completion or later authority |
| The negative SILENCE exhibits of section 4 | That each leak, or a run without the dropped premise, stays silent |
| `Exhibits.Cohort.matured_hold_releases`, `Exhibits.Cohort.undelivered_cohort_releases`, `Exhibits.Cohort.extracted_member_signs`, `Exhibits.Cohort.hold_unchecked_releases` | That a cohort blocks quorum without its timing, its count, its unextracted keys or the HotClock check |
| `Exhibits.late_selection_admits_both`, `Exhibits.cross_node_admits_both`, `Exhibits.Sweep.different_selected_sets` | That the single-sweep bound is federation-wide |
| `Exhibits.Sweep.insufficient_possession` | That the kernel's package test, read at input 0, is possession on every input |
| `Exhibits.Sweep.ancestry_moves_before_send` | That an ancestry check passed at assembly still holds at the send |
| `Package.twin_refused_with_plainRead` | That a plain read admits a replacement |
| `Exhibits.Settlement.mempool_sighting_evicted_with_withdrawn`, `Exhibits.Settlement.reorg_after_settlement_with_withdrawn` | That defeat read off the defeating transaction's presence survives its eviction or a reorganization |
| `Exhibits.Settlement.mempool_settlement_refunds_with_withdrawn` | That a mempool-only settlement may refund a reservation |
| `Exhibits.Settlement.late_confirmed_deposit` | That coverage checked at an assembly covers a deposit confirmed before the send |
| `Exhibits.Ingress.collision_breaks_binding` | That checking each request separates a spend's message from an Escape's without a collision-free identity |
| `Exhibits.Lifetime.preflight_race_without_marker`, `Exhibits.Lifetime.release_before_hold_admits_refresh` | That subordination read from the pending log alone, or a marker released before the registration hold, keeps a refresh off the Escape's input during a spend's preflight |
| `Exhibits.Lifetime.release_kept_at_refused_registration`, `Exhibits.Lifetime.unwind_by_commitment_drops_earlier_charge` | That a refused registration may keep its check's release, or unwind by commitment, and leave every charge in place |
| `Exhibits.Admission.retry_not_fresh`, `Exhibits.Admission.refunded_not_counted`, `Exhibits.Admission.backward_clock_uncounts` | That an admitted acceptance inside a node's interval is counted at its cut whether or not it placed the reservation, the reservation was refunded, or a later sample passed the cut's |
| `Exhibits.Admission.collision_splits_amount` | That checking every acceptance gives one amount per commitment without a collision-free commitment id |
| `Exhibits.HotAdmission.old_count_breaks_bound`, `Exhibits.HotAdmission.pruneOnly_breaks_bound`, `Exhibits.HotAdmission.ledgerless_counts_evicted` | That a count read off the run without the receipt's eviction, or with prune passes alone, bounds the admitted outflow of a run with evictions |
| `Progress.f13_starved`, `Exhibits.Progress.f13_starved_run`, `Progress.f13_postponed` | That the delay before Lockdown at `T` has a bound, under an unfair lock or under eventual service |
| `Exhibits.Progress.alternating_samples_never_latch` | That bounded driver service latches without the comparison holding at the driver's samples |
| `Progress.f3_blackhole`, `Exhibits.Progress.f3_no_arming_run`, `Exhibits.Progress.f3_outlasts_expiry` | That a scheduling premise repairs the freshness outage |
| `Progress.f4_no_arming`, `Exhibits.Progress.f4_no_arming_run`, `Progress.f4_log_outage` | That a scheduling premise repairs an unrelated high-water latch |
| `Progress.eventual_misses_any_expiry`, `Progress.service_without_stable_enabling` | That eventual service gives delivery before a finite expiry, or that recurring service meets recurring enabling |
| `Exhibits.Feasibility.fragments_infeasible`, `Exhibits.Feasibility.toxic_infeasible`, `Exhibits.Feasibility.deep_chain_infeasible`, `Exhibits.Feasibility.missing_parent_infeasible` | That a bounded request covering enough value always exists |
| `Exhibits.Feasibility.dust_stops_composer_only`, `Exhibits.Feasibility.prior_spend_composer_refuses` | That the composer's refusal means no request exists |
| `Exhibits.Feasibility.omitting_admits_two` | That dropping a coin from the denominator is a harmless repair |
| `Exhibits.Recovery.before_maturity_refused` | That a Recovery spend is possible before a coin's lock has passed, or with the sequence that disables it |
| `Exhibits.Recovery.missing_custody_refused` | That a mature coin is enough without 2 recovery keys, the descriptor and the network |
| `Exhibits.Recovery.lockdown_does_not_restart`, `Exhibits.Recovery.refresh_starts_own_count` | That Lockdown restarts a coin's lock, or that a refresh's output inherits its parent's age |
| `Exhibits.Recovery.reorg_makes_coin_young`, `Exhibits.Recovery.reorg_undoes_inclusion`, `Exhibits.Recovery.reorg_spends_coin` | That maturity or inclusion, once shown, is final |
| `Exhibits.Recovery.classes_stand_alone` | That two of the five failure classes are one |
| `Exhibits.EndToEnd.duress_too_late`, `Exhibits.EndToEnd.copied_keys_defeat`, `Exhibits.EndToEnd.third_signs_alone` | That arming at every node prevents a quorum, or stops every signer |
| `Exhibits.Recovery.submission_outlives_sender`, `Exhibits.Recovery.copy_before_death_stays` | That a sender's death recalls its submission, or that a dead node's key can be copied after |
| `Exhibits.EndToEnd.safe_without_progress`, `Exhibits.EndToEnd.sent_not_included`, `Recovery.no_inclusion_without_service` | That safety carries progress, or that a possible spend is an included one |
| `Exhibits.LedgerSilence.too_late_needs_budget` | That a history built without the Hot ledger is one gate 24 admits |
| `Exhibits.PreRelease.bypass_not_refined` | That every sweep history, releasing whatever the backend shows, is one the pre-release check admits |
| `Exhibits.CommonRun.old_history_not_refined` | That section 10's history, releasing before any read, is one the pre-release check admits |
| `Exhibits.Coinbase.later_read_refuses` | That the composer's additional check, passed at one read, is the node's coverage at another |
| `Exhibits.Coinbase.later_coinbase_no_bound`, `Exhibits.Coinbase.stalled_chain_no_progress` | That the reported maturity height bounds how long a spend can be refused, or that waiting reaches it |
| `Exhibits.Possession.starved`, `Exhibits.Possession.lost`, `Exhibits.Possession.lost_early` | That a release reaches a receiver's possession without its delivery being served, or that possession outlives the receiver's candidate |
| `Exhibits.Ladder.tops_out` | That the selected rung pays the fee a pressure reading asks for |
| `Exhibits.Ladder.possession_not_inventory`, `Exhibits.Ladder.split_across_rungs` | That a quorum in the inventory, or signatures pooled across rungs, lets a node finalize |
| `Exhibits.Lifecycle.resend_after_eviction`, `Exhibits.Lifecycle.stale_tuple_refused`, `Exhibits.Lifecycle.fresh_after_prune`, `Exhibits.Lifecycle.reorg_resend` | That a historical rung assembly is permission to send in a later pass or registration |
| `Exhibits.Lifecycle.kernel_escape_refused` | That the classed run's kernel send never marks a selected Escape broadcast |
| `Exhibits.ReleaseQuota.base_separate` | That the base's release meets `SPN-38`'s quota on a run whose fire pass binds no account: since `bps-xmq1.2` it is stated on `RungRelease`'s run, and `LadderRelease`'s run meters the base (section 26) |
| `Exhibits.ReleaseQuota.shared_peer` | That an account kept per candidate bounds the rows one pass sends to the same peers, `NCH-15`'s shared rate |
| `Exhibits.ReceiptLifecycle.eviction_refuses_send` | That the lifecycle run, whose delivery never evicts, refuses a send on a permit from before an eviction, or stops counting the evicted candidate's partials toward its quorum: on the same steps it admits the send and counts the partial, where the layer with the expiry-aware receipt refuses the send and keeps no record at the node (section 30) |
| `Exhibits.ReceiptPossession.layer_starved`, `Exhibits.ReceiptPossession.layer_expired_first`, `Exhibits.ReceiptPossession.layer_evicted_after`, `Exhibits.ReceiptPossession.layer_pruned_after`, `Exhibits.ReceiptPossession.layer_label_mismatch` | That on the expiry-aware layer a release reaches a receiver's possession without its delivery being served, after the candidate's expiry, or under another variant's label, or that possession outlives an eviction or a prune of the receiver's candidate; exposure is not possession (section 33) |
| `Exhibits.Threshold.exception_real` | That the threshold-safety law holds without its exception: after an honest node's normal opening the target reaches a quorum among the parts and is submitted (section 36) |
| `Exhibits.Threshold.bound_dropped`, `Exhibits.Threshold.escape_outside_scope`, `Exhibits.Threshold.escape_submitted_unopened`, `Exhibits.Threshold.unchecked_clawback` | That the law's count, or its submission half, holds with `t` copied keys, for an escape-class transaction, or without checked ingress (section 36) |
| `Exhibits.Threshold.copied_short_of_quorum` | That a quorum held in one honest node's possession, its own signature included, is a quorum among the partials that left nodes (section 36) |

## Proposed proofs and their non-vacuity examples

| Proposed result | Premise it takes over | Non-vacuity example it owes |
| --- | --- | --- |
| Honest projection is a `Kernel.Execution`, proved as `Federation.project_execution` | `hx` | `Exhibits.Composition.ordinary_run`, with `Exhibits.Composition.forged_relay_refused` on the other side |
| Derived `Kernel.HonestExposureProvenance`, proved as `Federation.honest_exposure_provenance` | `honestExposure`, honest rows | `Exhibits.Composition.authorized_provenance`, a run with nonempty honest target rows, which `Exhibits.Provenance.repeated_exposure_has_no_quorum` lacks |
| Linked earlier-release history, proved as `Exhibits.EarlierRelease.linked_preserves_prior_quorum` | The assembled `Exhibits.EarlierRelease.inventory` | That history, or the recorded obstruction instead of a proof |
| Hold-protected cohort, proved as `Federation.cohort_no_exposed_quorum` | `noNormal` and `bound`, for one target | `Exhibits.Cohort.cohort_blocks_quorum`, an earlier normal opening the Hold blocks, with a failing sibling per condition |
| Per-input authorization, proved as `Authority.normal_iff`, with `Authority.exposed_refines` and `Authority.held_refines` on one input | One input, one rung | `Exhibits.EveryInput.different_subsets_authorize`, hand-seeded; `Exhibits.EarlierRelease.linked_authorization`, on a composed run |
| Checked ingress, proved as `Ingress.accepted_validates`, `Ingress.one_amount_per_commitment` and `Ingress.hot_binding` | `accept` inputs, `hamt` at the candidates, the non-hot exclusion | `Exhibits.Ingress.checked_pair` and `Exhibits.Ingress.copies_reserve_alike`; `Exhibits.Ingress.checked_binding`, a run with honest rows of both classes; `Exhibits.Ingress.malformed_refused`, `Exhibits.Ingress.final_rung_refuses_group` and `Exhibits.Ingress.staged_duress_opens_nothing` |
| Ingress lifetime seams, proved as `Lifetime.refresh_subordinated_in_preflight`, `Lifetime.hold_logs_spend`, `Lifetime.hold_refusal_keeps_charges` and `Lifetime.hold_admitted_charges` | The registration hold as one transition, now named with the other sections in `Lifetime.Section.frame` (`Lifetime.step_frame`). Premises kept: `Lifetime.Subordination.pendingAndMarker` for the subordination result; an admitted, fresh pair and `Kernel.PendingSource.record` for the handoff; `Ledger.Release.acceptedAdmission` for the refusal results | `Exhibits.Lifetime.preflight_race_subordinated`, `Exhibits.Lifetime.panic_exit_releases`, `Exhibits.Lifetime.marker_hands_off` and `Exhibits.Lifetime.registration_refusals_keep_charges`; failing: `Exhibits.Lifetime.stuck_marker_subordinates`, `Exhibits.Lifetime.preflight_race_without_marker`, `Exhibits.Lifetime.release_before_hold_admits_refresh`, `Exhibits.Lifetime.release_kept_at_refused_registration` and `Exhibits.Lifetime.unwind_by_commitment_drops_earlier_charge` |
| Composed sweep, proved as `Sweep.assembled_of_packageOk`, `Sweep.submitted_in_order` and `Sweep.single_sweep_needs_common_floor`, with `Sweep.lift_unassembled` | `h₁`, `h₂`, `snap`, `mem`, `authorized`, the `Package.validate` link. Premises kept: `hpct`, `hS`, `hf₁`, `hf₂`, `hconserve`; the re-authorization before the send (`Kernel.Reauth`) for the order | `Exhibits.Sweep.successful_sweep`; failing: `Exhibits.Sweep.armed_without_eligible_escape`, `Exhibits.Sweep.insufficient_possession`, `Exhibits.Sweep.inadmissible_beside_admissible`, `Exhibits.Sweep.ancestry_moves_before_assembly`, `Exhibits.Sweep.ancestry_moves_before_send`, `Exhibits.Sweep.different_selected_sets` and `Exhibits.Sweep.stale_assembly_not_sent` |
| Chain observation in the sweep, proved as `Settlement.settlement_shown`, `Settlement.settlement_refunds_nothing`, `Settlement.exposure_persists` and `Settlement.defeat_persists`, with `Settlement.to_sweep` | The kernel's chain view at each step, now read off the acting node's latest observation (`Settlement.readOk`), an instant the truth has been (`Settlement.observed_was_truth`). Premises kept: repaired registration, the terminal flag, an honest node and the id resident throughout, for `Settlement.defeat_persists`; `Ledger.Settlement.retainOnMempool` and `Ledger.Release.acceptedAdmission` for the refund result; no inclusion or chain-progress premise, since no theorem concludes a confirmation | `Exhibits.Settlement.successful_sweep_observed`, `Exhibits.Settlement.mempool_sighting_evicted`, `Exhibits.Settlement.reorg_after_settlement`, `Exhibits.Settlement.reorg_keeps_exposure`; failing: `Exhibits.Settlement.conflicting_confirmed_spend`, `Exhibits.Settlement.late_confirmed_deposit`, and the three withdrawn runs listed above |
| Federation SILENCE under one fixed schedule, proved as `FedSilence.fed_silence` and `FedSilence.fed_silence_fresh`, over ledgered runs that are federation executions (`FedSilence.lrun_execution`) | The shared trace's peer relays and partials, produced by the composed run from a `Federation.Fresh` start. Premises kept: the six rule and marker values, `FedSilence.FCoupled` and `FedSilence.FInv` (discharged at `Federation.Fresh` with the sweep flags clear), the stop at `Silence.wfEvent`, and a schedule fixed in advance | `Exhibits.FedSilence.fed_run_silent`, 18 of 19 steps with relays and partials delivered and both nodes armed in one family, and `Exhibits.FedSilence.fed_horizon_is_where_the_runs_part`; failing: the five federation leaks of section 4 |
| Federation SILENCE against an adaptive observer, proved as `FedSilence.fed_silence_adaptive` and `FedSilence.fed_silence_adaptive_fresh`, with `FedSilence.awalk_walk` | The schedule fixed in advance: each run's next step is picked by one `FedSilence.Observer` from the observations that run has emitted, a function of that history alone by its type. Premises kept: those of the fixed-schedule row | `Exhibits.FedSilence.adaptive_run_silent`, an observer that branches on the partial inventory and selects the 18-step walk of `Exhibits.FedSilence.fed_run_silent`; failing: `Exhibits.FedSilence.hidden_state_reader_leaks` |
| Federation SILENCE per destination, proved as `FedSilence.fed_silence` and its siblings over `FedSilence.FObs` with addressed and delivered frames (`FedSilence.sent`, `FedSilence.received`), and `FedSilence.frame_preimage_length` with `Envelope.preimage_length` | That a peer message's destinations are an environment input. Premises kept: those of the fixed-schedule row, and one manifest peer list in both runs. Not derived: a payload's length or bytes, the JSON envelope, randomized nonces and signatures, transmission attempts | `Exhibits.FedSilence.fed_frames_per_destination`, the 18-step walk addressing every relay and partial to both other peers, node 3 included, and `Exhibits.FedSilence.fed_refund_run_silent`; failing: `Exhibits.FedSilence.fed_duress_route_leaks`, `Exhibits.FedSilence.fed_duress_refund_leaks`, `Exhibits.FedSilence.fed_horizon_frames`, `Exhibits.FedSilence.equal_frames_unequal_bytes` |
| Federation SILENCE over the expiry-aware receipt, proved as `ExpirySilence.xfed_silence`, `ExpirySilence.xfed_silence_fresh`, `ExpirySilence.xfed_silence_adaptive` and `ExpirySilence.xfed_silence_adaptive_fresh`, with `ExpirySilence.xwalk_walk` | A receipt that stores every delivered partial and answers nothing: the lookup, eviction, answer and refund are now derived from the coupling inside the horizon (`ExpirySilence.deliver_pub`). Premises kept: those of the fixed-schedule and adaptive rows, the receipt's sample being the common schedule's | `Exhibits.ExpirySilence.eviction_silent` and `Exhibits.ExpirySilence.exemption_silent`, with `Exhibits.ExpirySilence.eviction_horizon`; failing: `Exhibits.ExpirySilence.armed_only_exemption_leaks` |
| Federation admission, proved as `Admission.fed_bridge`, with `Admission.led_le_cap`, `Admission.one_amount` and `Admission.cohort_count` | `hinv`, `hamt`, `hcohort`, at the honest nodes' cuts of a ledgered run. Premises kept: `hnd`, `hval`, `hs`, `hr`, empty start ledgers, `Ingress.CheckedTrace`, a collision-free commitment id, `hclock`, and `q` distinct honest nodes at which each spend is `Admission.Counted` | `Exhibits.Admission.admission_bound_derived`; failing: `Exhibits.Admission.collision_splits_amount`, `Exhibits.Admission.seeded_ledger_breaks_premises`, `Exhibits.Admission.refunded_not_counted`, `Exhibits.Admission.retry_not_fresh`, `Exhibits.Admission.backward_clock_uncounts` |
| Progress under named profiles, proved as `Progress.latch_within_of_read`, `Progress.latch_within`, `Progress.received_within`, `Progress.armed_within`, `Progress.submitted_within` and `Progress.settled_within`, with `Progress.delayed_node_frozen` for the hot partial | None taken over: each takes a service profile and an enabling premise, both new and both named. Safety results take neither | `Exhibits.Progress.goals_are_separate`, `Exhibits.Progress.bounded_service_latches`, `Exhibits.Progress.received_and_armed_inhabited`, `Exhibits.Progress.submitted_inhabited`, `Exhibits.Progress.settled_inhabited`, `Exhibits.Progress.read_past_survives_backward_wall`; failing: section 8's counterexamples |
| Fast-exit feasibility, proved as `Feasibility.feasible_iff_best`, `Feasibility.compose_bounded` and `Feasibility.Vault.no_request_of_value_bound`, with `Feasibility.no_submission_of_uncovered` | Coverage and ancestry verdicts at each read, now reached from named size and topology assumptions | `Exhibits.Feasibility.feasible_constructed` beside a state with no bounded request for each of `F1`, `F2` and `F48` |
| Recovery composition, proved as `Recovery.publish_iff`, `Recovery.included_origin` and `Recovery.age_moves_only_by_chain`, with `Recovery.mem_failures` | Each coin's maturity, now read from its own chain history. Premises kept: custody, a supplied input; the descriptor and network (`OPS-23`); inclusion, an environment move | `Exhibits.Recovery.mature_with_custody_included`, beside `Exhibits.Recovery.before_maturity_refused` and `Exhibits.Recovery.missing_custody_refused` |
| Pre-release authorization, proved as `PreRelease.release_origin`, `PreRelease.inventory_provenance` and `PreRelease.no_premature_exposure`, with `PreRelease.execution_iff` and `PreRelease.lift_safety` | The fire pass's release regardless of the backend, now gated per candidate by the verdict the acting node computes from its latest observation and history. Premises kept: the observed instant's freshness, each transaction's legacy length and outpoint values, the ladder beyond the base | `Exhibits.PreRelease.base_sweep`, beside a failure per check (`Exhibits.PreRelease.coverage_at_bound`, `Exhibits.PreRelease.fee_at_max_vsize`, `Exhibits.PreRelease.missing_prevout_withholds`) and `Exhibits.PreRelease.bypass_not_refined` |
| Pre-release authorization on the composed run, proved as `Recovery.to_prerelease` and `Recovery.no_premature_exposure`, with `PreRelease.failingAt_pub` | Section 10's release before any read, now gated per candidate on the composed run, custody, death, latch and Recovery steps beside it. Premises kept: those of section 13; for SILENCE, one instant and one authorized set in both families | `Exhibits.CommonRun.coerced_refined` and `Exhibits.CommonRun.ordinary_refined`, beside `Exhibits.CommonRun.unusable_refined`, `Exhibits.CommonRun.prior_exposure_survives` and `Exhibits.CommonRun.old_history_not_refined` |
| Pre-release authorization over the ladder, proved as `Ladder.select_sound`, `Ladder.inventory_provenance`, `Ladder.refused_not_released` and `Ladder.common_base_fallback`, with `Ladder.verdict_one_rung` | Section 13's base-only verdict, now over the optional ladder, with the latch, `SPN-38`'s cursor and finalization from possession. Premises kept: the reads, supplied per pass and not bound to the composed run; `CHN-16`'s relations between rungs; for the fallback, the base's quorum in the finalizing node's possession | `Exhibits.Ladder.valid_ladder`, `Exhibits.Ladder.passes_progress` and `Exhibits.Ladder.stripped_fallback`, beside `Exhibits.Ladder.refusal_ladder`, `Exhibits.Ladder.latched_inadmissible`, `Exhibits.Ladder.refused_inside_prefix` and `Exhibits.Ladder.user_sig_mismatch` |
| The extensions on the composed run, proved as `Assembly.of_composed`, `Assembly.composed_submitted`, `Ladder.fire_withholds`, `Ladder.fire_release` and `Assembly.guard_pub` | The ladder's reads, the class checks and the composer's instants, each supplied per call; now the composed run's own. Premises kept: the median reading and retained rungs; the check's guards equal to the run's; the backend's package verdict; rung releases on the composed run from an unchecked list, which the refinement admits only when empty; for SILENCE, one instant, authorized set, claw-back list and possession in both families | `Exhibits.Integrated.ladder_on_run`, `Exhibits.Integrated.immature_then_accepted` and `Exhibits.Integrated.common_assembled`, beside the unusable history's refused assembly and the refusals in `Exhibits.Integrated.immature_then_accepted` |
