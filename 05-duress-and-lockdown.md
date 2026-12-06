# 05 — Duress and Lockdown

The two-track duress machine: how a duress PIN silently records an intent, how the federation
commits the arm once `t` members hold the Carrier, what the freeze suppresses, how `T` is
computed, why Lockdown at `T` is unconditional, and how the best-effort sweep selects and fires
its fee rung. `ADR-0012` is the decision record and its "Accepted residuals" section is the
honest boundary; this document is the requirement set.

## The two tracks

**DUR-1** Every observable a node emits MUST be identical between a normal-PIN and a duress-PIN
request across: response bytes, response timing class, `/events`, `/healthz`, `/pending`, peer
message shapes and sizes, lock counts, allocation counts, candidate visits and store-lock hold time.
**SILENCE** is the invariant most easily lost to one innocuous new field, log line, counter or
metric; the rule for extending any surface is that if a pre-`T` duress carrier can change a value,
the value does not belong there. Silence is claimed against an adversary holding the coordinator and
the physical scene but no node, subject to `SEC-10`'s "release-history premise" and "digest
premise"; a node sees the PIN, and a holder of a digest copy can test one, as can the holder of
another vault's coordinator auth key where either PIN is also enrolled there (`SEC-10`).
`BtcPolicy.Silence.silence` carries part of this silence clause in the formal model: for one node,
two enrolment tables and one input trace shared by both runs, the two runs started from initial
states related by `BtcPolicy.Silence.Coupled`, each satisfying the model invariant
`BtcPolicy.Silence.NodeInv` at its own time ratchet, emit equal observer projections
`BtcPolicy.Silence.Obs` at every step of `BtcPolicy.Silence.obsPair`, for every configuration and
ledger guard. Its marker and rule premises, held by `BtcPolicy.Silence.current` and
`BtcPolicy.Kernel.current`, are the marker keyed on the pin-uniform condition (`DUR-5`) rather than
the arm bit (`DEF-12`); unconditional traversal (`DUR-20`); dynamic `T` (`DUR-14`); registration
preserving residents (`SPN-32`); and the time ratchet (`DUR-7`) read by a hot window's close
(`SPN-38`) and the deadline driver. The walk stops when either entering state fails
`BtcPolicy.Silence.preHorizon`, or `BtcPolicy.Silence.wfEvent` rejects the event. Its admitted
request shape is a non-hot Escape and no incoming window-close values. The horizon admits an unarmed
state or a driver's sample strictly below that state's current `T`, at `max(ratchet, effective)`
under the stated driver premise. No premise is taken on the trace's samples.
`BtcPolicy.Silence.silence_initial`, under the same marker and rule premises, proves equality along
that walk for every state admitted by `BtcPolicy.Kernel.Reachable.init` with its sweep flag clear,
taken in both runs: the node is not armed and holds no candidate and no Carrier. Thus the coupling
and model-invariant premises narrow none of those same-state starts with the sweep flag clear. The
observer projection carries the response by commitment and recorded instants or refusal code, the
pending listing, the Lockdown latch, the confirmation marker, the ordered effects and the ordered
work. Before any step, `BtcPolicy.Silence.pending_pub` and `BtcPolicy.Silence.pub_lockedDown` prove
the pending listing and the Lockdown latch equal across coupled initial states, from their coupling
alone, whatever the horizon. Where that walk stops at the trace's first step, the projection
`BtcPolicy.Silence.obsOf_eq` proves equal from the given initial states when each satisfies
`BtcPolicy.Silence.NodeInv` at its own time ratchet, under the marker, traversal and time-ratchet
premises above when both are inside the concealment horizon, the confirmation marker
`BtcPolicy.Silence.markerOf_pub` proves equal from them under the marker premise, and the response
`BtcPolicy.Silence.respond_pub` proves equal from their coupling alone, each of the last two
whatever the horizon. For coupled initial states, `BtcPolicy.Silence.silence`'s premises reach only
states that each satisfy `BtcPolicy.Silence.NodeInv` at its own time ratchet, and
`BtcPolicy.Silence.silence_initial`'s only one state taken in both runs whose node
`BtcPolicy.Kernel.Reachable.init` admits with its sweep flag clear, with any ledger and any exposure
history. From coupled initial states outside both, for example one state
`BtcPolicy.Kernel.Reachable.init` admits with its sweep flag set, taken in both runs, which fails
`BtcPolicy.Silence.NodeInv`, at the trace's first step the confirmation marker
`BtcPolicy.Silence.markerOf_pub` proves equal under the marker premise and the response
`BtcPolicy.Silence.respond_pub` proves equal from their coupling alone, both whatever the horizon.
`BtcPolicy.FedSilence.fed_silence` carries the per-node relation over a federation's composed run
under one schedule both runs take, in which only the enrolment tables differ: under the marker and
rule premises above, from two federation states related by `BtcPolicy.FedSilence.FCoupled`, each
with `BtcPolicy.Silence.NodeInv` at every honest node at its own time ratchet, the two runs emit
equal `BtcPolicy.FedSilence.FObs` at every step of `BtcPolicy.FedSilence.walk`, which stops at the
first step that is not admitted or whose acting node, in either run, fails
`BtcPolicy.Silence.preHorizon` or `BtcPolicy.Silence.wfEvent`. That observation is the acting node's
`BtcPolicy.Silence.Obs`; each message the step addresses, by sender, destination and body shape, one
per peer on a manifest peer list that both runs share; the message a delivery hands to its node; and
the relay and partial inventories. `BtcPolicy.FedSilence.fed_silence_fresh` discharges the coupling
and model-invariant premises at every `BtcPolicy.Federation.Fresh` state with the honest nodes'
sweep flags clear, and `BtcPolicy.FedSilence.fed_silence_adaptive_fresh` lets each run's next step be
chosen from that run's own observations. For a peer message these give equal shapes, not equal
bytes: `BtcPolicy.FedSilence.frame_preimage_length` makes a message's envelope preimage a fixed width
plus its payload's length, and no theorem derives a payload's length or a message's bytes.
No theorem carries the rest of this silence clause. For example, no theorem carries this silence
clause across response bytes, the bytes of the `/pending` and `/healthz` bodies, response timing
class, `/events`, the other `/healthz` fields, peer message sizes and bytes, a message's
transmission attempts, lock counts, allocation counts or store-lock hold time, or across a step the
formal kernel has no event for, such as a refresh's ingress (`SPN-48`) or the deadline driver's pass,
or across anything after such a step in a run. A
claw-back's post-check registration is inside the walk: `BtcPolicy.Silence.respond` answers it from
`BtcPolicy.ClawbackIngress.verdict`, `BtcPolicy.Silence.respond_clawback_pub` shows that answer reads no
arm state, and under the entry target as it stands `BtcPolicy.Silence.wfEvent_clawback_escapeRole`
admits every claw-back, so the walk ends there only at admission or at the horizon. The handler's
retained-replay lookup before it (`SPN-50`) is inside `BtcPolicy.ClawHandler.hwalk`, which adds the
claw-back request to the walk's schedule with the same stop: a retained key answers the stored
response and changes no state, and any other request is the registration above, whose acceptance
retains the request's key with the commitment's first `Accepted`. Under the premises of
`BtcPolicy.FedSilence.fed_silence_adaptive_fresh` and one acceptance log for both runs,
`BtcPolicy.ClawHandler.hfed_silence_adaptive_fresh` gives equal observations at every step of that
walk against an observer; the checks before the lookup, nonce admission, the log's expiry and the
request's relay and re-relay stay outside, and the stored response is compared in structured form,
not as bytes. A
copy of fewer than `t` node keys that runs no node is not a node, and the
claim covers its holder when the adversary also holds no record of either PIN from any source. Such
a record is excluded whatever its source, because "Two PINs are enrolled per vault" (`MAN-20`) and
its holder can compare either one with the PIN offered at the wrench. A key copy is one source: a
spend request "carries the plaintext PIN" (`OPS-50`), and the transport mechanism is not chosen
(`F37`); under "onion addresses derived from node key material" (`OPS-51`), a copy can answer as its
node before the wrench and collect the normal PIN. The keys carry no PIN digest: a node's key "is
derived in RAM at startup" from a preimage (`MAN-15`), while its `node-<id>.toml` "carries both PIN
digests" (`MAN-33`); a copy taken from a running node host can come with that file, and its holder
is then outside the "digest premise" (`SEC-10`). What the copy can receive in its node's place
includes a relay, which carries "the coordinator's bytes verbatim, PIN included" (`NCH-27`): before
the wrench that is the route just named, and from the wrench on that adversary holds those bytes
already. It can also receive a peer's partial signature (`NCH-1`), whose payload names its candidate
and its `spend_purpose` (`NCH-23`). `BtcPolicy.Silence` is per node, as formalized by
`BtcPolicy.Silence.silence` under the marker and rule premises above with two enrolment tables over
one shared input trace: under its theorem's premises (coupled initial states, `NodeInv`
(`BtcPolicy.Silence.NodeInv` at each state's own time ratchet), its rule premises), at every step of
the prefix on which both entering states are inside the concealment horizon and `wfEvent`
(`BtcPolicy.Silence.wfEvent`) admits the request shape, the partials the node queues are equal
across the two runs in message, input, class and commitment, though not as bytes; "a peer's relays"
are inputs it takes as equal, not a result. That a key copy learns nothing more is argued here, not
proved.

**DUR-2** Duress is two independent tracks. The **safety track** — freeze hot-class
finalization, then Lockdown at `T` — is keyed on the duress PIN alone plus `t`-of-`n`
confirmation, and depends on no chain view, balance, mempool, coverage or fee judgment. The
**sweep track** — combine and broadcast the pre-signed Escape at `T` — is best-effort, and every
admissibility check it performs is a fire-time check that can fail without touching the safety
track.

**DUR-3** Arming and Lockdown MUST take no transaction class, no coverage, no feerate and no
package-acceptance input. Coverage, feerate and mempool acceptance are fire-time sweep checks
and MUST NEVER be arm gates: a chain-view-dependent arm splits the armed set across nodes whose
backends disagree, and an unarmed sub-quorum then finalizes the coerced spend.

## Intent, confirmation, and the arm

**DUR-4** At ingress (`SPN-5` gate 12) the node MUST record a same-shaped **arm intent** for every
SpendRequest under either PIN, keyed by the Carrier identity, holding: the set of holders (empty
until staged), whether it is ready to propagate, whether its owner is still ruling, its duress bit
(monotonic OR with the constant-time-selected verdict), `first_seen`, its signed expiry `E` and
its monotonic deadline `D` (`NCH-33`), and whether it is committed and locally accepted. The intent
also holds its two commitment ids from the gate 12 lookup of `SPN-23`'s "Binding at the arm hook",
or once `SPN-23` has computed or exactly matched them later, using
`SPN-11`'s “fixed space for two commitment ids and a presence tag”. A refusal at gate 13, 14 or 16
stages the intent with that gate 12 binding, and a matched intent that leaves by the non-staged
exit at gate 15 or 18 retires with it (`SPN-23`). Gate 20a uses
`SPN-23`'s “stage and propagate the bound refused intent”. An intent with no gate 12 match that is
refused before `SPN-23` computes or matches its ids names no pair. The intent write MUST run before the PIN attempt budget is charged, so a
locked-out node records a valid duress intent; the duress bit MUST be set for a refused-but-staged
duress request just as for an accepted one. **Ingress never arms.** The cover overlay of `DUR-10` is rewritten under both
PINs with `arm = false`.

**DUR-5** A **holder** of a Carrier is this node once it has staged the Carrier for propagation
(`SPN-32`), plus each distinct peer whose authenticated relay of the same Carrier this node
receives (`NCH-31`). Receiving a peer's relay proves the peer received and processed the Carrier,
not that it froze or signed. When the holder set reaches `t`, the node MUST run one **pin-uniform
holder decision** under a single store lock: mark the intent committed; write the overlay with
`arm` set to the **pair duress bit**: the OR of this intent's duress bit and those of every
resident intent and retained nonce tombstone (`NCH-40`) naming the same **spend commitment**,
under both PINs. An unbound intent uses only its own duress bit; absent bindings MUST NOT group
unbound intents. Apply this same bit to `sweep_active`, the selected Escape insertion and the
hot-candidate freeze. Only for a Carrier this node accepted, or replayed as accepted under
`SPN-23`, set `holder_quorum_reached` on both members of its pair, which opens their release
gate. Apply `DUR-10`'s Escape selection with the pair duress bit, then retire the Carrier
(`NCH-40`). A refused Carrier MUST NOT open any candidate. A refusal at gate 13, 14 or 16 carries
the binding of `SPN-23`'s "Binding at the arm hook". A gate 20a refusal binds under
`SPN-23`'s “Binding despite history refusal” rule. Gate 21 uses `SPN-21`'s “stage and relay
the gate 21 fail-closed refusal with the canonical pair”. Both bound spend ids participate in
the same pair duress bit even if their own holder decision has yet to run. Each decision MUST perform the
arm write, scan every Hot candidate, and do the applicable set and window work under both PINs.
A normal holder decision
performs the identical scan, overlay write, applicable set insertion and window refresh as its
duress twin with the same local acceptance and pair-binding outcome. The result separates
`committed` (pin-uniform, the only thing production may consume) from `armed` (duress-only, never
exposed). *(Amended 2026-10-02: refused staging grants holder authority to arm, never authority
to open candidates; pair binding follows commitment computation. Pair inheritance, including
nonce-tombstone metadata, decided 2026-10-02 and implemented 2026-10-03: separate Carriers retain
separate intents; staging or accepting a replay never arms by itself. Amended 2026-12-03: a
refusal at gate 13, 14 or 16 is bound by the exact retained lookup at gate 12, and still opens
nothing; a matched request keeps its pair at the non-staged exits at gates 15 and 18
(`SPN-23`).)*

**DUR-6** A receipt for an intent whose `deadline ≤ mono_now` MUST be ignored; one whose
`expiry ≤ now` MUST answer the fixed 30-second retry (`NCH-36`) and change nothing; a sender
already counted, an uncommitted duplicate, or a committed intent MUST be an idempotent no-op. A
new holder is admitted only at attempt time `< E` while `mono_now < D`.

**DUR-7** Once armed, the node MUST enter **Lockdown** at `T` **unconditionally**: no branch, no
chain view, no sweep failure and no further authorization can skip it, and a dedicated deadline
driver attempts it on every 1-second tick with no backend I/O, one lock and one comparison
(`armed ∧ max(ratchet, effective) ≥ T`). Lockdown is a latch that survives for the process lifetime with no reset;
every subsequent spend, refresh and claw-back answers `FRAUD_SUSPECTED` / `lockdown` / `funds
quarantined by policy`, presented as automated fraud prevention and never as "duress PIN used".
Lockdown blocks
NEW signing and MUST NOT block the in-flight Escape combine the sweep needs. The latch is
persisted only as `STO-4`'s extended attribute. Recovery is the only exit for coins no other
permitted Normal-path spend can still move (`SEC-54`); Lockdown revokes no earlier signature.

The **time ratchet** is the greatest effective time this node has read at a holder decision
(`DUR-5`), a refused Carrier's included, or at a hot acceptance, a repeat `SPN-23` accepts included,
under both PINs: at each such event `ratchet ← max(ratchet, effective time of that event)`. Nothing
else moves it — not a fire pass, a prune, a tick of this driver or of the store prune driver, nor a
refused request of any kind — and it is never lowered. Its readers are exactly three: this
driver's comparison, the close of a hot candidate's fire window (`SPN-38`) and the seed of a holder
decision's start (`DUR-13`). No other comparison reads the
ratchet; the samples a fire window's opening and close read are `SPN-38`'s. `DUR-13`'s hot domain
reads a hot candidate's close, and that is `SPN-38`'s comparison, not a fourth reader.
`BtcPolicy.Exhibits.TwoRun.ratchet_moves_only_at_its_events` runs the advancing events, a refused
Carrier's holder decision included, beside a fire pass, a tick, a prune, the refusals in its trace
and an accepted spend that is not hot, none of which moves it.

Formal scope: `BtcPolicy.Kernel.lockdown_preserves_in_flight` proves that, for one
`BtcPolicy.Kernel.firePass`, one `BtcPolicy.Kernel.packageAccepted` call and one
`BtcPolicy.Kernel.send`, for every rule value, environment, world and candidate id, the fire pass's
effects and the candidates it marks released, the package step's candidates and the send's effects
are the same whether `node.lockedDown` is set or clear, with no reachability or unpoisoned-state
premise. Its candidate-list conjunct equates the whole resulting list, including candidates the pass
does not mark released. That is `DUR-7`'s "MUST NOT block the in-flight Escape combine" as carried
by these projections. `BtcPolicy.Progress.step_latW_other` carries it through one `BtcPolicy.Kernel.step` of every
event but an acceptance, a staged refusal and a claw-back. On the expiry-aware lifecycle run with the deadline driver
as a step of each node (`BtcPolicy.Lockdown.Execution`), at every state: `BtcPolicy.Lockdown.admits_ignores_latch`
carries it through the admission of every step, over the same history, and `BtcPolicy.Lockdown.step_ignores_latch`
through the next state of every step of the lifecycle run that is none of those three at any node, every part of it
equal and each node's world equal up to its latch bit; a driver attempt reads the latch it keeps. On that run
`BtcPolicy.Lockdown.latched_refuses` has an acceptance, a staged refusal or a claw-back at a latched node leave that
node's world, the partial inventory and the submissions as they were; the reply's bytes and a Refresh, which has no
kernel event, are outside. `BtcPolicy.Lockdown.latch_origin` has an honest node's latch, on a run from
`BtcPolicy.Lockdown.Fresh` under the driver rule as it stands (`BtcPolicy.Lockdown.currentDriver`), entered only by
that node's attempt with the comparison `BtcPolicy.Progress.driverDue` true or by its fire or ladder pass under
`DUR-9`'s poison rule; that it is entered is `BtcPolicy.Lockdown.latch_of_service`, given an attempt in the history
and `BtcPolicy.Progress.driverDue` true at it, both premises and neither claimed;
`BtcPolicy.Exhibits.ReleaseKernel.armed_escape_can_broadcast` shows the path is nonempty under
`BtcPolicy.Kernel.current`, from `BtcPolicy.Exhibits.ReleaseKernel.w0` on
`BtcPolicy.Exhibits.ReleaseKernel.armedEscapePrefix`, followed by its send at
`BtcPolicy.Exhibits.ReleaseKernel.envFire`; this kernel exhibit has no ledger configuration or
enrolment table. `BtcPolicy.Kernel.lockdown_preserves_in_flight` proves neither the
refusal of new signing nor entry into Lockdown at `T`, and it leaves `DUR-9`'s "a poisoned node MUST
release nothing" in force. It is not runtime conformance or a guarantee that a sweep succeeds or
confirms (`ADR-0023`).

**DUR-8** **The release gate.** No partial signature MAY leave a node before its candidate's
authorized fire event. This gate is the sole authority to export a new partial. `DUR-29` binds
each actual input, rung and alias to its reserved record before queueing or export, and governs
transport of already-authorized rows. Every check that can block arming also
blocks signing at ingress, and a hot partial is released only when the node is NOT armed, with
the freeze bit set over every hot candidate under the same store lock that would release. So an
armed honest node releases no new coerced hot partial. Whether the target transaction can still
reach a quorum depends on its whole release history, not on the arm alone: a partial an honest node
released before it armed is not revoked, and a new commitment over the same transaction revokes no
existing signature authority. Only when no honest node ever opened the target by a normal-PIN
holder decision, under any commitment (the all-history premise of the formal scope below), do its
signatures come from `≤ t − 1` compromised nodes alone, and that is never a signing quorum. Without
that premise, a Hold-protected cohort of at least `n − t + 1` honest nodes whose keys are not
extracted leaves fewer than `t` possible contributors outside it, under the premises of the cohort
scope below; nodes outside the cohort may still release. This coupling, not the holder count, is the safety proof: with
`n = 2t − 1` a set of `t` holders contains as few as one honest member, so `t` receipts cannot
prove `t` honest nodes froze. The count schedules when the commit happens; the gate is what
holds. The gate is symmetric: a SpendRequest pair under EITHER PIN waits for the holder decision
of a Carrier naming it, with the local acceptance authority of `DUR-5` ("only for a Carrier
this node accepted, or replayed as accepted"), before its fire time is release authority, or `t − 1` malicious peers could
withhold receipts, collect a node's released share at fire time, and complete a coerced spend
before the duress carrier confirmed.

Formal scope: `BtcPolicy.Kernel.hot_release_provenance` proves that every hot input-0 release among
the effects of one `BtcPolicy.Kernel.step` from a world reached by `BtcPolicy.Kernel.Execution` in
an execution from the kernel's reachable initial boundary, under the accepted-only opening rule,
`r.refusedOpening = .acceptedOnly` (`DUR-5`), is unarmed and has an earlier normal-PIN holder
decision opening that same commitment and symbolic sighash message, with this node's local
acceptance authority and a clear inherited pair duress bit. The evidence is execution history; it
survives Carrier retirement without granting tombstones authority. `BtcPolicy.Kernel.NormalRelease`
records membership of an earlier `BtcPolicy.Kernel.NormalOpening` in that execution history; the
release-effect membership is the theorem's remaining hypothesis.
`BtcPolicy.Kernel.no_exposed_quorum_without_normal` proves absence of exposed quorum for the target
message at input 0, in one world, over every rule value, signer-history function, compromised-signer
list and candidate, with no reachability hypothesis on that world, conditional on
`BtcPolicy.Kernel.HonestExposureProvenance` for every relevant honest signer's row,
`BtcPolicy.Kernel.NoHonestNormalDecision` across all commitments on that message, and fewer than `t`
distinct compromised signers. The local theorem supplies provenance for this node's hot queue
effects; the cross-signer hypothesis is not proved for arbitrary environment-supplied rows. The
premise also assumes that no honest non-hot row shares the target message; this is message binding
outside the formal layer. The symbolic message is `(tx.id, i)`; this proves neither BIP143 binding
nor full per-input or per-rung finalizability, and is not runtime conformance (`ADR-0023`).

Lifecycle scope: on every run of the lifecycle layer (`BtcPolicy.Lifecycle.Execution`) whose federation steps are
checked by `BtcPolicy.RungIngress.CheckedTrace` with one check context, under `r.refusedOpening = .acceptedOnly` and
`r.reauth = .beforeSend`, with a collision-free transaction identity, `BtcPolicy.Threshold.law` proves, for the
transaction of a well-formed member with a destination output outside the vault and escape descriptors (hot-class or
unclassed), given fewer than `t` distinct extracted keys and, for a hot member, no honest node's normal-PIN opening of
its message under any commitment: no `t` distinct signers on every input among the partials honest nodes queued for
transport and those made under extracted keys, and no honest node submits it. There the message binding is derived,
under the checked ingress and the collision-free identity (`BtcPolicy.Threshold.binding`), and an unclassed member is
never opened (`BtcPolicy.Threshold.unclassed_unopened`). Without the bound on the extracted keys and without the
opening premise, on the same runs under the same two rule values, checked ingress, identity and scope,
`BtcPolicy.Threshold.submitted_opened` has every submission of such a transaction made by an honest node with a normal
opening of its message in that node's history; the record named below gives each of these theorems its own premises.
Possession
at one node, signatures that never left a node, refresh ingress and the expiry-aware run off its quiet subdomain are
outside; section 36 of the [proof-boundaries record](docs/research/proof-boundaries.md) lists what is not carried.

Research boundary: `BtcPolicy.Kernel.NoHonestNormalSince` weakens all-history absence to
absence of normal openings at or after an effective-sample cutoff, across every commitment.
`BtcPolicy.Kernel.no_normal_implies_no_normal_since` proves the implication, and
`BtcPolicy.Exhibits.EarlierRelease.cutoff_is_strictly_weaker` witnesses the non-converse.
`BtcPolicy.Exhibits.EarlierRelease.later_freeze_preserves_prior_quorum` refutes the quorum
conclusion under that weaker premise: two honest earlier releases and one compromised signer
suffice in a 3-of-5 inventory, even after all four honest nodes arm and freeze. It includes
legal per-node histories and honest exposure provenance; it is not itself a linked distributed
execution or Bitcoin finalization. `BtcPolicy.Exhibits.EarlierRelease.linked_preserves_prior_quorum`
links the same local histories, unchanged, into one reachable `BtcPolicy.Federation.Execution` over
`BtcPolicy.Kernel.current`, in which both candidates still have exposed quorum; that is not Bitcoin
finalization either. The [research record](docs/research/earlier-honest-releases.md)
states the precise premises, message/validity boundaries and remaining question. No protocol
rule or existing theorem changes.

Cohort scope: `BtcPolicy.Federation.cohort_no_exposed_quorum` proves, over one
`BtcPolicy.Federation.Execution` with the HotClock Hold check at its current value, that the
target message's input-0 rows in the partial inventory have no exposed quorum when a cohort of
honest nodes, none of whose keys is in the cumulative extracted-key set, each satisfies
`BtcPolicy.Federation.HoldProtected` at an instant of its own clock: every step it takes unarmed
reads a sample at or before that instant, and no acceptance it takes unarmed whose spend or Escape
carries the target message has a Hold matured by it. It also takes
`BtcPolicy.Federation.HotBinding` for the target message, and a key list holding every honest and
extracted signer with fewer distinct members than the cohort plus `t`. It takes no premise on
normal decisions and no bound on the extracted set beyond the cohort's keys. With `n` distinct
authorized keys, a cohort of `n − t + 1` leaves fewer than `t` possible contributors outside it;
that count is the intuition, and the declaration is the property. The timing is a property of the
schedule, not a delivery guarantee: `BtcPolicy.Exhibits.Cohort.undelivered_cohort_releases` and
`BtcPolicy.Exhibits.Cohort.matured_hold_releases` reach quorum when selective delivery leaves the
protected nodes one short of `n − t + 1`, or when an older commitment's Hold matures before a node
arms. The earlier-release exhibits above stay counterexamples to quorum
exclusion under the cutoff premise; they fall outside the cohort's premise
(`BtcPolicy.Exhibits.Cohort.earlier_release_unprotected`) and are not failures of this theorem.
The result is for one target message at input 0; possession, other inputs, the user signature,
finalization and inclusion stay out, and it is not runtime conformance (`ADR-0023`).

**DUR-9** The gate MUST fail closed. A panic while holding the sign lock or the store lock
poisons it; a poisoned node MUST release nothing, MUST force the Lockdown latch through a path
that takes no lock, and MUST stop its driver passes so that a frozen heartbeat beside
`locked_down: true` is the external signal (`API-19`). The fail-closed property MUST be asserted
by a test that poisons the lock and drives a fire pass, not left to the accident of lock order.
Opening the pair and setting the arm bit MUST be one atomic write: a duress candidate is never
observable as due-but-unfrozen.

**DUR-10** The **Armed overlay** holds: `active`, the deadline `fire_at` (`T`), `sweep_active`,
the set `selected_escapes` of Escape commitment ids, and `combine_slack_secs`. `active` has
exactly one writer — the holder decision with `arm = true` — and once set it is never cleared.
Subject to the exception below for refusals at gates 13, 14, 16, 20a and 21, every holder decision
whose intent names a pair adds that pair's Escape id to
`selected_escapes` together with the pair duress bit (`DUR-5`), under either PIN, in identical
work. For a refusal at gate 13, 14, 16, 20a or 21, set the selection only when its Escape entry
already exists or has a separately reserved selection slot. `SPN-21` requires “Release the request's in-flight
marker and all its provisional history in that exit”. Under both PINs perform the same slot check and the same update
for the same slot state. This decision MUST NOT allocate new retained-history capacity. A
bound refusal at any of these gates can therefore leave an Escape with no reserved slot unselected.
The spend mark, freeze, deadline and existing window refresh still apply.
Selection keeps every admitted id. The release enumeration uses resident Escape-role
candidates, and accounting uses the separate retained records of `DUR-22`. At the first local
authorization of an automatic Escape partial, the node MUST fix its accounting cohort to the
selected Escapes with complete checked material records at that instant. Selection of an id from
a refused intent, by itself, supplies no accounting record. A record materialized later MUST enter
retained accounting under `DUR-22`, with first-cohort membership fixed. A refused intent
that names no pair (`DUR-4`) has no Escape id to insert; that absence MUST NOT suppress its duress arm,
hot-candidate freeze, deadline computation or the refresh of existing selected windows. A
refused intent with bound ids MUST perform the applicable insertion without opening any candidate
(`DUR-5`: "A refused Carrier MUST NOT open any candidate"). Entries are keyed by Escape commitment
id alone; when two Carriers name the same Escape, the entry's duress bit becomes the OR of its
old value and the newly inserted pair bit, so a normal-PIN replay can never clear a duress authorization,
and the write is the same write under both PINs. Release of an entry requires BOTH
`sweep_active` AND that entry's own duress bit: `sweep_active` is a single overlay flag set for
the whole node by a holder decision with `arm = true`. It cannot by itself distinguish a marked
pair from an unrelated unmarked pair. An entry whose duress bit remains clear therefore sits in
the set present and never released. A normal-PIN holder decision can insert a set bit through
`DUR-5`'s "pair duress bit", inherited over the "same **spend commitment**", into the Escape id
named by its own intent. Subject to the exception for those five gates, this insertion also applies when that intent connects the spend of one
registered pair to the already-open Escape of another and registration is refused; the stored
pair identities do not isolate selection. `DUR-5`'s "A refused Carrier MUST NOT open any
candidate" preserves the existing opening bits. Node-wide `sweep_active` alone grants no
authorization to an entry whose duress bit remains clear.
The release gate above and `DUR-20`'s window write act only on the candidate registered in the
Escape role with that entry's id, the role `SPN-32` registers, `SPN-36`'s "its role (spend or
escape)". `SPN-41`'s removal does reach a spend, through the pair: `SPN-41` says it removes every
selected Escape "together with its pair, the spend registered as its sibling". A candidate in the
spend role is gated by `SPN-38`'s due test alone, whatever ids the set holds, and the insertion
above is unchanged. The role must be read because the id does not carry it:
`CHN-24` says a commitment is "the exact-transaction binding a node evaluates, signs, records and
keys its replay log by", and no role is among the fields it binds, so an intent refused after its
commitments are computed and before gate 25 verifies its Escape (`SPN-5`, `SPN-27`) can name a
resident hot spend's exact transaction as its Escape. The role test reads only registration-owned
fields, the pair and its role, which are the same under both PINs, so the visit and the test are
identical work (`DUR-1`).
Each selected duress Escape is then gated, laddered, latched, finalized and
re-authorized on its own (`DUR-20`–`DUR-31`): a node releases its partial on every one whose own
fire-time checks pass. Nodes therefore need not agree on which Escape fires and
are not asked to. Several distinct duress Carriers — a retry after a timeout, a re-composed
spend — each carry their own Escape and reach nodes in different orders, and with a single
selector honest nodes could split 2/2/1 on 3-of-5 so that nothing reached `t`. Selecting eligible
holder-confirmed Escapes gives each one an opportunity to finalize if it reaches `DUR-28`'s
"`≥ t` distinct eligible signers on every input" and passes its own gates. `DUR-29` says
"The finalized rung MUST pass package assembly and the backend's mempool-acceptance test".
`CHN-14` requires an Escape to "pay every destination output to the escape descriptor".
`DUR-28` limits authority from this node in its first-authorization cohort: "One honest node MUST
NOT give automatic Escape partial authority to two distinct co-confirmable transactions in its
fixed first-authorization cohort". The same clause says "Two transactions can confirm through
those routes" after naming late records, other nodes' signatures and ordinary claw-back
authority. Choosing which one confirms is inside the powers `SEC-21` already
grants a post-wrench coordinator, which can "censor, selectively deliver". Selecting among distinct
Escapes through request delivery is separate from removing rungs of one Escape. `SEC-21` bounds stripping:
"Stripping uniformly or differently per node only downgrades the `T`-time sweep, at worst to the
base when that base is admissible." Every selected Escape's coverage is delivered by its own
outputs (`ADR-0022`).

Formal scope: `BtcPolicy.Kernel.entryActs` is the role test, under the guard parameter
`BtcPolicy.Kernel.EntryTarget`, whose withdrawn value acts on any candidate carrying the entry's id;
`BtcPolicy.Kernel.releaseAuthorized` and `BtcPolicy.Kernel.withWindow` read it, and so does
`DUR-13`'s scan. Under both values `BtcPolicy.Kernel.inHotDomain` reads a hot, unbroadcast candidate
whose expiry has not passed and that a selected entry acts on as inside the hot domain whatever its
window, and `BtcPolicy.Kernel.unarmedDeadline` reads that candidate's fire time at the node's
`unarmedT`. The values differ in which candidate that is: under the current one, the candidate
registered in the Escape role with the entry's id, so that a spend carrying a selected id is read by
its own window, by these definitions, which no theorem states for that read at one hot-domain call,
one earliest-fire scan, one holder decision, one acceptance, one kernel step, a composed step or a
run; under the withdrawn one, any candidate carrying the id. `DUR-13`'s formal scope says where the
current value's case stands against the text.
`BtcPolicy.Kernel.EntryTargetCases.crossed_refusal_under_each_target` runs a refused request whose
computed Escape id is a resident hot spend's under each value, using
`BtcPolicy.Kernel.EntryTargetCases.rules` from `BtcPolicy.Kernel.RegistrationCases.w0` on
`BtcPolicy.Kernel.EntryTargetCases.crossedTrace`, without a ledger configuration or enrolment table,
and `BtcPolicy.Exhibits.TwoRun.crossed_refusal_spend_releases_at_fire` shows that spend released at
its `fire_at` under the normal PIN. This second exhibit uses `BtcPolicy.Kernel.current` and
`BtcPolicy.Ledger.current`, `BtcPolicy.Exhibits.TwoRun.cfg`, `BtcPolicy.Exhibits.TwoRun.holdSys`
with Hold 300, and `BtcPolicy.Exhibits.TwoRun.tblN` on
`BtcPolicy.Exhibits.TwoRun.crossedPaymentTrace`, in one run.

**DUR-11** The freeze applies to every candidate with `hot = true`, existing and future, at once.
A frozen candidate is never due, cannot authorize a new partial or finalize, and is refused at
the broadcast authorization even after mempool acceptance passed. `DUR-29` governs transport
of previously authorized rows. Refreshes, claw-backs and Escape candidates are unaffected.
The Hot-budget ledger is not touched by the freeze (`POL-21`).

`BtcPolicy.Kernel.no_hot_broadcast_while_armed` proves that, for every reachable world whose
entering node is armed, every environment and candidate id, every send effect broadcasts the
transaction of a resident non-hot candidate with that id. Its only rule-field hypothesis is
`reauth = .beforeSend`; the recorded-class boundary lives at `SPN-28`.
`BtcPolicy.Exhibits.ReleaseKernel.armed_escape_can_broadcast` supplies a reachable armed
Escape send with a broadcast effect.

**DUR-36** An armed node MUST sign a claw-back under the same applicable role and registry
rules as an idle node (`SPN-50`, `SPN-51`). The freeze of `DUR-11` reaches hot-class candidates
only. Outside the `SPN-41` prune that `SPN-50` runs on a fresh miss, a claw-back records no intent
and reads no arm state. That prune reads the `active` bit (`DUR-10`): `SPN-41` says "On a node whose
`active` bit (`DUR-10`) is set, the registry MUST remove every selected Escape", and makes that removal
a conjunct "false on every node until the close, which is at or after `T`". Strictly past `T +
combine_slack_secs` with the latch clear, an armed node's prune therefore takes each selected pair
before the claw-back's verification and registration, which `SPN-50` says "use the registry after
pruning"; on a node that is not armed that removal takes nothing (`SPN-41`). Compare runs with equal public request and admission inputs,
applicable role and registry results, backend inputs, external faults, and Lockdown gate
results. The entering Lockdown latches MUST be equal at the compared gate, or the applicable
gate verdicts along the compared path MUST be equal. At the existing ingress Lockdown gate
(`SPN-50`), a latched node refuses a new request before its new history work. Under these
premises the added history path MUST take equal reservation and capacity
work, alias lookups, ordered visits, write addresses and sizes, allocation and authority
recording under both PINs and both arm states. Differences in arm, exposure or retirement
bits MUST NOT change that path's capacity or authorization verdict or ordered work. Masked
writes MUST take the same work irrespective of whether an envelope was retired or already exposed. A matching
claw-back records its authority and restores the record to counting before egress, keeping the
permanent mask on subsequent automatic Escape authorization (`DUR-22`). The ordinary claw-back
uses its pin-less ingress rules and `CHN-35`'s fee "bounded by `POL-12` and by nothing tighter".
A resident or confirmed claw-back spending the Escape's inputs conflicts with that Escape.
An evicted claw-back no longer supplies that residency evidence, but recorded authority and
the applicable retained floor persist. `DUR-7` says "Lockdown blocks NEW signing".
`STO-7` requires an “exclusive provisional reservation until valid user signatures have been
verified on every input of the principal transaction, which MUST have at least one input”.
The same gate facts require equal commit or release work, replies and stored state under the
existing concealment relation before `T`.
A claw-back already signed before the latch can first queue in its original fire window
under `SPN-38` and the ordinary release and authority checks below.
"Sweep these coins now and lock down at `T`" is no longer one request: an Operator
who wants both claws back everything, after which Lockdown guards nothing, or submits a hot
spend under the duress PIN (`ADR-0022`). A valid claw-back and an automatic Escape can supply
authority for two co-confirmable transactions from the same node. `DUR-28` covers only two
automatic authorizations. The existing registry and after-window paths remain under `SPN-41`
and `SPN-51`. The history-work rule supplies no whole-result equality when those paths have
different applicable results past the sticky concealment horizon.

For an ordinary claw-back, use the exact request, candidate, role, registry, applicable
backend evidence and reserved authority row at the ordinary commit gate. A change that
invalidates that evidence prevents authorization. An unusable automatic Sweep snapshot or a
change confined to automatic exposure or generation MUST NOT withhold the ordinary row.
The journal and critical-lock integrity checks still apply (`DUR-29`, `DUR-9`).

The model checks symbolic responses and row authorization. Production correspondence remains
unproved for encoded byte lengths, actual data and buffers, ordered visits and write addresses
and sizes, allocations, execution timing and paired runs that differ only in PIN across the
retained history path.

`BtcPolicy.RetainedRelease.clawback_response_eq` takes the same decoded request, reservation cost,
environment, commitment hash function and evaluator, with equal entering Lockdown latches, local
signer ids, charged history footprints, journal fault bits and exact replay lookup results. On the
miss path it takes equal evaluation results for the computed commitment and equal projected
`Silence.respond` answers for every candidate, both on the pruned registries. It gives equal
symbolic handler responses. `BtcPolicy.RetainedRelease.clawback_locked`
gives the handler's early refusal from its entering locked latch.
`BtcPolicy.EscapeAccounting.clawback_result` proves equality of `authorize(...).isSome` for
two `.coverageExempt` attempts on the same row with `p.role = .clawback`, the same role eligibility,
equal reserved rows, equal journal fault bits and equal permit rows. The attempts can differ in
their arm-owned view, cohort, exposure and retirement state. `BtcPolicy.EscapeAccounting.clawback_restores`
takes a successful ordinary claw-back authorization and a matching envelope. It proves that
the record is countable and its mask has the same value. These conclusions concern the symbolic
authorization result and history state. Observation traces and production work remain obligations
of this requirement.

Registry-based formal scope: `BtcPolicy.Kernel.Event.clawback` is the claw-back's ingress, `BtcPolicy.Kernel.clawback`,
which registers `BtcPolicy.Kernel.clawbackBorn`'s one candidate, not hot, born open, with no pair. For
every environment, node and candidate, `BtcPolicy.Kernel.clawback_reads_no_arm` proves that changing the arm
bit, `sweep_active`, `T`, the selection, the Carriers, the tombstones or the time ratchet before the ingress
changes the result by that change alone, and `BtcPolicy.Kernel.clawback_records_nothing` that the ingress
writes none of them nor the pending log. That ingress is the post-check registration and holds no prune:
`BtcPolicy.RetainedRelease.clawback` runs `BtcPolicy.RetainedRelease.pruneFreshMiss` before its evaluator.
With both latches clear, `BtcPolicy.Exhibits.EscapeAccounting.frozen_and_ordinary_cleanup_agree_before_T`
has that prune leave equal registries on an armed and an idle node before `T`, and
`BtcPolicy.Exhibits.EscapeAccounting.fresh_clawback_prunes_selected_pair_before_verification` has it take
a selected pair on an armed node strictly past `T + combine_slack_secs` before the claw-back registers.
`BtcPolicy.Kernel.clawback_release_arm_blind`, under
`r.entryTarget = .escapeRole`, for a candidate with no pair, proves it is due at one node exactly when it is
at another with the same time ratchet, `hold_secs` and `combine_slack_secs`, and authorized to release at
both.
`BtcPolicy.Kernel.clawback_refused_locked` leaves a locked-down node unchanged. On a composed run,
`BtcPolicy.Exhibits.Clawback.armed_signs_alike` has two nodes armed before their `T` and two idle ones
release the same claw-back rows and submit its transaction; in
`BtcPolicy.Exhibits.Clawback.latched_refuses_clawback` the composed run admits no claw-back step at a
latched node; `BtcPolicy.Exhibits.Clawback.resident_clawback_defeats_escape` has the Escape covered and
failing ancestry at a read of the claw-back resident or confirmed, and admitted at a read without it,
including one after an eviction that the schedule places before a step of that node at a sample before
`T`. The claw-back's checks are a supplied upstream verdict, `POL-6`
and `BtcPolicy.Classification.validateRequestShape` (`BtcPolicy.Ingress.checkClawback`); its expiry
predicates, `WTC-25`'s replacement test, its relay to peers and `WTC-24` at
its own assembly are not modelled. `DUR-21`'s check before the Escape's release is modelled on the refined run
of `BtcPolicy.PreRelease` alone, where `BtcPolicy.Exhibits.PreRelease.clawback_residency_pair` stops the
Escape at ancestry, with no Escape partial leaving, at a read of the claw-back resident or confirmed, and
releases it at a read after the eviction. SILENCE is stated across the post-check registration and the
retained-replay lookup before it (`DUR-1`): in `BtcPolicy.Exhibits.ClawSilence.clawback_inside_walk` the armed
and idle families take the claw-back at 70, before `T`, release, assemble and submit it with equal
observations at every step, and in `BtcPolicy.Exhibits.ClawHandler.handler_inside_walk` they also answer a
retry under another nonce from the log and evaluate a changed-bytes request afresh, alike. A claw-back
byte-identical to a change-free resident pair's Escape, with equal wallet, expiry, node policy version
and fee evidence, names that Escape's commitment. `SPN-51` owns its refusal: "the node MUST refuse
`PSBT_INCONSISTENT` / `candidate_identity`". `BtcPolicy.ClawbackIngress.refuses_pair` gives that response
when Lockdown is clear and the id belongs to a resident pair, preserving the whole node. No theorem
carries the rest of this clause.

**DUR-12** A hot spend already pending at a holder decision on a pair whose duress bit is set
MUST be suppressed by that decision: its fire is tombstoned and its partial never released.
An unbound duress holder decision suppresses it too (`DUR-5`: "An unbound intent uses only its own
duress bit"). Until a holder decision sets the node's arm bit, the node is not armed and the
spend is not suppressed. A later accepted Carrier naming a marked pair can supply that decision,
including a pair marked by a duress entry refused at gate 13, 14 or 16 (`DUR-4`); the remaining
residuals, the limits of that binding among them, are `DUR-34`'s.

## The deadline

**DUR-13** `T` MUST be computed at the holder decision from its start: the seed
`max(ratchet, now)`, read at `DUR-7`'s time ratchet, lowered to the `first_seen` of each record
naming the same spend commitment whose own duress bit is set, among this intent, every resident
intent and every retained nonce tombstone (`NCH-40`). The pass visits every such record under
**both** PINs, and a record's own duress bit masks only its contribution, by constant-time
selection; the pair duress bit (`DUR-5`) still ORs every record. The visit includes the bound
spend id of a gate 20a refusal under `SPN-23`'s “Binding despite history refusal”. A decision with no duress-bit
record starts at the seed. An unbound intent reads only its own record: the seed, lowered to its
own `first_seen` if its own duress bit is set. Each `first_seen` is the INGRESS-hold effective time at
which the nonce was consumed, never the commit-hold time, so that slow or selective delivery
cannot stretch the hostage window. An unrelated spend's record MUST NOT contribute. With `start`
denoting that minimum, compute:

```
earliest_hot = min{ fire_at : candidate in the hot domain }   (if any)
hot domain   = candidate is hot, not broadcast, fire window not closed at max(ratchet, now)
t_ceiling    = start + duress_delay_secs             # `t_ceiling`, never the threshold `t`
if earliest_hot exists:  t_ceiling = min(t_ceiling, earliest_hot − epsilon_secs)
T            = max(t_ceiling, now)                          # a past T fires now
```

Here and below `now` is the decision's effective time. The **hot domain** holds the hot candidates
still in play: whether a candidate's fire window has closed is `SPN-38`'s close, read at
`max(ratchet, now)`, and a candidate before its `fire_at` has not closed. A settled or terminal hot
candidate whose window has not closed stays in it (`SEC-37`). A hot candidate's `fire_at` and fire
window are `SPN-30`'s, and no selected entry writes them: `DUR-10` says the release gate and the
window write "act only on the candidate registered in the Escape role with that entry's id", and a
candidate in that role is escape-class, never hot. `SPN-27` says the Escape's verification runs
"with every refusal's check prefixed `escape:`, then require escape-class", and `CHN-30` says "The
escape test MUST run before the hot test for each output". The seed and
`SPN-38`'s close are the only readings of the ratchet in this computation, and `first_seen`, the
outer floor `max(t_ceiling, now)` and the clamp read effective time. A hot candidate whose window shut unfired, or that this node
has broadcast, caps no `T`, and a backward wall step does not bring a shut window back, since the
close reads at or above the ratchet. The seed does not reach a duress intent ingressed after a
backward wall step: its `first_seen` is the rolled-back sample, so its own decision can write a
`T` already due under `DUR-7`'s comparison.

That value is `T_computed`. A holder decision on a node not armed before it writes `T ←
T_computed`, which may be larger than the `T` it replaces. A holder decision on a node armed
before it, whether an ordinary, a duress or a refused Carrier's, MUST write `T ← max(min(T,
T_computed), now)`, `DUR-14`'s own update, so the written `T'` satisfies `T' ≤ max(T, now)`: no
later holder decision extends the hostage window, and one landing after `T` writes `now`. The
selection between the two writes MUST be constant-time on the arm bit as it stood before the
decision, never on the bit the decision writes and never on its pair duress bit. Every comparison
MUST use constant-time selection so a normal and a duress commit do identical work.

Formal scope: `BtcPolicy.Kernel.decisionStart` is the start, seeded at
`BtcPolicy.Kernel.seedSample`, and `BtcPolicy.Kernel.writtenDeadline` is the one value a holder
decision writes to `T` and to every selected window. At one `BtcPolicy.Kernel.holderDecision` call,
the `T` assignment is by its definition, which no theorem states.
`BtcPolicy.Kernel.holderDecision_writes_every_window` (`DUR-20`) proves the window part for one
holder decision over every rule value, environment, node and Carrier, for a candidate that belongs
to the resulting candidate list of `BtcPolicy.Kernel.holderDecision` (`DUR-5`), on which the entry
acts (`DUR-10`), and whose id belongs to the selected set computed by
`BtcPolicy.Kernel.selectIntent` (`DUR-10`) with `BtcPolicy.Kernel.pairDuress` (`DUR-5`): its fire
time is the `T` the decision writes and its close is that `T` plus `combine_slack_secs`.
`BtcPolicy.Silence.inv_step` and `BtcPolicy.Silence.inv_sysStep` prove the model invariant
`BtcPolicy.Silence.NodeInv` at the leaving state's own time ratchet for one `BtcPolicy.Kernel.step`,
a receipt included, and one composed `BtcPolicy.Ledger.sysStep`, respectively, for every environment
and entering state, and any ledger guards and configuration in the composed case, under
unconditional traversal (`DUR-20`), dynamic `T` (`DUR-14`) and registration preserving residents
(`SPN-32`), with the entering state's `BtcPolicy.Silence.NodeInv` at its own time ratchet,
`BtcPolicy.Silence.wfEvent` admitting the event, and, when the entering state is armed, the step's
effective sample not having reached that state's `T`. For a candidate in the resulting registry on
which a selected entry acts,
`BtcPolicy.Silence.NodeInv.windows` gives its fire time as `T` when its `quorum` is set;
`BtcPolicy.Silence.NodeInv.selWin` gives an installed close as `T` plus `combine_slack_secs`, and a
hot candidate's fire time as `T` (`DUR-20`). No theorem carries equality of the shared value with
`BtcPolicy.Kernel.writtenDeadline` beyond one `BtcPolicy.Kernel.holderDecision` call through one
receipt step, a composed step or a run, or the rest of the shared-window write through those steps
or a run: the fire time of a selected acted-on candidate with neither `quorum` nor the hot flag,
whatever its close, and that the close of a selected acted-on candidate is installed at all. Outside
the premises of `BtcPolicy.Silence.inv_step` and `BtcPolicy.Silence.inv_sysStep`, no theorem carries
any of the shared-window write through one receipt step, a composed step or a run. No theorem
carries `BtcPolicy.Silence.NodeInv.windows` or `BtcPolicy.Silence.NodeInv.selWin` over a run.
`BtcPolicy.Kernel.holderDecision_bounds_T`
proves, for one `BtcPolicy.Kernel.holderDecision` call with no reachability hypothesis, for every
environment, node and Carrier and given the selector on the prior arm bit, `r.clampOn = .priorArm`
(`DUR-13`), the bound `T' ≤ max(T, now)` on a node armed before the decision and the computed write
on any other. No theorem carries the rest of that bound and computed write through one receipt step,
a composed step or a run. `BtcPolicy.Exhibits.Inheritance.duress_only_ingress` asserts the `T` the
start writes on a trace where
`BtcPolicy.Kernel.InheritanceCases.earliest_pair_starts_at_ordinary_ingress` and
`BtcPolicy.Kernel.InheritanceCases.own_ingress_stretches_window` assert other values under the two
readings it replaced, the earliest of every record and the deciding intent's own. These exhibits run
from `BtcPolicy.Kernel.InheritanceCases.timeWorld` on `BtcPolicy.Kernel.InheritanceCases.timeTrace`
for each retirement case, under `BtcPolicy.Kernel.InheritanceCases.rules` with inheritance and
tombstones and the respective ingress-time value, without a ledger configuration or enrolment table.
On an armed node, `BtcPolicy.Exhibits.TwoRun.f68_resubmission_keeps_T` runs a fresh-nonce
resubmission of an old ordinary hot pair, and
`BtcPolicy.Exhibits.TwoRun.late_ordinary_decision_keeps_T` an unbound wrong-PIN intent decided long
after its ingress, each inside the concealment horizon with every hot `fire_at` past `T`; neither
moves `T`. These exhibits use `BtcPolicy.Kernel.current`, `BtcPolicy.Ledger.current`,
`BtcPolicy.Exhibits.TwoRun.cfg` and `BtcPolicy.Exhibits.TwoRun.sys0`, on
`BtcPolicy.Exhibits.TwoRun.resubmitTrace` for both refusal outcomes and on
`BtcPolicy.Exhibits.TwoRun.wrongPinTrace`, respectively; their deadline conclusions use
`BtcPolicy.Exhibits.TwoRun.tblD`, and their horizon checks use it and
`BtcPolicy.Exhibits.TwoRun.tblN`. After a backward wall step,
`BtcPolicy.Exhibits.Inheritance.backward_step_keeps_duress_start` and
`BtcPolicy.Exhibits.Inheritance.backward_step_keeps_armed_T` run a duress decision and a later
ordinary one; `BtcPolicy.Kernel.SeedCases.effective_seed_due_at_once` shows both due at once under a
seed at the effective time alone, and `BtcPolicy.Kernel.SeedCases.pair_latest_fallback_due_at_once`
the second under a seed at `max(now, latest first_seen naming the pair)`, which on that trace is
`now`. The seed exhibits run from `BtcPolicy.Kernel.RegistrationCases.w0` on
`BtcPolicy.Kernel.SeedCases.duressTrace` and `BtcPolicy.Kernel.SeedCases.ordinaryTrace`: the current
pair uses `BtcPolicy.Kernel.current`, the effective-seed pair uses
`BtcPolicy.Kernel.InheritanceCases.rules` with its effective seed, and the fallback uses those
spelled rules at their default seed through `BtcPolicy.Kernel.SeedCases.fallbackWrite` after the
ordinary trace's acceptance. They are kernel exhibits without a ledger configuration or enrolment
table. `BtcPolicy.Exhibits.TwoRun.clamp_reads_effective_below_ratchet` runs the clamp at a holder
decision whose effective time is below the time ratchet (`DUR-7`), with `now` that effective time:
the decision at 205 starts at the seed, the ratchet's 270, a hot candidate whose window `[260, 300]`
has not closed at 270 pulls the computed value to `260 − 5 = 255`, and the armed node writes
`max(min(270, 255), 205) = 255`, where a clamp at the ratchet would write 270. The clamp exhibit
uses `BtcPolicy.Kernel.current`, `BtcPolicy.Ledger.current`, `BtcPolicy.Exhibits.TwoRun.cfg` and
`BtcPolicy.Exhibits.TwoRun.sys0` on `BtcPolicy.Exhibits.TwoRun.clampTrace`, with
`BtcPolicy.Exhibits.TwoRun.tblD` and `BtcPolicy.Exhibits.TwoRun.tblN`.
`BtcPolicy.Kernel.inHotDomain` is the hot domain under the guard parameter
`BtcPolicy.Kernel.HotDomain`, whose withdrawn value reads every hot, unbroadcast candidate whose
expiry has not passed, and `BtcPolicy.Kernel.earliestHotFire` is `earliest_hot` over it. The
kernel's domain has one case with no instance in the text: under the current value of
`BtcPolicy.Kernel.EntryTarget` it reads a hot, unbroadcast candidate whose expiry has not passed,
registered in the Escape role and carrying a selected id (`BtcPolicy.Kernel.entryActs`), as inside
whatever its window. The rule's sentence on the Escape role, with its `SPN-27` and `CHN-30` quotes,
is why the text has none; the kernel has the case because its class is a flag: `SPN-28` says "In the
formal kernel the recorded class is the candidate's `hot` flag, which `BtcPolicy.Kernel.accept`
takes as given". `BtcPolicy.Silence.silence` is proved over that domain, for one node under any
configuration and ledger guard, two enrolment tables and one shared input trace, with initial states
related by `BtcPolicy.Silence.Coupled`, each satisfying the model invariant at its own time ratchet,
under the marker and rule premises `DUR-1` names for it, with equality stopping at
`BtcPolicy.Silence.obsPair`'s concealment horizon
(`BtcPolicy.Silence.preHorizon`) and request-shape boundary (`BtcPolicy.Silence.wfEvent`), and
`BtcPolicy.Silence.NodeInv`, which it assumes of each run, has no clause that fixes a candidate's
`hot` flag from its role. `DUR-1` names the initial states `BtcPolicy.Silence.silence_initial`
carries.
`BtcPolicy.Kernel.HotDomainCases.shut_window_under_each_domain` runs a first arm beside a hot spend
whose window shut unfired under each value of `BtcPolicy.Kernel.HotDomain`. That exhibit uses
`BtcPolicy.Kernel.HotDomainCases.rules` from `BtcPolicy.Kernel.RegistrationCases.w0` on
`BtcPolicy.Kernel.HotDomainCases.shutTrace`, with both acceptance reads, without a ledger
configuration or enrolment table. `BtcPolicy.Exhibits.TwoRun.shut_unfired_spend_keeps_first_arm`
runs a first arm with a hot spend whose window shut unfired,
`BtcPolicy.Exhibits.TwoRun.backward_step_keeps_window_shut` an arm on a wall stepped back inside a
window the ratchet has passed, and `BtcPolicy.Exhibits.TwoRun.arm_past_close_not_capped`,
`BtcPolicy.Exhibits.TwoRun.arm_at_close_is_capped` and
`BtcPolicy.Exhibits.TwoRun.arm_before_fire_at_is_capped` the boundary at the close and before
`fire_at`; `BtcPolicy.Exhibits.TwoRun.settled_spend_in_window_caps_arm` keeps a settled or terminal
hot spend in the domain (`SEC-37`). These domain exhibits use `BtcPolicy.Kernel.current`,
`BtcPolicy.Ledger.current`, `BtcPolicy.Exhibits.TwoRun.cfg`, `BtcPolicy.Exhibits.TwoRun.sys0` and
`BtcPolicy.Exhibits.TwoRun.tblD`, respectively on `BtcPolicy.Exhibits.TwoRun.unfiredTrace`,
`BtcPolicy.Exhibits.TwoRun.revivedTrace`, `BtcPolicy.Exhibits.TwoRun.edgeTrace` at the three stated
boundary cases, and `BtcPolicy.Exhibits.TwoRun.settledTrace` for each settlement case; the first two
also check both tables' horizons with `BtcPolicy.Exhibits.TwoRun.tblN`.
`BtcPolicy.Exhibits.TwoRun.reused_id_spend_keeps_floor_and_releases` registers a hot spend under a
pruned selected Escape's id, and `T` stays where the arm put it. This exhibit uses
`BtcPolicy.Kernel.current`, `BtcPolicy.Ledger.current`, `BtcPolicy.Exhibits.TwoRun.cfg`,
`BtcPolicy.Exhibits.TwoRun.holdSys` with Hold 300 and `BtcPolicy.Exhibits.TwoRun.tblD` on
`BtcPolicy.Exhibits.TwoRun.reusedIdTrace`; its horizon and release conclusions also use
`BtcPolicy.Exhibits.TwoRun.tblN`. That route is the kernel's, whose ids are abstract: `CHN-24` says
"Two distinct transactions MUST never share a commitment".

**DUR-14** On every hot spend accepted while armed, `T ← max(min(T, its fire_at − epsilon_secs),
now)` when the candidate the acceptance leaves registered is in `DUR-13`'s hot domain, and `T` is
retained when it is not; on a node not armed before it, a hot acceptance retains `T`. That candidate
is the one the acceptance births, or on a repeat (`SPN-23`) the resident: `SPN-32` says "an already
resident compatible pair is left exactly as is", so a repeat reads the resident's `fire_at` and
whether the resident is in the domain, never the request's. The selection between the two MUST
be constant-time on the arm bit as it stood before the acceptance, and the traversal runs either
way: `DUR-20` says "every hot acceptance and every holder decision MUST visit every selected
entry and write its window". This is **dynamic `T`**: without it a post-arm hot spend with a nearer
`fire_at` would settle visibly under the normal PIN and be frozen under duress, leaking the armed
state before `T`. `duress_delay_secs` is therefore a **ceiling**, not a guarantee: a hot spend in
the hot domain at arm time whose `fire_at − epsilon_secs` has already passed collapses the window
to now, and the ceremony MUST say so (`MAN-29`).

Formal scope: `BtcPolicy.Kernel.shrunkDeadline` is the update, reading
`BtcPolicy.Kernel.shrinkTarget`, the candidate registration leaves, under the guard parameter
`BtcPolicy.Kernel.AcceptRead`, whose withdrawn value reads the request's own `fire_at` with no
domain test, and `BtcPolicy.Kernel.HotDomainCases.replay_under_each_read` runs a replay under each
value of `BtcPolicy.Kernel.AcceptRead`. This kernel exhibit uses
`BtcPolicy.Kernel.HotDomainCases.rules`, both domain values and both acceptance reads, from
`BtcPolicy.Kernel.RegistrationCases.w0` on `BtcPolicy.Kernel.HotDomainCases.replayTrace`, without a
ledger configuration or enrolment table. `BtcPolicy.Exhibits.TwoRun.replay_keeps_T_through_resident`
replays, on an armed node, an old hot spend this node has broadcast while its window is still open:
the resident is outside the domain and `T` stays where the arm put it, where a read of the request
would write `now`. `BtcPolicy.Exhibits.TwoRun.live_replay_caps_T` replays one still in the domain.
These two exhibits use `BtcPolicy.Kernel.current`, `BtcPolicy.Ledger.current`,
`BtcPolicy.Exhibits.TwoRun.cfg`, `BtcPolicy.Exhibits.TwoRun.sys0` and
`BtcPolicy.Exhibits.TwoRun.tblD` on `BtcPolicy.Exhibits.TwoRun.replayTrace` and
`BtcPolicy.Exhibits.TwoRun.liveReplayTrace`, respectively; the first also checks both tables'
horizons with `BtcPolicy.Exhibits.TwoRun.tblN`. `BtcPolicy.Kernel.shrinkTarget_registered` proves,
for every rule value, environment, node and request pair, with no hypotheses and for one
registration lookup, that `BtcPolicy.Kernel.shrinkTarget` is the first candidate under the spend's
id in the registry `BtcPolicy.Kernel.register` returns, and
`BtcPolicy.Kernel.shrunkDeadline_ignores_request_pair` that for one update value, over every rule
value, environment, node, request pair and replacement pair fields, with no hypotheses, the update
takes the same value whatever `pair` field either record of the request carries, which
`BtcPolicy.Kernel.accept_ignores_request_pair` proves of the whole acceptance for one acceptance
node, over every rule value, environment, node, Carrier id, PIN class, expiry, request pair and
replacement pair fields, with no hypotheses; the following birth description is by their
definitions, which no theorem states: where `BtcPolicy.Kernel.register` births the pair, the target
is the spend it births, carrying the pair it writes. No theorem carries the rest of the request-pair
independence through one kernel step, a composed step or a run.
`BtcPolicy.Exhibits.TwoRun.request_pair_keeps_T_and_registry` accepts, on an armed node, a hot spend
whose window has closed, under a pruned selected Escape's id, once with its request record's `pair`
field empty and once with that field naming the record an Escape: under each `T` stays where the arm
put it, and the two leave the same registry. This exhibit uses `BtcPolicy.Kernel.current`,
`BtcPolicy.Ledger.current`, `BtcPolicy.Exhibits.TwoRun.cfg`, `BtcPolicy.Exhibits.TwoRun.holdSys`
with Hold 300 and `BtcPolicy.Exhibits.TwoRun.tblD` on `BtcPolicy.Exhibits.TwoRun.requestPairTrace`
under its two stated pair fields. That route is the kernel's, for the reasons the exhibit gives.

**DUR-15** The DELAY before Lockdown lands has no finite bound and this set claims none. The
transition needs the sign lock; the lock is unfair; the `/sign` bulkhead (`API-4`) sheds excess
jobs but cannot change the memory-hard service rate, which one node-wide work lock serialises;
and a post-wrench coordinator holding the auth key can mint validly signed requests
indefinitely. A semaphore bounds simultaneous jobs, not successive ones, and MUST NOT be
described as bounding this delay. What is bounded is the CONSEQUENCE: a
merely delayed node is still frozen and releases nothing (`DUR-8`), `E` bounds new holder and
arm decisions, and `D` bounds residency. Read "unconditional Lockdown at `T`" everywhere as a
statement about the decision, never about its latency (`SEC-11`).
`BtcPolicy.Progress.f13_starved` exhibits the delay under a schedule that never grants the driver,
and `BtcPolicy.Progress.delayed_node_frozen` proves, over every schedule from a reachable world, that a
fire pass on the armed node queues no hot partial.
`BtcPolicy.Progress.latch_within` takes driver service within a bound and the comparison true at the
driver's samples; no such service is claimed. A positive statement is conditional and counted in
slots, a slot being one critical section and not a second, so it is not a latency and `SEC-11`'s
"as a decision and never as a latency" stands. Service premise: the deadline driver is granted the
sign lock within `B` slots of every instant. Enabling premise, in one of two forms: the comparison
holds at every driver sample from slot `t0` to slot `t0 + B` (`BtcPolicy.Progress.latch_within`,
run by `BtcPolicy.Exhibits.Progress.bounded_service_latches`), or the time ratchet has read `T` on
the armed node at `t0`, under the clamp on the arm bit as it stood before the decision and the
driver comparing at the ratchet, whatever the wall reads after (`BtcPolicy.Progress.latch_within_of_read`,
run by `BtcPolicy.Exhibits.Progress.read_past_survives_backward_wall`). Under both, the latch is
set by slot `t0 + B + 1`. A wall stepped back below `T` before either form holds is outside the
premise: `BtcPolicy.Exhibits.Progress.alternating_samples_never_latch` serves the driver at every
other slot at a sample below `T`, a store prune tick between them samples past `T`, and the node
never latches. A post-wrench coordinator's flood of signed requests can make the service premise
false: in `BtcPolicy.Progress.f13_starved` the schedule grants the flood ahead of the driver at
every slot. Where a premise fails, the unconditional sentences above govern.

**DUR-16** There is no abort of the safety track and there MUST be no cancel operation for a
pending spend. Once armed, no key, PIN, or command cancels Lockdown; the user can truthfully say
"I cannot stop it, nobody can." A cancel would also be a duress oracle: cancel-then-refresh
completes under the normal PIN and is held under duress. The Escape is the implicit cancel
(`SPN-33`).

**DUR-18** A rebooted armed node is dead (`STO-1`): it holds no schedule, no partials and no
key, and contributes nothing further. Armed survivors attempt the sweep from `T`.
Survival alone supplies no quorum. Completion requires enough eligible exact shares and a
successful finalizer. Prior shares can still contribute. Lockdown remains independent, and
coins without a permitted Normal-path exit depend on Recovery. Killing nodes is denial, never theft.

## The sweep

**DUR-19** The sweep is best-effort. Each node's fire-time checks govern its own authority and
broadcast. A failed check cannot change arming, freeze or the Lockdown decision. If no permitted
Normal-path spend completes for an output, its exit is Recovery.

**DUR-20** Each selected Escape's fire window is `[T, T + combine_slack_secs]` for the overlay's
CURRENT `T`, not capped by its commitment's expiry. It is installed at that Escape's holder
decision, and every hot acceptance and every holder decision MUST visit every selected entry and
write its window at the `T` that event writes, under BOTH PINs and whether or not `T` actually moved
(`DUR-13`, `DUR-14`): an actual shrink MUST NOT trigger a traversal a non-shrink does not, because
`DUR-14` shrinks only on an armed node and a traversal that ran only there would be work a
normal-PIN twin does not do (`DUR-1`). The write lands only on the candidate registered in the
Escape role with the entry's id (`DUR-10`): a candidate in the spend role keeps `SPN-30`'s window
whatever ids the set holds, and the visit itself is unchanged, every entry visited under both PINs.
That `T` is the one the event writes: a holder decision's by
`DUR-13`, a hot acceptance's by `DUR-14`. The result is that all selected windows share one `T` and
one close; without it an Escape selected under an earlier, later `T` would keep a window `SPN-41`
closes at the new `T + slack` before the Escape's own opened. Re-broadcast continues while the
window is open and that Escape is not confirmed; the loop is finite, and widening
`combine_slack_secs` widens the sweep horizon. Retained accounting shadow windows MUST be written
on the same visit schedule. `DUR-21` through `DUR-31` apply per target using the shared view and
retained history.

**DUR-21** Before ANY automatic partial of a selected Escape is released, the node MUST establish
that Escape's admissibility in this order. It MUST release nothing of it and advance no release
bookkeeping if any step fails. Evaluate each target's own gates on the shared history and view.
The steps are as follows. The ladder's rung
transactions exist; one batched mempool read over the whole ladder finds which rung, if any, is
resident (a resident txid outside the ladder is an error); the sweep environment of `DUR-22` is
computed, refusing on conflicting claims, missing target grounding, a retirement mask, or an
unusable view; each rung's maximum finalized vsize (`CHN-16`) is computed; each rung's admissibility
(`DUR-23`, `DUR-24`) is decided; the rung is selected (`DUR-26`); the selected rung's ancestry is
validated (`WTC-24`); and the authorization fence in `DUR-29` is passed before committing latch,
release cursor and queued effects. A shared data failure can refuse several targets. Arm and
Freeze do not read these verdicts.

`BtcPolicy.RetainedRelease.checkLadder` establishes the authenticated ladder and retained floor
before `BtcPolicy.RetainedRelease.choose` selects a rung. A missing denominator refuses that
preparation. Membership, vsize, fee and ancestry observations are
supplied by the respective checks.

Registry-based formal scope: the following declarations check the selected-resident accounting
model and its ladder refinements. They do not carry the retained history fence. For the base
rung, `BtcPolicy.PreRelease.Attempt.verdict` reads
`BtcPolicy.PreRelease.attempt`'s record in this order and reports the first step that fails, and
`BtcPolicy.Kernel.firePass` releases nothing of a candidate `BtcPolicy.Kernel.Env.withholds` names. On the
refined composed run, `BtcPolicy.PreRelease.release_origin` proves that every partial an honest node's fire
pass emits for an Escape-role candidate follows a verdict releasing rung 0 at that pass, read from that
node's latest observation and its history, with no premise that the release was authorized;
`BtcPolicy.PreRelease.no_premature_exposure` carries it to every inventory row whose signer's key was never
extracted. `BtcPolicy.PreRelease.refusal_preserves` proves that a failed verdict releases nothing of that
Escape and leaves its cursor as it was, and `BtcPolicy.PreRelease.lift_safety` that arming and freezing need
no Escape's verdict. Possession is not read (`BtcPolicy.PreRelease.verdict_reads_no_possession`). On the
composed run of `BtcPolicy.Recovery`, when every fire pass carries the computed verdict and every ladder pass
lists no release, `BtcPolicy.Recovery.to_prerelease` makes the run a refined one and
`BtcPolicy.Recovery.no_premature_exposure` gives the same inventory result;
`BtcPolicy.Exhibits.CommonRun.coerced_refined` runs the coerced history that way from checked ingress to
inclusion. Two nodes with one `BtcPolicy.Silence.pubNode`, at one observation and one authorized set, withhold
the same Escapes (`BtcPolicy.PreRelease.failingAt_pub`). Over the optional ladder,
`BtcPolicy.Ladder.Attempt.verdict` reads the same order with every rung, `DUR-26`'s selection included, and
fails at `BtcPolicy.PreRelease.Stage.latched` when the latch refuses an admissible choice; on a ladder of the
base alone it is `BtcPolicy.PreRelease.verdict` (`BtcPolicy.Ladder.verdict_one_rung`). On the composed run its reads
are the acting node's at a ladder pass (`BtcPolicy.RungRelease.readAt`), and the observed instant carries no freshness
bound. On that run the fire pass judges an Escape with rungs by its base alone; on the refinement beside it the
fire pass's verdict is taken over the whole ladder (`BtcPolicy.LadderRelease.releaseOk`), and
`BtcPolicy.LadderRelease.base_origin` proves that every partial an honest node's fire pass emits there for an
Escape-role candidate with rungs follows the ladder's verdict releasing a rung, with the base admissible, at that
node's own read and latch; `BtcPolicy.LadderRelease.refused_base` that an Escape whose ladder refuses its base releases
nothing at that pass.

**DUR-22** At each pass compute the protected value separately for each target Escape from
the coherent view of `WTC-10` and the retained accounting history. The node MUST NOT store
the computed value for use in a later pass. The history is independent of registry residency.

A checked material record MUST retain its ordered inputs with signed claims, the exact base
transaction shape, known base and rung bytes and their actual non-witness txids. All inputs
and variants MUST survive registry pruning, expiry, compatible replay and rebirth. A refused
selection with no complete checked record contributes no restored inputs. A selected id can
acquire its record through a later checked registration. Keep the exact bytes, ordered inputs,
exact outputs and authorization provenance of every transaction in the local authorized
history that the proofs use (`SPN-33`). Use commitment ids only to look up records. For each
record `f`, its family envelope `F(f)` is every transaction with its ordered input
outpoints, version, zero locktime, Escape sequences and ordered output scripts, irrespective
of output values or fees. This includes every potentially finalizable rung, including an
earlier, stripped or as-yet-unseen rung. `CHN-16` requires "the same ordered input set, the
same ordered output script set" and "Every rung is separately user-signed over its own exact
bytes."

A spender edge is `(outpoint, actual non-witness txid)`. Build the edges of a variant from its
exact inputs and the inputs of every proper ancestor proved through its input txids in the
node's authorized history. A conflict requires different actual spender txids on one
outpoint, one in each variant's proven closure. Shared ancestors with the same spender do
not supply conflict. Exclude `f` for a target `e` only on evidence of a conflict for every
pair of variants in `F(e) × F(f)`. Fixed ancestor edges can prove this, as can a fixed
ancestor whose exact bytes place it outside the other envelope and whose input is spent by
every variant in that envelope. Incomplete proofs supply no exclusion. A walk MUST NOT
enumerate output-value variants or truncate the accounting floor. Use the work limits in
`STO-7`; on exhaustion include uncertified pairs or refuse the pass.

Commit retirement of `f` only if the node's journal contains no local partial authorized
for egress for any variant in `F(f)`, across every input, role and commitment. The exact
bytes of a node-authorized transaction `X` MUST prove it is outside `F(f)` and consumes
at least one input of `f`. Require the linked `WTC-10` observation of `X` in block `(h,b)`
of the named tip `(H₀,t)`, with `h ≤ H₀` and `H₀ − h + 1 ≥ 10`. The confirming block
counts as one. Retirement relies on the premise that every later canonical chain retains
that original tip's prefix through `H₀ − 9`. Neither `WTC-7`'s settled depth nor a bound
on each individual rollback implies this premise. `BtcPolicy.Retirement.t10_preserves_transaction`
takes the checked scan, authenticated block links, active named tip, block-local inclusion of
the exact txid, the depth check and the permanent prefix premise. It concludes that the
same txid remains included at the certified height. It takes no position on future Bitcoin
chain selection.

Retirement MUST atomically recheck the journal and the permit bindings in `DUR-29`. It
stores the permanent envelope and input mask, the `(X,h,b,H₀,t)` certificate and its block
anchor. It prohibits automatic Escape authorization for that envelope even after rebirth
or an expiry or commitment change. A matching authorized claw-back MUST restore counting
before its partial can leave while preserving the mask (`DUR-36`). A conclusive reorg
removing a committed certificate's block MUST latch a process-lifetime retirement-evidence
fault and suppress new automatic Escape authority. Missing or failed observations cannot
establish removal. Never clear the journal or mask or recall an earlier partial. This
fault does not supply a claw-back gate or alter the Lockdown decision.

Apply the protected-value rule independently of which coins the coordinator includes (`OPR-33`).
For a coherent view `V`, let `B` be the full `WTC-10` watched unspent map, including immature
confirmed outputs and vault-authorized resident unconfirmed outputs. Independently ground
input values in `A` from current `B` or confirmed-prevout evidence, retained checked
confirmed-value evidence, or exact outputs of proven authorized ancestors in the checked
view. Record and pin the evidence and its generation. Supplied parent bytes, script equality,
a signed witness claim, and bare authorization membership alone supply no grounded value.

```text
Countable(f) = not Retired(f) or ExposedInEnvelope(f)
K_e = {e} ∪ {f : complete retained selected record, Countable(f), no proved Exclude(e,f)}
C_e = union of input outpoints of K_e, counted once per outpoint
X_e = exact output outpoints of selected Escape variants verified in the Escape role,
      whose every signed input value equals an independently grounded value in A
H_e = input outpoints actually consumed by proven authorized proper ancestors of e
      active or resident in V
D_e = sum(value_C(o) for o in C_e)
    + sum(B[o] for o in dom(B) outside C_e ∪ X_e ∪ H_e)
```

Before using `D_e`, compare every restored claim for each outpoint in `C_e` to all retained
claims for that outpoint and all independently grounded values available in `V`, including
`B`. Refuse the attempt on disagreement. Every target input MUST have an independently grounded
value equal to its signed claim, including an unconfirmed input. Unknown, consistent claims
of other counted records still restore value. Unknown evidence gives no output exclusion and
does not remove an unrelated live output. The target and all counted inputs take precedence
over both exclusions, even if a counted input spends another Escape's change. An empty
denominator is an error. Coverage and every other fire-time gate remain independent of arm,
Freeze and Lockdown.

`BtcPolicy.EscapeAccounting.co_confirmable_not_excluded` takes both actual transactions in
their envelopes, a parent-closed valid shared branch and txid identity for transaction shapes.
It proves that the bounded lineage check cannot exclude the pair. `own_input_floor` takes an
accepted denominator and duplicate-free target input outpoints. `compatible_input_floor` also
takes the other material record, its passing compatibility check and duplicate-free combined
outpoints. These prove the respective input floors. `retired_spender_survives` connects a successful
inclusive-ten retirement to `BtcPolicy.Retirement.t10_preserves_transaction`, with the same
authenticated links, active tip, block-local inclusion and retained prefix premises. Success
supplies the checked range captured by the accepted look. The authenticated certificate blocks
must match that range.

**DUR-23** Per rung: `fee = total_in − Σ outputs`; `vsize` MUST be positive; and
`fee ≥ escape_feerate_floor × vsize` compared in arithmetic that cannot overflow, never as a
truncated integer feerate.

**DUR-24** Per rung, coverage MUST hold on **outputs**: `delivered × 100 ≥ protected_value ×
escape_coverage_pct`, where `delivered` is the sum of output values whose script derives from
the escape descriptor within `max_derivation_index`. `DUR-22` counts the target's independently
grounded inputs in `protected_value`. With correct input values and authorization, consensus
validity and the actual rung passing this check at honest-node automatic authorization, the rung
delivers at least that percentage of its actual inputs. Count one row per distinct actual
finalized transaction with such authority on one canonical branch. The aggregate upper bound on
fees is `(100 − escape_coverage_pct)%` of those transactions' summed input values. This includes
recycled value and treats vault change as part of the difference between inputs and delivery.
A rung unable to meet this inequality at the needed feerate cannot pass the coverage gate.
`BtcPolicy.Coverage.burn_bound_aggregate` assumes for every row that delivery is at most inputs,
inputs are at most its own denominator, and the row passes coverage. The accounting obligation
is discharged per authorization by `BtcPolicy.EscapeAccounting.controlled_coverage` and
`own_input_floor`, under a successful controlled authorization and distinct target outpoints.
Equality of ground values to actual amounts remains a premise of the bound. The bound needs no
depth premise.
Ordinary claw-back authority follows `DUR-36`.

**DUR-25** Admissibility before release MUST be evaluated at each rung's **maximum** finalized
vsize, so it still holds once the missing signatures land; after finalization it MUST be
re-evaluated on the exact finalized transaction at its exact vsize.

**DUR-26** Rung selection MUST be:

```
if the ladder has one rung:   rung 0 if admissible, else fail
target   = bump target (DUR-30), or 0 on any error or no reading
required = max(target, escape_feerate_floor)
needed   = the cheapest rung whose fee ≥ required × its maximum finalized vsize, else the top rung
choice   = the cheapest ADMISSIBLE rung ≥ needed,
           else the most expensive admissible rung (the cap),
           else fail
selected = max(choice, current latch)
if selected is not admissible: fail        # a lower rung cannot replace a higher live one
```

A fee-pressure reading is never new liveness authority: an error reading it falls back to the
sealed floor.

**DUR-27** The latch MUST be monotone and bounded by the ladder length, so the loop cannot
bump, unbump and rebump as a median jitters, and a reorg re-broadcast does not raise it (the rung
re-sent is the one `DUR-28` finalizes, `DUR-31`).
Partials MUST be released for the prefix from the lowest admissible rung through the latch, within
`SPN-38`'s budget, and a
rung the node's own predicate refused MUST be released to nobody: a partial on an inadmissible
rung is finalizable authority in `t − 1` compromised hands. **Prefix** here is the CUMULATIVE
release obligation across fire passes, not a retransmission of its beginning on every pass;
`SPN-38` owns how the passes are batched and advances the cursor that makes them cumulative.
That budget can afford no rung, and then no part of the prefix is ever released. `SPN-38` says "If
`affordable_rungs = 0`, release nothing and advance no release bookkeeping on this pass"; the
budget reads only this node's `per_peer_quota_per_min`, which `NCH-15` says "is per node, not
sealed", and the candidate's inputs per variant. At `NCH-15`'s default quota of 600 that is every
candidate over 598 inputs per variant, and at a quota of 3 every candidate over one input per
variant (`SPN-38`'s boundary rows). A node whose budget affords no rung of a candidate releases
no partial of it, its base included, on any pass, and since `DUR-8` says the release gate is "the
sole authority to export a new partial", that node contributes no partial to any quorum on the
candidate at another node: for a selected Escape the duress sweep gets nothing from it, and whether
the Escape still reaches a quorum rests on the other nodes (`DUR-28`). No check at the node's
ingress refuses such a request, and `SPN-38` names no refusal or event for the starved candidate. The Operator program's screen does not see a node's quota: `OPR-83`
says its screen of a Spend's input set at 598 inputs is "the most `SPN-38`'s release budget admits
per variant at `NCH-15`'s default quota of 600", and that "Selection uses only the bracket's checked
chain evidence, the sealed manifest, the amount, the destination and the fee snapshot". The limit
for a claw-back, which has no such screen, is the one `OPR-35` gives.
`BtcPolicy.Cursor.zero_rule_agrees` takes `affordableRungs quota inputs = 0` and proves the cap is
`none` for every release floor, lowest admissible rung and last rung, so by its definition
`BtcPolicy.Cursor.pass` releases nothing at that quota and input count whatever the latch.
`BtcPolicy.Cursor.prefix_covered` takes `affordableRungs quota inputs ≠ 0` and a rung `r` with
`max c.floor c.a ≤ r`, `r ≤ c.latch`, `r ≤ c.last` and
`r < max c.floor c.a + k * affordableRungs quota inputs`, and proves `r` released within `k`
passes from candidate `c` with the cap anchored on `F`, over passes that keep the quota, the input
count, the latch, the lowest admissible rung and the last rung as they were and move only the
release floor; neither result models a pass that settles the candidate, raises its latch or
changes its lowest admissible rung.
Each authorized input of each rung MUST pass the identity and journal fence in `DUR-29` before
the node queues it. The ancestry check at `DUR-21` applies to the selected rung. A resident base
that passes fee and coverage remains in the unscheduled prefix even when the replacement's view
reads its prevouts as spent by the base itself. Transport of queued rows follows `DUR-29`.

**DUR-28** Automatic Escape finalization takes the highest rung at or below the latch with
`≥ t` distinct eligible signers on every input. `DUR-29` owns which held witnesses are eligible.
Quorum on an Escape's own commitment id IS cross-node agreement on that Escape, and it is
reached per Escape — several selected Escapes may each gather `t` on different
subsets of nodes. That agreement covers the base transaction, not the ladder. `SPN-32` requires
"the same **ordered rung txids**, including the empty list" on a compatible repeat; first accepted
deliveries can nevertheless leave different nodes retaining different subsets of already signed
rungs. `NCH-24` requires that "the rung is found by txid" and "the user-signature hash matches",
so a higher rung present at fewer than `t` nodes cannot gather a quorum from that split alone.
With a common base and matching user-signature material, stripping can therefore downgrade the
sweep to the base at its own fee when that base is admissible. This fallback requires enough
successful fire passes, quotas and partial delivery within the fire windows; it promises neither
unconditional admissibility nor confirmation. The *Held partial* set defined in `CONTEXT.md`
describes possession. One honest node MUST NOT give automatic Escape partial authority to two distinct
co-confirmable transactions in its fixed first-authorization cohort (`DUR-10`). The scope is
this node's two automatic authorizations. The argument needs both complete retained cohort
records in both passes, stable grounded values, distinct actual txids, valid transactions on
one chain, sound universal conflict proofs, permanent masks checked before each authorization,
and coverage of at least `BtcPolicy.Coverage.floorPct`. Each pass restores the inputs of both
co-confirmable families, so `BtcPolicy.Coverage.floor_single_sweep` applies with their nonzero
combined disjoint input value and combined deliveries at most that value. Inclusion of a late
record, a signature from another node or ordinary claw-back authority supplies no such premise.
Two transactions can confirm through those routes (`F59`, `DUR-36`). This claim needs no depth
premise.
`BtcPolicy.EscapeAccounting.one_node_controlled` proves the contradiction from two successful
automatic authorizations and the premises above. It takes both records in the opposite passes,
monotone retirement masks and a journal retaining the first authorization, parent closure in
both views, txid identity, the given ordered duplicate-free inputs, coverage at the policy
floor, positive combined inputs and conservation on the shared branch. The full runtime's
cohort-to-pass and valid-chain correspondence remain external to this theorem.
The finalized transaction MUST pass `DUR-23` and `DUR-24` again at its exact vsize.

Formal scope: for `DUR-26` to `DUR-28`, over one selected Escape and reads supplied per pass,
`BtcPolicy.Ladder.select_sound` proves that a selected rung is admissible and at or above the latch, and
`BtcPolicy.Ladder.latch_bounded` and `BtcPolicy.Ladder.track_mono` that each node's latch stays inside the
ladder it retains and never decreases. `BtcPolicy.Ladder.inventory_provenance` proves that every partial in
the inventory names an extracted key or was emitted by its honest signer for a rung admissible at that
pass, inside `SPN-38`'s interval, and `BtcPolicy.Ladder.refused_not_released` that a refused rung is
released to nobody. The historical `BtcPolicy.Ladder.finalize` reads the finalizing node's *Held partial* set
(`BtcPolicy.Ladder.held`), and a rung's count reads only its own transaction's records
(`BtcPolicy.Ladder.quorum_own_rung`). `BtcPolicy.Ladder.common_base_fallback` is the downgrade under its
premises, the base's quorum in that node's possession among them, which the theorem takes and does not
derive. The journaled path supplies per-rung eligible possession to the same projected walk
through `BtcPolicy.RetainedRelease.projectedRank`. Given a successful
`BtcPolicy.RungAssembly.finalAtWith` at `m`, `BtcPolicy.RungAssembly.finalAtWith_sound` gives
quorum in the supplied records at `m`, the latch bound and absence of quorum in the supplied
records at every higher rung within that bound. On the composed run, `BtcPolicy.RungRelease.releaseOk` admits
a ladder pass only with the release `BtcPolicy.Ladder.release` computes at the node's own read, the rungs
the candidate retains and its own latch.
`BtcPolicy.RungRelease.rung_origin` proves that every partial such a pass emits is a rung that release lists, the
base only while the candidate's `released` bit is clear,
`BtcPolicy.RungRelease.inventory_provenance` adds those rungs to the inventory's alternatives, and
`BtcPolicy.RungRelease.refused_rung` that no row such a pass adds is the release of a rung index above the base that
the candidate's own predicate refused there. Over every step of that run, `BtcPolicy.Retained.latch_on_ladder` proves
the latch inside the ladder at each honest node, and `BtcPolicy.Retained.lifetime_mono` that the latch and the
release floor never fall within one retained lifetime, which a fresh registration after pruning ends. On the
refinement whose fire pass carries `SPN-38`'s account (`BtcPolicy.LadderRelease.starvedAt`), the base is released
only where that account lists it: a fire pass queues only the base of a candidate with a rung affordable and its
release floor at rung 0 (`BtcPolicy.ReleaseQuota.fire_quota`), a ladder pass whose release lists rung 0 queues the
base while the candidate's `released` bit is clear (`BtcPolicy.ReleaseQuota.ladder_base`, at a node whose ids are
distinct), and, under `BtcPolicy.Kernel.Registration.preserve`, a candidate with no rung affordable gets nothing at
either pass (`BtcPolicy.ReleaseQuota.starved_silent`) and the bit both passes set holds the base to one row within a
lifetime (`BtcPolicy.ReleaseQuota.base_once_paths`). A fire pass that releases the base also moves the release floor
past rung 0 (`BtcPolicy.Kernel.firePass_keeps`), as either pass that releases the base does. The shared per-peer
quota (`NCH-15`) is not claimed. Nothing here
promises a fee the chain asks for or a confirmation.

**DUR-29** The finalized rung MUST pass package assembly and the backend's mempool-acceptance
test (`WTC-24`, `WTC-26`) and MUST be re-authorized under the store lock — this Escape still in
`selected_escapes` with `sweep_active` AND its own duress bit set, not frozen, window open —
immediately before the send, as
the linearization point between arming
and sending. A resident lower rung is replaced by RBF; the replacement MUST spend exactly the
same ordered outpoints.

For an automatic Escape release, finalization and send, pin the relevant registry, selection,
ledger, authorized-lineage and view generations and the exact transaction and sighash bindings.
Take backend observations outside node locks. At the reservation or retirement commit and again
at authorization under the existing release lock ownership, compare the pinned view (including
tip and mempool sequence) and generations with the current checked observations and local state.
A change invalidates the permit for a new authorization. Each new attempt to obtain such a
permit is bounded by `WTC-10` and must read the complete applicable history again. This rule
joins checked observations and local execution; the backend can move after the check.

Before any local partial can leave, the node MUST atomically claim its reserved slot and record
its exact commitment, transaction bytes and non-witness txid, user-signature hash, input,
sighash message, signer and signature. Only the exact same row can reuse that slot (`STO-7`).
Examine all matching authorized rows when testing exposure of an envelope (`DUR-22`).
This fence
applies to direct, queued, relay and cached effects of every role and rung. If new authorization
fails its applicable eligibility or history checks it MUST queue nothing and keep its cursor.
Use the automatic Escape's coverage, window, per-entry and retirement gates only for that role.
Ordinary Hot, refresh and claw-back release uses its own applicable preflight, including current
role and prevout evidence and the applicable registry generation under `SPN-38`.
For ordinary Hot, that evidence is the successful current direct prevout observation of the
exact candidate inputs under `WTC-2` (“an unspent output INCLUDING this node's mempool, with a
confirmed flag; batched”), bound to the ordinary release attempt and the applicable registry
generation. A missing or failed required observation supplies no release evidence. A null reply
does not show an unspent output, while a positive reply for a live unconfirmed output can supply
direct prevout evidence. That evidence does not establish the parent's
membership in this node's authorized set, transitive ancestry, or the `WTC-24` ancestor count.
This is separate from the confirmed script/value comparison at ingress (`SPN-25`) and the
assembly walk (`SPN-39`).
An automatic Sweep snapshot fault alone cannot withhold those rows. A claw-back also uses the
applicable commit checks of `DUR-36`. Record authorized authority before queueing even if
transport never succeeds.
Retirement and this write serialize. Retained journal authority and existing world exposure survive candidate removal
independently of possession, successful delivery and settlement. An unexpected history
bookkeeping failure MUST set the irreversible process-lifetime journal fault, preserve previously
recorded authority and suppress new partial egress in all roles. Ordinary reservation refusal
for exhausted space leaves the fault latch alone. A poisoned critical lock takes `DUR-9`'s
distinct path. An independently established certificate-removal fault
with sound journal state takes `DUR-22`'s automatic-only path. Record failures through the
existing driver or request outcome, with fixed details that reveal no selection, PIN or
retirement bit.

Transport uses the same authorized row and its existing queue entry on the first dispatch,
each endpoint attempt and each retry. Bind the payload to the recorded commitment, exact
transaction variant, user-signature hash, signed input and sighash, signer and signature. Bind
the dispatch to the original recipient, order and deadline. No fresh release permit is required
for this transport. Do not sign a rung, rebind a row, advance or reset the release cursor,
extend the deadline or reset the queue to dispatch it. Follow the schedule under `SPN-38`
and `NCH-7`–`NCH-9`, including `NCH-7`'s “fresh nonce, fresh timestamp, fresh signature” in
the outer envelope for every endpoint. Apply `NCH-24`–`NCH-26` at the receiver and keep their
expiry and retry semantics. Verify exact recorded authority before dispatch. `DUR-9`'s poison
stop applies. Ordinary Lockdown still permits the in-flight Escape combine under `DUR-7`.

Finalized transaction broadcast is a separate authorization. Assembly MUST use only eligible
witnesses. An eligible witness is a valid partial held in this resident candidate's canonical PSBT,
with its exact signature bytes bound to the commitment, exact rung and transaction variant,
user-signature hash, signed input, sighash and signer. `NCH-25` says a duplicate "never displaces
the first". Re-registration after removal
starts a new candidate lifetime with its own retained rows, even under the same commitment.
A local witness additionally requires the exact row in this node's authority journal. For automatic
Escape finalization, use the same eligible witness set to count the quorum and to select the
witnesses on every input of the finalized rung. A quorum of exact remote witnesses can satisfy
assembly without a local signature.
Every selected local witness MUST still be journaled at the send check. The prepared assembly
must belong to the current pass. `SPN-39` requires assembly and mempool acceptance work "On
every fire pass, for each due candidate". A quorum of remote witnesses that reaches this node from
peers whose own `T` (`DUR-13`) is earlier, before this node's window opens, is therefore not
assembled until a pass finds the Escape due (`DUR-31`). An eligible top rung that
fails a later assembly or send check ends that attempt without trying a lower rung on the same
pass. The final send MUST pass its own current check above.
First delivery of an already-authorized row can complete a peer's quorum after this sender
would refuse to authorize the row again. An honest finalizer still applies its own assembly
and current send checks. A recipient with enough authority can use the earlier signature.

`BtcPolicy.RetainedRelease.publish_records_before_fanout` takes one successful locally checked
publication. It preserves the earlier journal and gives a journal row for every expanded
`BtcPolicy.Federation.fanout` row. `released_world_has_journal` takes a successful base or ladder
`releaseWith` and journal witnesses for its prior exposures with this node's signer. It preserves
that claim for the resulting local exposures. Peer receipts extend world authority separately.
The kernel's projected message is symbolic. The exact row also carries the authenticated variant,
user-signature binding, signed input values and symbolic signature identity. `BtcPolicy.RetainedRelease.transport`
takes a dispatch furnished by the existing scheduler. `BtcPolicy.RetainedRelease.transport_exact`
takes a successful dispatch and proves it matches the exact queue slot and journal row. Transport
checks the deadline, journal integrity and poison gate without reading a current view or release
permit. `BtcPolicy.RetainedRelease.send_refuses_changed_view` rejects a rung submission if a stamp
member changed. `BtcPolicy.RetainedRelease.send_records_exact_witnesses` takes a successful send
and proves that the broadcast records the prepared permit's witnesses and that each local witness
is in the current journal. Production must supply the checked current generations,
authenticated variants and the first-retained canonical rows for the registry's current birth,
witness weights from the selected bytes, complete retained history, and the physical release
lock. `BtcPolicy.RetainedRelease.send_refuses_later_pass` takes a permit for the entering pass
and rejects it after the driver advances that node's pass identity. Network scheduling, endpoint envelopes, ingress/receipt
correspondence and paired PIN work remain open.

Historical formal scope: on the composed run with the check before release, `BtcPolicy.Assembly.Execution` admits an
assembly only when every resident under its commitment passes its class's check at the node's latest
observation and its own history (`BtcPolicy.Assembly.checkAt_iff`): `t` distinct signers on every input of the
node's possession, `WTC-24`'s ancestry, the backend's package verdict, and for the Escape `DUR-24` at the
assembly's pass and `DUR-23` at the exact finalized vsize. That size is computed from a supplied weight for each
input's finalized witness; under the stated relation `BtcPolicy.Assembly.Fits` it is at most the maximum the
release checked (`BtcPolicy.Assembly.exact_le_max`, `BtcPolicy.Assembly.exact_fee_of_max`).
`BtcPolicy.Assembly.submitted_in_order` proves that every submission, of a Hot spend, an Escape or a claw-back, is
of a resident whose package test was earned at an earlier admitted assembly and which the send's own state
re-authorizes; the send reads no backend (`BtcPolicy.Assembly.send_admits`), so a state change between them
counts (`BtcPolicy.Exhibits.Assembly.frozen_after_assembly`) and a backend that moves after the assembly does not
(`BtcPolicy.Exhibits.Assembly.backend_moves_after_assembly`). Over a ladder's per-pass reads,
`BtcPolicy.Assembly.rungCheck` is a rung's assembly as a replacement of the resident lower rung. On the composed run,
as a layer over the run whose fire passes check the whole ladder, `BtcPolicy.RungAssembly.assemble_sound` proves that an
admitted rung assembly is the historical possession-only finalization on the ladder, counted on that rung's own
transaction, and passes that check at the node's own read, and `BtcPolicy.RungAssembly.sent_in_order` that every rung a
node sends was assembled by it earlier and is re-authorized at the send's own state. Over the store that compares the
user-signature hash, `BtcPolicy.ClassAssembly.guard_sound` proves that an assembly on that run's base path passes
each resident's class check and, for an Escape, is the finalization of rung 0, and
`BtcPolicy.ClassAssembly.assemble_sound` that a rung's assembly is the finalization over that store. The backend's
verdict, the witness weights and the per-pass ladder reads are inputs, and nothing here says anything confirms.

The current decision is `BtcPolicy.RetainedRelease.assemble`. It uses the retained denominator,
the projected eligible rank, the fee check at actual finalized vsize, replacement ancestry and
the package verdict. It takes no instant and reads no due test, and neither does
`BtcPolicy.RungAssembly.assembleOk` or `BtcPolicy.ClassAssembly.assembleOk`: each admits a rung's
assembly before the node's window opens, which `SPN-39` and `DUR-31` do not. The window is read at
the send: `BtcPolicy.RetainedRelease.sendOk` requires `BtcPolicy.RungAssembly.sendOk`, which reads
`Kernel.due` at the send's own instant. The pass identity is independent of the clocks
(`BtcPolicy.RetainedRelease.beginPass`), so the formal model also admits a send inside the window
on a permit assembled earlier in the same pass. No theorem carries `SPN-39`'s due test at a rung's
assembly. On successful retained assembly,
`BtcPolicy.RetainedRelease.assemble_uses_projected_rank` identifies the resident Escape, checked
ladder, projected rank and selected witnesses from that rung's eligible possession.
The transition records the exact checked rung and shared view stamp for
`BtcPolicy.RetainedRelease.send`.
The premises are the supplied coherent read, exact transaction and signature-message authentication
and finalized witness weights. This transition concerns admission and send.

**DUR-30** The **bump target** MUST be a pure function of the confirmed chain: with `tip` the
node's tip height, `anchor = tip − (tip mod 6)`; `median` = the 50th-percentile feerate of the
block at `anchor` in sat/vB, computed by the algorithm `WTC-2`'s backend contract fixes
(`WTC-15`); `target = ⌊median / 5⌋ × 5`, quantised **down**. No mempool reading, no fee estimator
and no wall clock may enter it. Different quantised medians can give different targets.
The following convergence argument assumes `SPN-38`'s "common ladder with compatible
user-signature hashes", a common lowest admissible rung, affordable overlapping release intervals
and enough successful passes and partial delivery within the fire windows.
`DUR-28` finalizes "the highest rung at or below the latch with `≥ t` distinct eligible signers
on every input". Completion also requires the later checks for the selected rung. A fee split can
leave a cheaper rung under fee pressure. A local admissibility split can leave every rung short of
quorum even at the same tip (`SEC-21`). Three choices reduce fee-signal differences: quantising the
anchor to six blocks means nodes whose tips differ by
a block usually read the same block, though tips straddling a multiple of six (5 and 6 anchor to 0
and 6) do not; the five-unit step means nodes reading different blocks usually agree, though
medians straddling a step boundary (4 and 5) do not; rounding down means the ladder never charges
for pressure the chain is not showing. No reading means no pressure, which sets `target = 0` and
leaves `required` at the sealed floor — it does NOT mean the base rung is selected, because
`DUR-26` still takes the cheapest ADMISSIBLE rung at or above `needed` and still applies
`selected = max(choice, current latch)`.

`BtcPolicy.Cursor.split_finalizes_lower_latch` concerns supplied release intervals. It takes a
positive affordable-rung count, a common lowest admissible rung `a ≤ L`, space for rung `L + 1`,
enough passes that `L < a + k × affordableRungs`, and a finalizer latch at least `L`. With
fresh cursors at latches `L` and `L + 1` the interval walk selects `L`. Delivery, exact eligibility
and later checks are separate premises for sending a transaction.

**DUR-31** A selected Escape MUST NOT be marked broadcast. On every pass that finds a selected
Escape due (`SPN-38`, `SPN-39`) the node re-classifies that Escape's ladder: any rung confirmed ⇒
the paired spend's Hold and every conflicting
hot candidate are cleared (`SPN-33`) and that Escape stays resident and unlatched so an in-window
reorg permits a new attempt; a rung resident at or above the latch ⇒ nothing; otherwise ⇒
combine and send subject to `DUR-28`'s rank, "the highest rung at or below the latch with
`≥ t` distinct eligible signers on every input", and `DUR-29`'s later checks. These branches
decide only this Escape's own attempt: on the resident branch the node combines and sends no rung of
it on that pass. Before the Escape's own fire window opens (`DUR-20`) no pass finds it due, so the
node finalizes, assembles, tests and sends nothing of it, whatever partials it holds. Settlement
is `SPN-33`'s, read off what the network shows and not off this classification, mempool or
confirmed alike: `SPN-33` says "When any transaction settles — seen in
the mempool or confirmed, including a confirmed armed Escape — the node MUST remove from the pending
log the settled id, its paired sibling, and every other hot candidate that shares an input with it".
So a rung another node sent, resident at or above the latch while the paired spend is still
pending, settles at the node's settlement of it without waiting for a confirmation: the entries
`SPN-33` names leave the pending log then, the paired spend's among them whenever that spend shares
an input with the rung, and the settlement refunds no reservation (`SPN-33`: "Mempool-only
settlement MUST NOT refund a reservation"). `SPN-39`'s "settle it if the network already shows it
(in mempool or confirmed) rather than re-sending" is that settlement together with the resident
branch's no-send.
A reorg does not itself raise the latch. A confirmation that spends another target's
required input bars that target while the spend is in its checked view. A confirmation by
itself does not bar a co-confirmable target. Apply `DUR-22`'s compatibility and retirement
checks and `DUR-29`'s current permit and egress fence on each new authorization and finalized
send. Already-authorized partial transport follows the exact recorded authority rule in
`DUR-29`. Registry removal still
follows `SPN-41`. The journal, retained input values and retirement masks survive that removal.

On the historical classed run, `BtcPolicy.Lifecycle.Execution` refuses a kernel send under a commitment with an
Escape-role resident, so a selected Escape's sends, rung 0 included, take the rung path, and
`BtcPolicy.Lifecycle.escape_never_broadcast` proves that no Escape of an honest node is marked broadcast. A rung send
needs a live permit left by the same node's assembly of that rung's txid; the observation that assembly read must
show no rung of the ladder confirmed and none at or above the latch, nor the rung itself, resident
(`BtcPolicy.Lifecycle.quiet`). A rung's assembly is admitted only for the rung the shared walk picks at the node's
latch over variant-bound possession (`BtcPolicy.ClassAssembly.assembleOk`), a re-send after a reorganization included.
The journaled path supplies eligible possession to that walk and checks `BtcPolicy.Lifecycle.quiet` at assembly and
send. In the historical run, a permit ends at the node's next fire or ladder pass or pruning, at a step that
births a record under its commitment at the node, a fresh registration or a rebirth, at the node's settlement of a
transaction of that Escape's ladder, and at the send that uses it (`BtcPolicy.Lifecycle.permit_lifetime`,
`BtcPolicy.Lifecycle.permit_birth`, `BtcPolicy.Lifecycle.permit_settle`, `BtcPolicy.Lifecycle.permit_consumed`),
so an in-window re-send of the same rung needs a new assembly at a new reading, and a higher rung's replacement needs
its own. A refused repeat request keeps the permit; after a pruning and a fresh registration the old assembly
authorizes no send, and a permit read before a rung's confirmation authorizes none after the node settles it
(`BtcPolicy.Exhibits.Lifecycle.stale_tuple_refused`, `BtcPolicy.Exhibits.Lifecycle.fresh_after_prune`,
`BtcPolicy.Exhibits.Lifecycle.settle_ends_permit`). After a rung above the base is confirmed and settled, an in-window
reorganization re-sends it on a new assembly (`BtcPolicy.Exhibits.Lifecycle.reorg_resend`). For the base,
`Kernel.settle` marks the Escape itself settled, on a mempool sighting of another sender's base as on a confirmation,
and `Kernel.due` does not read that mark on an Escape-role candidate (`BtcPolicy.Kernel.due_escape_pre`; the earlier
body is `BtcPolicy.Kernel.duePre`, and the two agree wherever no Escape is marked settled,
`BtcPolicy.Kernel.due_eq_pre`, `BtcPolicy.Lifecycle.due_eq_pre_run`). So after a node settles its Escape's base,
`DUR-29`'s replacement of the resident base by a higher rung and the re-send after a reorganization are admitted
(`BtcPolicy.Exhibits.Lifecycle.settled_base_blocks_replacement`, `BtcPolicy.Exhibits.Lifecycle.settled_base_blocks_resend`),
with the latch and floor as they were (`BtcPolicy.Kernel.settle_track`, `BtcPolicy.Lifecycle.ladder_track_mono`), and a
permit read before the settlement authorizes no send after it (`BtcPolicy.Exhibits.Lifecycle.base_settle_ends_permit`).
The earlier theorem that stated the refusal, `settled_refuses_send`, is withdrawn with the repair.
`SPN-39`'s "settle it if the network already shows it (in mempool or confirmed) rather than re-sending" is read at each
attempt, as this requirement's re-classification: a send needs the assembly's observation to show no rung of the ladder
confirmed and neither the rung sent nor any rung at or above the latch resident; on the run of
`BtcPolicy.Exhibits.Lifecycle.settled_base_blocks_resend` the base's assembly at the reading that shows it confirmed is
refused. Below this layer the kernel's own send reads no network, so a settled
Escape is due again at the fire pass, the package test and the kernel send
(`BtcPolicy.Exhibits.Lifecycle.settled_kernel_send_widened`), a widening chosen explicitly with this reading; this
layer refuses every kernel send of an Escape. The settlement half is the kernel's own settle step, below this layer:
`Kernel.settle` reads presence alone, the same whether the observation showed the transaction resident or confirmed
(`BtcPolicy.Settlement.settle_reads_seen_only`), and `BtcPolicy.Lifecycle.quiet` reads no pending entry.
`BtcPolicy.Exhibits.Lifecycle.reorg_resend` settles a confirmed rung at the latch, which clears the pending entry of
the hot spend sharing its input, and `BtcPolicy.Exhibits.Lifecycle.resident_no_send` refuses the assembly of that rung
resident; no exhibit settles a rung at the latch on a mempool sighting.
`BtcPolicy.Lifecycle.submitted_origin` proves that every rung in the submission history was sent by an honest node at
a state that re-authorizes the Escape, on a permit whose assembly no step of that node's in between ended. No step
removes a submission (`BtcPolicy.Lifecycle.history_kept`), a rung send moves no chain or ledger state
(`BtcPolicy.Lifecycle.send_moves_no_chain`), and the Recovery classification is the history's reading at the truth
(`BtcPolicy.Lifecycle.awaiting_tie`), so a chain move changes it while the history stays
(`BtcPolicy.Lifecycle.chain_step`). What a confirmed rung clears, the
re-classification of the other selected Escapes, the release quota and the bytes are not modelled here; the backend's
verdict and chain events are inputs, and nothing here says anything confirms.

**DUR-32** On any sweep failure — pre-release inadmissibility, no preflight context, no quorum,
post-finalization inadmissibility, package rejection, broadcast error — the node MUST log and
continue. Lockdown at `T` has already happened; the outcome is frozen funds and Recovery, never
theft. A `fail` from `DUR-26` is the designed fail-safe, not an error path.

**DUR-33** A confirmed armed Escape MUST clear from the pending log the candidates it defeated —
its paired spend and every hot candidate sharing an input — exactly as a normal settlement does;
the confirmation refunds none of their reservations, which are refundable only under `POL-18`'s
condition (`POL-18`: "a reservation is refundable exactly when it is unexposed, its signed expiry
has strictly passed on the wall sample `POL-19`'s expiry disjunct reads, and its candidate is no
longer resident"). *(The reference
implementation once removed only the paired candidate on this path — `DEF-5`.)*

## Residuals stated here

**DUR-34** **Censorship.** If the duress Carrier reaches fewer than `t` nodes, nodes that
recorded its intent can still arm at a later accepted Carrier's holder decision naming the marked
pair, including after the intent retires (`DUR-5`, `NCH-40`). A node that never recorded the
intent inherits no mark from it. If no holder decision sets its arm bit, it stays unfrozen and a
hot spend already pending can finalize once it is due (`SPN-38`). That spend is
user-authored and user-destined, so the attacker reaches funds only if they also hold the hot
wallet's keys. Admission remains metered, but `POL-20` states: "The Hot budget provides an
**acceptance-time admission bound**, not a rolling completion-loss bound." Gate 8's early
PIN-independent nonce-log capacity refusal consumes, retains, signs and relays nothing.
Gate 20a's history capacity refusal uses `SPN-23`'s “stage and propagate the bound refused
intent”, so a later holder decision naming the same spend can inherit its mark. A
delivery-horizon refusal keeps the
nonce tombstone and the relay record and follows the gate-specific staging rules `SPN-9` owns —
signing no partial on either path, creating no intent only at gate 10; neither contributes a
coerced partial. A refusal at gate 13, 14 or 16, including a PIN-attempt lockout's (`MAN-23`),
stages the intent with `SPN-23`'s gate 12 binding, so a later holder decision naming the exactly
matched pair inherits its mark. That binding has limits. On a node on which no holder decision
arms before a pending spend's partial is released, that spend can finalize, unmarked by the
binding, when:
- the retained key is already pruned when gate 12 looks, for example after a forward wall-clock
  step past the commitment's expiry, since `SPN-34` does not "choose a log-pruning clock";
- the spend, Escape or rung bytes of the duress request, or of an ordinary copy refused at gate
  13, 14 or 16 whose holder decision would otherwise inherit the mark, differ from every retained
  key for that spend's transaction and expiry, so no exact lookup matches (`SPN-23`: "a hash alone
  or a similar request MUST NOT supply a hit"), although the spend commitment is the pair's;
- the duress request's expiry is re-quoted, which names a different spend commitment (`CHN-27`:
  "A changed transaction or expiry gets a fresh commitment and evaluation");
- gate 10 refuses the duress request or the node never receives it, so no intent exists.
Each limit still needs a pending spend and, for any gain, the hot wallet's keys. What is at stake
is not only the spend the duress request names but every pending spend, admitted before or after
the duress entry, whose partial this node releases before a holder decision arms the node, since
arming is what freezes "every candidate with `hot = true`, existing and future, at once"
(`DUR-11`). Each was metered when admitted (`POL-16`), and the bound quoted above from `POL-20` is
"not a rolling completion-loss bound", so it does not bound the total that finalizes this way
across several windows.
Apart from these, a previously admitted pending spend
finalizes unfrozen only on a node where no holder decision arms before its partial is released:
after a true total drop, under sustained admission censorship, or when the spend becomes due
before the duress Carrier's holder decision on that node, since for the cohort scope of `DUR-8`
"The timing is a property of the schedule, not a delivery guarantee". Closed in a later version
by a direct user-to-node path.

**DUR-35** **Forged receipts** can over-arm a proper subset of honest nodes — an admitter plus
`t − 1` forged holders — which is fund-identical to censorship and lands on the same residual:
Lockdown at `T`, then Recovery, never theft. An adversary who can partition delivery per link,
passing `t − 1` relays to one node while blocking the links among the rest, obtains a genuine
split; that adversary is stronger than the untrusted relay of `DOM-2` and is out of model. The
exact shape `n = 2t − 1` (`CHN-2`) is what leaves no unfrozen signing quorum outside an armed
set while tolerating every `t − 1` withholding minority.
