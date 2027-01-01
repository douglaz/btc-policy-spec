# 05 — Duress and Lockdown

The two-track duress machine: how a duress PIN silently records an intent, how the federation
commits the arm once `t` members hold the Carrier, what the freeze suppresses, how `T` is
computed, why Lockdown at `T` is unconditional, and how the best-effort sweep selects, checks and
hands off its Escapes. `ADR-0012` is the decision record and its "Accepted residuals" section is the
honest boundary; `ADR-0030` records the decisions of revision 5. This document is the requirement
set.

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

The first sentence is the implementation's duty in full. What backs it comes in two tiers, and a
claim of SILENCE MUST say which tier it rests on.

**Tier 1, proved.** The observation classes are the response code, detail and body fields,
`/pending`, the `/healthz` fields, `/events` alert kinds, message kinds, destinations and lengths,
and the ordered effects. `S25.law1`: two federations whose nodes are pairwise related by
`S25.ordinaryPinTwin` (same policy, keys and limits; the Normal and Duress verdicts of every PIN
swapped, an invalid PIN invalid in both), run on the same schedule, give equal `observations`
whenever neither run's `crossedCutoff` is set. A run sets `crossedCutoff` at the first step whose
acting node, entering or leaving it, is armed with `max(ratchet, effective) ≥ T` (`DUR-7`), and keeps
it. The shared schedule gives both runs the same clock, backend, transport and fault inputs. `S25.law1Adaptive` is the same
for an observer that chooses each next action from what it has seen, for any number of steps. These
observations are semantic: they are not bytes on the wire, time, memory or lock counts. Past the
cutoff this set claims nothing.

**Tier 2, engineered and measured, outside every theorem.** The node MUST:

- keep the response timing class, lock counts, allocation counts, candidate visits and store-lock
  hold time equal under both PINs, by the constant-time selections and identical visits that the
  requirements below state;
- evaluate both enrolled PIN digests in constant work (`SEC-23`);
- wipe the PIN, and every buffer, stack area and Argon2 working memory that held it (`STO-11`);
- pad every relay and partial to the size its public shape fixes (`NCH-21`, `NCH-43`).

`F22` owns the measurement of timing and bytes over paired Normal and Duress runs. A Tier 2 property
is reported as engineered and as measured, never as proved equality.

A copy of fewer than `t` node keys that runs no node is not a node, and the
claim covers its holder when the adversary also holds no record of either PIN from any source. Such
a record is excluded whatever its source, because its holder can compare it with the PIN offered at
the wrench. A key copy can itself be a source: under either form of `MAN-4`, a copy
that answers as its node before the wrench gets the PIN because `NCH-27` says "The relay carries
the coordinator's bytes verbatim, PIN included". For the routable form, this assumes the copy
can derive the sealed channel key and present the binding that `NCH-44` requires. A copy taken
from a running host's memory can come with the guardian's two PIN digests (`MAN-21`), which puts
its holder outside the digest premise (`SEC-10`). Otherwise the copy can
receive a peer's partial signature, whose payload names its candidate and its `spend_purpose`
(`NCH-23`). That a key copy learns nothing more is argued here. No theorem carries this.

**DUR-2** Duress is two independent tracks. The **safety track** — freeze hot-class
finalization, then Lockdown at `T` — is keyed on the duress PIN alone plus `t`-of-`n`
confirmation, and depends on no chain view, balance, mempool, coverage or fee judgment. The
**sweep track** — combine the pre-signed Escape at `T` and hand it off — is best-effort, and every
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
its monotonic deadline `D` (`NCH-33`), and whether it is committed and locally accepted. The duress
bit records this node's own PIN verdict only: a wrong PIN sets nothing, and no peer's claim does. The
intent also holds its two commitment ids from the gate 12 lookup of `SPN-23`'s "Binding at the arm hook",
or once `SPN-23` has computed or exactly matched them later, using
`SPN-11`'s “fixed space for two commitment ids and a presence tag”. A refusal at gate 13, 14 or 16
stages the intent with that gate 12 binding, and a matched intent that leaves by the non-staged
exit at gate 15 retires with it (`SPN-23`). Gate 20a uses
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
exposed). Separate Carriers retain separate intents; staging or accepting a replay never arms by
itself. `S25.NodeState.holderDecision` is the decision.

**DUR-6** A receipt for an intent whose `deadline ≤ mono_now` MUST be ignored; one whose
`expiry ≤ now` MUST answer the fixed 30-second retry (`NCH-36`) and change nothing; a sender
already counted, an uncommitted duplicate, or a committed intent MUST be an idempotent no-op. A
new holder is admitted only at attempt time `< E` while `mono_now < D`.

**DUR-7** Once armed, the node MUST enter **Lockdown** at `T` **unconditionally**: no branch, no
chain view, no sweep failure and no further authorization can skip it, and a dedicated deadline
driver attempts it on every 1-second tick with no backend I/O, one lock and one comparison
(`armed ∧ max(ratchet, effective) ≥ T`). Lockdown is a latch that survives for the process lifetime with no reset;
every subsequent spend and refresh answers `FRAUD_SUSPECTED` / `lockdown` / `funds
quarantined by policy`, presented as automated fraud prevention and never as "duress PIN used".
Lockdown blocks
NEW signing and MUST NOT block the in-flight Escape combine the sweep needs. The transition
publishes the in-RAM latch first and then attempts the marker; a persistence failure neither delays
nor clears the latch. The latch is
persisted only as `STO-4`'s extended attribute. Recovery is the only exit for coins no other
permitted Normal-path spend can still move (`SEC-54`); Lockdown revokes no earlier signature.

`S25.tickLocks`: a tick at or past the cutoff latches Lockdown. It holds for every node state and is
by definition of the tick; it does not say that a tick is served (`DUR-15`). That Lockdown leaves the
selected Escape eligible is `S25.Candidate.eligible`, whose Escape case does not read the latch.

The **time ratchet** is the greatest effective time this node has read at a holder decision
(`DUR-5`), a refused Carrier's included, or at a hot acceptance, a repeat `SPN-23` accepts included,
under both PINs: at each such event `ratchet ← max(ratchet, effective time of that event)`. Nothing
else moves it — not a fire pass, a prune, a tick of this driver or of the store prune driver, nor a
refused request of any kind — and it is never lowered. Its readers are exactly three: this
driver's comparison, the close of a hot candidate's fire window (`SPN-38`) and the seed of a holder
decision's start (`DUR-13`). No other comparison reads the
ratchet; the samples a fire window's opening and close read are `SPN-38`'s. `DUR-13`'s hot domain
reads a hot candidate's close, and that is `SPN-38`'s comparison, not a fourth reader.

**DUR-8** **The release gate.** No partial signature MAY leave a node before its candidate's
authorized fire event. This gate is the sole authority to export a new partial. `DUR-29` binds
each actual input to its reserved record before queueing or export, and governs
transport of already-authorized rows. Every check that can block arming also
blocks signing at ingress, and a hot partial is released only when the node is NOT armed, with
the freeze bit set over every hot candidate under the same store lock that would release. So an
armed honest node releases no new coerced hot partial. Whether the target transaction can still
reach a quorum depends on its whole release history, not on the arm alone: a partial an honest node
released before it armed is not revoked, and a new commitment over the same transaction revokes no
existing signature authority. Only when no honest node ever opened the target by a normal-PIN
holder decision, under any commitment, do its
signatures come from `≤ t − 1` compromised nodes alone, and that is never a signing quorum. Without
that premise, stopping the target takes at least `n − t + 1` distinct honest nodes, none of whose
keys is extracted, that withhold authority for its signing messages through the Hold, released none
earlier, and receive the Carrier in time; fewer than `t` possible contributors are then left
outside that cohort. The timing is a property of the schedule, not a delivery guarantee. No theorem
carries this count. The coupling of arm and release, not the holder count, is the safety argument: with
`n = 2t − 1` a set of `t` holders contains as few as one honest member, so `t` receipts cannot
prove `t` honest nodes froze. The count schedules when the commit happens; the gate is what
holds. The gate is symmetric: a SpendRequest pair under EITHER PIN waits for the holder decision
of a Carrier naming it, with the local acceptance authority of `DUR-5` ("only for a Carrier
this node accepted, or replayed as accepted"), before its fire time is release authority, or `t − 1` malicious peers could
withhold receipts, collect a node's released share at fire time, and complete a coerced spend
before the duress carrier confirmed.

`S25.law3` carries the quorum statement. Take any run and any transaction with a destination that is
neither the vault nor the escape wallet. If no Normal opening at an honest node covers one of its
input signing messages, then no set of `t` distinct signers is counted for it on any input, and no
node hands it off with its exact input facts. A step that leaves the node armed is no Normal
opening, even when the Carrier that reached its quorum was normal and the duress bit came from
another (`DUR-5`). Its premises are a positive threshold, at least one input with one fact for each,
every node using the same signing-message function, and no other transaction having one of its
signing messages at the same input. A counted signer is a compromised node's key or a signature an
honest node exposed, and the run extracts fewer than `t` keys (`S25.extractedBelow`); signature
unforgeability is an assumption, not a theorem. The armed node's side is `S25.law2` (`DUR-11`).

**DUR-9** The gate MUST fail closed. A panic while holding the sign lock or the store lock
poisons it; a poisoned node MUST release nothing, MUST force the Lockdown latch through a path
that takes no lock, and MUST stop its driver passes so that a frozen heartbeat beside
`locked_down: true` is the external signal (`API-19`). That path, `poisonLatch`, sets the volatile
poison and Lockdown latches and waits for no persistence. Once it has returned, the node MUST begin
no signing, no partial authorization, and no transport or backend handoff, queued and retried ones
included; a handoff that completed earlier is not recalled. The fail-closed property MUST be asserted
by a test that poisons the lock and drives a fire pass, not left to the accident of lock order.
Opening the pair and setting the arm bit MUST be one atomic write: a duress candidate is never
observable as due-but-unfrozen. `S25.poisonLocks`: a poisoned commit latches Lockdown, from any node
state, by definition of the step. `S25.law2`: from a reachable node state, a poisoned node emits no
effect at all.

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
authorization of an automatic Escape partial, a withheld local share authorized for finalization
included, the node MUST fix its accounting cohort to the
selected Escapes with complete checked material records at that instant. A node that finalizes from
remote partials alone fixes no cohort and still evaluates the retained denominator of `DUR-22` at its
own authorization. Selection of an id from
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
the set present and never released. `active` and `sweep_active` are set by the same write, and the
formal core carries both as its one `armed` bit. A normal-PIN holder decision can insert a set bit through
`DUR-5`'s "pair duress bit", inherited over the "same **spend commitment**", into the Escape id
named by its own intent. Subject to the exception for those five gates, this insertion also applies when that intent connects the spend of one
registered pair to the already-open Escape of another over the same coins and registration is refused; the stored
pair identities do not isolate selection. `DUR-5`'s "A refused Carrier MUST NOT open any
candidate" preserves the existing opening bits. Node-wide `sweep_active` alone grants no
authorization to an entry whose duress bit remains clear.
The release gate above and `DUR-20`'s window write act only on the candidate registered in the
Escape role with that entry's id, the role `SPN-32` registers (`SPN-36`). `SPN-41`'s removal does
reach a spend, through the pair: it takes every selected Escape together with the spend registered
as its sibling. A candidate in the
spend role is gated by `SPN-38`'s due test alone, whatever ids the set holds, and the insertion
above is unchanged. The role must be read because the id does not carry it:
`CHN-24` says a commitment is "the exact-transaction binding a node evaluates, signs, records and
keys its replay log by", and no role is among the fields it binds, so an intent refused after its
commitments are computed and before gate 25 verifies its Escape (`SPN-5`, `SPN-27`) can name a
resident hot spend's exact transaction as its Escape. The role test reads only registration-owned
fields, the pair and its role, which are the same under both PINs, so the visit and the test are
identical work (`DUR-1`).
Each selected duress Escape is then gated, finalized and
re-authorized on its own: a node releases its partial on every one whose own
fire-time checks pass. Nodes therefore need not agree on which Escape fires and
are not asked to. Several distinct duress Carriers — a retry after a timeout, a re-composed
spend — each carry their own Escape and reach nodes in different orders, and with a single
selector honest nodes could split 2/2/1 on 3-of-5 so that nothing reached `t`. Selecting eligible
holder-confirmed Escapes gives each one an opportunity to finalize if it reaches `DUR-28`'s
"`≥ t` distinct eligible signers on every input" and passes its own gates.
`CHN-14` requires an Escape to "pay every destination output to the escape descriptor".
`DUR-28` limits authority from this node in its first-authorization cohort: "One honest node MUST
NOT give automatic Escape partial authority to two distinct co-confirmable transactions in its
fixed first-authorization cohort". Two transactions can still confirm through a late record or other
nodes' signatures. Choosing which one confirms is inside the powers `SEC-21` already
grants a post-wrench coordinator, which can "censor, selectively deliver". Every selected Escape's
coverage is delivered by its own outputs.

**DUR-11** The freeze applies to every candidate with `hot = true`, existing and future, at once.
A frozen candidate is never due, cannot authorize a new partial or finalize, and is refused at
the broadcast authorization even after mempool acceptance passed. `DUR-29` governs transport
of previously authorized rows. Refreshes and Escape candidates are unaffected.
The Hot-budget ledger is not touched by the freeze (`POL-21`).

An armed node MUST sign a refresh under the same role, registry and history rules as an idle node.
For a Spend or a Refresh, with equal public request and admission inputs, backend inputs, external
faults and Lockdown gate results, differences in arm, exposure or retirement bits MUST NOT change the
retained-history path's capacity or authorization verdict or its ordered work, and masked writes MUST
take the same work whether or not an envelope was retired or already exposed (`STO-7`).

`S25.law2`: for every step from a reachable node state, Lockdown, poison and the arm are sticky; an
armed node emits no effect that authorizes a Hot transaction; a poisoned node emits no effect at all.

**DUR-12** A hot spend already pending at a holder decision on a pair whose duress bit is set
MUST be suppressed by that decision: its fire is tombstoned and its partial never released. A
partial that the node authorized before the decision is not pending any more, and `DUR-8` governs it.
An unbound duress holder decision suppresses it too (`DUR-5`: "An unbound intent uses only its own
duress bit"). Until a holder decision sets the node's arm bit, the node is not armed and the
spend is not suppressed. A later accepted Carrier naming a marked pair can supply that decision,
including a pair marked by a duress entry refused at gate 13, 14 or 16 (`DUR-4`); the remaining
residuals, the limits of that binding among them, are `DUR-34`'s. The Operator's use of this
suppression against an unauthorized pending spend is `OPS-74`.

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
candidate in that role is escape-class, never hot (`SPN-27`, `CHN-30`). The seed and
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

`S25.NodeState.computeDeadline` is `T_computed` and `S25.NodeState.holderDecision` the write. The
bound on `T'` is arithmetic on that write. No theorem carries this.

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
to now, and the ceremony MUST say so (`MAN-29`). `S25.NodeState.acceptanceSchedule` is the update.

**DUR-15** The DELAY before Lockdown lands has no finite bound and this set claims none. The
transition needs the sign lock; the lock is unfair; the `/sign` bulkhead (`API-4`) sheds excess
jobs but cannot change the memory-hard service rate, which one node-wide work lock serialises;
and a post-wrench coordinator holding the auth key can mint validly signed requests
indefinitely. A semaphore bounds simultaneous jobs, not successive ones, and MUST NOT be
described as bounding this delay. What is bounded is the CONSEQUENCE: a
merely delayed node is still frozen and releases nothing (`DUR-8`), `E` bounds new holder and
arm decisions, and `D` bounds residency. Read "unconditional Lockdown at `T`" everywhere as a
statement about the decision, never about its latency (`SEC-11`).
`S25.tickLocks` is a statement about a tick that runs; no theorem says that a tick is served. A wall
stepped back below `T` before a served tick samples at or past it also defers the latch, unless the
time ratchet has already read `T`.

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
handoff. A failed check cannot change arming, freeze or the Lockdown decision. If no permitted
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
on the same visit schedule. The requirements below apply per target using the shared view and
retained history.

**DUR-21** Before ANY automatic partial of a selected Escape is released, the node MUST establish
that Escape's admissibility in this order. It MUST release nothing of it and advance no release
bookkeeping if any step fails. Evaluate each target's own gates on the shared history and view.
The steps are as follows. Named observations (`WTC-10`) find whether the exact Escape is resident; the sweep
environment of `DUR-22` is
computed, refusing on conflicting claims, missing target grounding, a retirement mask, a
certificate-removal fault, or an
unusable view; the bounds on its finalized vsize (`CHN-34`) are computed; its fee floor and coverage
(`DUR-23`, `DUR-24`) are decided; its fee evidence (`DUR-37`) is established; its ancestry is
validated (`WTC-24`); and the authorization fence in `DUR-29` is passed before committing the
journal row and queued effects. A partial the node's own checks refused is finalizable authority in
`t − 1` compromised hands, so it MUST be released to nobody. A shared data failure can refuse
several targets. Arm and Freeze do not read these verdicts. `S25.Candidate.releaseEvidence` is the
evidence test.

**DUR-22** At each pass compute the protected value separately for each target Escape from
the coherent view of `WTC-10` and the retained accounting history. The node MUST NOT store
the computed value for use in a later pass. The history is independent of registry residency. The
node MUST apply this requirement and `DUR-24` at partial authorization and again at the final
handoff (`DUR-29`).

A checked material record MUST retain its ordered inputs with signed claims, the one exact Escape
transaction and its actual non-witness txid. All inputs
MUST survive registry pruning, expiry, compatible replay and rebirth. A refused
selection with no complete checked record contributes no restored inputs. A selected id can
acquire its record through a later checked registration. Keep the exact bytes, ordered inputs,
exact outputs and authorization provenance of every transaction in the local authorized
history that the proofs use (`SPN-33`). Use commitment ids only to look up records. A
record `f`'s **envelope** is its version, zero locktime, ordered input outpoints with their
sequences, and ordered output scripts, irrespective of output values or fee.

A spender edge is `(outpoint, actual non-witness txid)`. Build a transaction's edges from its
exact inputs and the inputs of every proper ancestor proved through its input txids in the
node's authorized history. A conflict requires different actual spender txids on one
outpoint, one in each transaction's proven closure. Shared ancestors with the same spender do
not supply conflict. Exclude `f` for a target `e` only when their envelopes differ and both proven
closures are complete and conflict; an ancestor supplies a conflict with the other Escape only when
its exact bytes place it outside that Escape's envelope. Incomplete proofs supply no exclusion. A
walk MUST NOT truncate the accounting floor. Use the work limits in
`STO-7`; on exhaustion include uncertified pairs or refuse the pass.

Commit retirement of `f` only if the node's journal contains no local partial authorized
for egress for any transaction in `f`'s envelope, across every input, role and commitment. The exact
bytes of a node-authorized transaction `X` MUST prove it is outside that envelope and consumes
at least one input of `f`. Require the linked `WTC-10` observation of `X` in block `(h,b)`
of the certificate's named tip `(H₀,t)`, with `h ≤ H₀` and `H₀ − h + 1 ≥ 10`. The confirming block
counts as one. Retirement relies on the premise that every later canonical chain retains
that original tip's prefix through `H₀ − 9`. Neither `WTC-7`'s settled depth nor a bound
on each individual rollback implies this premise.

Commit only with the certificate applicable to the current tip under `WTC-10`. Retirement MUST
atomically recheck the journal and the permit bindings in `DUR-29`. It
stores the permanent envelope and input mask, the `(X,h,b,H₀,t)` certificate and its block
anchor. It prohibits automatic Escape authorization for that envelope even after rebirth
or an expiry or commitment change. A conclusive reorg
removing a committed certificate's block MUST latch a process-lifetime retirement-evidence
fault and suppress new automatic Escape authority, at partial authorization and at final handoff.
Missing or failed observations cannot
establish removal. Never clear the journal or mask or recall an earlier partial. This
fault is distinct from `DUR-29`'s journal fault, and neither changes the arm, the deadline or the
Lockdown decision.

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
X_e = exact output outpoints of selected Escapes verified in the Escape role,
      whose every signed input value equals an independently grounded value in A
H_e = input outpoints actually consumed by proven authorized proper ancestors of e
      active or resident in V
protected_value = D_e = sum(value_C(o) for o in C_e)
                      + sum(B[o] for o in dom(B) outside C_e ∪ X_e ∪ H_e)
```

Before using `D_e`, compare every restored claim for each outpoint in `C_e` to all retained
claims for that outpoint and all independently grounded values available in `V`, including
`B`. Refuse the attempt on disagreement. Every target input MUST have an independently grounded
value equal to its signed claim, including an unconfirmed input. Unknown, consistent claims
of other counted records still restore value. Unknown evidence gives no output exclusion and
does not remove an unrelated live output. The target and all counted inputs take precedence
over both exclusions, even if a counted input spends another Escape's change. Sums are checked; an
empty or overflowing denominator is an error. Coverage and every other fire-time gate remain
independent of arm, Freeze and Lockdown.

`S25.NodeState.protectedValueWith` is the computation, and `S25.protectedValueNormative` fixes its
work limits at `STO-7`'s, by definition. `S25.lineageBounded` keeps every lineage proof inside its
limits. When the target's own walk is incomplete, `S25.countableIncomplete` keeps every unmasked
selected record counted and `S25.consumedIncomplete` leaves `H_e` empty. No theorem carries that a
proved exclusion is sound on a Bitcoin chain.

**DUR-23** For each Escape: `fee = total_in − Σ outputs`; `vsize` MUST be positive; and
`fee ≥ escape_feerate_floor × vsize` compared in arithmetic that cannot overflow, never as a
truncated integer feerate.

**DUR-24** For each Escape, coverage MUST hold on **outputs**: `delivered × 100 ≥ protected_value ×
escape_coverage_pct`, where `delivered` is the sum of output values whose script derives from
the escape descriptor within `max_derivation_index`. `DUR-22` counts the target's independently
grounded inputs in `protected_value`. With correct input values and authorization, consensus
validity and the exact Escape passing this check at honest-node automatic authorization, the Escape
delivers at least that percentage of its actual inputs. Count one row per distinct actual
finalized transaction with such authority on one canonical branch. The aggregate upper bound on
fees is `(100 − escape_coverage_pct)%` of those transactions' summed input values. This includes
recycled value and treats vault change as part of the difference between inputs and delivery.
An Escape unable to meet this inequality at the needed feerate cannot pass the coverage gate.
`S25.NodeState.escapeCoverageOk` is the check, and `S25.law4` (`DUR-28`) has every Escape handoff
pass it. No theorem carries the aggregate bound.

**DUR-25** Admissibility before release MUST be evaluated at the Escape's **maximum** finalized
vsize (`CHN-34`), so it still holds once the missing signatures land; after finalization it MUST be
re-evaluated on the exact finalized transaction at its exact vsize.

**DUR-37** **Fee evidence for the Escape.** Composition prices the Escape for one delivery form,
*standalone* or *CPFP* (`OPR-38`); the request does not name it. Before authorizing a partial, the
node MUST hold evidence bound to the exact accepted member, its resident generation and the current
chain view: grounded prevouts and ancestry, unsigned shape, the applicable non-witness standardness
checks, verified user witnesses, the exact signed fee, the absolute fee cap (`POL-12`), and the
sealed floor met at the checked **upper** bound on finalized vsize (`CHN-34`). The floor is an integer
sat/vB rate (`MAN-9`). Missing or inconclusive evidence grants no partial authority.

**One fee test before the witness.** That floor is the only fee test there, on every node alike,
provisioned with an escape operator (`MAN-42`) or not. The node MUST NOT compare the fee with the
standalone requirement (`WTC-15`) at that step, and needs no reading of it. A partial goes to the
peers, and any one of them that holds the table can finalize with it and export, so what this node can
deliver by itself is not the question. The grant gives away no more than the Escape does. Every output
outside the vault pays the escape wallet (`CHN-14`), and `DUR-24` holds what that wallet receives. The
fee is at least the sealed floor and at most `POL-12`'s cap. Whoever completes the quorum with the
partial has that one transaction. No theorem carries this argument as a whole; `S25.law4` carries the
class, the coverage and the final check of each Escape that a node hands off.

**The delivery.** At finalization the node MUST verify the complete witness and make the fee checks on
the exact witnessed transaction at its exact vsize; no fee check reads a size bound there. The fee MUST
meet the sealed floor at that vsize. Then two pieces of current evidence choose the delivery, in this
order:

1. the backend accepts the transaction on its own (`WTC-26`): `Broadcast`, whatever the signed fee is;
2. the **below-floor result**: the backend refuses the transaction for its fee alone, and the signed
   fee is below the standalone requirement, read afresh, at that vsize: `ExportEscapeParent`
   (`DUR-38`), which only a node with an escape operator has;
3. anything else delivers nothing on that pass, and a later pass inside the window asks again.

The two can disagree. The requirement can move between the two reads, and Bitcoin Core judges a fee
that includes the delta its operator set with `prioritisetransaction`. A transaction that the backend
accepts below the requirement is broadcast: it pays what every Escape pays, and the node's own mempool
holds it. `DUR-31` says "resident in the mempool ⇒ nothing", so while it stays there this node does
not export it either, also when no other mempool takes it: denial, not theft. One that the backend
refuses for its fee at or above the requirement has no delivery on that pass, and neither has one
refused for any other reason. So a parent that the backend refuses is never broadcast, and without
the table a parent below the requirement never leaves the node, unless its backend accepts that parent
on its own.

At handoff, apply the same choice again with current evidence, including a fresh fee reading for a
below-floor export. `S25.CheckedTx.preWitnessFee` and `S25.Candidate.finalHandoff` are the two checks.
`S25.preWitnessHolds` takes a passing `S25.CheckedTx.preWitnessFee` and a vsize at or below the upper
bound: at that vsize the fee meets the sealed floor. `S25.exportedInWindow` (`DUR-38`) has every export
come from a node whose policy provisions an escape operator. No theorem carries that a fee these checks
admit relays or confirms.

**DUR-28** Automatic Escape finalization requires
`≥ t` distinct eligible signers on every input. `DUR-29` owns which held witnesses are eligible. The
finalized witness carries exactly `t` of them per input, in descriptor order.
Quorum on an Escape's own commitment id IS cross-node agreement on that Escape, and it is
reached per Escape — several selected Escapes may each gather `t` on different
subsets of nodes. Completion requires enough
successful fire passes, quotas and partial delivery within the fire windows; this set promises neither
unconditional admissibility nor confirmation. The *Held partial* set defined in `CONTEXT.md`
describes possession. One honest node MUST NOT give automatic Escape partial authority to two distinct
co-confirmable transactions in its fixed first-authorization cohort (`DUR-10`). The scope is
this node's two automatic authorizations. The argument needs both complete retained cohort
records in both passes, stable grounded values, distinct actual txids, valid transactions on
one chain, sound universal conflict proofs, permanent masks checked before each authorization,
and coverage of at least `MAN-9`'s lower bound. Each pass restores the inputs of both
co-confirmable Escapes, so their combined deliveries are at most their nonzero
combined disjoint input value, and both cannot cover one denominator. Inclusion of a late
record or a signature from another node supplies no such premise.
Two transactions can confirm through those routes (`F59`). This claim needs no depth
premise. `S25.Figures.disjointCoverage` carries the last step only, for a positive denominator, a
coverage of at least that lower bound, and combined deliveries at most the denominator. No theorem
carries the rest of the argument.
The finalized transaction MUST pass `DUR-23`, `DUR-24` and `DUR-37` again at its exact vsize.

`S25.law4`: every Escape handoff from a reachable state has escape class, passes the coverage check
on that step's chain view and retained history, and carries for every input exactly `t` witnesses
from distinct signers that verify in descriptor order. The handoff's exact checked member is
resident and passes `S25.Candidate.eligible` at the handoff sample after retirement. The exact
witnessed transaction passes `S25.Candidate.finalHandoff` for the dispatched kind. Those checks
carry the time window and fee evidence.

**DUR-29** The finalized Escape MUST pass package assembly (`WTC-24`) and, to be broadcast, the
backend's mempool-acceptance test (`WTC-26`); an exported parent passes `DUR-37`'s below-floor check
instead. It MUST be re-authorized under the store lock — this Escape still in
`selected_escapes` with `sweep_active` AND its own duress bit set, not frozen, window open —
immediately before the handoff, as
the linearization point between arming
and sending.

For an automatic Escape release, finalization and handoff, pin the relevant registry, selection,
ledger, authorized-lineage and view generations and the exact transaction and sighash bindings.
At reservation, retirement commit, partial authorization and final handoff, obtain a fresh
`WTC-10` bracket outside node locks after slow work. Take applicable current fee or exact
acceptance evidence before the closing collection and tip read, including after session
authentication for an export. Under the existing release lock ownership immediately compare the
pinned tip, cache binding, relevant observations and node-local generations to the fresh view and
local state. A change invalidates that permit. Each new attempt to obtain one is bounded by
`WTC-10` and reads the complete applicable history again. The backend can move after the check.

Before any local partial can leave, the node MUST atomically claim its reserved slot and record
its exact commitment, transaction bytes and non-witness txid, user-signature hash, input,
sighash message, signer and signature, bound to the candidate generation and the original dispatch
deadline. Only the exact same row can reuse that slot (`STO-7`).
Examine all matching authorized rows when testing exposure of an envelope (`DUR-22`).
This fence
applies to direct, queued, relay and cached effects of every role, and to a withheld local share
before this node's own assembly uses it. If new authorization
fails its applicable eligibility or history checks it MUST queue nothing. Only public transport
charges the outbound queue, and a full queue yields no new authorization (`STO-16`).
Use the automatic Escape's coverage, window, per-entry and retirement gates only for that role.
Ordinary Hot and refresh release uses its own applicable preflight, including current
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
An automatic Sweep snapshot fault alone cannot withhold those rows. Record authorized authority
before queueing even if transport never succeeds.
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
transaction, user-signature hash, signed input and sighash, signer and signature. Bind
the dispatch to the original recipient, order and deadline. No fresh release permit is required
for this transport. Do not sign again, rebind a row,
extend the deadline or reset the queue to dispatch it. Follow the schedule under `SPN-38`
and `NCH-7`–`NCH-9`, including `NCH-7`'s “fresh nonce, fresh timestamp, fresh signature” in
the outer envelope for every endpoint. Apply `NCH-24`–`NCH-26` at the receiver and keep their
expiry and retry semantics. Verify exact recorded authority before dispatch. `DUR-9`'s poison
stop and the journal fault apply. Ordinary Lockdown still permits the in-flight Escape combine under `DUR-7`.

Handoff of a finalized transaction is a separate authorization. Assembly MUST use only eligible
witnesses. An eligible witness is a valid partial held in this resident candidate's canonical PSBT,
with its exact signature bytes bound to the commitment, exact transaction,
user-signature hash, signed input, sighash and signer. `NCH-25` says a duplicate "never displaces
the first". Re-registration after removal, where `SPN-32` allows it,
starts a new candidate lifetime with its own retained rows, even under the same commitment.
A local witness additionally requires the exact row in this node's authority journal. For automatic
Escape finalization, use the same eligible witness set to count the quorum and to select the
witnesses on every input. A quorum of exact remote witnesses can satisfy
assembly without a local signature.
Every selected local witness MUST still be journaled at the send check. The prepared assembly
is bound to the candidate generation, the exact witnesses and the view it was checked on, and
must belong to the current pass. `SPN-39` requires assembly and mempool acceptance work "On
every fire pass, for each due candidate". A quorum of remote witnesses that reaches this node from
peers whose own `T` (`DUR-13`) is earlier, before this node's window opens, is therefore not
assembled until a pass finds the Escape due (`DUR-31`). The final handoff MUST pass its own current
check above, in every role, serialized with arm and poison: a stale assembly is cancelled with no
handoff, no change of exposure and no change of broadcast status.
First delivery of an already-authorized row can complete a peer's quorum after this sender
would refuse to authorize the row again. An honest finalizer still applies its own assembly
and current send checks. A recipient with enough authority can use the earlier signature.

Record the handoff, the backend's answer and checked presence on the network separately. A transport
or backend reply is never settlement. `S25.NodeState.authorize` and `S25.NodeState.handoff` are the
two authorizations.

**DUR-38** **`ExportEscapeParent`.** An Escape that finalizes with `DUR-37`'s below-floor result, where
the backend refuses it for its fee and its signed fee is below the standalone requirement, leaves
the federation only as the exact finalized parent, sent to an **authenticated, authorized
escape-operator session bound to the vault and the recipient**, at or before `T +
combine_slack_secs` and strictly past `T + delivery_horizon_secs`, which is past the concealment
horizon. That interval is empty unless `delivery_horizon_secs < combine_slack_secs`. The startup
check for an empty interval is `MAN-9`'s. At the defaults it is `(T + 60, T + 180]` (`MAN-7`). The
node records the recipient and the result as a public post-horizon effect; the `/events` schema is
unchanged. It MUST NOT submit a parent with that result standalone or export it to anyone else. At
export apply `DUR-29` and `DUR-37`, which requires "a fresh fee reading for a below-floor export". A
missing or invalid session refuses it. An export is neither a broadcast nor a settlement. What the
escape operator does next is `OPR-86`.

**The session.** `[escape_operator]` provisions it node-locally (`MAN-42`), and a node without that
table has no session and never exports. Custody is governed by `OPS-60`. A session is one connection, which the node
opens to the link the table pins: loopback on the node's own machine, or anywhere else TLS 1.3 with
both ends authenticated, to the pinned endpoint and the TLS identity pinned for it. It adds no route
to `API-2`.

On that connection the node and the escape operator MUST each prove possession of the credential
with HMAC-SHA-512 over a message that binds five values: the vault's `wallet_id` (`CHN-6`), the
provisioned recipient, the txid of the exact parent, a nonce the node drew for this connection and a
nonce the escape operator drew for it. The two proofs MUST differ in a direction label, so that
neither can be returned as the other. A session is *authenticated* when the escape operator's proof
verifies over those five values, and *authorized* when the recipient it names is the provisioned
one. It serves one parent on one connection.

The node MUST verify the escape operator's proof before it sends any byte of the parent, and MUST
send the parent only on the connection that carried that proof. It MUST refuse the export when the
proof is missing or does not verify, when it names another vault, recipient or parent, or when the
connection is not the provisioned link. A refused or failed session sends no parent. An existing
Lockdown latch stays set because `DUR-7` says it "survives for the process lifetime with no reset".
A further attempt inside the interval uses
fresh nonces. `WIR-41` fixes the frames of the exchange, the proof message and its direction labels.

`S25.exportedInWindow` proves, for every step of a node from any state, that each
`ExportEscapeParent` the step emits falls strictly past `T + delivery_horizon_secs` and at or before
`T + combine_slack_secs` on that step's effective time, and goes to the provisioned recipient
through a session that is present, authenticated and authorized and whose proof binds this vault,
that recipient, the exported parent's txid and the provisioned link. `S25.exportLive` proves the
other direction at one node. Its premises: an opened Escape candidate that a duress selection names,
on an armed node that is not poisoned, with all the checks in `S25.ExportReady` passing, including
the session binding, coverage, quorum and fee evidence. Under those premises the candidate is
eligible and the node offers the export exactly when the effective time is in the interval.
`S25.defaultExportLive` instantiates that at `MAN-7`'s defaults and adds that no export is offered
at or before the default horizon. In all three the session's flags and bound values are inputs: the
model contains no HMAC and no TLS, so that a proof verifies only over the values it was computed
from is a premise. No theorem carries that the escape operator is reachable inside the interval, nor
what it does with the parent.

**DUR-31** A selected Escape MUST NOT be marked broadcast. On every pass that finds a selected
Escape due (`SPN-38`, `SPN-39`) the node re-classifies that Escape by named observations under
`WTC-10`: confirmed ⇒
the paired spend's Hold and every conflicting
hot candidate are cleared (`SPN-33`) and that Escape stays resident so an in-window
reorg permits a new attempt; resident in the mempool ⇒ nothing; otherwise ⇒
combine and hand off subject to `DUR-28`'s quorum and `DUR-29`'s later checks. These branches
decide only this Escape's own attempt. An earlier handoff, whatever its answer, never permanently
suppresses an eligible attempt inside the window, after an eviction or a reorg included. Before the
Escape's own fire window opens (`DUR-20`) no pass finds it due, so the
node finalizes, assembles, tests and sends nothing of it, whatever partials it holds. Settlement
is `SPN-33`'s, read off what the network shows and not off this classification, mempool or
confirmed alike. So an Escape another node sent, resident while the paired spend is still
pending, settles at the node's settlement of it without waiting for a confirmation: the entries
`SPN-33` names leave the pending log then, the paired spend's among them whenever that spend shares
an input with the Escape, and the settlement refunds no reservation.
A confirmation that spends another target's
required input bars that target while the spend is in its checked view. A confirmation by
itself does not bar a co-confirmable target. Apply `DUR-22`'s compatibility and retirement
checks and `DUR-29`'s current permit and egress fence on each new authorization and finalized
handoff. Already-authorized partial transport follows the exact recorded authority rule in
`DUR-29`. Registry removal still
follows `SPN-41`. The journal, retained input values and retirement masks survive that removal.

**DUR-32** On any sweep failure — pre-release inadmissibility, no preflight context, no quorum,
post-finalization inadmissibility, package rejection, broadcast or export error — the node MUST log and
continue. Lockdown at `T` has already happened; the outcome is frozen funds and Recovery, never
theft. A refusal by `DUR-21`'s checks is the designed fail-safe, not an error path.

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
  step past the commitment's expiry, since `STO-6` has the replay log "pruned at commitment
  expiry";
- the spend or Escape bytes of the duress request, or of an ordinary copy refused at gate
  13, 14 or 16 whose holder decision would otherwise inherit the mark, differ from every retained
  key for that spend's transaction and expiry, so no exact lookup matches (`SPN-23`: "a hash alone
  or a similar request MUST NOT supply a hit"), although the spend commitment is the pair's;
- the duress request's expiry is re-quoted, which names a different spend commitment (`CHN-27`:
  "A changed transaction or expiry gets a fresh commitment and evaluation");
- gate 9, the relay-queue reservation after it (`STO-16`) or gate 10 refuses the duress request, or
  the node never receives it, so no intent exists.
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
before the duress Carrier's holder decision on that node, since `DUR-8` says
"The timing is a property of the schedule, not a delivery guarantee". Closed in a later version
by a direct user-to-node path.

**DUR-35** **Forged receipts** can over-arm a proper subset of honest nodes — an admitter plus
`t − 1` forged holders. The armed nodes follow the Lockdown rule of `DUR-7`, under the served-tick
premise below. An adversary who can partition delivery per link,
passing `t − 1` relays to one node while blocking the links among the rest, obtains a genuine
split; that adversary is stronger than the untrusted relay of `DOM-2` and is out of model. The
shape `n = 2t − 1` (`CHN-2`) leaves at most `t − 1` nodes outside a set of at least `t` armed
nodes. This count also leaves a quorum when at most `t − 1` nodes withhold and every other node
can sign. These counts establish neither delivery nor liveness under partition.

**On real links** the acceptance stands (`ADR-0031` decision 3). Assume the adversary controls
delivery between honest endpoints, holds none of their keys and observes only the link. Under
`NCH-44`, "every connection between two nodes MUST be TLS 1.3 with both ends authenticated by
certificate". Given confidentiality and peer authentication on that connection, the adversary can
drop or delay traffic. Neither property is proved over the wire.

The resulting censorship case is `DUR-34`'s: a "hot spend already pending can finalize once it is
due" if an unfrozen quorum can still sign it, or if enough partials have already escaped. The
spend is user-authored and its admission was metered. `POL-20` says "The Hot budget provides an
**acceptance-time admission bound**, not a rolling completion-loss bound." An armed node latches
Lockdown on a served tick at or past the cutoff, by definition of the tick (`S25.tickLocks`,
`DUR-7`). `DUR-15` says "no theorem says that a tick is served". Recovery exclusivity is subject
to `SEC-54`'s premise: "when no already-signed payment, in-flight Escape, user-signed refresh, or
other permitted Normal-path spend can still move that coin".

An agreement round would also depend on delivery over the controlled links. The operational
response is owned by `OPS-75`: "the Operator MUST alert on a link that stays failed". No theorem
establishes Carrier delivery or the split over real links.
