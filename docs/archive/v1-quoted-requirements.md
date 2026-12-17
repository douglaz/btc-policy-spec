# Requirements of Protocol v1 that frozen records quote

Nothing here is normative. Each body is verbatim from commit `4863fec4167b3da1900f13be598b2d911a2c7df2`, the frozen Protocol v1
set ([v1-protocol-rev4.md](v1-protocol-rev4.md)), under the document that held it. The citation gate
reads this file only to check a quotation in a record written before Protocol v2: an ADR through
`ADR-0029`, or an evidence file in `docs/research/` other than `proof-boundaries.md`. A current
document may not quote from it. A body is here only because a frozen record quotes words that the
current requirement no longer carries.

## From `00-overview.md`

**OVR-9** A node MUST decide each Escape's admissibility from the checked tip, its own checked
observations, applicable release state and retained history, and the exact request and policy.
This includes the node's current mempool and prevout observations, selected records, authority,
retirement, faults, capacity and window. At a given stage, the same applicable inputs MUST give
the same decision. A common tip alone does not promise agreement between nodes on admissibility,
release or the actual rung. Policy evaluation remains pure (`POL-1`). The fee-bump target remains
consensus-derived (`DUR-30`), distinct from a rung chosen using local latch and witness state.
Peer assertions cannot authorize signing (`NCH-3`).

## From `01-domain-model.md`

**DOM-24** Three clocks exist and MUST NOT be confused:

- **wall time** — unix seconds from the host clock; the authority for signed expiries and for
  every deadline compared against a coordinator-signed instant;
- **effective time** — `max(nonce-log high-water, wall)`; the rollback-guarded lower bound every
  freshness decision uses (`SPN-13`);
- **monotonic time** — elapsed seconds since the channel was constructed, the **HotClock**; the
  authority for the Hot-budget window and for Carrier residency (`POL-22`, `NCH-33`).

A wall reading may refuse an attempt; only monotonic time may retire Carrier state
(`NCH-35`). Monotonic time is also the authority for a hot spend's Hold beside its wall-domain
`fire_at`: `SPN-38` says "A hot candidate is due only when, also, its Hold has matured on the
HotClock". The time ratchet records effective-time readings and is not a fourth clock; `DUR-7`
says its driver compares "`armed ∧ max(ratchet, effective) ≥ T`", `SPN-38` says a hot
candidate's close is read "at `max(ratchet, effective)`, the time ratchet of `DUR-7`", and
`DUR-13` says a holder decision's start is "the seed `max(ratchet, now)`, read at `DUR-7`'s time
ratchet".

## From `02-onchain-contract.md`

**CHN-15** Every Escape MUST set every input's `nSequence` to `0xfffffffd`, on the base and
on every rung, with or without a fee ladder. This signals BIP125 replaceability while keeping
bit 31 set so BIP68 relative locks stay disabled. Signalling permits replacement; it does not
prevent relay or confirmation. The sequence decision and its full-RBF rationale are recorded
in `ADR-0016`.

## From `04-spend-lifecycle.md`

**SPN-27** Verifying the Escape MUST run the same three steps on the Escape with every refusal's
check prefixed `escape:`, then require escape-class. Gate 25 MUST check `CHN-15`'s
"every input's `nSequence` to `0xfffffffd`" on the base even when the ladder is empty, and on
every rung; any other sequence value refuses as `escape:bump_ladder`. It MUST apply the ladder
rules of `CHN-14`–`CHN-16` to every rung with refusals `escape:bump_ladder`, then verify each rung
as an Escape against the Escape's own prevouts. An Escape whose evaluation refuses stages nothing.
Diagnostics follow `API-25`: "No later check or other transaction may contribute" and
"Fee-bump rungs MUST NOT carry a fault list"; the base Escape uses `tx = escape`.

Formal scope: `BtcPolicy.LadderShape.check` runs gate 25 in this order over the decoded members:
the Escape's own checks, then `CHN-16`'s relations of each rung over the rung below it
(`BtcPolicy.LadderShape.ladderOk`), then each rung with the Escape's input maps
(`BtcPolicy.LadderShape.rungFault`). An acceptance carries those relations
(`BtcPolicy.LadderShape.accepted_valid`), and short of gate 25 the verdict is
`BtcPolicy.RungIngress.check`'s (`BtcPolicy.LadderShape.check_before`).

**SPN-34** The response to an accepted spend is `Accepted { commitment_id, first_seen,
remaining_secs }` with `first_seen` the ingress time and `remaining_secs = fire_at − first_seen`
— zero for a refresh and a claw-back — using the acceptance selected below. A retained acceptance
key returns the commitment's first `Accepted` verbatim until commitment expiry (`SPN-23`,
`SPN-24`). For a hot spend it is a lower bound on the time until the spend can fire, not that
time, subject to the reservation premise below: the spend waits for `fire_at` on effective time
and for its age on the HotClock, since `SPN-38` says "A hot candidate is due only when, also, its
Hold has matured on the HotClock". It carries no signature and no PSBT (`API-12`).

The elapsed-time lower bound is measured on the HotClock from the acceptance whose `first_seen`
the response reports. It is claimed only when the reservation charged to the spend was placed
at that acceptance or a later acceptance. If a replacement pair inherits a reservation placed
before the acceptance its response reports, `remaining_secs` still reports that pair's recorded
`fire_at − first_seen`, but is not claimed as an elapsed-time lower bound from that acceptance.
The replacement can fire less than `remaining_secs` HotClock seconds after its acceptance when
the inherited reservation's Hold has already matured. Returning an answer does not restart the
Hold (`POL-18`: "a retry keeps the original reservation time"; `SPN-38`). No theorem carries
this response-bound claim across re-registration with a surviving ledger reservation.

While the pair registered by the commitment's first acceptance on this node is still resident,
an accepted request for that commitment MUST return that first acceptance's `first_seen` and
`remaining_secs`, whether the request matched the replay log or its changed PSBT bytes were
evaluated afresh. The elapsed-time lower bound has the reservation premise above.

The owner's 2026-10-26 priority ruling applies to bps-rz5 comment 85, quoted verbatim below.
For a retained-key hit, part 2 takes priority over part 1's "whether it matched the log":
the commitment's first `Accepted` is returned, including while a compatible replacement pair
is resident. Part 1 governs fresh evaluation.

> 1. **Response.** A request accepted while a compatible pair from an earlier acceptance of its
>    commitment is resident answers that earlier acceptance's `first_seen` and `remaining_secs`, whether
>    it matched the log or its changed PSBT bytes were evaluated afresh. `SPN-34`'s lower bound is
>    measured from that `first_seen`. The kernel already answers this way and `SPN-34`'s formal scope
>    already says so ("a request whose PSBT bytes changed is answered as such a repeat").
> 2. **Replay log.** The log keeps every acceptance key a commitment was accepted under until the
>    commitment's expiry, all answering the commitment's first `Accepted`; a later acceptance adds its
>    key and replaces nothing. After bytes A, then B, both A and B are verbatim hits. `SPN-23`'s
>    "matches an earlier `Accepted`" must read as any retained one. The number of keys per commitment
>    is bounded by the nonce log, not by a new limit: each acceptance consumes a fresh live nonce
>    (`SPN-11`'s 4 096 live entries; `SPN-14`: "Capacity **refuses; it never evicts.**"; `SPN-13`'s
>    high-water). If you state the bound, cite those; do not add a new cap.

After that first pair has left, a request that undergoes fresh evaluation and is accepted MUST
return the accepting pair's recorded instants: those of a compatible resident replacement pair,
otherwise those of the newly registered pair. This includes the case in which gate 27 read a
compatible pair and both members left before registration (`SPN-30`, `SPN-32`). The acceptance
key joins the log under `SPN-24`; its later replay follows `SPN-23`, even when the commitment's
first response differs from that fresh response. This rule does not change the registry or
schedule (`SPN-32`, `DUR-14`) or choose a log-pruning clock.

Formal scope: `BtcPolicy.Kernel.born`, through `BtcPolicy.Kernel.register`, records the accepting
step's effective first-seen instant and the born spend record's fire time together in
`BtcPolicy.Kernel.Cand.acceptanceTimes`. `BtcPolicy.Silence.respond` carries the spend commitment id
and, under `BtcPolicy.Kernel.Registration.preserve` (`SPN-32`), reads those recorded instants for an
accepted repeat while the pair is resident, as
`BtcPolicy.Exhibits.TwoRun.accepted_repeat_keeps_instants`, under `BtcPolicy.Silence.current`,
`BtcPolicy.Ledger.current` and `BtcPolicy.Kernel.current`, with the fixed
`BtcPolicy.Exhibits.TwoRun.cfg`, the state `BtcPolicy.Exhibits.TwoRun.holdSys` with Hold 300 in both
runs, `BtcPolicy.Exhibits.TwoRun.tblN` in both runs and
`BtcPolicy.Exhibits.TwoRun.acceptanceTimesTrace` at the request fire times enumerated by the
exhibit, and `BtcPolicy.Silence.AcceptanceTimesCases.accepted_repeat_keeps_instants_under_idAlone`,
under `BtcPolicy.Silence.Marker.committed`, its spelled
`BtcPolicy.Silence.AcceptanceTimesCases.rules` with the withdrawn
`BtcPolicy.Kernel.EntryTarget.idAlone`, and its own `BtcPolicy.Silence.AcceptanceTimesCases.guards`,
`BtcPolicy.Silence.AcceptanceTimesCases.cfg`, `BtcPolicy.Silence.AcceptanceTimesCases.initial`,
`BtcPolicy.Silence.AcceptanceTimesCases.tblD`, `BtcPolicy.Silence.AcceptanceTimesCases.tblN` and
`BtcPolicy.Silence.AcceptanceTimesCases.trace`, show for those fixed traces, with no quantified
inputs. `BtcPolicy.Kernel.resident_acceptanceTimes_preserved`, below, carries one
`BtcPolicy.Kernel.step` of that residency; no theorem carries the rest of "reads those recorded
instants for an accepted repeat while the pair is resident" over a composed
`BtcPolicy.Ledger.sysStep` or a run. `BtcPolicy.Silence.respond_resident_ignores_fireAt` proves for
one `BtcPolicy.Silence.respond` answer, over every rule value, configuration, environment, system,
nonce, PIN class, Carrier expiry, pair of request records and replacement fire time, that, under
`BtcPolicy.Kernel.Registration.preserve` (`SPN-32`) and `BtcPolicy.Kernel.ExpiryRead.registered`
(`SPN-30`), with a resident under the spend's id that `BtcPolicy.Kernel.pairAdmits` admits as this
pair (`SPN-32`), the response does not depend on the incoming spend's fire time;
`BtcPolicy.Kernel.accept_ignores_request_acceptanceTimes` and
`BtcPolicy.Silence.respond_ignores_request_acceptanceTimes` prove for one `BtcPolicy.Kernel.accept`
node and one `BtcPolicy.Silence.respond` answer, respectively, with no hypotheses, over every rule
value, environment, node or system, configuration where taken, nonce, PIN class, Carrier expiry,
pair of request records and replacement recorded values, that incoming copies of the recorded value
have no authority. No theorem carries the rest over a composed `BtcPolicy.Ledger.sysStep` or a run.
`BtcPolicy.Kernel.resident_acceptanceTimes_preserved` proves preservation across a kernel step with
duplicate-free resident ids before the step under preserving registration (`SPN-32`), for a
candidate resident before the step and a candidate resident after it with the same id. This theorem
takes no premise on reachability or the selected entry's target. `BtcPolicy.Kernel.ids_nodup` proves
the premise that resident ids are duplicate-free on every `BtcPolicy.Kernel.Reachable` world under
preserving registration (`SPN-32`). Once the pair has left the registry, registration records the
new request's instants: `BtcPolicy.Exhibits.TwoRun.collected_pair_records_new_instants` shows, under
`BtcPolicy.Silence.current`, `BtcPolicy.Ledger.current` and `BtcPolicy.Kernel.current`, with the
fixed `BtcPolicy.Exhibits.TwoRun.cfg`, the state `BtcPolicy.Exhibits.TwoRun.holdSys` with Hold 300
in both runs, `BtcPolicy.Exhibits.TwoRun.tblN` in both runs and
`BtcPolicy.Exhibits.TwoRun.acceptanceTimesAfterPrune`, the kernel's collection route, whose Carrier
expiry outlives its members' expiries, and claims nothing about a node following the text there.
`BtcPolicy.Kernel.shrinkTarget_registered` proves, for one `BtcPolicy.Kernel.register` lookup over
every rule value, environment, node and pair of records, with no hypotheses, that the first
candidate under the spend's id is `BtcPolicy.Kernel.shrinkTarget`. With no candidate resident under
that id, `BtcPolicy.Kernel.shrinkTarget` and `BtcPolicy.Kernel.born` give the accepting effective
sample and the incoming spend's fire time by their definitions, which no theorem states.
`BtcPolicy.Kernel.withWindow_acceptanceTimes` proves, for
one `BtcPolicy.Kernel.withWindow` call over every rule value, selected-entry list, deadline, slack
and candidate, with no hypotheses, that the window write inside `BtcPolicy.Kernel.accept` keeps
those instants. No theorem carries the rest of "Once the pair has left the registry, registration
records the new request's instants" over one `BtcPolicy.Kernel.accept` node, one
`BtcPolicy.Kernel.step`, a composed `BtcPolicy.Ledger.sysStep` or a run. The formal model has no
replay log (`STO-6` says
"the replay log with matching keys owned by `SPN-23`, pruned at commitment expiry"). Under
`BtcPolicy.Kernel.Registration.preserve` (`SPN-32`) it answers an accepted request as a repeat when
a candidate is resident under the spend's id: `BtcPolicy.Kernel.register` then keeps the registry
and `BtcPolicy.Kernel.shrinkTarget` returns that resident. It carries no PSBT bytes, so a request
whose PSBT bytes changed and whose Escape keeps the resident's ordered rung txids is answered as such
a repeat. No theorem carries this. It carries
neither a rendered `remaining_secs` nor serialized response bytes. This is not runtime conformance
(`ADR-0023`).

**SPN-50** A claw-back MUST arrive only as a ClawbackRequest, pin-less, and fires at ingress
(`ADR-0022`). Its handler is `SPN-43`'s with the refresh-only steps removed and the spender
read below added: Lockdown checks;
coordinator authentication, nonce length, freshness, replay and capacity as `SPN-5` gates 4–8
(a claw-back, like a Refresh, records no `D` but samples the monotonic clock); propagatability;
the in-flight marker of `SPN-31`, claimed exactly as a spend claims it, so that `SPN-45` holds
a refresh off the claw-back's inputs for the length of its preflight; outside the lock, one
batched prevout fetch, with `SPN-25`'s tolerance of an absent or unconfirmed prevout, then one
batched mempool spender read of the inputs it reads absent (`WTC-2`); under the lock, Lockdown, the two expiry predicates, decode, idempotent replay, retained-history
reservation on a miss, pruning, verification
as a spend (`SPN-26`, whose `POL-6` pass is the claw-back's only fee bound, `POL-12`), class —
escape-class per `CHN-35`, with its no-change, `nSequence` and `nLockTime` rules, refused
`PSBT_INCONSISTENT` / `transaction_class` otherwise — signing, registration, and the response.
Its decode step refuses a claw-back PSBT that carries a `non_witness_utxo`, with HTTP 400 and no
PIN work (`SPN-8`).
`SPN-43` says "On a fresh miss, run the `SPN-41` prune before verification".
On that miss path, verification and registration use the registry after pruning, which persists
if verification or registration refuses.
It carries NONE of refresh's four guards, and each omission is deliberate: not `SPN-45`'s
subordination, because a claw-back exists to spend a pending spend's inputs before that spend
fires (`OPS-19`), and one that spends the armed Escape's inputs pays the same wallet, so it is
the sweep firing early; not `SPN-46`'s interval, because a coin that leaves the vault cannot be
swept again; not `SPN-47`'s sealed feerate cap, because the burn is one-shot under `POL-12`
once `CHN-35` forbids change, and an emergency sweep may need to outbid a thief; not `SPN-44`'s
input cap, because a percentage cap leaves the attacker no vsize lever. An outpoint a resident
claw-back already spends reads absent from the mempool-inclusive prevout read; the node MUST
apply `WTC-25`'s test — the resident is a vault-authorized claw-back over exactly these ordered
outpoints — or refuse `UNKNOWN_INPUT` / `replacement_inputs` (`API-14`), with the fault list
owned by `API-25`'s "Inputs failing the replacement test" row and `tx = clawback`.
`SPN-24` states: "confirmed-prevout and replacement-test refusals MUST NOT be cached as pure
policy refusals merely because their codes overlap"; this test depends on this node's mempool.
Here a resident is a transaction in this node's mempool, not a candidate its registry holds
(`SPN-41`): `WTC-24` names the replacement case as a candidate that "replaces a mempool-resident
vault-authorized transaction (`WTC-25`)". The mempool spender read decides which absent inputs
those are. An input it names a spender for is a mempool-spent input, and that spender is the
resident the test reads, whatever it is: a claw-back, a Hot spend or any other transaction,
whether or not this node accepted it. The test passes only when the spender is a claw-back this
node registered, which put its txid in this node's vault-authorized set (`SPN-51`), over exactly
these ordered outpoints, as at assembly, where the replacement target is a claw-back this node
registered; any other spender fails it. An absent input with
no mempool spender keeps `SPN-25`'s tolerance, whether it was spent in a block, is the output of
an unconfirmed parent this node has not seen, or does not exist; the node reads nothing more to
tell those apart, since a mempool transaction cannot spend an output a block already spent. So a
claw-back over coins a confirmed claw-back already spent, over the same ordered outpoints or an
overlapping set, and even while this node's registry still holds the confirmed one, is signed and
registered by a fresh evaluation with every other check passing, which `SPN-51` says is
"answered `Accepted` with `remaining_secs = 0`"; `WTC-24`'s "unknown or spent is an error" then
refuses its assembly while that block stays in the active chain. The same tolerance admits
`OPR-68`'s named unconfirmed leaf at ingress on a node whose mempool does not yet hold its parent;
while that parent is unconfirmed, `WTC-24` requires it to be "resident in the mempool AND in the
vault-authorized set" before the leaf's claw-back is assembled.
Every refusal a claw-back can receive is federation-uniform or node-local exactly as the same refusal is on a spend (`SPN-19`); none stages, since a claw-back records no
arm intent. A new claw-back MUST provisionally reserve the same applicable history as an otherwise
identical request on an armed or idle node, before fresh commitment computation. The claw-back
is the principal under `STO-7`'s “exclusive provisional reservation until valid user signatures
have been verified on every input of the principal transaction, which MUST have at least one input”.
Commit on success of that check.
`HISTORY_CAPACITY`
propagates without staging and is never cached. Keep the admitted nonce consumed and release the
in-flight marker on this refusal. The retained index follows `SPN-23`'s exact comparison with
the claw-back role, its singleton bytes and its commitment context. A hit supplies the stored
commitment id before any fresh computation and reuses its complete replay reservation.

For a claw-back, the acceptance key MUST be the request role `clawback`, its commitment id, and its
exact base64-decoded PSBT bytes, excluding the coordinator nonce and coordinator signature. A
SpendRequest's pair acceptance MUST NOT match this key, including through its Escape commitment.
After the preceding admission and post-preflight checks pass, a retained acceptance key MUST return
the claw-back commitment's first `Accepted` on this node verbatim and re-relay the request, without
signing again, registering again, reopening a window or resetting any resident lifecycle state.
The log MUST retain every accepted key until commitment expiry; a later successful fresh evaluation
adds its key without replacing earlier keys or that first `Accepted`. A cacheable evaluation refusal
uses the same role, commitment and exact PSBT-byte binding and returns its recorded response,
including the fault member, verbatim; eligibility remains `SPN-24`'s, by originating check. Neither
pair acceptance nor a spend-evaluation refusal supplies a claw-back replay hit. A request matching
neither a retained acceptance key nor a cacheable evaluation refusal MUST undergo fresh evaluation,
even if only its PSBT metadata differs while its commitment is unchanged. A fresh nonce alone
establishes no commitment replay hit; nonce admission still precedes this lookup.

## From `05-duress-and-lockdown.md`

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

## From `07-node-api.md`

**API-24** A `ClawbackRequest` is the third `/sign` variant (`API-9`), keyed `clawback`, with
`API-11`'s shape: `clawback` (required, base64 PSBT of the user-signed sweep to the escape
wallet), `nonce`, `expiry`, `policy_version` and `coord_sig`, and no `pin`, `escape` or
`escape_bumps`. It is handled by `SPN-50`, answered by `API-12`'s two bodies, and has no
refusal codes of its own (`API-13`): `BAD_PIN`, `HOT_VELOCITY_EXCEEDED` and the three
`REFRESH_*` codes are unreachable on it, `HOT_BUDGET_EXCEEDED` is reachable only on a malformed
request carrying hot-allowlist outputs, because `POL-6`'s evaluation precedes classification
(`SPN-26`), and every other code is reachable as on a spend. For `HISTORY_CAPACITY`, `SPN-50`
specifies that it "propagates without staging and is never cached". The decoder fixture is in
`WIR-7`.

## From `12-security-requirements.md`

**SEC-21** A post-wrench coordinator can censor, selectively deliver, strip
ladder rungs and re-sign, and submit a claw-back, which pays only the escape wallet (`CHN-35`:
"paying EVERY output to the escape descriptor").
`BtcPolicy.Classification.admitted_members_classed`, with
`validateRequestShape rule r = true`, proves that an admitted claw-back is escape-class;
`BtcPolicy.Classification.required_pays_no_vault_coin`, with
`validateRequestShape .required (.clawback nSequence nLockTime outs) = true`, excludes vault
outputs. Together with `classify`, this carries the output-kind restriction in the model,
where membership is supplied; it does not establish descriptor derivation or the coordinator's
complete powers. Censoring or selectively delivering requests
can suppress the sweep or influence which selected Escape confirms, including by delivering a
request with a complete retained selected Escape record whose consistent claims raise the compatible
floor (`DUR-22`: "Unknown, consistent claims of other counted records still restore value").
A retained claim that disagrees with a grounded value refuses the applicable attempt. Lifetime
exhaustion and a permanently counted matching claw-back are additional availability costs
described in `F70`.

A coordinator already holding valid user signatures on every input of an earlier nonempty
vault transaction can consume remaining lifetime history through fresh pin-less requests.
The user's signature covers the transaction under `CHN-11`'s “BIP143 P2WSH sighash computed
with `SIGHASH_ALL`”. It does not bind the request role. After authentication, nonce,
freshness, size and applicable preflight gates, earlier signed Escape, ordinary Clawback or
Refresh material can reach principal verification as a Clawback or, where those gates permit,
as a Refresh. A signed Hot Spend or an Escape with vault change can also commit history at
that boundary. Class, fee, Refresh age and other later checks can still refuse node signing.
A fresh nonce is required for admission. A still-valid changed expiry or admissible PSBT
padding can miss the exact history index while leaving the user's transaction signatures
valid. `CHN-24` binds “the coordinator-proposed `expiry`” into the commitment. `SPN-50` says
“A fresh nonce alone establishes no commitment replay hit”. Exact replay uses `STO-7`'s
“Exact replay reuses its earlier charge.” `STO-7` says “A later
refusal keeps the committed charge even when its originating check is ineligible for replay.”
Spending and releasing signatures still require every applicable later gate. A history charge
does not grant the coordinator authority to sign as the user or change what the user signed.

For a fresh Spend miss with all earlier checks passed, gate 20a is the first point where
history exhaustion is observable as `HISTORY_CAPACITY`. For Refresh and Clawback, it is the
reservation after the exact replay lookup and before pruning and verification (`SPN-43`:
“reservation of retained history on a miss, pruning, verification”). The earlier shared
nonce ceiling has its own outcome at `SPN-5` gate 8. If exhaustion of the shared history
leaves fewer than `t` nodes eligible to sign, there is no fresh emergency quorum even when
`t` or more nodes are online. Older authority
remains subject to its own gates and Lockdown still runs under its existing conditions.
`STO-7` says “There is no same-wallet history reset.” Recovery requires `OPS-26`'s “2 of the 3
recovery keys after each coin's relative timelock matures”. Normal-path rotation needs
`OPS-30`'s sweep and actual funding of the successor. No theorem proves coordinator-driven
federation exhaustion, production capacity consumption, recovery or rotation.

Even at the same tip with the same selected records, an earlier local claw-back authorization
can keep an old family counted at one node while another retires it. A difference in when
retirement succeeds can have the same effect without earlier exposure. In a three-of-five
wallet, take a 1,000,000-sat old input and a later unrelated 500,000-sat deposit. At 95 percent,
two nodes that retire the old family can authorize the later 499,000-sat Escape against a
475,000-sat floor. Three nodes that still count the old input refuse against a 1,425,000-sat
floor. The old spender must be authorized, outside the old envelope and ten confirmations deep
in the checked view. The new target has no ancestor conflict excluding the old family, and
no earlier share supplies the missing third signer. Two eligible shares on its input cannot
satisfy `DUR-28`'s “`≥ t` distinct eligible signers on every input.” See `F70` for the accounting
scope. `BtcPolicy.Exhibits.EscapeAccounting.local_history_two_share_example` checks the
coverage arithmetic and short quorum for those supplied amounts. Lockdown is independent of
this failure. Unspent vault coins remain subject to the existing Recovery conditions and any
authority already issued.

Two Escapes can confirm outside `DUR-28`'s “fixed first-authorization cohort”, including
with late checked material or signing sets without a common honest signer. A claw-back and an
automatic Escape can also both confirm. The fixed-cohort guarantee covers one honest node's
automatic authorizations under its stated premises. Each transaction still needs its own
valid signatures and must pay the escape descriptor. `DUR-24` bounds the fees of the automatic
transactions in its scope. Ordinary claw-backs use `POL-12`'s own cap.
`BtcPolicy.Exhibits.phantom_denies_a_real_escape`, with no hypotheses, proves that
`e1` fails 51-percent coverage in `passPhantom`: `e1` spends value 60 and the selected phantom
names value 1000 in a read totaling 100. This uses the earlier selected-set model. It is one fixed denial, not a delivery strategy
or confirmation theorem. No theorem carries the rest of "Censoring or selectively delivering
requests can suppress the sweep or influence which selected Escape confirms". Stripping uniformly or differently per node
only downgrades the `T`-time sweep, at worst to the base when that base is admissible. This
bound assumes a common base with matching user-signature material and enough successful fire
passes, quotas and partial delivery; it promises neither confirmation nor success under arbitrary
delivery failure (`DUR-28`: "This fallback requires enough successful fire passes, quotas and
partial delivery within the fire windows").
`BtcPolicy.Cursor.finalized_reaches`, with `m ≤ top` and
`t ≤ nodes.countP (released · m)`, proves that model finalization returns rung `m` or higher.
This carries only the rung-selection part once the required releases are supplied; it does
not prove that stripping leaves enough matching partials at the base, or model user signatures,
delivery or confirmation. No theorem carries the rest of "Stripping uniformly or differently
per node only downgrades the `T`-time sweep, at worst to the base when that base is admissible".
It cannot redirect funds, cause arbitrary bytes to be broadcast, create a new
attacker-authorized spend, or steal.
No theorem carries "It cannot redirect funds, cause arbitrary bytes to be broadcast, create a
new attacker-authorized spend, or steal". A pre-wrench-compromised one can substitute the PIN
(`SEC-42`). No theorem carries "A pre-wrench-compromised one can substitute the PIN".

## From `17-operator-program.md`

**OPR-33** Every composer validates the **whole** stable confirmed inventory in canonical
outpoint order, and no composer omits a scanned coin from that validation. `clawback --all`
spends every coin of it. The other claw-back contracts are in `OPR-68` ("the transaction's inputs are exactly `T`") and `OPR-69`
("exactly those recorded inputs"). The Spend composer chooses its inputs by the bounded
selection of `OPR-83`, over this inventory and the one resident parent's change of `OPR-39`;
a coin it leaves out is still validated and still counts in its floor. Refresh instead applies `OPR-65`'s age filter:
"Only coins meeting this inequality are eligible; equality passes." The entire stable confirmed
inventory MUST be validated before any refresh filtering; age filtering MUST NOT narrow a
spend's or its mandatory Escape's inputs. `DUR-22` says "Apply the protected-value rule
independently of which coins the coordinator includes (`OPR-33`)." Each inventory pass
invokes `OPR-82`'s "over a caller-supplied coin set
inside one tip bracket", including "at most three brackets per invocation, with no sleep,
backoff or scheduler" and "The chain info MUST NOT report initial block download". Before other chain reads, the composer validates chain identity as a
node does (`WTC-3`: "the backend's reported chain equals the sealed `network`, and on signet
its `signet_challenge` equals the default public signet's"). It sorts the scan and rejects
duplicates, off-script records and an empty set, runs the zero-amount two-shape preflight
subject to the named claw-back rule below and, for a Spend, to `OPR-35`'s per-candidate rule
(for a Refresh, to its per-batch rule; for `clawback --all`, to its rule over `U`), opens the
candidates that path requires, resolves
grouped block-qualified full parents through the evidence contract, and closes the required
confirmed-path candidates before the bracket closes. That path accepts only if
every closing value and script equals its opening read. A confirmed-path coin needs more than
zero confirmations.

For named confirmed claw-back inputs, `OPR-68` limits the opening and closing
mempool-inclusive reads to the named set. Chain identity, the complete scan and independent
block-qualified evidence for every scanned coin still apply. For a named claw-back, the
zero-amount preflight under `OPR-35` checks the one sweep shape over its named inputs.
The replacement path in `OPR-69` likewise uses the full scan and independent chain evidence
for every scanned coin. It preflights the one sweep shape and uses its own opening and closing
rules over the recorded inputs.

An **immature coinbase** is an output of a coinbase transaction with fewer than 100 confirmations
at the accepted tip; one confirmed at height `h` has 100 at tip height `h + 99`. It lies outside
the stable confirmed inventory, which `WTC-28` defines as "every confirmed, mature (at least 100
confirmations for a coinbase), mempool-unspent output paying the vault script", so leaving it out
is not omission. Its chain evidence is validated like every scanned coin's. Where the mode
requires mempool-inclusive reads for it, a failure in its reads or evidence refuses the
whole inventory as any coin's does; only a coin that passes is left out.
Whether a coin is a coinbase's output is read from the creating transaction `OPR-82` already
obtains. Spend and its mandatory Escape do not spend it, and `OPR-38` counts its value in a
second coverage check; a claw-back does not spend it (`OPR-68`); refresh never selects it
(`OPR-65`). An immature coinbase refuses no command by being present: spend refuses only on
`OPR-38`'s second check, and a claw-back only when `T` names the coin. When leaving them out
empties the inventory, a spend refuses with that check's report and `clawback --all` refuses
because `OPR-68`'s `T` "MUST be non-empty". The node's denominator still
counts it (`DUR-22`).

For each confirmed coin with a required positive opening read, the composer MUST compare its
opening value and script to the creating transaction's referenced output. These comparisons
are composer preconditions, separate from the independent evidence contract. For an unnamed
coin in a named confirmed claw-back, compare against the complete scan under `OPR-82`.
For an unconfirmed path's root whose opening read is null, also use the complete scan's value
and script under `OPR-82`. Include verified immature coins in the opening comparisons
where the path requires their positive opening reads.
