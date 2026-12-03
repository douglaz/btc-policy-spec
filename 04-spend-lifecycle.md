# 04 — Spend lifecycle

What a node does with a request from the moment its bytes arrive until the transaction is on
the chain: the ingress pipeline and its gate order, the coordinator nonce log, candidates and
the Hold, release and combine, refresh, and the pending projection. The duress overlay that
rides on this lifecycle is `05-duress-and-lockdown.md`; the channel that carries the messages is
`06-node-channel.md`.

## Model B

**SPN-1** The federation MUST assemble and broadcast every spend itself. A node signs its
partial at ingress, keeps it until the candidate's authorized fire event, releases it to peers
over the channel, and whichever node first holds `t` valid partials on every input combines and
broadcasts through its own chain backend. The coordinator relays and pulls; it never holds a
finalizable transaction.

**SPN-2** There MUST be exactly one ingress implementation. A request relayed by a peer over the
channel (`NCH-31`) enters the same pipeline as one delivered by the coordinator, runs the same
gates in the same order, and differs only in that the channel path additionally counts the
sender as a holder of the Carrier (`DUR-5`).

**SPN-3** Ingress MUST be **pin-independent in every observable**. On every request that passes
the pre-PIN admission gates, normal or duress, the node performs the identical operations in the
identical order — authenticate, validate both transactions, sign both partials, write a
same-shaped schedule record, stage for propagation — and answers with the same response shape.
The PIN decides only the contents of one internal selector bit. Doing the duress work
asynchronously after the response does not satisfy this: the work itself must be identical.

**SPN-4** Refusals before the nonce-consumption boundary in the ingress table (`SPN-5`)
MUST consume no nonce, perform no memory-hard work, evict nothing, and relay nothing, so that a
node at an admission ceiling behaves identically to every request regardless of what it carries.
Later refusals follow that table's nonce and propagation columns even when they read no PIN.

## The ingress pipeline

**SPN-5** A node MUST process a SpendRequest through the following gates in this order,
returning at the first failure. Three columns matter beyond the refusal: whether the gate
**consumed the nonce**, whether a failure **propagates** the request to peers, and whether it
**stages** — counts this node as a holder of the Carrier (`DUR-5`). Staging implies
propagating.

<!-- formal: BtcPolicy.Render.spn5Gates -->
| # | Gate | On failure | nonce | propagates | stages |
|---|---|---|---|---|---|
| 1 | body ≤ 1 MiB | HTTP 413 | `no` | `no` | `no` |
| 2 | JSON decodes to a tagged request | HTTP 400 | `no` | `no` | `no` |
| 3 | not locked down (before and again under the lock) | `FRAUD_SUSPECTED` / `lockdown` | `no` | `no` | `no` |
| 4 | coordinator signature verifies, then the request's `policy_version` equals the node's (`API-15`) | `COORD_AUTH_INVALID` / `coord_sig`; `PSBT_INCONSISTENT` / `policy_version` | `no` | `no` | `no` |
| 5 | nonce length 1..=64 bytes | `COORD_AUTH_INVALID` / `coord_nonce` | `no` | `no` | `no` |
| 6 | expiry inside the freshness window (`SPN-10`) | `COMMITMENT_EXPIRED` / `commitment_expiry` | `no` | `no` | `no` |
| 7 | nonce not replayed | `NONCE_REPLAYED` / `coord_nonce` | `no` | `no` | `no` |
| 8 | nonce log below capacity | `COORD_NONCE_CAPACITY` / `coord_nonce_capacity` | `no` | `no` | `no` |
| — | **nonce consumed**; `D` fixed for a channel-mode spend (`NCH-33`) | | `yes` |  |  |
| 9 | request fits the channel envelope bound | HTTP 400 | `consumed` | `no` | `no` |
| 10 | `expiry ≥ now + delivery_horizon_secs` | `EXPIRY_TOO_SHORT` / `delivery_horizon` | `consumed` | `yes` | `no` |
| — | lock released; PIN evaluation and carrier derivation (`SPN-16`) | |  |  |  |
| 11 | not locked down | `FRAUD_SUSPECTED` | `consumed` | `no` | `no` |
| 12 | arm hook records intent (`DUR-4`), bound to the pair an exact retained lookup names (`SPN-23`) — never fails | |  |  |  |
| 13 | the three clock predicates, re-decided (`SPN-17`) | `COMMITMENT_EXPIRED` ×2, `EXPIRY_TOO_SHORT` | `consumed` | `yes` | `yes` |
| 14 | PIN attempt budget (`SPN-18`) | `BAD_PIN` / `pin` or `pin_attempt_budget` | `consumed` | `yes` | `yes` |
| — | lock released; chain preflight (`SPN-21`) | |  |  |  |
| 15 | not locked down | `FRAUD_SUSPECTED` | `consumed` | `no` | `no` |
| 16 | the three clock predicates, re-decided after the preflight | as 13 | `consumed` | `yes` | `yes` |
| 17 | spend and Escape PSBTs decode, neither carrying a `non_witness_utxo` (`SPN-8`) | HTTP 400 | `consumed` | `no` | `no` |
| 18 | ladder has at most 3 rungs, then each rung decodes and carries no `non_witness_utxo` (`SPN-8`) | `PSBT_INCONSISTENT` / `escape:bump_ladder`; HTTP 400 | `consumed` | `no` | `no` |
| 19 | idempotent replay of an earlier ACCEPTED verdict (`SPN-23`) | returns it, re-stages |  | `yes` | `yes` |
| 20 | replay of an earlier Spend refusal with an exact retained binding for the incoming Escape (`SPN-23`) | returns it |  | `no` | `no` |
| 20a | provisionally reserve the incoming Escape binding for a matched Spend refusal or complete history for fresh evaluation. On exhaustion, bind the canonical pair in the admitted nonce slot | `HISTORY_CAPACITY` / `retained_history_capacity` | `consumed` | `yes` | `yes` |
| 21 | prevout fetch succeeded. On failure, stage the bound refusal and release the provisional history, including the selection slot | the fail-closed refusal | `consumed` | `yes` | `yes` |
| 22 | verify the spend (`SPN-26`), committing history when its user signatures pass on every input | policy codes | `consumed` | only `HOT_BUDGET_EXCEEDED` | `same` |
| 23 | classify; hot-class only; not mixed (`CHN-30`, `CHN-32`) | `PSBT_INCONSISTENT` / `transaction_class` | `consumed` | `no` | `no` |
| 24 | hot velocity reservation (hot only, `POL-16`) | `HOT_VELOCITY_EXCEEDED` | `consumed` | `yes` | `yes` |
| 25 | verify the Escape and every rung (`SPN-27`) | policy codes with `escape:` | `consumed` | `no` | `no` |
| 26 | withdrawn with `CHN-33` (`ADR-0022`); the row is kept so later gate numbers stand | — | — | — | — |
| 27 | hot: `expiry ≥ fire_at + combine_slack_secs` (`SPN-30`) | `EXPIRY_TOO_SHORT` / `commitment_expiry` | `consumed` | `yes` | `yes` |
| 28 | sign spend, Escape and every rung (`SPN-32`) | `PSBT_INCONSISTENT` / `signing` | `consumed` | `no` | `no` |
| 29 | stage the Carrier; register the pair atomically | `EXPIRY_TOO_SHORT` / `commitment_expiry` (gate 27 re-decided, `SPN-30`), `PSBT_INCONSISTENT` / `candidate_identity`, `CANDIDATE_CAPACITY` | `consumed` | `yes` | `yes` |
| 30 | record authorized txids, the Hold, the verdict; respond `Accepted` | |  |  |  |
<!-- /formal -->

**SPN-6** Lockdown MUST be checked before the lock, under the ingress hold, under the commit
hold, and after the preflight. A locked-down node answers every spend and every refresh
`FRAUD_SUSPECTED` with check `lockdown` and the fixed detail `funds quarantined by policy`
(`DUR-7`), and a `FRAUD_SUSPECTED` refusal MUST NOT stage.

**SPN-7** Coordinator authentication MUST verify a strict-DER ECDSA signature, decoded from
lowercase hex, over the tagged digest of `WIR-21` against the pinned `coordinator_auth_pubkey`.
The three failures are distinguishable in `detail` (not hex, not DER, does not verify) but share
one code and check. The signature profile is `WIR-6`; high-S takes the does-not-verify outcome.
Freshness state MUST be mutated only after the signature verifies, so an
unauthenticated flood cannot move the nonce log.

**SPN-8** A body larger than 1 MiB MUST be refused HTTP 413 before decoding; a body that does
not decode as the tagged union, a PSBT that does not decode, and a request that would not fit
the federation-uniform channel envelope MUST be refused HTTP 400 (`API-5`, `API-6`). The last of
these is checked after the nonce is consumed so that a request this node cannot relay is never
acknowledged and never relayed by a peer that could.
A `/sign` PSBT any of whose input maps carries a `non_witness_utxo`, the full previous
transaction of an input, does not decode as a node request, even when it is otherwise a decodable
BIP174 PSBT and the parent it carries is consistent. It takes the existing HTTP 400 for a PSBT that
does not decode, with an error body of `API-3`'s shape and no detail text specified (`API-5`), at
that request kind's existing decode step: `SPN-5` gate 17 for the
spend and the Escape, gate 18 for each rung after the 3-rung bound, and the decode step of
`SPN-43` and of `SPN-50`. Each step keeps its place and its nonce, propagation and staging
effects; no check moves before the nonce or the PIN, and the outcome depends on the PSBT bytes,
not on the PIN. A PSBT without the field passes this check, subject to every other check. The
failure precedes the replay lookup, so a copy matching a retained key fails here rather than
returning that key's verdict, and it creates no replay-log entry: `SPN-24` says the log records
"`Accepted` and the eligible spend-evaluation policy refusals", and a decode failure is neither.
The user's signer still requires the field (`CHN-22`); the operator program strips it from every
wire PSBT it sends (`OPR-46`, `OPR-65`, `OPR-69`). The answer to a relayed copy that fails this
check is `NCH-27`'s.

**SPN-9** A request MUST satisfy `expiry ≥ now + delivery_horizon_secs`, so that a Carrier this
node admits can still reach and be processed by every peer before it lapses. The horizon is
per-node, not sealed (`MAN-7`); the check is skipped only in the channel-less test build. **At
gate 10** the refusal propagates but does not stage: the arm hook has not yet run, so that
refusal signs no partial and creates no local intent, and this node counts itself in no holder
set. The same predicate is re-decided at gates 13 and 16, after the arm hook; `SPN-17` owns
those and states: "Each failure propagates and stages, since the node has by then recorded an
intent." Neither path signs a partial. Propagating without a local intent is not the same as
supplying no holder evidence: a peer that receives this node's relay still counts it under
`DUR-5`, which states that a relay "proves the peer received and processed the Carrier, not that
it froze or signed".

## The coordinator nonce log

**SPN-10** Every request MUST be coordinator-signed and fresh. Freshness is decided against two
readings: `expiry > effective_now` where `effective_now` is `SPN-13`'s rollback-guarded value,
and `expiry ≤ raw_now + max_commitment_age_secs` against the RAW wall clock, so that rollback
protection cannot widen the horizon a hostile coordinator may claim. Equality on the lower
bound is stale; on the upper bound it passes.

**SPN-11** The nonce log MUST hold, for every accepted nonce, its signed wall expiry and — for a
channel-mode spend only — its monotonic Carrier deadline `D` (`NCH-33`); refreshes, claw-backs
and channel-less spends carry no `D`. An entry is **live** while `expiry > effective_now` OR
`mono_now < D`; a deadline-bearing entry with no monotonic sample is live (fail closed). The log
is bounded at **4 096** live entries and nonces of **1 to 64 bytes** of any encoding; the
operator program draws 32 random bytes and sends them as 64 lowercase hex characters
(`OPR-47`).
Each admitted nonce MUST include fixed space for two commitment ids and a presence tag,
charged when the nonce is consumed and retained until ordinary nonce pruning removes the
record (`NCH-40`).
Reserve the same space under either PIN. Gate 8's nonce ceiling is the only bound on this
space. Retained-history capacity cannot refuse the reservation for these fields.

**SPN-12** One nonce log MUST serve Spend, Refresh and Clawback alike, with one shared non-decreasing
high-water mark. Refresh entries are wall-only, so an accepted transition that prunes a Refresh
whose expiry exceeds a live Carrier's signed expiry advances the high-water past that Carrier;
`F4` records the consequence and the repair is open.

**SPN-13** `effective_now = max(high_water, raw_now)`. The high-water is advanced, on an accept
only, to the greatest expiry of every entry that accept pruned. It is the tombstone: a backward
clock step can never revive a pruned nonce, because the nonce it would revive has an expiry at
or below the high-water. A forward excursion passes straight through, which is why Carrier
residency has its own clock (`NCH-35`). It is also why a hot spend's Hold is read on the HotClock as
well as against `fire_at` (`SPN-38`: "A hot candidate is due only when, also, its Hold has matured
on the HotClock").

**SPN-14** On a request the log MUST decide in this order — length, window, replay, capacity —
so that an expired entry is pruned before its nonce is judged replayed, and a live entry is
judged replayed before capacity is consulted. Capacity **refuses; it never evicts.** A refused
request MUST mutate nothing: no entry, no high-water. On accept, and only then, the log prunes
under both clocks, computes `D = mono_now + (expiry − effective_now)` with overflow failing
closed as a window refusal, and inserts. On a channel node a nonce shared by two handler
generations is admissible only once both its wall expiry and its `D` have lapsed.

**SPN-15** The nonce is single-use per **logical** request. Endpoint failover within one
delivery re-offers the identical signed bytes including the nonce; a new logical retry draws a
fresh nonce and re-signs. Idempotency is keyed on the commitment (`SPN-23`), not the nonce, so a
retried request that was already accepted answers from the replay log after `NONCE_REPLAYED`
would otherwise have refused it — the coordinator treats `NONCE_REPLAYED` after a possible
earlier delivery as "already delivered".

## PIN evaluation

**SPN-16** After the ingress hold releases, and before any further lock is taken, the node MUST
evaluate BOTH enrolled Argon2id digests unconditionally, in the fixed order normal then duress,
and select the verdict in constant time: `0` wrong, `1` normal, `2` duress, with a double match
failing closed to duress (the parameters: `MAN-20`, `MAN-21`). A PIN that is empty or longer than 64
bytes is forced to WRONG **after** both evaluations, never before. In the same lock-free window
the node derives the Carrier identity (`NCH-31`), which is memory-hard for a Spend, and
base64-decodes the fields `SPN-23`'s "Binding at the arm hook" looks up. Roughly 600
milliseconds of work therefore sits outside the lock a waiting Lockdown contends for (`DUR-15`).

**SPN-17** Under the commit hold the node MUST re-decide the three clock predicates on the commit
clock — `expiry > effective_now`, `expiry ≤ raw_now + max_commitment_age_secs`, and the delivery
horizon — because the PIN window has no bound. Each failure propagates and stages, since the
node has by then recorded an intent.

**SPN-18** The PIN attempt budget (`MAN-23`) MUST be charged under the commit hold, AFTER the arm
hook, so that a locked-out node still records a valid duress intent, with the binding the arm
hook writes (`DUR-4`). Only a WRONG verdict
consumes budget. A wrong PIN is refused `BAD_PIN` / `pin`; any PIN on a locked-out node is
refused `BAD_PIN` / `pin_attempt_budget` with a fixed detail — a correct PIN while locked out
gets the same bytes, so lockout is not a PIN oracle. The backoff sleep the budget prescribes is
taken after every lock is released.

**SPN-19** The propagation rule is: **node-local refusals propagate; federation-uniform policy
refusals do not**. A clock, horizon, budget or backend refusal is something this node alone
decided, and the carrier must still reach `t` peers; a policy refusal would be refused by every
honest node, and propagating it would fan a theft out to the honest set and let a locally
refused intent become a one-node arm. `HOT_BUDGET_EXCEEDED` is the one deliberate exception on
the staging side, because an over-cap coerced spend must still freeze the federation; it is
correspondingly excluded from the replay log (`SPN-24`).

## Locks and the chain preflight

**SPN-20** The handler MUST hold the sign lock in three separate critical sections — the ingress
hold, the commit hold, and the registration hold — with the memory-hard PIN and Carrier work in
the window between the first two and the chain preflight in the window between the last two.
Nothing memory-hard and no chain I/O may run under the lock: `enter_lockdown` needs the same
lock, and the lock is unfair.

**SPN-21** The chain preflight MUST fetch every prevout of the spend and of the Escape in exactly
two batched backend calls (the ladder reuses the Escape's, having the same inputs), under the
backend timeout, outside every lock. A fetch failure is node-local; when converted to a refusal,
it propagates and stages so a peer with a working backend still processes the carrier. The I/O
runs before the registration hold and its clock rechecks. Only the conversion of a fetch error
into a refusal MUST run after the accepted and refused replay lookups, as ordered
in the ingress table. A still-fresh cached acceptance therefore wins over the fetch-error
result; a retry does not skip the I/O or the post-I/O freshness gates. If the preflight consumes
its remaining lifetime or delivery margin, the retry is refused and staged at the clock gate
even though an earlier request was accepted.

For a fresh miss, stage and relay the gate 21 fail-closed refusal with the canonical pair in
`SPN-11`'s “fixed space for two commitment ids and a presence tag”. Release the request's
in-flight marker and all its provisional history in that exit, before any holder decision can
use the released slot. `DUR-10` applies selection “only when its Escape entry already exists or
has a separately reserved selection slot”.

**SPN-22** The ladder MUST be bounded before its rungs are decoded: more than 3 rungs is
`PSBT_INCONSISTENT` / `escape:bump_ladder`.

## Commitments and idempotency

**SPN-23** After all preceding admission, PIN and post-preflight clock gates pass, the node MUST
check for retained keys through an exact pre-computation index over the decoded bytes and
commitment context (vault, expiry and policy version). The index supplies the stored commitment
ids to the primary commitment lookup (`CHN-27`); a hash alone or a similar request MUST NOT
supply a hit. Answer idempotently: a request
whose acceptance key — the spend commitment and bytes, the Escape commitment and bytes, and every
rung — matches an acceptance key the replay log retains for that commitment (`SPN-24`) returns
the commitment's first `Accepted` on this node verbatim, re-applies its schedule, records its own intent (`DUR-4`), and re-stages; a spend whose commitment AND exact
base64-decoded PSBT bytes match an earlier recorded spend-evaluation refusal returns that refusal,
including its `API-25` fault member verbatim, and does NOT stage the matched refusal.
Gate 20 returns a cached refusal directly only when the incoming Escape has an exact retained
binding. That replay reuses its complete commitment bindings.
When the incoming Escape lacks an exact retained binding, including when its bytes differ,
gate 20a MUST first provisionally reserve the unresolved selection binding for the incoming
Escape. If it fits, compute the incoming Escape's commitment and store the actual Spend/Escape
pair in the new intent's admitted nonce space (`SPN-11`). Release the whole provisional
reservation, including its selection slot, and return the recorded Spend refusal without staging.
This path keeps no new replay entry, selection slot, digest or decoded Escape bytes in retained
history. It adds no signature or policy check on the incoming Escape. The gate 12 arm hook
precedes the replay lookup on this path. The nonce remains consumed and the nonstaged exit retires
under `NCH-40`'s “a non-staged terminal owner exit”, preserving the actual pair in the tombstone
without holder authority. Perform the same reserve, computation, nonce write, release and reply
work under both PINs under the existing `DUR-1` concealment premises.
An identical retry with a fresh nonce goes through gate 20a again unless it matches an
independently retained exact binding. If the reservation cannot fit on that retry, return the
bound staged capacity refusal below even if the earlier request returned the recorded Spend
refusal. Existing exact hits still use gate 20, including when history is full.
A request that matches neither a retained acceptance key nor a recorded refusal MUST take
gate 20a and then undergo fresh evaluation, even when only its PSBT bytes differ and the
commitment is unchanged. For fresh evaluation, gate 20a MUST provisionally reserve the
selected-id slot and space for complete history, including all applicable variant, lineage, journal and
retirement obligations, before fresh evaluation. Reserve the decoded spend, Escape and every rung
together, including the spend's own journal and lineage obligations. `STO-7` requires an
“exclusive provisional reservation until valid user signatures have been verified on every
input of the principal transaction, which MUST have at least one input”. The principal of a
SpendRequest is its spend, as `SPN-26` specifies with “the user signature on every input”.

**Binding despite history refusal.** If either Spend reservation at gate 20a fails, the node MUST
compute the canonical spend and Escape commitment ids from the incoming decoded pair
(`CHN-24`–`CHN-27`). An exact index hit may supply its matching id. Store both in the already
reserved nonce space (`SPN-11`) before staging. With the nonce consumed, stage and propagate
the bound refused intent, release its in-flight marker and return `HISTORY_CAPACITY`. The ids grant no replay,
registration, opening or signature authority. Leave existing history and reservations untouched
and create no replay entry. Perform the same reservation attempt, lookup or computation,
writes and refusal work under either PIN. The arm hook and subsequent holder decision remain
in force, including `DUR-10`'s “only when its Escape entry already exists or has a separately
reserved selection slot”. Refusal matching excludes the PIN and coordinator nonce.
**Idempotency before cache**
for the PIN: because the arm hook runs at gate 12, a duress resubmission of a previously
normal-accepted commitment under a fresh nonce still records a duress intent before the cached
verdict is returned. Conversely, a resubmission whose pair is named by a duress intent or its
retained nonce tombstone arms at its own holder decision (`DUR-5`: "`arm` set to the **pair
duress bit**"), including a normal-PIN resubmission. Recording the new intent and accepting the
replay do not themselves arm. The schedule a repeat re-applies is the resident's: `DUR-14` says "a
repeat reads the resident's `fire_at` and whether the resident is in the domain, never the
request's".

**Binding at the arm hook.** At gate 12, in the arm hook's critical section under the commit
hold, the node MUST look every request that reaches gate 12 up once in this exact index, before
gates 13, 14 and 16 can refuse it. The fields are base64-decoded in `SPN-16`'s lock-free window,
and later gates reuse the bytes. The lookup reads the retained entries gates 19 and 20 read, with
vault, expiry and policy version: a retained acceptance key over the spend, the Escape and every
rung in order, or a recorded Spend refusal over the spend whose incoming Escape has an exact
retained binding, which reads no rung, as gate 20 does. A field that does not base64-decode, or a
ladder of more than 3 rungs, left undecoded, is a miss. The lookup refuses nothing, and gates 17
and 18 keep their place and effects (`SPN-8`: "no check moves before the nonce or the PIN"). Gate
20a's reservation and computation are not a retained lookup, and a request only they would bind
is a miss. On a match the arm hook
writes the two stored ids into `SPN-11`'s “fixed space for two commitment ids and a presence tag”
and into the intent, in its existing intent write; on a miss it writes the same-shaped absent
value. A refusal at gate 13, 14 or 16 therefore stages an intent bound to the pair it names
exactly, and a later holder decision naming that pair inherits its mark (`DUR-5`). The index and
the nonce space are under the sign lock (`STO-6`), and the intent is under the store lock taken
inside it (`STO-9`: "sign lock, then store lock"); no lock acquisition is added. Under the lock
the lookup adds one exact index lookup, at most one comparison bounded by the request's own bytes
(gates 1 and 9), and fixed-width writes: no memory-hard work, no chain I/O and no
retained-history allocation. This set states no time bound for that hold, as it states none for
the delay before Lockdown (`DUR-15`).

The binding grants no replay, registration, opening or signature authority. A match is not a
Carrier "replayed as accepted" (`DUR-5`); only gate 19's answer is, and `DUR-5` keeps "A refused
Carrier MUST NOT open any candidate". Selection follows `DUR-10`'s rule for gates 13, 14 and 16.
The mark is readable by another Carrier's holder decision from the gate 12 write, while the
request is still being handled, not only once it stages or retires. A request that matches at gate
12 and is not refused carries that pair from gate 12, earlier than gate 19, gate 20 or the
computation above would name it; if its retained key is pruned before gate 19, gate 20, gate 20a
or fresh evaluation names the same ids, since an exact match holds the request's own commitments.
A request that matches and then leaves by a non-staged exit keeps the pair and its own duress bit
in its tombstone (`NCH-40`), which a later holder decision of another live Carrier naming that
pair reads (`DUR-5`). Only a duress verdict on that request changes anything, since a normal one
leaves a clear bit, and a wrong PIN reaches neither exit (`SPN-18`). There are two such exits:
- Gate 15, when Lockdown latched while the request was being handled. A holder decision can still
  run on that node for another Carrier for the same spend, staged before the latch, whose relay is
  counted after its Lockdown refusal (`NCH-29`); on a poisoned node none runs. No Hot partial is
  released: the node is armed (`DUR-7`) or poisoned (`DUR-9`), and `DUR-8` says "a hot partial is
  released only when the node is NOT armed". The decision sets the duress bit on the Escape entry
  it selects (`DUR-10`), so that Escape becomes releasable on the armed node as an in-flight
  combine, which Lockdown does not block (`DUR-7`). That partial can complete a signer quorum the
  other nodes hold one short, and can never make one alone. The moment the first accounting cohort
  is fixed (`DUR-10`) can come sooner. When the node's effective time is below its ratchet, the
  decision can write an earlier `T` and move every selected window (`DUR-13`, `DUR-20`), the same
  computation a staged duress refusal gets.
- Gate 18, after a recorded-refusal match, whose lookup reads no rung, when a rung fails to
  decode. A later holder decision naming the pair inherits the bit, and on a node not yet armed it
  arms the node: it freezes every Hot candidate (`DUR-11`), starts `T` from the tombstone's
  `first_seen` (`DUR-13`), and Lockdown follows at `T` (`DUR-7`). The same request with decodable
  rungs left that pair and bit in its tombstone at its gate 20 exit before this rule.

The owner confirmed on 2026-12-03 that the mark stays at these two exits. The decoding, the lookup
and the write read neither the PIN verdict, nor the attempt budget's state, nor a clock: a normal,
a duress and a wrong PIN, on a node locked out or not, do the same added work for the same request
bytes and retained state, and a hit and a miss differ in cost only with those; what the bound
intent then contributes through its own duress bit follows its verdict, as for any intent
(`DUR-4`, `DUR-5`). `DUR-1` compares the normal
and the duress PIN; `SPN-18` answers every PIN on a locked-out node alike, and on a node that is
not locked out it refuses a wrong PIN at gate 14. Across the three PINs, equal allocation counts
and ordered operations of the decoding, equal lock counts, allocation counts, ordered operations
and store-lock hold time of the gate 12 critical section, and, wherever the three requests leave
by the same gate, equal response bytes and response timing class, are production obligations
(`CNF-158`); no theorem carries them. What an exact lookup leaves open is `DUR-34`'s.
*(Decided 2026-12-03; amends the 2026-10-02 rule that an intent names a pair only once this
clause has computed its commitments.)*

Formal scope: `BtcPolicy.RetainedRelease.armBinding` looks supplied exact keys up and takes no
PIN, and `BtcPolicy.RetainedRelease.stageArmRefusal` projects a gate 13, 14 or 16 refusal that
carries its result, with the ingress sample and the reply supplied.
`BtcPolicy.Exhibits.EscapeAccounting.lockout_mark_freezes_at_exact_normal_replay` checks a resident
pair, an entry under either PIN refused for the lockout or either clock check, and a timely exact
normal replay through the latter's holder decision: the inherited freeze, and a Hot share only
without the duress bit. `BtcPolicy.Exhibits.EscapeAccounting.stored_refusal_binds_at_arm` checks
the stored-refusal match and the misses gate 20a would compute, and
`BtcPolicy.Exhibits.EscapeAccounting.unmatched_refusal_stays_unbound` checks that changed bytes
bind nothing and the replay then releases.

The singleton claw-back matching rule is owned by `SPN-50`; accepting a SpendRequest creates no
claw-back acceptance key.

Formal scope: `BtcPolicy.RetainedRelease.spendAdmission` compares supplied exact keys and
`BtcPolicy.RetainedRelease.SpendAdmission.stageCapacity` projects the refusal after earlier
admission, with the ingress sample and canonical ids supplied.
`BtcPolicy.Exhibits.EscapeAccounting.cached_spend_refusal_binds_incoming_escape`
checks the actual pair in the with-room result, unchanged history, a fresh retry at
capacity, and an independently retained exact hit even at capacity. The result carries a
supplied commitment and refusal.
`BtcPolicy.Exhibits.EscapeAccounting.history_capacity_mark_freezes_at_exact_normal_replay`
checks a resident pair, a capacity refusal, and a timely exact normal replay through the latter's
holder decision. It checks the inherited freeze and absence of a new Hot share in that trace.
`BtcPolicy.RetainedRelease.SpendAdmission.finishRefusal` takes the fresh provisional footprint,
the principal's inputs, signature verdict and the originating check's replay eligibility. The early
and later Spend refusal exhibits compare history and replay entries at that boundary.
`BtcPolicy.Exhibits.EscapeAccounting.backend_refusal_releases_selection_slot` supplies the
gate 21 failure and a timely receipt under both PINs, with the same pair and each of the
existing-entry, separately-reserved-slot and unreserved cases.
Nonce byte allocation, canonical decoding, lock timings and real delivery are conformance duties.

Here, "answer idempotently" specifies the retained-key replay behavior above. A fresh
evaluation's response is selected by `SPN-34` and can differ from its later retained-key replay.

**SPN-24** The replay log MUST record `Accepted` and the eligible spend-evaluation policy refusals
after valid user signatures have been verified on every input of a nonempty principal.
In fresh evaluation, no earlier refusal MAY create a replay entry or retain a digest or
decoded bytes in history. This excludes a principal `USER_SIG_INVALID` or `BAD_SIGHASH`
refusal, and the `POL-7` refusal of “a transaction with no inputs”. The eligible later origins
are policy evaluation refusals with `UNKNOWN_INPUT`, `DEST_NOT_ALLOWED`, `CHANGE_NOT_DERIVABLE`,
`FEE_EXCEEDS_CAP` or `PSBT_INCONSISTENT` from evaluation. The log MUST NOT record
`HOT_BUDGET_EXCEEDED`, `HOT_VELOCITY_EXCEEDED`, `EXPIRY_TOO_SHORT`, `COMMITMENT_EXPIRED`, the
refresh codes, `BAD_PIN`, `COORD_*`, `NONCE_REPLAYED`, capacity refusals or `FRAUD_SUSPECTED`:
those depend on state or time and must be re-decided. Cached refusals MUST retain the exact
spend PSBT binding for the matching rule in `SPN-23`: signature and derivation metadata are
validation inputs even though they are absent from the commitment. Escape and ladder refusals
MUST NOT populate the spend-refusal entry. A cacheable refusal MUST be recorded with its
`API-25` fault member verbatim for replay. Cache eligibility is decided by the originating check,
never just the code: confirmed-prevout and replacement-test refusals MUST NOT be cached as pure
policy refusals merely because their codes overlap. Log entries expire with their commitment.
The original evaluation supplies the principal-signature authority for a cached policy refusal.
`SPN-23` governs its replay and the separate binding miss that must “Release the whole
provisional reservation, including its selection slot”.

For a commitment accepted on this node, the replay log MUST retain every acceptance key under
which it was accepted until that commitment's expiry. A later acceptance MUST add its key without
replacing an earlier key or the commitment's first `Accepted`. What a retained key answers is
`SPN-23`'s rule.

## Validation

**SPN-25** For every input whose prevout the backend reports as **confirmed**, the node MUST
require the PSBT's `witness_utxo` script and value to equal the chain's; a difference is
`PSBT_INCONSISTENT` / `prevout_ground_truth`. A prevout the backend reports absent or
unconfirmed is tolerated here. For ordinary Hot release, `DUR-29` requires “current role and
prevout evidence and the applicable registry generation”; `SPN-39` requires “Assemble the
package (`WTC-24`) and test it for mempool acceptance” for the node's own finalization.
The fault-list rule is `API-25`'s
"Confirmed prevout script/value mismatches" row; absent and unconfirmed prevouts do not enter it.
For automatic Escape authorization, `DUR-22` requires "Every target input MUST have an
independently grounded value equal to its signed claim, including an unconfirmed input."
This is a fire-time environment check and preserves the ingress fault-list boundary.

**SPN-26** Verifying the spend MUST run, in order: the user signature on every input
(`CHN-12`); the prevout comparison (`SPN-25`); policy evaluation (`POL-6`). Then classification
(`CHN-30`), the refresh-shaped refusal (`CHN-32`), and for a hot spend the velocity reservation
(`POL-16`). On a fresh evaluation, commit the provisional history when the last principal
input's user signature passes, before the next check. An empty principal has no such check
and reaches the existing `POL-7` consistency refusal for “a transaction with no inputs”
in the same order. `STO-7` says “A later refusal keeps the committed charge even when its
originating check is ineligible for replay.” The Escape
and its rungs use `SPN-27`'s “the same three steps on the Escape with every refusal's check
prefixed `escape:`” for validation, with the charge already committed at the principal check.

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

**SPN-28** Classification MUST be recorded with the candidate: the class decides the fire time
(`SPN-30`), the freeze (`DUR-11`), and whether the pending log records it.

In the formal kernel the recorded class is the candidate's `hot` flag, which
`BtcPolicy.Kernel.accept` takes as given: the kernel's safety theorems concern that flag and do
not bind a transaction's outflow to real outputs, so a non-hot candidate with positive outflow
lies outside their classification-to-value reading.

**SPN-29** The velocity reservation MUST be placed before signing and re-validated under the
registration hold. If registration refuses, only a reservation placed by this request MUST be
unwound in the same step. A reservation placed by an earlier acceptance of the same commitment
MUST remain unchanged by that refusal (`POL-18`). A registration refusal also discards the release
its request's admission check evaluated, which `POL-19` says "persists only with the acceptance
that check admits", so every reservation that check found releasable stays charged.

## The Hold and the fire window

**SPN-30** A hot-class spend's fire time is `ingress_now + hold_secs`. Its fire window is
`[fire_at, min(expiry, fire_at + combine_slack_secs)]`, both
ends inclusive. A hot spend MUST satisfy `expiry ≥ fire_at + combine_slack_secs`, equality
passing, or it is refused `EXPIRY_TOO_SHORT` / `commitment_expiry`. Gate 27 tests the `fire_at`
of the spend registration would leave registered: where registration would retain a resident pair
compatible with the request, the resident spend's fire time as recorded when its pair was born;
otherwise the request's own `ingress_now + hold_secs` (`SPN-32`: "an already resident compatible
pair is left exactly as is"). The pair gate 27 read can leave before registration: gate 27 runs
under the sign lock (`SPN-20`: "the registration hold"), while the registry sits under the store
lock (`DOM-21`: "A node holds, under one **channel store lock**", "the **candidate registry**").
`NCH-24` says "it is not expired (`expiry < now`, except the delayed-slot exemption of `SPN-41`),
else evict it", so its lookup eviction can take a member; `SPN-41` says "The registry MUST prune
every candidate whose `expiry < now` on each pass", and its armed removal acts "regardless of
their own expiries".
Registration MUST re-decide gate 27 on the registry it registers against, in its own atomic step
and before its identity checks, refusing `EXPIRY_TOO_SHORT` / `commitment_expiry` as a registration refusal.
Every accepted hot-class
spend MUST be recorded in the **pending log** as `commitment_id → expiry`; this record is the
Hold timer, what refresh subordination reads, and what `/pending` projects. Refreshes and
claw-backs are never pending. A hot spend accepted after the wall clock ran ahead across a holder
decision or a hot acceptance and then fell back can have its close, `min(expiry, fire_at +
combine_slack_secs)`, below the time ratchet (`DUR-7`) that `SPN-38` reads the close against: it
is accepted, charged (`POL-16`) and listed in `/pending` but never fires, and no refusal is
added for it. Its window closed at the ratchet, it is outside `DUR-13`'s hot domain and caps no
`T`. Its charge is not refunded while it is resident, and `POL-18` says "`POL-19`'s
release can come first". `SPN-41`: "The registry MUST prune every candidate whose
`expiry < now` on each pass, EXCEPT a non-broadcast Escape whose fire window has not closed and its
paired spend". `POL-18`: "a reservation is refundable exactly when it is unexposed, its signed
expiry has strictly passed on the wall sample `POL-19`'s expiry disjunct reads, and its candidate is
no longer resident".

**SPN-31** Before its chain preflight begins, a spend MUST claim an **in-flight marker** that
refresh subordination consults alongside the pending log (`SPN-45`), released on every exit
including a panic unwind. Without it a refresh could register during the preflight window and
consume an input the mandatory Escape needs.

## Signing and registration

**SPN-32** After reserving the applicable retained history, the node MUST sign the spend, the
Escape and every rung at ingress, pin-independently,
with `SIGHASH_ALL` (`CHN-11`), and MUST transmit none of those partials in the response or to
any peer at this point. It then stages the Carrier — pushes the request to the outbox and counts
itself as a holder — and registers the spend and Escape as one **pair** in the candidate registry
atomically: a candidate that cannot be BUILT from its accepted spec is `PSBT_INCONSISTENT` /
`candidate_registration`; a conflicting resident commitment is `PSBT_INCONSISTENT` /
`candidate_identity`; a registry that cannot admit both members within `max_active_candidates` and
`max_candidate_store_bytes` is `CANDIDATE_CAPACITY` / `candidate_registry_capacity`; an already
resident compatible pair is left exactly as is. `SPN-30` says "Registration MUST re-decide gate 27 on the registry it registers against, in its own atomic step
and before its identity checks, refusing `EXPIRY_TOO_SHORT` / `commitment_expiry` as a registration refusal". Subject to these checks, registration MUST admit
both distinct ids together when both are absent, or retain both residents when they are
compatible **as this pair**. Each
resident MUST have the requested role (spend or Escape), the request's other id recorded as its
sibling, and the same transaction, hot classification and expiry. The resident Escape MUST also
have the same **ordered rung txids**, including the empty list. Compare neither PSBT bytes nor
held partials, the rung latch, release floor or `released_through`: valid changed PSBT bytes
preserving the transactions remain compatible after fresh evaluation.

Equal member ids, exactly one resident id, crossed members of different pairs, swapped roles,
an unpaired resident claw-back under either id, or any immutable mismatch MUST refuse the whole
registration as `PSBT_INCONSISTENT` / `candidate_identity`, leaving every resident untouched.
Registration MUST NOT reset terminality, release state, held partials, quorum or any other resident
lifecycle state. This preservation applies to registration itself. An accepted replay follows
`SPN-23`: "re-applies its schedule, records its own intent (`DUR-4`), and re-stages". The schedule path remains:
`DUR-14` says "On every hot spend accepted while armed, `T ← max(min(T, its fire_at −
epsilon_secs), now)` when the candidate the acceptance leaves registered is in `DUR-13`'s hot
domain", and on a repeat that candidate is the resident this clause leaves exactly as is, with its
own `fire_at`. `DUR-20` says "every hot acceptance and every holder decision MUST visit
every selected entry and write its window … under BOTH PINs and whether or not `T` actually moved".
Staging on registration refusal remains governed by `SPN-5`, row 29 (Staging: "yes").

Successful atomic registration also installs the Escape's checked material record with its
accounting input references and all authorized variants under the reserved history. The spend's
authority rows bind to the spend commitment. The Escape's and its rungs' rows bind to the Escape
commitment. Previously retained records, aliases and retirement masks MUST survive a compatible
repeat or a fresh resident birth. A failed registration supplies no new checked material. No
live candidate is ever evicted for capacity:
the whole reservation — current bytes plus the maximum partial-signature growth over every rung,
input and member — is charged at registration.

**SPN-33** On acceptance the node MUST add the spend's, the Escape's and every rung's txid to its
**vault-authorized set**, which the watchtower recognises (`WTC-18`) and which qualifies
unconfirmed parents at fire time (`DUR-22`). Record the exact transactions and the provenance of
the local authorization in the retained lineage at the same step. Authorization-set membership
alone supplies neither ground truth for a claimed value nor a complete ancestor path. When any
transaction settles — seen in the mempool
or confirmed, including a confirmed armed Escape — the node MUST remove from the pending log the
settled id, its paired sibling, and every other hot candidate that shares an input with it,
whether or not the registry still holds it, and mark the resident input-conflicting candidates
**terminal**: removal from the pending log is not
removal from the registry, and a terminal candidate stays resident until `SPN-41`'s pruning
collects it or `NCH-24`'s lookup evicts it, as either would any other candidate, and is never due
(`SPN-38`), so a hot spend a claw-back has defeated is not finalized once its Hold has matured even
if the claw-back is later evicted. That pruning includes `SPN-41`'s armed removal "on the first
prune pass at effective time strictly past `T + combine_slack_secs`, even with the Lockdown latch
clear". The pending-log removal reads the entry
alone, its own id, its sibling's and its inputs, so it reaches, by any of the three, an entry whose
candidate has already left the registry by either route; the terminal mark is the registry's and
reaches resident candidates only. Reservation refunds follow `POL-18`: "invalidated by a
conflicting confirmation while unexposed." Mempool-only settlement MUST NOT refund a reservation;
the ledger retains its original reservation time, expiry and exposure state independently of
candidate residency. An unexposed retained charge is refunded by `POL-18`'s condition alone —
`POL-18`: "a reservation is refundable exactly when it is unexposed, its signed expiry has
strictly passed on the wall sample `POL-19`'s expiry disjunct reads, and its candidate is no
longer resident" — so a conflicting confirmation refunds nothing at the confirmation. The
candidate it invalidates is either terminal and resident, or has already left the registry by
`SPN-41`'s pruning or `NCH-24`'s lookup eviction; either way its charge is refunded only under
`POL-18`'s condition, and never while the candidate is resident. An exposed charge is never
refundable, and leaves the ledger only at `POL-19`'s release: `POL-19` says "a reservation is
released when both disjuncts are false". Candidate terminality or registry
removal alone MUST NOT refund this charge. The escape sweep
is the implicit cancel of a pending spend; there is no cancel
message, and there MUST NOT be one (`DUR-16`).

Formal scope: `BtcPolicy.Sweep.authorized` is the vault-authorized set: the txid of the base and of every rung that
each candidate of the node's registry, now or before one of its steps, retains. Nothing removes an id, so pruning,
expiry and settlement leave it (`BtcPolicy.AcceptedSet.registered_authorized`). On an execution, at an honest node,
every id is the txid of a member of a ladder that an acceptance or claw-back of that node registered
(`BtcPolicy.AcceptedSet.authorized_origin`), and a refused registration adds none
(`BtcPolicy.AcceptedSet.accept_refused`, `BtcPolicy.AcceptedSet.authorized_same`). Refresh is not modelled.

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

**SPN-35** After the handler returns, the node MUST drain its outbox: one relay of the verbatim
request to every peer, with deadline = the request's `expiry` (`NCH-31`). The relay is
loop-free by construction: the nonce was consumed on first processing, so a copy that comes
back is `NONCE_REPLAYED` and is not relayed again; a fan-out ends after one round at
`n × (n − 1)` messages.

## Candidates

**SPN-36** A **candidate** is one exact commitment, born fully signed and fully withheld, with:
its role (spend or escape), whether it is hot, its paired sibling's id, whether its holder quorum
has been reached, its base signing variant and up to 3 rung variants each holding the canonical
PSBT, the recomputed sighashes, the user-signature hash and the partials received per `(input,
signer)`, a monotone rung latch and release floor, its expiry, its fire window if any, and the
`released`, `released_through` and `broadcast` flags. A rung's variant strips every partial that
is not the user's or this node's before it is stored.

**SPN-37** A SpendRequest's pair is registered **closed**: `holder_quorum_reached = false`,
opened only by the holder decision of a Carrier naming it, with `DUR-5`'s local acceptance authority
("only for a Carrier this node accepted, or replayed as accepted"). A refresh is born open. The Escape
member of a pair is registered with **no** fire window; its window `[T, T + combine_slack_secs]`
is installed by the arm commit and is deliberately not capped by the commitment expiry.

Formal scope: `BtcPolicy.Kernel.register` clears the fire time on the Escape member it births, keeps
the spend's fire time as given, and leaves residents as they are under
`BtcPolicy.Kernel.Registration.preserve` (`SPN-32`). `BtcPolicy.Kernel.accept_ignores_escape_fireAt`
proves for one `BtcPolicy.Kernel.accept` node, with no hypotheses, that an acceptance is independent
of the incoming Escape record's fire time, over every rule value, node and pair of records,
environment, nonce, PIN class, Carrier expiry and replacement fire time.
`BtcPolicy.Exhibits.TwoRun.request_escape_fireAt_keeps_effects_and_registry` shows, under
`BtcPolicy.Ledger.current` and `BtcPolicy.Kernel.current`, with the fixed
`BtcPolicy.Exhibits.TwoRun.cfg` and the state `BtcPolicy.Exhibits.TwoRun.holdSys` with Hold 300, for
each of `BtcPolicy.Exhibits.TwoRun.tblN` and `BtcPolicy.Exhibits.TwoRun.tblD` on
`BtcPolicy.Exhibits.TwoRun.requestEscapeFireTrace` at the two Escape fire times, none and some 0,
with every request presenting a PIN ordinary under both tables, the same effects and registry
prefixes with two such records on its trace, over every prefix of that fixed trace, and no fire time
on the born Escape. No theorem carries the rest of "an acceptance is independent of the incoming
Escape record's fire time" over a `BtcPolicy.Silence.respond` answer, a composed
`BtcPolicy.Ledger.sysStep` or a run. That trace is the kernel's: it reuses a pruned spend's id as an
Escape's. This checks registration's fire time; the request-shape boundary remains
`BtcPolicy.Silence.wfEvent`. It is not runtime conformance (`ADR-0023`).

**SPN-38** A candidate is **due** iff it is not broadcast, is not terminal (`SPN-33`), is not
a frozen hot candidate (`DUR-11`), its slot is active — its quorum is reached and, for an Escape, `sweep_active` holds
AND the entry's own duress bit is set (`DUR-10`) — and its fire window is open now. For a hot
candidate, its fire window's opening, `fire_at ≤ now`, is read at effective time and its close at
`max(ratchet, effective)`, the time ratchet of `DUR-7`; every other candidate's fire window,
opening and close, is read at effective time. A hot candidate is due only when, also, its Hold has
matured on the HotClock (`POL-22`): `now_mono − reserved_at ≥ hold_secs`, equality passing, with
`reserved_at` the reservation time `POL-18` places at acceptance, of which it says "a retry keeps
the original reservation time". This HotClock check is a conjunct of the due test beside the fire
window and does not move the window's opening; an Escape, a refresh and a claw-back are not gated
by it, and it reads only the hot bit and HotClock samples, so it is read alike under both PINs.
Its cost is stated at `NCH-41`. `BtcPolicy.Exhibits.HotClockHold.forward_step_waits_for_hold`,
`BtcPolicy.Exhibits.HotClockHold.hold_counts_from_acceptance`,
`BtcPolicy.Exhibits.HotClockHold.replay_keeps_reservation_time` and
`BtcPolicy.Exhibits.HotClockHold.armed_escape_not_gated` show the check on traces,
`BtcPolicy.Exhibits.TwoRun.hot_opening_on_effective_time` and
`BtcPolicy.Exhibits.TwoRun.other_windows_close_on_effective_time` show the readings at effective
time with the ratchet above it, and
`BtcPolicy.Kernel.HoldCases.due_restricts` shows that it only ever withholds a candidate the due
test without it admits. The two
Escape conjuncts MUST be read unconditionally and combined in constant time, never as an early
return: before `T` the window conjunct is false on every node, so the bits decide nothing, and a
branch on them would be work a normal-PIN node does not do. The release gate (`DUR-8`) is the sole egress
for a partial and MUST release the **prefix** of rungs from the release floor through the
authorized rung `min(latch, quota_rung_cap)`. Over a common ladder with compatible user-signature
hashes, this permits nodes whose readings differ by one step to converge on a rung signed by
`t` nodes, given enough successful passes and partial delivery within their fire windows. Compute
`rung_budget = max(saturating_sub(per_peer_quota_per_min, 2), 1)` and
`affordable_rungs = rung_budget ÷ inputs_per_variant`, where division is integer floor,
`inputs_per_variant > 0`, and `saturating_sub(a, b) = max(a − b, 0)`.
If `affordable_rungs = 0`, release nothing and advance no release bookkeeping on this pass.

`release_floor` is the candidate's **next-unscheduled-rung cursor**, per candidate and monotone.
It MUST be initialised to `0` at registration (`SPN-32`). Let `a` be the lowest rung this node's
own pre-release predicate currently admits (`DUR-21`; `a = 0` for a candidate with no ladder) and
`F = max(release_floor, a)`. A pass releases the interval `[F, U]` where
`quota_rung_cap = min(last_rung_index, F + affordable_rungs − 1)`, computed without overflow, and
`U = min(latch, quota_rung_cap)`. If `F > U` the pass MUST release nothing and leave the cursor
unchanged. The cap MUST be anchored on `F` and never on `release_floor`: with the cursor still at
an inadmissible low rung, a cap measured from the cursor can fall below `F` on every pass, and the
candidate then never releases anything at all. This is a per-candidate batch bound; peer admission
remains subject to the shared quota (`NCH-15`). The release time MUST be sampled after the guard
is acquired. The node MUST reserve and mark every authorized local partial in the interval
through `DUR-29` before queuing it. Only a pass that released at least one rung MUST set
`release_floor = U + 1`;
`last_rung_index + 1` denotes exhaustion. The cursor records that a rung has been queued for
transport, not that a peer received it: rungs already queued keep their own retry schedules
(`NCH-8`) and MUST NOT be re-queued merely to reconstruct the prefix, since `NCH-15` charges a
duplicate envelope even though `NCH-25` makes a duplicate partial an idempotent `ACCEPTED`.
Dispatch of that queue entry follows `DUR-29`'s exact recorded-row and queue binding.
After actual candidate removal and fresh registration, the new candidate's own release state
and window govern its first queue. It still needs the applicable current permit and exact
reserved row. The earlier journal authority stays recorded. Any earlier queue entry keeps
its original binding and schedule.
For a common exact ladder the minimum fee fixes the same lower fee-admissible rung:
`DUR-25` requires “Admissibility before release MUST be evaluated at each rung's **maximum**
finalized vsize”. Coverage can cap the interval or leave it empty. A shared fee bound therefore
does not supply the same admissible start `a` at each node. The prefix convergence argument
requires a common admissible start and enough compatible releases within the window.
Partial exchange also requires compatible user-signature hashes: `NCH-24` requires that "the
rung is found by txid" and "the user-signature hash matches". Local cursor progress establishes
neither ladder agreement nor delivery; the per-node split and admissible-base fallback are
specified in `DUR-28`.

Boundary examples, rendered from `BtcPolicy.Render.spn38Table` (`none` means no release). The
last column is the cap the withdrawn cursor anchor would give, so the rows whose two caps differ
are the ones that distinguish the anchors: `a > 0` is necessary for them to differ and not
sufficient, and `BtcPolicy.Cursor.a_gt_zero_is_not_sufficient` names a row with `a > 0` whose
caps agree, because the budget from the cursor reaches past `a` (`F51`).

<!-- formal: BtcPolicy.Render.spn38Table -->
| peer quota | inputs per variant | release floor | lowest admissible | last rung index | quota rung cap | cap if anchored on the cursor (`F51`) |
|---|---|---|---|---|---|---|
| 0 | 1 | 0 | 0 | 3 | 0 | 0 |
| 1 | 1 | 0 | 0 | 3 | 0 | 0 |
| 2 | 2 | 0 | 0 | 3 | none | none |
| 3 | 2 | 0 | 0 | 3 | none | none |
| 600 | 598 | 0 | 0 | 3 | 0 | 0 |
| 600 | 599 | 0 | 0 | 3 | none | none |
| 600 | 1 | 2 | 0 | 3 | 3 | 3 |
| 3 | 1 | 0 | 1 | 3 | 1 | 0 |
| 3 | 1 | 0 | 3 | 3 | 3 | 0 |
| 600 | 1 | 0 | 2 | 3 | 3 | 3 |
<!-- /formal -->

**SPN-39** On every fire pass, for each due candidate, the node MUST: settle it if the network
already shows it (in mempool or confirmed) rather than re-sending; otherwise finalize on a clone.
For automatic Escape finalization, walk down from the latch using `DUR-28`'s "highest rung at or
below the latch with `≥ t` distinct eligible signers on every input". For other candidates,
finalization requires at least `t` distinct valid partials on every input. Assemble the package
(`WTC-24`) and test it for mempool acceptance. Re-check the slot, the freeze and the window under
the store lock as the linearization point
between arming and sending; then broadcast. The window re-checked there is the one `SPN-38`
defines. With it the send re-checks a hot candidate's HotClock check, which `SPN-38` states as
"`now_mono − reserved_at ≥ hold_secs`", so the fire pass, the package test and the send read one
due test. Redundant broadcast of identical bytes is the
designed steady state; a duplicate-rejection whose transaction is now visible is treated as
settled.

`BtcPolicy.Exhibits.ReleaseKernel.no_hot_broadcast_while_armed_with_current` instantiates the
general armed-send theorem at the current rules, discharging the send-time re-authorization
premise. The general claim lives at `DUR-11`, with the recorded-class boundary at `SPN-28`.
The kernel's package test, `BtcPolicy.Kernel.packageAccepted`, reads the due test; no rung
assembly of the formal model reads it, as `DUR-29`'s formal scope states.
The first step, settling rather than re-sending, is read from what the network shows at that pass:
the node's settled mark refuses `Kernel.due` for every candidate but an Escape-role one (`BtcPolicy.Kernel.due_escape_pre`); for a selected Escape
the reading is `DUR-31`'s re-classification at each attempt, so a settled base's re-send after a
reorganization is admitted (`BtcPolicy.Exhibits.Lifecycle.settled_base_blocks_resend`), and the
formal scope of `DUR-31` records how far each layer reads it.

**SPN-41** The registry MUST prune every candidate whose `expiry < now` on each pass, EXCEPT a
non-broadcast Escape whose fire window has not closed and its paired spend — the exemption is
granted to the normal PIN's inert slot too. Here `now` is effective time. Apply the same test to
frozen and ordinary Hot candidates. On a node whose `active` bit (`DUR-10`) is set, the registry
MUST remove every selected Escape, its entry's duress bit set or clear, together with its pair,
the spend registered as its sibling (`SPN-32`, `SPN-36`), regardless of their own expiries, on the
first prune pass at effective time strictly past `T + combine_slack_secs`, even with the
Lockdown latch clear.
At equality the special removal is inapplicable. Once that removal has taken a selected pair,
a re-signed request matching neither a retained acceptance key nor a recorded refusal undergoes
fresh evaluation (`SPN-23`) if Lockdown has not yet landed. It can be refused; if accepted,
its response is selected by `SPN-34`, and a later
retained-key replay follows `SPN-23`. The formal model's re-signed request can be refused or
accepted with its own `first_seen` and `remaining_secs` in the duress-PIN run where the normal-PIN
run answers with the first acceptance's instants
(`BtcPolicy.Exhibits.TwoRun.resigned_after_removal`). That exhibit has no replay log and does not
select the text's fresh-response rule. A conforming node's response difference after this
removal, as well as the model's difference, is outside the horizon: the removal runs only past
`T + combine_slack_secs`, so the difference falls outside the sticky concealment horizon
(`CONTEXT.md`, *Concealment horizon*), even if a backward wall step makes
`BtcPolicy.Silence.preHorizon` true again
(`BtcPolicy.Exhibits.TwoRun.removal_difference_outside_sticky_horizon`). Beyond that horizon the
set claims nothing:
`DUR-1` says "if a pre-`T` duress carrier can change a value, the value does not belong there".
The close is read at effective time and never at the time ratchet (`DUR-7`: "No other comparison
reads the ratchet"), so after a backward wall step the removal leaves a selected pair whose window is
still open on effective time, the ratchet past its close
(`BtcPolicy.Exhibits.TwoRun.removal_closes_on_effective_time`). The removal MUST be a constant-time conjunct of each candidate's keep test on
the pass, never a branch on `active` around it: a branch would make the pass visit candidates on
one run only before `T`, against `DUR-1`'s "lock counts, allocation counts, candidate visits and
store-lock hold time", while the conjunct is false on every node until the close, which is at or
after `T` (`BtcPolicy.Silence.removal_false_preHorizon`). The removal is the registry's alone, and
the pending log keeps the spend's entry: `SPN-42` says "The pending log MUST retain an unsettled
entry while `expiry ≥ now`" and "Before expiry, an id is removed only on a public network
settlement event", and `SPN-33` says a settlement's removal reaches every hot candidate sharing an
input with it "whether or not the registry still holds it". A node that is not armed keeps the
pair: removing it there would kill an ordinary spend whose Hold outlasts its pair's window, which
happens whenever the spend's own holder decision starts at the seed before `fire_at −
duress_delay_secs − combine_slack_secs` and no later holder decision raises `T` (`ADR-0027`):
`DUR-13` says "A decision with no duress-bit record starts at the seed", "the seed `max(ratchet,
now)`, read at `DUR-7`'s time ratchet".
`BtcPolicy.Exhibits.TwoRun.unarmed_spend_fires_past_close` runs
that spend to its fire time on an unarmed node,
`BtcPolicy.Exhibits.TwoRun.armed_removal_keeps_pending` runs the removal and the entry it leaves,
and `BtcPolicy.Exhibits.TwoRun.settlement_clears_removed_pending` the settlement that clears it.
When the pass collects a candidate, `POL-21` requires that "a candidate's terminal removal and
the refund it makes due are one atomic step". If an armed pair leaves while its signed expiry
is still live on the raw wall sample, the charge stands pending refund under `POL-18`, which
requires that it be "unexposed, its signed expiry has strictly passed on the wall sample
`POL-19`'s expiry disjunct reads, and its candidate is no longer resident".
`BtcPolicy.Exhibits.EscapeAccounting.fresh_clawback_prunes_selected_pair_before_verification`
starts from a registered pair selected by a holder decision, with its charge unexposed and
the latch clear. It checks retention at the window close, joint removal with the charge
still held just past close, and joint removal with the refund when the first collecting
prune is delayed past raw expiry. The pending entry follows its own expiry.
The last authorized second is `now == expiry`; `expiry < now`
is expired at lookup as well as at prune. A spend the exemption keeps resident past its expiry
is not refunded while it is resident (`POL-18`: "never while the candidate is resident"), though
`POL-18` says "`POL-19`'s release can come first".

**SPN-42** The pending log MUST retain an unsettled entry while `expiry ≥ now`, including
equality, and prune it when `expiry < now`. Before expiry, an id is removed only on a public
network settlement event (`SPN-33`), never by a PIN-dependent path. Expiry pruning is identical
under both PINs.

## Refresh

**SPN-43** A refresh MUST arrive only as a RefreshRequest, pin-less, and fires at ingress. The
handler runs: Lockdown checks; coordinator authentication, nonce length, freshness, replay and
capacity as `SPN-5` gates 4–8 (a Refresh records no `D` but still samples the monotonic clock);
propagatability; then, outside the lock, one batched prevout fetch and — for EVERY input,
looked up by the txid of its creating transaction and never by the prevout read's confirmed
flag — the confirming block of that transaction and its median-time-past, and the tip's
(`WTC-2`'s two mempool-independent rows), because `SPN-46` compares those and `SPN-20` forbids
chain I/O under the lock. The prevout read includes the mempool, so an outpoint a resident
replacement candidate already spends reads ABSENT there while its creating transaction is
confirmed; that is the replacement case, and the node MUST apply `WTC-25`'s test at ingress —
the resident is a vault-authorized refresh over exactly these ordered outpoints — or refuse
`UNKNOWN_INPUT` / `replacement_inputs` (`API-14`). The list is owned by `API-25`'s
"Inputs failing the replacement test" row, with `tx = refresh`. Then,
under the lock again, Lockdown, the two expiry predicates, decode, idempotent replay, reservation
of retained history on a miss, pruning,
verification, class, subordination, interval (a comparison of the values already fetched),
feerate, signing, registration, and the response. Its decode step refuses a refresh PSBT that
carries a `non_witness_utxo`, with HTTP 400 and no PIN work (`SPN-8`).

A fresh evaluation MUST provisionally reserve its applicable history before computing a fresh
commitment or signing. The refresh is the principal under `STO-7`'s “exclusive provisional
reservation until valid user signatures have been verified on every input of the principal
transaction, which MUST have at least one input”. Use the `SPN-26` order beginning with “the
user signature on every input” and commit at that boundary. The exact replay index in `SPN-23` uses the refresh role and its
singleton bytes here.
`HISTORY_CAPACITY` consumes the admitted nonce, propagates without staging and is never cached.

On a fresh miss, run the `SPN-41` prune before verification. It says "Apply the same test to
frozen and ordinary Hot candidates". The cleanup persists if verification or registration
refuses. `POL-21` requires that "a candidate's terminal removal and the refund it makes due are
one atomic step".
`BtcPolicy.RetainedRelease.pruneFreshMiss` takes a state after the preceding gates and uses the
same transition as periodic prune. The retained claw-back handler applies it directly.
`BtcPolicy.Exhibits.EscapeAccounting.frozen_and_ordinary_cleanup_agree_before_T` compares
these paths with both latches clear, the old spend's unexposed charge still live on the
HotClock and the old pair outside the expiry exemption. It checks equal remaining registry
ids and charges and equal acceptance of the next Hot pair in that trace.

A refresh has no gate table of its own, so `SPN-19`'s classes are assigned here rather than left
to be inferred. `SPN-19` states the rule: "**node-local refusals propagate; federation-uniform
policy refusals do not**". `REFRESH_SUBORDINATED` is node-local — decided from this node's own
pending log and in-flight marker, which no peer shares (`DOM-7`) — and therefore propagates, so a
peer that has no spend pending can still accept the refresh. `REFRESH_TOO_SOON` and
`REFRESH_FEE_EXCEEDS_CAP` do NOT propagate: both are federation-uniform policy refusals, the first
read from the chain every honest node shares (`SPN-46`, `WTC-1`) and the second from a
manifest-sealed ceiling (`MAN-2`), so every honest node at the same tip refuses the same
transaction, exactly like `FEE_EXCEEDS_CAP` on a spend. Two honest nodes whose tips differ by a
block CAN split on a coin whose age crosses the interval in that block; that is harmless, and not
a reason to propagate: the nodes that accept it relay it to every peer (`SPN-35`), so the lagging
node still receives it from them; the refusal is never replay-logged (`SPN-24`) so a resubmission
under a fresh nonce is re-decided once the node's tip advances; and the lagging node
alerts `UNRECOGNIZED_SPEND` when the refresh confirms (`WTC-18`), the same false positive every
node-local refusal produces. No refresh refusal ever **stages**:
staging counts this node as a holder of a Carrier (`DUR-5`), and a refresh records no arm intent
(`SPN-49`).

**SPN-44** A refresh MUST verify like a spend (`SPN-26`) and classify as refresh-class; any other
class is `PSBT_INCONSISTENT` / `transaction_class`, and `CHN-30` is where a transaction that
mints vault coins is refused. A refresh MUST have at most **24** inputs, refused
`PSBT_INCONSISTENT` / `transaction_class` above that: `SPN-47` bounds the fee by
`refresh_max_feerate × vsize`, and a vsize the composer chooses is a bound the attacker chooses —
anyone can deposit dust to the vault script, wait one interval, and refresh that dust beside one
large vault coin, paying for a standardness-sized transaction from the large coin; at the
`WIR-14` ceiling that is roughly ten million satoshis per vault coin per interval against the
twenty thousand a one-in-one-out refresh burns. With the input count capped the per-coin bound is
`refresh_max_feerate × vsize(24-in, 24-out)`, a number an Operator can read. The constant
matches `WTC-24`'s ancestor limit; a vault with more coins refreshes in batches. Every input's
`nSequence` MUST be `0xfffffffd` (`CHN-18`), refused `PSBT_INCONSISTENT` / `transaction_class`
otherwise, so that every refresh signals BIP125 and a later higher-fee refresh of the same coins
can replace it in the mempool — BIP125 is a property the RESIDENT must carry, which is why the
rule is unconditional rather than a rule for replacements only.

**SPN-45** A refresh MUST be refused `REFRESH_SUBORDINATED` / `refresh_subordination` while ANY
spend is pending on this node — the pending log has any live entry, or a spend's in-flight
marker (`SPN-31`) is held. The rule is deliberately **coarse**, not input-overlap: the armed
Escape sweeps most of the vault while the triggering spend touches a subset, so an overlap rule
would let a refresh spend an Escape input and invalidate the sweep. Both halves of the predicate
MUST produce byte-identical refusals. The refusal is retriable and is not recorded.

**SPN-46** A refresh MUST be refused `REFRESH_TOO_SOON` / `refresh_min_interval` unless EVERY
input's coin is at least `refresh_min_interval_secs` old **by the chain's own clock**: with
`confirming` the block in which the input's creating transaction confirmed on the active chain,
`tip` the node's current tip, and `MTP` BIP113 median-time-past,

```
MTP(tip) − MTP(confirming) ≥ refresh_min_interval_secs
```

with equality passing. `confirming` is found from the input's creating transaction by txid
(`WTC-2`), NEVER from the prevout read's confirmed flag: that read includes the mempool, and an
outpoint a resident replacement already spends reads absent there while its creating transaction
is confirmed, which would refuse the bump path `WTC-25` exists to keep open and would make this
verdict depend on this node's mempool. An input whose creating transaction is not confirmed on
the active chain has no age and MUST be refused the same way — its recovery timer (`CHN-4`) has
not started
either, so refreshing it resets nothing. The rule reads nothing about WHAT created the coin: a
deposit, change from a hot spend, and the output of an earlier refresh are all refused while
younger than the interval, and all admissible once older. `API-25` owns the fault list for
"Too-young or unconfirmed refresh inputs", with `tx = refresh`.

This is a fact of consensus, read identically by every honest node from the same tip (`WTC-1`),
and that is what makes the bound hold: a coin can be refreshed at most once per interval, at most
`refresh_max_feerate × vsize` is burned each time (`SPN-47`), and no arrangement of which nodes
co-sign can change either, because there is no per-node record to route around. **A node keeps
no refresh-age log.** `ADR-0019` withdrew the “private record of the outpoints consumed and
produced by the refreshes *that node* accepted, with the time”. `F52` records its defects.
A refresh that is signed but never confirms leaves
no trace on the chain, so a replacement of it over the same inputs at a higher fee is admissible
on every node for as long as the coins stay old enough, `WTC-25` walks its ancestry over the
resident as a replacement, and `CHN-18`'s `0xfffffffd` lets the mempool accept it — that is the
bump path, end to end, and refresh needs no ladder for it. The MTP is chain state and not one of `DOM-24`'s three node clocks; nodes whose
tips differ by a block differ by minutes on an interval of days, the tolerance `DUR-30` already
accepts. A backend that cannot answer fails closed (`WTC-1`), the dependency every input's
preflight already carries (`SPN-21`).

**SPN-47** A refresh MUST be refused `REFRESH_FEE_EXCEEDS_CAP` / `refresh_fee_cap` when
`fee > refresh_max_feerate × vsize` in arithmetic that cannot overflow, with `fee = Σ
witness_utxo − Σ outputs` and `vsize` the refresh transaction's **maximum finalized vsize**
(`CHN-34`). Equality passes. It is the finalized size and never the unsigned one: a refresh is a
Normal-path spend, so it carries `t + 1` signatures by the time it is broadcast, and at the
worked shape of `WIR-36` the unsigned transaction measures 82 vB against a finalized 203. Bounding
an absolute fee by the unsigned size would make the sealed feerate bite two and a half times
harder than it reads, forcing every refresh to underpay the rate its operator chose. A refresh is
not subject to the Hold and has no PIN, which is why it needs these two bounds in place of them
(`ADR-0006`). The cap is an absolute sealed `sat/vB`, and that supersedes the form `ADR-0012`'s
refresh section first proposed — "a small multiple of the node's fee estimate". A multiple of a
per-node backend estimate diverges between honest nodes by construction, the disease `DUR-30`
spends its whole requirement fighting on the sweep path, and it cannot be audited at seal time;
`ADR-0012`'s historical instruction does not override this requirement (`README`, *The decisions
this specification is built on*).

**SPN-48** A refresh is registered as ONE candidate — not hot, not duress, born open — with fire
window `[now, min(expiry, now + combine_slack_secs)]`, no Escape, no hot reservation, and a
Carrier identity derived from its coordinator request digest without the memory-hard step
(`NCH-31`). Its txid enters the authorized set and it is relayed to peers like a spend. Its
response is `Accepted` with `remaining_secs = 0`.

**SPN-49** A refresh MUST NOT touch the PIN attempt budget, MUST NOT record a duress intent, and
MUST NOT change the Armed overlay. There is no duress-versus-normal decision on a refresh, so it
cannot be used as a duress probe. Retained-history reservation and journal work MUST preserve
that boundary for both pin-less roles (`DUR-29`, `DUR-36`).

## The claw-back path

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

**SPN-51** Subject to the registration identity rule below, a claw-back is registered, relayed and
answered exactly as a refresh is (`SPN-48`):
one candidate, not hot, not duress, born open, fire window `[now, min(expiry, now +
combine_slack_secs)]`, no Escape, no hot reservation, a Carrier identity that is `NCH-31`'s
tag over the request digest with no stretch, as a Refresh's is, its txid in the vault-authorized set, relayed to peers
like a spend, answered `Accepted` with `remaining_secs = 0`. `SPN-49` applies to it word for
word: no PIN attempt budget, no duress intent, no change to the Armed overlay, so it cannot be a
duress probe. An armed node signs a claw-back exactly as an idle one does, because `DUR-11`
freezes hot-class candidates only (`DUR-36`); a locked-down node refuses it with everything
else (`DUR-7`). Release records every alias under `DUR-29` and updates matching retained
accounting under `DUR-36` before egress.

At registration, under the store lock, if the claw-back's commitment id belongs to any resident
member of a Spend/Escape pair, the node MUST refuse `PSBT_INCONSISTENT` / `candidate_identity`, with
fixed detail `commitment belongs to a resident pair`. This test compares commitment id and resident
pair membership, never PSBT bytes, selection, quorum, window, release state or arm state. The node
MUST discard this request's newly generated partials and export none of them, leaving every
resident, its sibling links, held partials and lifecycle state untouched. The authorized set,
pending log, Hot reservation, intents, tombstones, overlay, selection and `T` MUST remain unchanged.
The admitted nonce remains consumed and the in-flight marker is released. This refusal propagates
without staging and MUST NOT be cached as an evaluation refusal; a fresh-nonce retry re-decides it.
Earlier admission, freshness, Lockdown and chain refusals retain their precedence. On successful
fresh evaluation over an already resident unpaired claw-back, registration MUST preserve that
resident's lifecycle state; the replay log adds the newly accepted key as `SPN-50` prescribes.

This identity refusal is bookkeeping, not a security barrier: a different valid expiry changes the
commitment without changing the user-signed transaction. Such a retry still faces admission,
capacity, verification and chain checks; acceptance is not promised.

Formal scope: `BtcPolicy.ClawbackIngress.register` gives this registration refusal and
`BtcPolicy.ClawbackIngress.register_projection` preserves `BtcPolicy.Kernel.clawback`'s entire node state.
Its answer is `BtcPolicy.ClawbackIngress.verdict` (`BtcPolicy.ClawbackIngress.register_verdict`), which
`BtcPolicy.Silence.respond` gives the post-check registration inside the SILENCE walks (`DUR-36`).
`BtcPolicy.ClawbackIngress.lookup` and `BtcPolicy.ClawbackIngress.retain` model the singleton key and retained
acceptance bytes. Exact decoded PSBT and response bytes are supplied; log expiry, admission,
nonce consumption, signing material and relay work are outside these functions.
`BtcPolicy.ClawHandler.happly` runs the lookup, the registration and the retention as one request step after
the earlier checks, Lockdown first (`BtcPolicy.ClawHandler.lockdown_precedes_replay`): a retained key
answers the stored response and changes no state (`BtcPolicy.ClawHandler.replay_unchanged`), and any other
request is the registration (`BtcPolicy.ClawHandler.fresh_projection`). Its log is kept in structured form;
`BtcPolicy.ClawHandler.lookup_encode` and `BtcPolicy.ClawHandler.retain_encode` equate it with the byte log
under every encoder. No theorem carries the rest of the singleton handler.
