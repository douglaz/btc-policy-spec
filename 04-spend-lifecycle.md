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
broadcasts through its own chain backend. The one transaction it does not broadcast is the parent
of a CPFP Escape, which leaves only under `DUR-38`. The coordinator relays and pulls; it never holds a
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

<!-- formal: S25.Render.spn5Gates -->
| # | Gate | On failure | nonce | propagates | stages |
|---|---|---|---|---|---|
| 1 | body ≤ 1 MiB | HTTP 413 | `no` | `no` | `no` |
| 2 | JSON decodes to a tagged request whose PIN and nonce are at most 64 bytes and whose coordinator signature is at most 144 characters (`API-5`) | HTTP 400 | `no` | `no` | `no` |
| 3 | not locked down (before and again under the lock) | `FRAUD_SUSPECTED` / `lockdown` | `no` | `no` | `no` |
| 4 | coordinator signature verifies, then the request's policy version equals the node's (`API-15`) | `COORD_AUTH_INVALID` / `coord_sig`; `PSBT_INCONSISTENT` / `policy_version` | `no` | `no` | `no` |
| 5 | nonce non-empty; gate 2 already refused one over 64 bytes | `COORD_AUTH_INVALID` / `coord_nonce` | `no` | `no` | `no` |
| 6 | expiry inside the freshness window (`SPN-10`) | `COMMITMENT_EXPIRED` / `commitment_expiry` | `no` | `no` | `no` |
| 7 | nonce not replayed | `NONCE_REPLAYED` / `coord_nonce` | `no` | `no` | `no` |
| 8 | nonce log below capacity | `COORD_NONCE_CAPACITY` / `coord_nonce_capacity` | `no` | `no` | `no` |
| — | **nonce consumed**; `D` fixed for a channel-mode spend (`NCH-33`) | | `consumed` |  |  |
| 9 | request fits the channel envelope bound (`NCH-43`), then the outbox reserves its whole relay fan-out (`STO-16`) | HTTP 400; `HISTORY_CAPACITY` / `relay_outbox_capacity` | `consumed` | `no` | `no` |
| 10 | `expiry ≥ now + delivery_horizon_secs` | `EXPIRY_TOO_SHORT` / `delivery_horizon` | `consumed` | `yes` | `no` |
| — | lock released; PIN evaluation and carrier derivation (`SPN-16`) | |  |  |  |
| 11 | not locked down | `FRAUD_SUSPECTED` / `lockdown` | `consumed` | `no` | `no` |
| 12 | arm hook records intent (`DUR-4`), bound to the pair an exact retained lookup names (`SPN-23`) — never fails | |  |  |  |
| 13 | the three clock predicates, re-decided (`SPN-17`) | `COMMITMENT_EXPIRED` / `commitment_expiry`; `EXPIRY_TOO_SHORT` / `delivery_horizon` | `consumed` | `yes` | `yes` |
| 14 | PIN attempt budget (`SPN-18`) | `BAD_PIN` / `pin`; `BAD_PIN` / `pin_attempt_budget` | `consumed` | `yes` | `yes` |
| — | lock released; chain preflight (`SPN-21`) | |  |  |  |
| 15 | not locked down | `FRAUD_SUSPECTED` / `lockdown` | `consumed` | `no` | `no` |
| 16 | the three clock predicates, re-decided after the preflight | `COMMITMENT_EXPIRED` / `commitment_expiry`; `EXPIRY_TOO_SHORT` / `delivery_horizon` | `consumed` | `yes` | `yes` |
| 17 | spend and Escape PSBT decode (`SPN-8`) | HTTP 400 | `consumed` | `no` | `no` |
| 18 | withdrawn (`ADR-0030`); the row is kept so later gate numbers stand | — | — | — | — |
| 19 | idempotent replay of an earlier ACCEPTED verdict (`SPN-23`) | returns it, re-stages | `consumed` | `yes` | `yes` |
| 20 | replay of an earlier Spend refusal with an exact retained binding for the incoming Escape (`SPN-23`) | returns it | `consumed` | `no` | `no` |
| 20a | provisionally reserve the incoming Escape binding for a matched Spend refusal or complete history for fresh evaluation. On exhaustion, bind the canonical pair in the admitted nonce slot | `HISTORY_CAPACITY` / `retained_history_capacity` | `consumed` | `yes` | `yes` |
| 21 | prevout fetch succeeded. On failure, stage the bound refusal and release the provisional history, including the selection slot | the fail-closed refusal | `consumed` | `yes` | `yes` |
| 22 | verify the spend (`SPN-26`), committing history when its user signatures pass on every input | policy codes | `consumed` | only `HOT_BUDGET_EXCEEDED` | only `HOT_BUDGET_EXCEEDED` |
| 23 | classify; hot-class only; not mixed (`CHN-30`, `CHN-32`) | `PSBT_INCONSISTENT` / `transaction_class` | `consumed` | `no` | `no` |
| 24 | hot velocity reservation (hot only, `POL-16`) | `HOT_VELOCITY_EXCEEDED` / `hot_budget_velocity` | `consumed` | `yes` | `yes` |
| 25 | verify the Escape (`SPN-27`) | policy codes with `escape:` | `consumed` | `no` | `no` |
| 26 | withdrawn with `CHN-33` (`ADR-0022`); the row is kept so later gate numbers stand | — | — | — | — |
| 27 | hot: `expiry ≥ fire_at + combine_slack_secs` (`SPN-30`) | `EXPIRY_TOO_SHORT` / `commitment_expiry` | `consumed` | `yes` | `yes` |
| 28 | sign spend and Escape (`SPN-32`) | `PSBT_INCONSISTENT` / `signing` | `consumed` | `no` | `no` |
| 29 | stage the Carrier; re-decide gate 27 (`SPN-30`); register the pair atomically (`SPN-32`) | `PSBT_INCONSISTENT` / `candidate_identity`; `CANDIDATE_CAPACITY` / `candidate_registry_capacity` | `consumed` | `yes` | `yes` |
| 30 | record authorized txids, the Hold, the verdict; respond `Accepted` | | `consumed` | `yes` | `yes` |
<!-- /formal -->

**SPN-6** Lockdown MUST be checked before the lock, under the ingress hold, under the commit
hold, and after the preflight. A locked-down node answers every spend and every refresh
`FRAUD_SUSPECTED` with check `lockdown` and the fixed detail `funds quarantined by policy`
(`DUR-7`), and a `FRAUD_SUSPECTED` refusal MUST NOT stage.

**SPN-7** Coordinator authentication MUST verify a strict-DER ECDSA signature, decoded from
lowercase hex, over the tagged digest of `WIR-21` against the pinned `coordinator_auth_pubkey`.
The three failures are distinguishable in `detail` (not hex, not DER, does not verify) but share
one code and check. The signature profile is `WIR-6`; high-S takes the does-not-verify outcome. A `coord_sig`
longer than 144 characters never reaches this check: the body fails decode at `SPN-5` gate 2 with
HTTP 400 (`API-5`) and consumes no nonce.
Freshness state MUST be mutated only after the signature verifies, so an
unauthenticated flood cannot move the nonce log.

**SPN-8** A body larger than 1 MiB MUST be refused HTTP 413 before decoding; a body that does
not decode as the tagged union, a PSBT that does not decode, and a request that would not fit
the federation-uniform channel envelope MUST be refused HTTP 400 (`API-5`, `API-6`). The last of
these is checked after the nonce is consumed so that a request this node cannot relay is never
acknowledged and never relayed by a peer that could. The outbox reservation of `STO-16` follows it
at the same gate, so a request whose relay fan-out has no room is refused before any PIN, history,
registry or ledger work.

At `SPN-5` gate 17 for the spend and Escape, and at `SPN-43`'s decode step for a refresh, a PSBT
MUST fail decoding as a node request if any input map carries any of these fields.

- `non_witness_utxo`, even with a consistent parent.
- `PSBT_IN_FINAL_SCRIPTSIG` or `PSBT_IN_FINAL_SCRIPTWITNESS`, including an empty value.
- `PSBT_IN_WITNESS_SCRIPT` with a value that differs byte for byte from the vault's sealed witness
  script, including an empty value. The field is optional.

It MUST also fail if an output map carries a malformed `PSBT_OUT_BIP32_DERIVATION`, because that field
decides a refusal code (`POL-10`). Well formed is a key of 33 bytes that is a point of the curve, and a
value of at least four bytes whose length is a multiple of four. A 65-byte key is malformed. No
derivation field of an input is read.

The `API-5` decode response is HTTP 400. Each decode step keeps its place and effects: no check
moves before the nonce or the PIN. The decode step precedes replay lookup and neither relays nor
stages the request on failure. `SPN-24` records "`Accepted` and the eligible spend-evaluation policy
refusals", so a decode failure creates no replay entry. See `NCH-27` for the response to a relayed
copy and `CHN-22` for the user's signing rules. `S25.Request.fits` checks envelope capacity. No
theorem carries the PSBT field checks.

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
channel-mode spend only — its monotonic Carrier deadline `D` (`NCH-33`); refreshes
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

**SPN-12** One nonce log MUST serve Spend and Refresh alike, with one shared non-decreasing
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
The length check refuses an empty nonce. Decode applies `API-5`'s bound on "a `pin` or a `nonce`
longer than 64 bytes". `S25.NodeState.admitNonce` retains its over-length branch. No request
decoded within that bound can reach that branch. The model accepts abstract requests directly.

**SPN-15** The nonce is single-use per **logical** request. Endpoint failover within one
delivery re-offers the identical signed bytes including the nonce; a new logical retry draws a
fresh nonce and re-signs. Idempotency is keyed on the commitment (`SPN-23`), not the nonce, so a
retried request that was already accepted answers from the replay log after `NONCE_REPLAYED`
would otherwise have refused it — the coordinator treats `NONCE_REPLAYED` after a possible
earlier delivery as "already delivered".

## PIN evaluation

**SPN-16** After the ingress hold releases, and before any further lock is taken, the node MUST
evaluate BOTH enrolled Argon2id digests unconditionally, in their stored order, the same on every
request. `MAN-21` says “the two slots MUST be kept in an order drawn from the random generator”.
The node MUST select the verdict in constant time: `0` wrong, `1` normal, `2` duress, with a double match
failing closed to duress (the parameters: `MAN-20`, `MAN-21`). An empty PIN is forced to WRONG
**after** both evaluations, never before. A PIN longer than 64 bytes never reaches evaluation:
its body fails decode at `SPN-5` gate 2 (`API-5`), before the nonce or any node state is touched,
because `NCH-21`'s fixed pad budget cannot carry it. That refusal reads the PIN's length alone, and
no enrolled PIN is longer than 63 bytes (`MAN-20`), so it names no PIN class. Every PIN of 0 to 64
bytes takes the same evaluation order. In the same lock-free window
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
correspondingly excluded from the replay log (`SPN-24`). Gate 9's outbox refusal is node-local and
still does not propagate: the space it lacks is the fan-out's own (`STO-16`).

## Locks and the chain preflight

**SPN-20** The handler MUST hold the sign lock in three separate critical sections — the ingress
hold, the commit hold, and the registration hold — with the memory-hard PIN and Carrier work in
the window between the first two and the chain preflight in the window between the last two.
Nothing memory-hard and no chain I/O may run under the lock: `enter_lockdown` needs the same
lock, and the lock is unfair.

**SPN-21** The chain preflight MUST fetch every prevout of the spend and of the Escape in exactly
two batched backend calls, under the backend timeout, outside every lock. A fetch failure is
node-local; when converted to a refusal, it propagates and stages so a peer with a working backend
still processes the carrier. The I/O runs before the registration hold and its clock rechecks. Only
the conversion of a fetch error into a refusal MUST run after the accepted and refused replay
lookups, as ordered in the ingress table. A still-fresh cached acceptance therefore wins over the
fetch-error result; a retry does not skip the I/O or the post-I/O freshness gates. If the preflight
consumes its remaining lifetime or delivery margin, the retry is refused and staged at the clock
gate even though an earlier request was accepted.

For a fresh miss, stage and relay the gate 21 fail-closed refusal with the canonical pair in
`SPN-11`'s “fixed space for two commitment ids and a presence tag”. Release the request's
in-flight marker and all its provisional history in that exit, before any holder decision can
use the released slot. `DUR-10` applies selection “only when its Escape entry already exists or
has a separately reserved selection slot”.

## Commitments and idempotency

**SPN-23** After all preceding admission, PIN and post-preflight clock gates pass, the node MUST
check for retained keys through an exact pre-computation index over the decoded bytes and
commitment context (vault, expiry and policy version). The index supplies the stored commitment
ids to the primary commitment lookup (`CHN-27`); a hash alone or a similar request MUST NOT
supply a hit. Answer idempotently: a request
whose acceptance key — the spend commitment and bytes, and the Escape commitment and bytes —
matches an acceptance key the replay log retains for that commitment (`SPN-24`) returns
the commitment's first `Accepted` on this node verbatim, re-applies its schedule, records its own
intent (`DUR-4`), and re-stages; a spend whose commitment AND exact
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
retirement obligations, before fresh evaluation. Reserve the decoded spend and Escape
together, including the spend's own journal and lineage obligations. `STO-7` requires an
“exclusive provisional reservation until valid user signatures have been verified on every
input of the principal transaction, which MUST have at least one input”. The principal of a
SpendRequest is its spend, as `SPN-26` specifies with “the user signature on every input”.

**Binding despite history refusal.** If either Spend reservation at gate 20a fails, the node MUST
compute the canonical spend and Escape commitment ids from the incoming decoded pair
(`CHN-24`–`CHN-27`). An exact index hit may supply its matching id. Store both in the already
reserved nonce space (`SPN-11`) before staging. With the nonce consumed, stage and propagate
the bound refused intent, release its in-flight marker and return `HISTORY_CAPACITY`. The ids grant
no replay, registration, opening or signature authority. Leave existing history and reservations
untouched and create no replay entry. Perform the same reservation attempt, lookup or computation,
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
vault, expiry and policy version: a retained acceptance key over the spend and the Escape, or a
recorded Spend refusal over the spend whose incoming Escape has an exact retained binding. A field
that does not base64-decode is a miss. The lookup refuses nothing, and gate 17 keeps its place and
effects (`SPN-8`: "no check moves before the nonce or the PIN"). Gate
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
leaves a clear bit, and a wrong PIN does not reach this exit (`SPN-18`). That exit is gate 15, when
Lockdown latched while the request was being handled. A holder decision can still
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

The decoding, the lookup and the write read neither the PIN verdict, nor the attempt budget's state,
nor a clock: a normal, a duress and a wrong PIN, on a node locked out or not, do the same added work
for the same request bytes and retained state, and a hit and a miss differ in cost only with those;
what the bound intent then contributes through its own duress bit follows its verdict, as for any
intent (`DUR-4`, `DUR-5`). `DUR-1` compares the normal
and the duress PIN; `SPN-18` answers every PIN on a locked-out node alike, and on a node that is
not locked out it refuses a wrong PIN at gate 14. Across the three PINs, equal allocation counts
and ordered operations of the decoding, equal lock counts, allocation counts, ordered operations
and store-lock hold time of the gate 12 critical section, and, wherever the three requests leave
by the same gate, equal response bytes and response timing class, are production obligations
(`CNF-158`); no theorem carries them. What an exact lookup leaves open is `DUR-34`'s.

Here, "answer idempotently" specifies the retained-key replay behavior above. A fresh
evaluation's response is selected by `SPN-34` and can differ from its later retained-key replay.

**SPN-24** The replay log MUST record `Accepted` and the eligible spend-evaluation policy refusals
after valid user signatures have been verified on every input of a nonempty principal.
In fresh evaluation, no earlier refusal MAY create a replay entry or retain a digest or
decoded bytes in history. This excludes a principal `USER_SIG_INVALID` or `BAD_SIGHASH`
refusal, and the `POL-7` refusal of “a transaction with no inputs”. The eligible later origins
are policy evaluation refusals with `UNKNOWN_INPUT`, `DEST_NOT_ALLOWED`, `CHANGE_NOT_DERIVABLE`,
`FEE_EXCEEDS_CAP` or `PSBT_INCONSISTENT` from evaluation or from `SPN-26`'s shape check. The log
MUST NOT record
`HOT_BUDGET_EXCEEDED`, `HOT_VELOCITY_EXCEEDED`, `EXPIRY_TOO_SHORT`, `COMMITMENT_EXPIRED`, the
refresh codes, `BAD_PIN`, `COORD_*`, `NONCE_REPLAYED`, capacity refusals or `FRAUD_SUSPECTED`:
those depend on state or time and must be re-decided. Cached refusals MUST retain the exact
spend PSBT binding for the matching rule in `SPN-23`: signature and derivation metadata are
validation inputs even though they are absent from the commitment. Escape refusals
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
(`CHN-12`); the prevout comparison (`SPN-25`); policy evaluation (`POL-6`). The first of them reads the
sighash type of every signature present before it verifies one, so `BAD_SIGHASH` comes before
`USER_SIG_INVALID`, whichever input has which fault: it needs neither a key nor a value. An input
with no `witness_utxo` then fails that check, `USER_SIG_INVALID`: `CHN-11` signs "with the input's
`witness_utxo` value", and the node MUST NOT verify a signature over a value it supplies itself. So
`POL-7`'s refusal of "any input without a `witness_utxo`", and its list in `API-25`, are reached
only where policy evaluation is called on its own. Then the transaction's shape — no outpoint spent
twice, `CHN-18`'s version and `nLockTime`, `CHN-19`'s dust threshold on every output and a maximum finalized vsize (`CHN-34`)
of at most 100 000 vB (`WTC-29`) — refused `PSBT_INCONSISTENT` / `psbt_consistency`. Then
classification (`CHN-30`, its bound on vault outputs included), the refusal of any class but hot
(`CHN-32`), and for a hot spend the velocity reservation
(`POL-16`). On a fresh evaluation, commit the provisional history when the last principal
input's user signature passes, before the next check. An empty principal has no such check
and reaches the existing `POL-7` consistency refusal for “a transaction with no inputs”
in the same order. `STO-7` says “A later refusal keeps the committed charge even when its
originating check is ineligible for replay.” The Escape
uses `SPN-27`'s “the same three steps on the Escape with every refusal's check
prefixed `escape:`” for validation, with the charge already committed at the principal check.

**SPN-27** Verifying the Escape MUST run the same three steps on the Escape with every refusal's
check prefixed `escape:`, then require escape-class (`CHN-30`), refusing `escape:transaction_class`.
Gate 25 MUST also check the Escape's shape: `SPN-26`'s shape rules, with `CHN-14`'s `nLockTime = 0`,
and `CHN-15`'s "every input's `nSequence` to `0xfffffffd`". Any other shape refuses
`PSBT_INCONSISTENT` / `escape:psbt_consistency`. It MUST then check `CHN-21`'s
"`sweep × 100 ≥ total_in × escape_coverage_pct`", `sweep` being the value paid to the escape
descriptor, and refuse a shortfall `PSBT_INCONSISTENT` / `escape:transaction_class`. This ingress
check reads the request's own inputs only; the fire-time check is `DUR-24`'s. Last, the Escape MUST
spend exactly the outpoints the spend's transaction spends, in any order; any other pair refuses
`PSBT_INCONSISTENT` / `escape:psbt_consistency`. `CHN-23` asks a signer for "a `(hot, escape)` pair
over the same non-empty coin set", and a signer sees only what it signs: whoever holds two signed pairs
can send the Hot of one with the Escape of the other, and only a node sees that. An Escape whose
evaluation refuses stages nothing. Diagnostics follow `API-25`: "No later check or other transaction
may contribute", with `tx = escape`.

**SPN-28** Classification MUST be recorded with the candidate: the class decides the fire time
(`SPN-30`), the freeze (`DUR-11`), and whether the pending log records it.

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
Hold timer, what refresh subordination reads, and what `/pending` projects. Refreshes are
never pending. A hot spend accepted after the wall clock ran ahead across a holder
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
refresh subordination consults alongside the pending log (`SPN-45`), released exactly once on every
exit including a panic unwind. The marker is held per ingress surface, admission permit and permit
generation, so a spend relayed over `/channel` (`NCH-19`) claims one as a spend on `/sign`
(`API-4`) does. A client timeout or disconnect MUST NOT release it while the evaluation it belongs
to still runs. Without it a refresh could register during the preflight window and
consume an input the mandatory Escape needs.

## Signing and registration

**SPN-32** After reserving the applicable retained history, the node MUST sign the spend and the
Escape at ingress, pin-independently,
with `SIGHASH_ALL` (`CHN-11`), discarding any federation signature the request carries, and MUST
transmit none of those partials in the response or to any peer at this point. It then stages the
Carrier — pushes the request to the outbox and counts itself as a holder — and registers the spend
and Escape as one **pair** in the candidate registry atomically: a candidate that cannot be BUILT
from its accepted spec is `PSBT_INCONSISTENT` / `candidate_registration`; a conflicting resident
commitment is `PSBT_INCONSISTENT` / `candidate_identity`; a registry that cannot admit both members
within `max_active_candidates` and `max_candidate_store_bytes` is `CANDIDATE_CAPACITY` /
`candidate_registry_capacity`; an already resident compatible pair is left exactly as is. `SPN-30`
says "Registration MUST re-decide gate 27 on the registry it registers against, in its own atomic
step and before its identity checks, refusing `EXPIRY_TOO_SHORT` / `commitment_expiry` as a
registration refusal". Subject to these checks, registration MUST admit
both distinct ids together when both are absent, or retain both residents when they are
compatible **as this pair**. Each
resident MUST have the requested role (spend or Escape), the request's other id recorded as its
sibling, and the same transaction, input scripts and values, hot classification and expiry. Compare
neither PSBT bytes, user signatures nor held partials: valid changed PSBT bytes
preserving the transactions remain compatible after fresh evaluation, and the residents keep the
user signatures they were registered with.

Equal member ids, exactly one resident id, crossed members of different pairs, swapped roles,
an unpaired resident under either id, or any immutable mismatch MUST refuse the whole
registration as `PSBT_INCONSISTENT` / `candidate_identity`, leaving every resident untouched.
So MUST a spend commitment this process has already accepted and whose pair is no longer resident:
a removed Hold is never revived, and the owner composes a new spend with a new expiry. A
retained-key hit (`SPN-23`) still returns that commitment's first `Accepted`.
Registration MUST NOT reset terminality, release state, held partials, quorum or any other resident
lifecycle state. This preservation applies to registration itself. An accepted replay follows
`SPN-23`: "re-applies its schedule, records its own intent (`DUR-4`), and re-stages". The schedule
path remains: `DUR-14` says "On every hot spend accepted while armed, `T ← max(min(T, its fire_at −
epsilon_secs), now)` when the candidate the acceptance leaves registered is in `DUR-13`'s hot
domain", and on a repeat that candidate is the resident this clause leaves exactly as is, with its
own `fire_at`. `DUR-20` says "every hot acceptance and every holder decision MUST visit
every selected entry and write its window … under BOTH PINs and whether or not `T` actually moved".
Staging on registration refusal remains governed by `SPN-5`, row 29 (Staging: "yes").

Successful atomic registration also installs the Escape's checked material record with its
accounting input references under the reserved history. The spend's
authority rows bind to the spend commitment and the Escape's rows to the Escape commitment.
Previously retained records, aliases and retirement masks MUST survive a compatible
repeat or a fresh resident birth. A failed registration supplies no new checked material. No
live candidate is ever evicted for capacity:
the whole reservation — current bytes plus the maximum partial-signature growth over every
input and member — is charged at registration.

**SPN-33** On acceptance the node MUST add the spend's and the Escape's txid to its
**vault-authorized set**, which the watchtower recognises (`WTC-18`) and which qualifies
unconfirmed parents at fire time (`DUR-22`). Record the exact transactions and the provenance of
the local authorization in the retained lineage at the same step. Authorization-set membership
alone supplies neither ground truth for a claimed value nor a complete ancestor path. When any
transaction settles — seen in the mempool
or confirmed, including a confirmed armed Escape — the node MUST remove from the pending log the
settled id, its paired sibling, and every other hot candidate that shares an input with it,
whether or not the registry still holds it, and mark the resident input-conflicting candidates
**terminal**, the settled transaction's own included, except an Escape, which `DUR-31`
re-classifies on each pass: removal from the pending log is not
removal from the registry, and a terminal candidate stays resident until `SPN-41`'s pruning
collects it or `NCH-24`'s lookup evicts it, as either would any other candidate, and is never due
(`SPN-38`), so a hot spend that a settled transaction has defeated is not finalized once its Hold
has matured, even if that transaction is later evicted. That pruning includes `SPN-41`'s armed
removal "on the first prune pass at effective time strictly past `T + combine_slack_secs`, even with
the Lockdown latch clear". The pending-log removal reads the entry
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
removal alone MUST NOT refund this charge. There is no cancel message for a pending spend, and there
MUST NOT be one (`DUR-16`); the Operator stops an unauthorized one by the second-PIN freeze
(`OPS-74`).

**SPN-34** The response to an accepted spend is `Accepted { commitment_id, first_seen,
remaining_secs }` with `first_seen` the ingress time and `remaining_secs = fire_at − first_seen`
— zero for a refresh. A retained acceptance
key returns the commitment's first `Accepted` verbatim until commitment expiry (`SPN-23`,
`SPN-24`). For a hot spend it is a lower bound on the time until the spend can fire, not that
time: the spend waits for `fire_at` on effective time
and for its age on the HotClock, since `SPN-38` says "A hot candidate is due only when, also, its
Hold has matured on the HotClock". It carries no signature and no PSBT (`API-12`).

The elapsed-time lower bound is measured on the HotClock from the acceptance whose `first_seen`
the response reports, which is the acceptance that placed the reservation charged to the spend.
Returning an answer does not restart the Hold (`POL-18`: "a retry keeps the original reservation
time"; `SPN-38`). No theorem carries this response-bound claim.

While the pair registered by the commitment's first acceptance on this node is still resident,
an accepted request for that commitment MUST return that first acceptance's `first_seen` and
`remaining_secs`, whether the request matched the replay log or its changed PSBT bytes were
evaluated afresh. After that pair has left, a retained-key hit still returns the first `Accepted`,
and a request that undergoes fresh evaluation is refused under `SPN-32`'s rule for an accepted
commitment whose pair has left. This includes the case in which gate 27 read a compatible pair and
both members left before registration (`SPN-30`, `SPN-32`).

**SPN-35** After the handler returns, the node MUST drain its outbox from the space gate 9
reserved (`STO-16`): one relay of the verbatim
request to every peer, with deadline = the request's `expiry` (`NCH-31`). The relay is
loop-free by construction: the nonce was consumed on first processing, so a copy that comes
back is `NONCE_REPLAYED` and is not relayed again; a fan-out ends after one round at
`n × (n − 1)` messages.

## Candidates

**SPN-36** A **candidate** is one exact commitment, born fully signed and fully withheld, with:
its role (spend or escape), whether it is hot, its paired sibling's id, whether its holder quorum
has been reached, the registration generation `DUR-29` binds, the canonical PSBT, the recomputed
sighashes, the user-signature hash, the partials received per `(input, signer)`, its expiry, its
fire window if any, its terminal mark (`SPN-33`), and the `released` and `broadcast` flags. Every
partial that is not the user's or this node's is stripped from the PSBT before it is stored.

**SPN-37** A SpendRequest's pair is registered **closed**: `holder_quorum_reached = false`,
opened only by the holder decision of a Carrier naming it, with `DUR-5`'s local acceptance authority
("only for a Carrier this node accepted, or replayed as accepted"). A refresh is born open. The Escape
member of a pair is registered with **no** fire window; its window `[T, T + combine_slack_secs]`
is installed by the arm commit and is deliberately not capped by the commitment expiry.

`S25.law3` carries what a closed pair guarantees. Take any run and any transaction with a
destination that is neither the vault nor the escape wallet. If no Normal opening at an honest node
covers one of its input signing messages, then no set of `t` distinct signers is counted for it on
any input, and no node hands it off with its exact input facts. A step that leaves the node armed is
no Normal opening. Its premises are a positive threshold, at least one input with one fact for each,
every node using the same signing-message function, and no other transaction having one of its
signing messages at the same input. A counted signer is a compromised node's key or a signature an
honest node exposed; signature unforgeability is an assumption, not a theorem.

**SPN-38** A candidate is **due** iff it is not broadcast, is not terminal (`SPN-33`), is not
a frozen hot candidate (`DUR-11`), its slot is active — its quorum is reached and, for an Escape,
`sweep_active` holds AND the entry's own duress bit is set (`DUR-10`) — and its fire window is open
now. A hot candidate or a refresh is due only while the node is not locked down, and a refresh only
while `SPN-45` does not subordinate it; an Escape stays due under Lockdown (`DUR-7`). For a hot
candidate, its fire window's opening, `fire_at ≤ now`, is read at effective time and its close at
`max(ratchet, effective)`, the time ratchet of `DUR-7`; every other candidate's fire window,
opening and close, is read at effective time. A hot candidate is due only when, also, its Hold has
matured on the HotClock (`POL-22`): `now_mono − reserved_at ≥ hold_secs`, equality passing, with
`reserved_at` the reservation time `POL-18` places at acceptance, of which it says "a retry keeps
the original reservation time". This HotClock check is a conjunct of the due test beside the fire
window and does not move the window's opening; an Escape and a refresh are not gated
by it, and it reads only the hot bit and HotClock samples, so it is read alike under both PINs.
Its cost is stated at `NCH-41`. `S25.hotEffectsMature` proves that every step that authorizes a
partial of a Hot transaction, or hands one off, does so for a candidate whose Hold has matured on
that step's HotClock sample; `S25.eligibleHotMature` is the same for the due test itself. The two
Escape conjuncts MUST be read unconditionally and combined in constant time, never as an early
return: before `T` the window conjunct is false on every node, so the bits decide nothing, and a
branch on them would be work a normal-PIN node does not do.

The release gate (`DUR-8`) is the sole egress for a partial. On a pass that finds a candidate due,
the node releases its own partial on every input, given the evidence that candidate's role requires:
`DUR-29`'s for every role, and for an Escape also `DUR-21`'s and `DUR-37`'s. The release time MUST
be sampled after the guard is acquired. The node MUST reserve and mark every partial through
`DUR-29` before queuing it, and using its own withheld partial for its own finalization is the same
authorization. A pass that is refused authorization queues nothing, and a later pass tries again. A
partial already queued keeps its own retry schedule (`NCH-8`) and MUST NOT be re-queued, since
`NCH-15` charges a duplicate envelope even though `NCH-25` makes a duplicate partial an idempotent
`ACCEPTED`. Dispatch of that queue entry follows `DUR-29`'s exact recorded-row and queue binding.
After actual candidate removal and any fresh registration `SPN-32` allows, the new candidate's own release state
and window govern its first queue. It still needs the applicable current permit and exact
reserved row. The earlier journal authority stays recorded. Any earlier queue entry keeps
its original binding and schedule.
Partial exchange also requires compatible user-signature hashes: `NCH-24` requires that "the
user-signature hash matches".

**SPN-39** On every fire pass, for each due candidate, the node MUST: settle it if the network
already shows it (in mempool or confirmed) rather than re-sending; otherwise finalize on a clone,
which requires `t` distinct valid partials on every input, placed in descriptor order.
Assemble the package (`WTC-24`) and test it for mempool acceptance. Re-check the slot, the freeze
and the window under the store lock as the linearization point between arming and sending; then
broadcast. The window re-checked there is the one `SPN-38` defines. With it the send re-checks a hot
candidate's HotClock check, which `SPN-38` states as "`now_mono − reserved_at ≥ hold_secs`", so the
fire pass, the package test and the send read one due test. Redundant broadcast of identical bytes
is the designed steady state; a duplicate-rejection whose transaction is now visible is treated as
settled.

For an Escape, apply the finalization and fresh handoff checks under `DUR-29` and `DUR-37`. A
parent that the mempool test accepts is then broadcast. One with `DUR-37`'s below-floor result MUST
NOT be submitted: it leaves only under `DUR-38`. A hot candidate or a refresh is marked
broadcast only when the backend accepted that exact transaction. A refused or unknown answer leaves
it retryable while it is still due. The send itself makes a hot candidate's charge exposed, whatever
the backend answers (`POL-18`).
The first step, settling rather than re-sending, is read from what the network shows at that pass.
The terminal mark refuses every candidate but a selected Escape, which `DUR-31` re-classifies at
each attempt, so its re-send after a reorganization is admitted.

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
fresh evaluation (`SPN-23`) if Lockdown has not yet landed, and is refused
`PSBT_INCONSISTENT` / `candidate_identity` at registration at the latest (`SPN-32`). That response can differ between a normal-PIN and a
duress-PIN run. The removal runs only past `T + combine_slack_secs`, so the difference falls outside
the sticky concealment horizon (`CONTEXT.md`, *Concealment horizon*), beyond which the
set claims nothing:
`DUR-1` says "if a pre-`T` duress carrier can change a value, the value does not belong there".
The close is read at effective time and never at the time ratchet (`DUR-7`: "No other comparison
reads the ratchet"), so after a backward wall step the removal leaves a selected pair whose window is
still open on effective time, the ratchet past its close. The removal MUST be a constant-time
conjunct of each candidate's keep test on the pass, never a branch on `active` around it: a branch
would make the pass visit candidates on one run only before `T`, against `DUR-1`'s "lock counts,
allocation counts, candidate visits and store-lock hold time", while the conjunct is false on every
node until the close, which is at or after `T`. The removal is the registry's alone, and
the pending log keeps the spend's entry: `SPN-42` says "The pending log MUST retain an unsettled
entry while `expiry ≥ now`" and "Before expiry, an id is removed only on a public network
settlement event", and `SPN-33` says a settlement's removal reaches every hot candidate sharing an
input with it "whether or not the registry still holds it". A node that is not armed keeps the
pair: removing it there would kill an ordinary spend whose Hold outlasts its pair's window, which
happens whenever the spend's own holder decision starts at the seed before `fire_at −
duress_delay_secs − combine_slack_secs` and no later holder decision raises `T` (`ADR-0027`):
`DUR-13` says "A decision with no duress-bit record starts at the seed", "the seed `max(ratchet,
now)`, read at `DUR-7`'s time ratchet".
When the pass collects a candidate, `POL-21` requires that "a candidate's terminal removal and
the refund it makes due are one atomic step". If an armed pair leaves while its signed expiry
is still live on the raw wall sample, the charge stands pending refund under `POL-18`, which
requires that it be "unexposed, its signed expiry has strictly passed on the wall sample
`POL-19`'s expiry disjunct reads, and its candidate is no longer resident". The pending entry
follows its own expiry.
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
gate 9's envelope and outbox checks; then, outside the lock, one batched prevout fetch and — for
EVERY input,
looked up by the txid of its creating transaction and never by the prevout read's confirmed
flag — the confirming block of that transaction and its median-time-past, and the tip's
(`WTC-2`'s two mempool-independent rows), because `SPN-46` compares those and `SPN-20` forbids
chain I/O under the lock. The prevout read includes the mempool, so an outpoint a resident
replacement candidate already spends reads ABSENT there while its creating transaction is
confirmed; that is the replacement case, and the node MUST apply `WTC-25`'s test at ingress —
the resident, the transaction in this node's mempool that spends these inputs, is a vault-authorized
refresh over exactly these ordered outpoints, whether or not the registry still holds its
candidate — or refuse
`UNKNOWN_INPUT` / `replacement_inputs` (`API-14`). The list is owned by `API-25`'s
"Inputs failing the replacement test" row, with `tx = refresh`. Then,
under the lock again, Lockdown, the two expiry predicates, decode, subordination (`SPN-45`),
idempotent replay, reservation of retained history on a miss, pruning,
verification, class, interval (a comparison of the values already fetched),
feerate, signing, registration, and the response. `SPN-8` owns the refresh PSBT's decode checks.

A fresh evaluation MUST provisionally reserve its applicable history before computing a fresh
commitment or signing. The refresh is the principal under `STO-7`'s “exclusive provisional
reservation until valid user signatures have been verified on every input of the principal
transaction, which MUST have at least one input”. Use the `SPN-26` order beginning with “the
user signature on every input” and commit at that boundary. The exact replay index in `SPN-23` uses
the refresh role and its singleton bytes here: the acceptance key is the role, the commitment id and
the exact base64-decoded PSBT bytes, never the coordinator nonce or signature, and a SpendRequest's
acceptance MUST NOT match it. A hit returns the commitment's first `Accepted` verbatim and re-relays
the request, without signing or registering again and without changing any resident's lifecycle
state. `HISTORY_CAPACITY` consumes the admitted nonce, propagates without staging and is never
cached.

On a fresh miss, run the `SPN-41` prune before verification. It says "Apply the same test to
frozen and ordinary Hot candidates". The cleanup persists if verification or registration
refuses. `POL-21` requires that "a candidate's terminal removal and the refund it makes due are
one atomic step".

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
`nSequence` MUST be `0xfffffffd` (`CHN-18`), refused `PSBT_INCONSISTENT` / `psbt_consistency`
otherwise, so that every refresh signals BIP125 and a later higher-fee refresh of the same coins
can replace it in the mempool — BIP125 is a property the RESIDENT must carry, which is why the
rule is unconditional rather than a rule for replacements only.

**SPN-45** A refresh MUST be refused `REFRESH_SUBORDINATED` / `refresh_subordination` while ANY
spend is pending on this node — the pending log has any live entry, or a spend's in-flight
marker (`SPN-31`) is held. The rule is deliberately **coarse**, not input-overlap: the armed
Escape sweeps most of the vault while the triggering spend touches a subset, so an overlap rule
would let a refresh spend an Escape input and invalidate the sweep. Both halves of the predicate
MUST produce byte-identical refusals. The refusal is retriable and is not recorded. The node MUST
read the predicate when it admits the refresh's nonce and again under the registration hold, either
reading refusing, and once more in `SPN-38`'s due test before the refresh's partial or finalized
transaction leaves. The predicate MUST NOT read the arm, the selected set or any PIN result.
Nothing else subordinates a refresh: a staged refusal does not, nor does a spend that has expired or settled, also
while the duress delay counted from it still runs, and an armed node answers as its ordinary twin (`DUR-11`).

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
is confirmed, which would refuse the replacement path `WTC-25` exists to keep open and would make this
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
resident as a replacement, and `CHN-18`'s `0xfffffffd` lets the mempool accept it. The MTP is chain
state and not one of `DOM-24`'s three node clocks; nodes whose
tips differ by a block differ by minutes on an interval of days. A backend that cannot answer
fails closed (`WTC-1`), the dependency every input's preflight already carries (`SPN-21`).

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
per-node backend estimate diverges between honest nodes by construction, and it cannot be audited
at seal time; `ADR-0012`'s historical instruction does not override this requirement
(`docs/decisions.md`).

**SPN-48** A refresh is registered as ONE candidate — not hot, not duress, born open — with fire
window `[now, min(expiry, now + combine_slack_secs)]`, no Escape, no hot reservation, and a
Carrier identity derived from its coordinator request digest without the memory-hard step
(`NCH-31`). Its txid enters the authorized set and it is relayed to peers like a spend. Its
response is `Accepted` with `remaining_secs = 0`. If any resident candidate already has its
commitment id, registration MUST refuse `PSBT_INCONSISTENT` / `candidate_identity`, discard the
partials it made and leave every resident untouched.

**SPN-49** A refresh MUST NOT touch the PIN attempt budget, MUST NOT record a duress intent, and
MUST NOT change the Armed overlay. There is no duress-versus-normal decision on a refresh, so it
cannot be used as a duress probe. Retained-history reservation and journal work MUST preserve
that boundary (`DUR-29`).
