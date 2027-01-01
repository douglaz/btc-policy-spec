# 11 — State and persistence

What a node holds, where, and what survives what. The short version: nothing survives. Every
mutable state that bears on safety is RAM-only, a reboot leaves a bare machine, and a rebooted
node never rejoins its vault. The two exceptions — a process-generation marker and the Lockdown
latch — live as extended attributes on a tmpfs inode and have exactly the RAM disk's
durability. This is the model this set specifies; `OPS-62` is the procedure by which the
alternative could replace it, and `F8` the open question.

## Reboot-death

**STO-1** The ENTIRE node deployment MUST run from volatile storage — the operating system as
provisioned, the binary, the configuration and all runtime state — so that a reboot leaves a
bare machine with no key, no configuration, no attempt budget, no Lockdown latch, no schedule,
and no PIN digest. `MAN-15` says the guardian's keys and PIN digests “exist only in the
guardian's memory”. `MAN-36` owns the start procedure.
A dead node never rejoins: reprovisioning with the same key and manifest is the resurrection
`ADR-0007` rejects, and a new key is not in the immutable manifest. Restoring capacity means
rotating to a successor vault.

**STO-2** Reboot-death is load-bearing for five separate security states, each of which would
otherwise need to be durable, monotonic and rollback-resistant before a restart could be
supported: the Lockdown latch; the duress arm state and its `T`; the PIN attempt budget; the
Hot-budget velocity window; and the process-generation and channel-replay state. A design that
persists any one of them without the others reopens a theft or brute-force path (`F9`).
The dead-node rule also enforces `STO-7`'s “There is no same-wallet history reset.”

**STO-3** At startup a node MUST verify that the filesystem holding its configuration inode is
tmpfs or ramfs, as its guardian verified the ceremony folder's (`MAN-43`), and MUST refuse to start otherwise unless an explicit
allow-durable-storage override is set, in which case it MUST print one warning; a failure to
read the filesystem type is treated as non-volatile. The check reads the filesystem of the
already-open configuration descriptor, which is held for the process lifetime so that symlinks
and hardlinks resolve to one inode. *(This is an assumption enforced by a warning, not by the
platform — `SEC-44`.)*

## The two extended attributes

**STO-4** A node MUST record two lifecycle markers as user extended attributes on the
configuration inode, with names in the `btc-policy` namespace and version-suffixed:

- the **process-generation marker**, written with create-only semantics at the serving
  boundary — after the listener is bound, before the first connection is accepted — so that a
  transient bind failure cannot permanently brick the key while no request can arm the node
  before the marker exists. A second process on the same inode fails the create and MUST refuse
  to start: a signing key whose RAM-only armed and candidate state may have died MUST NOT be
  reloaded. The marker records only "this key generation has run", never whether duress
  occurred;
- the **Lockdown latch**, created EMPTY with create-only semantics at load — proving the
  filesystem can take the later write, with a concurrent first start re-reading the winner's
  value — and written non-empty, then synced, by the Lockdown transition AFTER it has set the
  in-RAM latch. The write never delays that latch, and a failed write or sync neither clears it
  nor reopens serving. A crash between the two leaves the attribute empty, and the
  process-generation marker still refuses a second start. Absent means fresh; present-and-empty
  means writable and not locked; present-and-non-empty means locked, and is adopted at load. A
  persistence failure never prevents the in-RAM latch.

The filesystem MUST support user extended attributes; on Linux that is tmpfs from kernel 6.6,
and a node MUST refuse to start on one that does not, rather than run unable to lock down.

**STO-5** Both attributes have the config inode's durability and vanish with it on
reboot-death, which is strictly stronger than any persisted lockdown. There is no durable
lockdown flag on disk, no `/unseal`, and no reset.

## What each store holds

**STO-6** Under the **sign lock** (`DOM-20`): the replay log with matching keys owned by `SPN-23`, pruned at
commitment expiry; the coordinator nonce log with its high-water, Carrier deadlines and
the fixed pair-id allowance
(`SPN-11`); the pending log of hot-class Holds (`SPN-30`); the PIN attempt budget (`MAN-23`);
the in-flight spend marker (`SPN-31`). There is no refresh-age log: a coin's refresh age is read from
the chain (`SPN-46`, `ADR-0019`). The lock is a plain mutex with no fairness; `SPN-20` and
`DUR-15` state what that costs.

**STO-7** Under the **channel store lock** (`DOM-21`): the candidate registry (`SPN-36`), bounded by
`max_active_candidates` and `max_candidate_store_bytes` with the whole growth reserved at
registration; the Armed overlay (`DUR-10`); the arm intents and Carrier memos (`NCH-32`); the
Hot-budget ledger (`POL-16`); and the ingress guards — the freshness high-water, the seen envelope
nonces keyed `(sender, nonce)` and retained by their own timestamps for 300 seconds, and the
per-peer quota deques (`NCH-13`).

These bounds are independent of one another and of the history ceilings below, whichever lock or
queue holds the state:

| state | bound |
|---|---|
| candidate registry | 1,024 candidates and 64 MiB, the defaults of `MAN-8` |
| coordinator nonces, with their intents and tombstones | 4,096 (`SPN-11`) |
| Hot reservations | 4,096 (`POL-16`) |
| pending entries | 4,096 (`SPN-30`) |
| alerts | 1,024 (`WTC-20`) |

A pending entry MUST be reserved before acceptance and is released only on settlement or expiry
(`SPN-42`). When none is free the Spend is refused `HISTORY_CAPACITY` / `retained_history_capacity`,
with its pair bound to the admitted nonce.

Keep the retained Escape accounting records, selected ids, exact transactions, lineage, local
authority journal, retirement masks, pending certificate reservations and their generation state
under the channel store lock. The independent per-node history ceilings are 4,096 accounting
records, 262,144 accounting input references, 65,536 retained transaction and lineage entries
combined, 262,144 lineage edges, and 128 MiB combined for this history, including its bytes,
indexes, selected ids, reserved exposure slots, permanent masks, pinned evidence and pending
certificates. These are fixed ceilings separate from candidate registry capacity, Hot-budget
reservations and `WTC-24`'s unconfirmed package bound. The live intent and tombstone pair ids use
the nonce slot's fixed space under `SPN-11`. That space is outside these history ceilings. For
refusals at gates 13, 14, 16, 20a and 21, `DUR-10` allows selection “only when its Escape entry
already exists or has a separately reserved selection slot”.

A fresh Spend or Refresh MUST hold its applicable history footprint under an exclusive provisional
reservation until valid user signatures have been verified on every input of the principal
transaction, which MUST have at least one input. This includes the Spend's selected-id slot. The
reservation counts against the ceilings and cannot back another operation while held. Commit the
charge as soon as that verification succeeds. An empty principal reaches the existing `POL-7` check
for “a transaction with no inputs” with the reservation still provisional. A later refusal keeps the
committed charge even when its originating check is ineligible for replay. Return all provisional
capacity on every earlier refusal and discard its provisional history material. Preserve earlier
reservations and authority, required pruning, the admitted nonce and tombstone space, and any intent
staged by the applicable ingress gate. Apply `SPN-24`'s “In fresh evaluation, no earlier refusal MAY
create a replay entry or retain a digest or decoded bytes in history.” Exact replay reuses its
earlier charge. The matched Spend refusal with a missing incoming Escape binding uses `SPN-23`'s
separate provisional reservation. It must “Release the whole provisional reservation, including its
selection slot” on returning the recorded refusal. Only the admitted nonce space keeps the new pair.
If the reservation fails, the bound staged capacity refusal in `SPN-23` applies.

Reserve every future retained-history journal and tombstone slot, including maximum transaction
bytes, before making the corresponding authority possible. Reserve pending certificate bytes,
durable anchor and proof slots, and the pinned evidence and scan buffers before starting the
applicable proof or pinning any evidence. Charge the same sizes and visit the same slots on both PIN
paths, including for a retirement or exposure mask that will remain clear. Exclusive use of a
reusable buffer cannot be charged to another operation while it supplies pinned evidence. A slot
cannot back two authorizations. `DUR-29` requires recording the "exact commitment, transaction bytes
and non-witness txid, user-signature hash, input, sighash message, signer and signature". The exact
replay index is charged for its key bytes and binding references while a key is live and returns
them when `STO-6` prunes the key. No other pruning, expiry, exposure or retirement may refund
committed history capacity. There is no same-wallet history reset. Missing room refuses the
applicable request or effect before unrecorded authority can leave. Cap each lineage proof attempt
at 256 proper ancestor transactions and 16,384 edges and each sweep attempt at 1,000,000 edge
comparisons. An incomplete proof supplies no exclusion. A pinned proof may be stored as a
self-contained immutable certificate. Losing optional lineage evidence only removes prospective
exclusions. A retirement certificate needs 10 confirmations of the spending transaction, its
confirming block counted as one (`DUR-22`). For every node state, `S25.lineageBounded` keeps each
walk within the ancestor limit and each complete walk within the edge limit, and
`S25.countableIncomplete` and `S25.consumedIncomplete` give an incomplete walk no exclusion. By
definition, the fire-time check uses these limits (`S25.protectedValueNormative`).

Under either PIN, before the concealment horizon, a node MUST make the same reservation,
verification outcome, commit or release, reply and storage writes, visiting the same addresses with
the same sizes, order, bounded backend schedule and allocation effects. Exposure and retirement
writes MUST use the same masked write and allocation schedule under each PIN. Equal work here is
Tier 2 of SILENCE (`DUR-1`). No theorem carries this.

**STO-8** Independently of both locks, and never taken by `/healthz`: the alert queue
(`WTC-20`); the vault-authorized txid set (`SPN-33`), with its generation bound to the retained
lineage at authorization and checked by `DUR-29`; the vault-unspent cache and its anchor
(`WTC-5`); the watchtower cursor, owned by its driver task (`WTC-13`); the Lockdown latch, the
deadline heartbeat, the generation flag and the wallet-serving flag as atomics (`API-19`); the cache-sync snapshot
(`API-19`).

**STO-9** Lock order MUST be sign lock, then store lock, wherever both are held; the fire pass's
release loop holds the sign lock across nested store acquisitions and that ordering is
safety-critical (`DUR-9`) and MUST be moved intact, never restructured. The boundary between
the synchronous core and the async shell is two rules, not one: (1) a lock that is not
await-aware MUST NOT be held across an await — in a language whose lock guards are not
sendable across await points the compiler enforces this, except for the runtime's root future;
(2) such a lock MUST NOT be acquired on an async runtime worker at all — no language enforces
this, so every driver pass, the `/events` alert-queue read and the outbox propagation reached
from `/sign` and `/channel` run their lock touches inside dedicated blocking sections. An implementation SHOULD carry a debug-only assertion that
rule (2) holds, via a thread-local marker set by every blocking-pool spawn, because no runtime
API distinguishes a worker from a pool thread. The state locks MUST NOT be replaced with
await-aware locks, which would delete the compile-time tripwire for rule (1), and the chain RPC
stays synchronous. Whether the Lockdown latch's extended-attribute write on the post-await
poison path counts as a violation is `F47`.

**STO-10** Every lock a critical section holds MUST be poison-aware: a panic inside one poisons it,
the poison is read as a flag without acquiring, and the node then forces the Lockdown latch through
`DUR-9`'s lock-free path and stops its driver passes. That path MUST set the in-RAM poison flag and
the in-RAM latch before it attempts `STO-4`'s write. Both are sticky for the process lifetime, and
nothing the write does can delay or clear them. By definition, a poisoned commit latches Lockdown
(`S25.poisonLocks`). `S25.law2`: for every step from a reachable node state, both stay set and a
poisoned node emits no effect at all. The one deliberate exception is the Carrier retirement that
runs during unwinding (`NCH-40`), which tolerates poison because a double panic would abort the
process and leave the node dead but unlatched.

**STO-16** The **outbound effect queue** MUST be bounded at 64 MiB per node, independent of every
other budget. Each exact payload is charged once at its padded length, without the envelope
(`NCH-43`), plus 128 bytes for each queued recipient row, and a retry reuses its space. A relay is
admitted only if the whole charge, its own included, is at most 56 MiB; the rest is for partials
alone. Otherwise requests that wait for a peer that is down, which need no valid PIN to be relayed
(`SPN-19`), could hold back every partial of an Escape until they expire. The node MUST reserve the
relay's whole fan-out right after `SPN-5` gate 9's size check. No room there consumes the nonce and
refuses `HISTORY_CAPACITY` / `relay_outbox_capacity` under either PIN, staging nothing and changing
no candidate or ledger row. A full queue yields no new authorization. Space is released on terminal
work or deadline expiry, and a failed exit releases what it reserved. A request that is still
being ruled on MAY keep its space past its deadline until its ruling ends. A node that gives the
space back sooner MUST have it again before the ruling registers anything, or refuse as above: a
clock that jumps past the deadline and comes back must cost no accepted request its relay.

## Secrets in memory

**STO-11** The PIN, the coordinator-request preimage that contains it, the PIN digests and
every Argon2 output that produced one, the parent, signing and channel secrets of `MAN-16` and `MAN-17`, the Carrier KDF output and matrix, the padded request payload, and
every request body buffer MUST be zeroized on drop, MUST be redacted from any debug rendering,
and MUST never appear in a log line, trace, metric, crash dump, alert, replay entry or disk
write. Buffers that carry a secret MUST be allocated at their final size before the secret is
copied in, so no reallocation leaves a copy behind. The reference implementation asserts the
no-reallocation property in debug builds.

The same duty covers every transient copy: HTTP receive chunks, envelope fields read before
authentication, relay payloads held in the outbound queue (`STO-16`), the stack buffers of every
operation that handles a PIN or a secret key, and the working memory of every Argon2 evaluation.
Each MUST be wiped when its operation returns and when it unwinds. This wiping is Tier 2 of SILENCE
(`DUR-1`): an engineering duty outside every theorem.

**STO-12** No fast digest, MAC, full signature or retained request body MAY exist that would let
later process-memory capture cheaply test the plaintext PIN (`NCH-31`). The Carrier identity
is memory-hard for that reason.

## Drivers

**STO-13** A node MUST run these background loops, all of which die with the process:

| loop | cadence | reads the backend | resets its ticker from pass completion |
|---|---|---|---|
| Lockdown deadline driver (`DUR-7`) | 1 s, absolute, first tick immediate | never | no — never reset |
| fire pass (`SPN-39`, `DUR-21`) | 1 s | yes | yes |
| watchtower scan (`WTC-17`) | 10 s, first pass immediate, no wait while behind (`WTC-14`) | yes | yes |
| vault-unspent cache refresh (`WTC-6`) | 10 s | yes | yes |

The **Lockdown deadline driver MUST run on a dedicated operating-system thread** that is not
part of the async runtime or its blocking pool, so the deadline tick shares no worker with the
arm-dependent fire pass; a failure to start that thread MUST be fatal before the node serves,
because a node serving with no deadline driver is the worst available silent failure. The move
delivers isolation, not latency: it does not make Lockdown at `T` a bounded-delay claim
(`DUR-15`). The driver publishes the heartbeat BEFORE reading the overlay, returns without
publishing once the node is both locked down and poisoned, and keeps a clock seam so a test
can drive it deterministically and terminate it — an armed node and an idle node MUST publish
the same heartbeat bucket on the same tick (`API-20`). The fire pass stays on the runtime, its
lock touches inside blocking sections. Each backend-reading pass runs on a blocking thread with
a panic net that forces fail-closed Lockdown if a critical lock is poisoned.
The fire pass also performs the bounded retained-history observations on the same schedule
under each PIN. Run the reads before taking the release locks and compare generations at the
existing nested release holdings (`STO-9`, `DUR-29`). Certificate and history faults do not
gate the dedicated Lockdown tick.

**STO-14** Start the cache refresher with an immediate first pass after the startup checks.
Serving MUST NOT wait for a full scan or for the descriptor wallet to load or build. A cache
without a confirmed inventory at the current tip cannot supply Automatic Escape's denominator.
`WTC-5` says it "MUST refuse if the cache's anchor is not the current tip". The availability
report is in `API-19`.

## What is deliberately not persisted

**STO-15** Not persisted, and MUST NOT be: the replay log (idempotency and audit for the process
lifetime only; a restarted node forgets in-flight commitments, which is acceptable because the log
provides idempotency and not signature security); partial signatures; the escape transaction bytes;
the Armed overlay; the watchtower cursor; the attempt budget; the Hot-budget ledger; the channel
nonce cache; the outbound effect queue; the retained accounting history, lineage, journal,
certificate evidence, masks and faults. A restart resets the Hold on any pending spend to "never
seen", which is the failing-safe direction; it also loses this node's holder receipts and its vote
in any pending arm, which is why a rebooted node is counted dead and not degraded.
