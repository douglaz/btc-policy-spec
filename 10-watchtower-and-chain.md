# 10 — Watchtower and chain backend

What a node requires of its Bitcoin backend, how it keeps its view of the vault's coins, how it
detects reorgs, how it reads the one fee signal the sweep uses, and the watchtower every node
runs against its own chain. Every requirement here is per node: nodes share no chain oracle, and
that independence is part of the security claim.

## The backend contract

**WTC-1** Each node MUST run against its OWN chain backend and MUST fail closed when it cannot read
the chain. Use confirmed-chain data for consensus quantities such as a coin's age (`SPN-46`). For an
Escape use the node's checked view and applicable local facts. `OVR-9` says “A common tip alone does
not promise agreement between nodes on admissibility or release.” The coherent view of `WTC-10`
belongs to one backend.

**WTC-2** The backend MUST provide these operations, each with the stated contract. The
reference backend is Bitcoin Core over JSON-RPC and the table names the calls it uses; another
backend interoperates if it provides the same contract.

| operation | contract | reference RPC |
|---|---|---|
| broadcast | push a fully signed transaction; malformed input is an error, never a panic | `sendrawtransaction` |
| tip | the active chain's height and hash from one reading | `getblockchaininfo` |
| tip height | the active chain's height | `getblockcount` |
| block hash at height | the ACTIVE chain's hash, or none if no block occupies it (Core error −8 ⇒ none) | `getblockhash` |
| standalone relay requirement | the lowest feerate at which this node's mempool currently accepts a transaction on its own, in sat/kvB: the larger of its mempool minimum and its relay minimum; what `WTC-15` reads | `getmempoolinfo` `mempoolminfee` |
| spends of scripts in a height range | every spend of the watched scripts, with witness and prevout, plus the proven `(height, hash)` chain (`WTC-12`) | `getblockhash` + `getblock` verbosity 3 |
| block by hash with prevouts | the named block and its parent, transactions and input prevouts, including on a disconnected branch where data and undo are available. Missing evidence is an error | `getblock` verbosity 3 |
| prevout | an unspent output INCLUDING this node's mempool, with a confirmed flag; batched | `gettxout` with `include_mempool = true` |
| confirmed-only prevout | an unspent output at the active tip, ignoring the mempool, with a confirmed flag; batched | `gettxout` with `include_mempool = false` |
| vault unspent | confirmed vault outputs plus unconfirmed outputs whose parent is vault-authorized (`WTC-10`) | cache + batched `gettxout` |
| mempool membership | residency of each named txid; batched; Core error −5 from this call means absent | `getmempoolentry` |
| mempool transaction | raw bytes for a named txid whose residency is established in the applicable read; a byte lookup alone proves no residency | `getmempoolentry` + `getrawtransaction` |
| mempool spender | for each outpoint, the txid of the transaction in this node's mempool that spends it, or none; batched; names the resident that `WTC-25` tests | `gettxspendingprevout` |
| transaction confirmed | in the active chain (Core −5 ⇒ false) | `getrawtransaction` verbose |
| package acceptance | mempool-acceptance test of a package | `testmempoolaccept` |
| confirming block of a transaction | the ACTIVE chain's `(height, hash)` in which the transaction confirmed, or none if unconfirmed or not on the active chain | `getrawtransaction` verbose (`blockhash`) + `getblockheader` (active check) |
| block median-time-past | the BIP113 median-time-past of the active block at a hash, or none if not active; what `SPN-46` reads for both the tip and a coin's confirming block | `getblockheader` `mediantime` |

**WTC-3** At each preparation (`MAN-36`), before it answers that it is ready, a node MUST verify in this order:
the sealed network is supported; the backend's reported chain equals the sealed `network`, and on signet its
`signet_challenge` equals the default public signet's (case-insensitively; a custom signet, a missing challenge,
or a challenge on a non-signet chain is refused); the backend is not in initial block download; the transaction
index is present and synced; and the backend's incremental relay fee is at most 1 000 sat/kvB. Before it shows
its pairing code it makes the checks that need no sealed network (`MAN-25`). Chain identity comes FIRST because
a backend caught up on the wrong chain answers every later query completely and wrongly. Known residuals: two
regtest instances are indistinguishable, a fork truthfully reporting `main` passes, and no check runs again
after the start. With the other backend checks a node MUST probe whether the backend has a usable wallet RPC —
wallet support compiled in, not `-disablewallet`, a writable wallet directory — and print one loud warning at
boot when it does not. The cold-scan fallback is in `WTC-6`; the wallet-serving and cache-sync reports are in
`API-19`. This probe warns and does not refuse.

**WTC-4** The closed set of long backend operations is full UTXO-set scan, wallet load, descriptor
import (completion marker included), and wallet history rescan. Their Core RPCs are
`scantxoutset start`, `loadwallet`, `importdescriptors` and `rescanblockchain`. Every other call
is quick, including wallet creation, block reads, progress and cancellation. A quick call MUST
have one 60-second deadline from before connect through the complete reply. Failure supplies no
evidence for that call and MUST NOT permanently disable subsequent attempts. All backend calls
MUST run outside every node lock. `SPN-20` says "no chain I/O may run under the lock".

Run a long operation in its own background job, with no total deadline, retaining the original
connection until the complete reply or a transport failure. A caller MUST be told promptly that
work is pending, with the progress last observed when available. A caller's departure MUST NOT
cancel the job. Use separate quick progress calls, one outstanding per job, at most once every
10 seconds. Core reports scan progress through `scantxoutset status` and loaded wallet rescan
progress through `getwalletinfo.scanning`. Wallet load need not expose progress while the wallet
is opening. Report unavailable progress as unknown. Idle, elapsed duration, and repeated
percentages are not evidence of advance.

Progress is a higher backend-reported percentage or work position in the same operation, or a
completed, validated stage. Start measuring a stall from the first successful sample for that
operation and reset on advance. A stall requires successful samples of the active operation with no
advance for 10 monotonic minutes. A failed or unanswered progress read breaks that interval and MUST
NOT cancel the operation. On a stall, warn and keep the connection open: the operation can still
advance, and its valid completion is still accepted. Retry only once it has ended. Double the stall
window after each stall retry of the same work, with no fixed maximum. Reset it when that work
completes or is superseded by different work. On transient failure or cancellation, retry
indefinitely, using delays of 1 second doubled on each consecutive failure up to 60 seconds.

An operation can end while its connection stays open and silent, for example when a network device
has dropped an idle connection. When successful samples show for one whole stall window that the
operation is not running, and no complete reply has come, report it, treat the connection as lost and
retry, counting a stall retry. This infers no result: the fresh start supplies it, and wallet work is
first reconciled under `WTC-7`.

A busy reply waits for the prior operation to end and retries with the same backoff, without
charging a stall retry. Core's `scantxoutset start` error −8 can mean another scan or a reservation
held briefly by a progress read. Global status carries no owner or recoverable scan result. If the
start connection is lost, wait for the backend to allow a fresh start. A terminal reply or backend
evidence that the prior operation ended is required before retrying an already running operation.
Cancel a stalled operation only when the backend can target the job that this caller started, or
when exclusive admission proves no other job can take its place before cancellation. An open
connection and a status sample do not establish this for Core's unscoped `scantxoutset abort`.
Without that proof, wait for the operation to end by itself. An idle answer, or 100 percent, never
substitutes for its complete result.

## The vault's coins

**WTC-5** A node MUST maintain a **vault-unspent cache** of the confirmed outputs paying the vault
script, anchored to the `(height, hash)` it was computed at, and MUST serve every fire-time read
from that cache: the coverage denominator (`DUR-22`) MUST refuse rather than scan the UTXO set
on the combine path, and MUST refuse if the cache's anchor is not the current tip.

**WTC-6** The cache MUST be served, in order of preference, by: a node-owned **watch-only descriptor
wallet** read with one unspent listing and a since-block reconciliation, discarded unless the tip
captured before the listing is still the tip when the reconciliation ends, and re-proving after the
read that a completion marker's anchor is still active (`WTC-8`); a bounded delta walk of at most 32
blocks from the cached anchor, with a bounded disconnect when the anchor is inactive; or a cold
**full UTXO-set scan** for the vault script. While the repair latch is set or a build or repair attempt is in progress, `WTC-9`
restricts this order.

Supervise one cold scan at a time under `WTC-4`. Before using a complete scan, check that its block
is active at its height. A check that gets no answer proves nothing. Keep the scan and repeat the
check. A proved inactive scan anchor, including one above the active tip, may seed only the
disconnect and delta path below. The result cannot seed wallet work or satisfy a latch that still
requires a cold publication under `WTC-9`. If neither use is available or the disconnect or delta
is proved impossible, discard the scan and fall back to a new cold scan. New blocks above an active scan anchor
never discard it. A scan whose own anchor is active MUST be
published at the scan's own `(height, hash)` before its wallet build starts, with one exception. If
another source of this order has meanwhile advanced the cache to a later block of the same active
chain, keep that cache for serving and use the scan only as the seed for wallet work. The exception
does not apply while `WTC-9` requires the scan to replace the cache.

For an inactive anchor, take a private copy of the inventory and follow the anchor block's
own parent links, starting with the block at the anchor. Find the first block on that path
proved active at its height, undoing at most 100 blocks. Prove each read by `WTC-12` and
check activity by hash at height, treating a proved shorter chain as absence at that
height. To undo a block, visit its transactions in reverse order. Remove each vault output
it created and restore each vault coin it spent from the input's exact prevout, whether or
not the restored coinbase is mature. Coinbase inputs restore nothing. A coin created and
spent in one block is first restored and then removed. Never publish the private copy on
the disconnected branch.

After the disconnect, walk forward from the proved active ancestor. A block or prevout the
backend reports it does not have, an unproved block or parent, lack of an active ancestor within the
limit, or failure of the forward proof discards the entire repair for the cold scan. A read that gets
no answer, or any other error, discards only that attempt. That refresh still falls through to the
cold scan. Keep the cache or the finished scan the repair started from and repeat the repair on each
later refresh until a newer cache is published. For a zero-block forward walk,
re-prove the resulting anchor active after undo. If there is a forward walk, its first
parent and final active hash checks also prove the common ancestor. Publish the complete
result at its proved active anchor only if no newer cache publication superseded its base.
Any intermediate cache below the tip remains subject to `WTC-5`. Prefer an existing
usable cache over a disconnected scan if that cache is already at or beyond the recovered
result on the active chain.

The delta walk covers every height above its active starting anchor through the lesser of the tip captured
when the walk starts and 32 blocks above that anchor. A walk that covers less is discarded whole, as
is one that fails any proof (`WTC-12`), and the refresh falls through to the cold scan. A walk that
completes becomes the cache even where it ends below the tip, and any later delta walk starts from
that cache, for as many walks as the new blocks need. A cache whose anchor is not the current tip is
refused at fire time (`WTC-5`). Unfinished wallet work, a wallet read that has not answered
included, holds up neither the delta walk nor the cold scan, with one exception. When a walk fails
while a usable wallet is still being read for the new tip, the node MAY wait for that read before it
starts the cold scan, for at most one refresh interval from the first walk that failed. A later
failure or a newer tip does not renew that wait: when it ends with no source at the tip, the scan
starts. A running cold scan does not hold up the delta walk: each refresh tries the walk again from
the cached anchor, so one failed block read does not make the cache wait for the whole scan.

Every path MUST serve an immature coinbase output paying the vault script, since `DUR-22` counts it:
the wallet's unspent listing MUST request immature coinbase outputs, which a default listing leaves
out (measured on Bitcoin Core through 100 confirmations, while its cold scan returns them), and the
delta walk takes a coinbase transaction's outputs like any other transaction's.

**WTC-7** The wallet MUST be created with private keys disabled, blank, descriptor-based, not
loaded on startup, named from a hash of the node's identity and the watched script set, and
imported with the same `raw(<script>)` descriptors the cold scan uses. Let the **scan anchor**
A be the block the cold scan read at, and the **settled block** S the block the **settled
depth** — 10 blocks — below it, or genesis when A's height is below the settled depth. The cold
scan and a walk of the blocks above S proven to end at A itself (`WTC-12`) form one result, and
a walk that fails refuses the import. The import's **birthday** is the lowest height among S
and the blocks that created every output the scan found live or the walk found spent, so the
import covers every output a reorg that leaves S active can make live. A repair MUST keep
the earlier of this birthday and the lowest birthday carried by a held completion marker.
If already-proven wallet coverage suffices at that floor, the repair writes only a new marker.

Before registering descriptors, re-prove S active and durably record the wallet identity, watched
descriptors, S and the birthday in storage tied to the backend wallet. Keep this record and the
checkpoints below out of the wallet's descriptors, where `WTC-8` admits "only completion markers
otherwise". In Core a label on the vault script's address can hold them. Registering that script's
descriptor replaces the label, so pass the record as the new label. Register a descriptor only if
the wallet lacks it or holds it with too late a birthday, then verify registration from wallet
state. If registration also scans history, an interrupted or unacknowledged registration MUST be
reconciled from wallet state before retry. Descriptor presence proves registration only. Where the
backend takes a time rather than a height for historical coverage, count coverage only from a scan
starting no later than the birthday block.

Scan unproved history from the birthday through a tip captured after registration and after the
wallet starts following connected blocks. Use contiguous inclusive height ranges of at most 144
blocks. Advance the durable checkpoint only after wallet effects are durable and the backend has
proved the entire requested range on the active chain, recording its ending height and hash. A
short, failed, or unacknowledged range advances nothing. Resume the first unproved range after
interruption, including after Bitcoin Core restarts. If a checkpoint's block is no longer active, go
back to the highest checkpoint whose block is, or to the birthday if none is. An inactive S
invalidates the import plan. A valid checkpoint is bound to the same wallet state and descriptor
set. These checkpoints hold backend wallet progress only and confer no signing authority.

The wallet MUST account for blocks from the last proved range through the tip it reports,
including after loading or reorganizing. If the backend's automatic catch-up can skip
blocks because of a descriptor timestamp or a disconnected branch, prove the unaccounted
range by the same bounded procedure before serving the wallet. Core can register with
`timestamp: "now"` and still scans a recent time window. That registration grants no
historical checkpoint.

**WTC-8** A **completion marker** — an inert `raw(OP_RETURN …)` descriptor carrying the owner
hash, the anchor height and hash of the import's settled block, and the import's birthday
(`WTC-7`) — MUST be imported only after the history is proved and both S and the checked
range end are re-proved active. An interrupted marker write MUST be reconciled against wallet
state before repeating it. Count an import complete only after checking the written marker
and its active anchor.
The wallet is usable only with private keys disabled, every required descriptor, only
completion markers otherwise, no unfinished import or repair, and at least one marker whose
anchor is active. An active marker supplies the import's coverage floor. The wallet read MUST also meet
`WTC-7`'s requirement to "account for blocks from the last proved range through the tip it
reports".

Known residual: these conditions do not notice that a transaction was removed from the wallet at the
backend, as Core's `removeprunedfunds` does. The descriptors, the marker and the checkpoints stay
valid and the listing is short. `DUR-22` can then count too small a vault: a missing coin that no
retained record restores is left out of its balance. Whoever can make that call can use the wallet
RPC of the node's own backend, which this design trusts for every other reply. The operator of the
backend MUST NOT edit this wallet. Removing it whole does not by itself correct the cache or start a
cold scan: under `WTC-9` the node can build a new wallet only from an eligible scan result. Delta
walks carry the omission forward until a cold scan or a completed new wallet publishes an inventory
that includes the missing coin.

**WTC-9** If the wallet holds a completion marker and none it holds has an anchor on the active
chain, the node MUST latch a repair. A wallet with no marker does not latch. Re-prove that at least
one marker's anchor is active after every wallet read. While the latch is set no wallet read may
replace the cache. The repair starts with a cold scan, whatever cache the node holds. From the latch
until that scan is published, no other source may advance or replace the cache, and the scan
replaces it whatever its height. A cold scan already running when the latch is set MAY be that scan,
since `WTC-6` checks its block before use. The latch counts from the wallet read that finds the
repair due: a walk published before that read carries its own proof (`WTC-12`) and stands until the
scan replaces it. After publication, the cache follows the delta and fallback paths of `WTC-6` while
wallet work continues. A first build starts no cold scan of its own: once a wallet can be created, it
uses the result of a scan that `WTC-6` runs. If the only scan's anchor was replaced, the node serves
without the wallet until `WTC-6` runs another.

At most one build or repair is in progress. A transient failure leaves any repair latch set, and
MUST resume from the same scan and durable import progress while that evidence is valid. Failure
alone MUST NOT request another cold scan. If the evidence no longer supplies an active import plan,
run a new cold scan under `WTC-6` and retry from its result. This holds once an import plan has been
recorded (`WTC-7`) or the wallet holds a marker. Before that, a first build waits for the next scan
that `WTC-6` runs. Only completion of the latched wallet repair under `WTC-8` clears the latch.

**WTC-10** The sweep's checked view MUST name the active tip `(H, t)` and the cache at that tip.
Pin the applicable local facts under `DUR-29`. Read the tip, collect the relevant observations
twice, then read the tip again. Use batched named reads in both collections. Accept only when
the tips and the complete keyed observations agree, with no required reply missing or failed.
On failure retry the whole view once, then fail closed.

The observations are the mempool-inclusive prevout replies (null, or value, script and
confirmed flag) for every cached coin, vault output of a transaction in the pinned authorized
set, and target input. Include every additional prevout the decision uses, the residency and
active-confirmation facts used for named authorized ancestors and the target's own classification
(`DUR-31`), and any applicable named spender or confirmed-only prevout used in ancestry
validation. Compare the same keys and reply fields in both collections. Discover any additional
keys before the compared collections, and refuse a collection that requires evidence outside
that key set. Keep cached coins only on positive prevout replies confirming the watched
output. Add watched unconfirmed outputs only from pinned authorized transactions and only
on positive unconfirmed prevout replies.
A positive unconfirmed reply establishes both residency of that output's parent and the
output's unspentness. Unconfirmed external deposits supply no watched balance.

Two equal collections show agreement at the sampled reads. The bracket supplies no atomic
mempool snapshot or proof that a fact never changed. A fact that changes and returns between
samples can be missed. The agreed watched balance can lead to a smaller or larger
`D_e` than a balance at an intermediate instant; the reads across keys need not all have
been true at one instant. Coverage is over the agreed observations with `DUR-22`'s retained
accounting, and every target value still needs its own grounding. The fresh checks of
`DUR-29` and the exact handoff checks of `DUR-37` limit the use of that evidence. No theorem
carries point-in-time mempool coherence or a coverage bound against an unsampled balance.

Unrelated mempool arrivals, eviction and residency MUST NOT invalidate a view at any size
or rate. Fire-time reads MUST be keyed by the evidence the decision needs, with no read or
enumeration whose work is proportional to unrelated residents. The work does grow with the cached
coins and with the vault outputs of the pinned authorized set: its compared collections read each
key at most four times, the retry included. The standalone requirement is read separately under `WTC-15`.

For retirement (`DUR-22`), the first look MUST fix an ordered list of at most 256 distinct
candidate txids from the node's pinned authorization history for the entire pass. The retry
MUST recheck only those txids, in that order, with refreshed eligibility. The retry MUST NOT
add a newly authorized txid or enumerate from the new order. Release discarded evidence before
reusing its buffers.
For each eligible txid `X`, use the `WTC-2` confirming-block operation and then the existing
watched-spend scan over the contiguous range `[h, H]`.

Before the first look, reserve scan bytes within the `STO-7` history ceiling and a call
allowance for the whole pass, including its possible retry. Divide the reusable byte reservation
into 256 equal shares, rounded down. Each scanned height takes at least the 32 bytes of its block
hash from its candidate's share. Admit a range only when `h ≤ H` and its full `H − h + 1` heights
fit that share. If a share holds `L` heights, the shared retirement call allowance is
`2 × 256 × (4 + 2L)`. Charge four calls per eligible candidate, covering up to two confirming-block
RPCs and two bounding hash reads, plus one hash read and one block read per admitted height.
A failed reply still charges the fixed allowance and a failed scan charges its admitted heights.
Independently enforce the reservation for actual data and buffers, including retained certificate
bytes. Abandon a scan that cannot fit. At commit recheck eligibility in the original enumeration
and charge the range and its retained bytes to that reservation.
For `h > 0`, obtain the expected parent through the existing block-hash-at-height operation
at `h − 1`. Check the scan by `WTC-12`. The first scanned `(height, hash)` MUST be the returned `(h, b)`
and the last MUST be the named `(H, t)`. Bind the inclusion of `X` to the exact hash `b`.
The `WTC-2` confirming-block reply supplies inclusion in `b`; its local active flag alone
supplies no link to `t`. Use authenticated block data whose hashes bind their parent links.
An end-of-scan check against the then-active hash at `H` cannot replace the comparison to `t`.
Run the calls under `WTC-4` and within the reserved history work and byte budget (`STO-7`).
Leave a record counted if the range cannot be checked within budget or a call supplies no
usable evidence. A partial scan, a missing or inactive reply, mismatched txid or height,
mixed links or timeout MUST supply no retirement. The certificate depends only on the chain and pinned
local authorization facts. Its own named tip is fixed before the scan. An extension above it
allows the scan to finish and the certificate to be used at a later view that re-proves its
tip hash active at that height. Make that proof inside the fresh tip bracket before commit.
If the tips differ, charge the hash read to the second look’s fixed allowance for that candidate, and supply no retirement if that allowance is spent.
Reuse the reserved certificate within the shared allowance. A different active hash at that
height or a proved shorter chain invalidates the certificate. An inconclusive
read supplies no retirement. Unrelated mempool activity cannot discard the certificate.
The commit still requires the current view and local bindings of `DUR-29`.

`S25.NodeState.checkRetirement` takes the chain link and the view stamp of the evidence supplied
at commit as inputs. The stamp denotes its checked applicability to that view. No theorem
carries the scan, the active-prefix recheck, the byte accounting or view coherence.

## Reorgs

**WTC-11** A node MUST detect a reorg at every point where it binds a result to a chain: a
block hash at a height that no longer matches; a header height accepted only if that block is
still active at it; a block whose parent fails the link required by a disconnect or forward walk; a
wallet that holds completion markers none of whose anchors is still active (`WTC-8`).
Retirement binds an exact confirming block through the `WTC-10` linked check. Revalidate
pending proof and permit bindings on view changes. For committed masks, a checked change
of the certificate anchor supplies the retirement-evidence fault in `DUR-22`.

**WTC-12** A scan of a height range MUST prove the chain it scanned with three checks, any
failure discarding the whole result: the first block's `previousblockhash` equals the cursor's
expected parent (closing a fork below the range that rebuilt taller); each later block's
`previousblockhash` equals the previous scanned hash (breaking a mixed-fork straddle); and after
the loop the hash at the last height still equals the last scanned hash (closing a scan that ran
entirely on an abandoned fork, including one that returned to the captured tip). Coinbase inputs
are skipped; every other input MUST carry a prevout, and a missing one is an error, never a
silent negative. At genesis use the chain's genesis block in place of the parent check.
A disconnect under `WTC-6` instead reads by exact hash on the old branch. Require block data
bound to the requested hash and height, with its transactions, parent link and complete
prevouts, and follow that link at the preceding height. Its active-chain proof is made at
the ancestor and after the forward walk as specified in `WTC-6`.

**WTC-13** The watchtower **cursor** MUST hold the `(height, hash)` anchors of the top of its
scanned range, at most 101 contiguous anchors, and its next height, in RAM only. Capture
a tip at guardian startup and fix the **start height** at 144 blocks below it, or genesis
on a shorter chain. The first pass includes the start height. There is no earlier backfill.
A spend confirmed before the start height raises no alert on startup. This coverage
assumes a single RAM-only guardian lifetime and
funding after its ceremony (`ADR-0032`, `MAN-37`).

Before every pass, reconcile the newest anchor by an active hash read. On a mismatch or
proved shorter chain, search newest to oldest for the highest still-active anchor, drop
the later anchors and resume at the next height with a loud message. If none matches,
clear the anchors with a loud message and restart at the lower of the fixed start height
and 144 blocks below the current tip, floored at genesis. Use the same reset after a
panic. If that range starts lower than the startup height, classify its spends too. The replacement blocks of a
reorganization are not read below the restart height. Obtain the active hash at the height before the restart range for its expected
parent unless starting at genesis, and prove the range under `WTC-12`. A failed hash read
cannot establish that an anchor was removed.

**WTC-14** A pass MUST cover at most 144 blocks, from the cursor's next height. A pass that
completes below the tip it captured commits its cursor and alerts like any other, and the next pass
starts at once.
A pass whose tip is below the newest anchor MUST return without advancing; a pass
whose captured tip's hash is no longer the active hash at that height when the scan ends MUST
discard its candidate cursor — a block arriving on top during the scan is not such a change,
and is the next pass's range; a pass that errors keeps the unadvanced cursor so the same range
is retried and no block is skipped; a pass that panics, anywhere in it and the tip comparison
included, resets the cursor under `WTC-13`. The alert queue's dedup makes every redundant re-scan
harmless.

The tip comparison alone does not tie the scanned range to the captured tip: a chain that is
replaced during the scan and then comes back passes it, while the range belongs to the abandoned
fork. When the range reaches the captured tip's height, its last scanned hash MUST therefore equal
the captured tip's hash. When the range ends below that height, the last of the three checks of
`WTC-12` MUST be made after the tip comparison. A pass that fails either discards its candidate
cursor and publishes no alert or settlement from the range.

One limit remains for the shorter range. If the chain switches back to the abandoned fork between
those two reads, both pass. The next reconciliation that finds the fork inactive moves the cursor
back (`WTC-13`), but it withdraws no alert or settlement already published.

## The fee signal

**WTC-15** The only fee reading a node acts on is its own backend's current standalone relay
requirement (`WTC-2`), which it reads for `DUR-37`'s below-floor result, at finalization and at
handoff. The reading is a rate `r` in whole sat/kvB. A transaction of `v` vbytes meets it when its
fee is at least `⌈r × v / 1000⌉` satoshis, which is how Bitcoin Core rounds the fee it asks for. The
node MUST compare in sat/kvB, in arithmetic that cannot overflow, and MUST NOT convert the reading
to sat/vB first: rounded down, it admits a fee the backend refuses, and rounded up, it refuses one
the backend admits. `S25.relayFee` is that fee, and `S25.relayFeeMet` proves that a fee `f` meets it
exactly when `r × v ≤ 1000 × f`. The reading is local evidence: nodes at the same tip can read
different values, and each decides only its own delivery (`OVR-9`). No partial authority depends on
it (`DUR-37`). Each check uses its own current reading, with a fresh one at final handoff. Do not
include the requirement in the equality checks of `WTC-10` or `DUR-29`. A node MUST NOT use a fee
estimator or arrival order for any decision. An error or an absent reading is inconclusive evidence,
which exports nothing (`DUR-37`).

**WTC-16** The coordinator's composer (`CHN-20`) MAY use a fee estimator for the RATE it composes
at, because composition is the coordinator's and the user signs the result; the reference uses the
larger of the backend's conservative six-block estimate and the mempool's minimum and
incremental-relay floors, in sat/vB rounded up. The backend quotes its floors in sat/kvB; the
composer MUST convert each quote to integer sat/vB by rounding up, so that a converted rate is never
below the quote. That rate never enters a node decision.

## Watchtower

**WTC-17** Every node MUST scan its own chain every 10 seconds, first pass immediate, for every
spend of the vault's script in the range assigned by `WTC-13` and `WTC-14`, and classify each
spend with this precedence: a witness whose branch selector is the empty push (`CHN-9`) is a `RECOVERY_PATH_SPEND`, even if the txid is in
the authorized set; otherwise a txid NOT in the node's vault-authorized set is an
`UNRECOGNIZED_SPEND`; otherwise no alert. The recovery exit is never swallowed, because stolen
recovery keys are otherwise silent and that detection is the watchtower's most important job.

**WTC-18** Recognition is by **validation and acceptance**, never by co-signing and never by
evaluation. Only `t` of `n` nodes sign a legitimate spend, so "I did not sign it" false-alarms on `n
− t` honest nodes; and a spend a node REFUSED was evaluated, so "I evaluated it" would let an
attacker fanning a theft to honest nodes suppress its own alert. The authorized set is the txids of
every spend, Escape and refresh this node accepted (`SPN-33`). A legitimate spend is accepted by all
`n` and alerts nowhere; a theft the honest nodes refuse is in nobody's set and alerts at each
guardian that proves the block in its watched range.

**WTC-19** Recovery-branch identification MUST read the witness, not the script: both branches
share one scriptPubKey. A witness with fewer than two elements reads as non-recovery, which is
the safe default because it still alerts as unrecognised when unauthorized.

**WTC-20** The **alert queue** is RAM-only, capped at 1 024 events with the oldest evicted first,
sequence-numbered from 1, and served by `API-17`. Watchtower alerts are deduplicated on
`spend_txid:outpoint`: a re-scan of a retained spend never re-enqueues, and an evicted entry's
key is released so a later scan may re-alert it. Freshness diagnostics are keyed per peer and
coalesced by `NCH-16`. An alert carries `kind`, `spend_txid`, `outpoint` as `txid:vout`, and
`script` as lowercase hex.

**WTC-21** The watchtower MUST snapshot the authorized set and release its lock BEFORE the slow
chain read, so a concurrent ingress is never blocked on chain I/O, and MUST take the alert lock
only after the scan has been proven (`WTC-12`). Retirement can use the same scan proof but
binds its pinned authorization and lineage generations under `DUR-29`.

**WTC-22** Alert delivery is coordinator-pull (`ADR-0002`); nodes never push. The operator
program's consumption of the queue is `OPR-60`. Watchtower duty continues during Lockdown.

## Packages and broadcast

**WTC-23** A package for acceptance testing MUST be the candidate transaction alone: its
unconfirmed ancestors are already in this node's mempool and Bitcoin Core's package policy
rejects a package that re-lists present ancestry, while a singleton acceptance test still
evaluates the candidate against its full in-mempool ancestor set.

**WTC-24** Before assembling, a node MUST validate the candidate's ancestry. Every candidate input
MUST have a live prevout. Unknown or spent is an error, subject to the replacement rule below. Every unconfirmed parent MUST be resident and in the
vault-authorized set. A positive unconfirmed prevout proves residency. In the replacement case
of `WTC-25`, prove the resident is the spender of its exact inputs before treating them as
unspent for the replacement. Ground those inputs with confirmed-only prevouts or with the exact
outputs of proved resident authorized parents. Absence from the mempool alone supplies no
confirmation evidence. Resolve internal edges from the exact inputs and parent outputs of each
proved resident authorized transaction. An internal output already spent by that resident need not read unspent.
Deduplicate diamond ancestry and refuse more than 24 distinct ancestors.

Resolve named observations in batches, using `WTC-10` for the Escape view and the same two
collections and tip bracket over the applicable ancestry observations for ordinary assembly.
Use the whole-view retry and closed failure of `WTC-10`. No assembly reads the full mempool.

**WTC-25** Refresh is the only class that replaces. A replacement — a refresh over a resident
refresh of the same coins — MUST spend exactly the same ordered outpoints as the resident
transaction, and its ancestry MUST be walked over the resident transaction with inputs treated as
spent, because a prevout read including the mempool hides what the resident already spends. The
resident MUST be in this node's vault-authorized set (`WTC-18`); a resident the node never accepted
is not something it replaces. The node asks for a higher absolute fee and no more
(`S25.NodeState.refreshReplacementOk`): whether the increase also pays for its own relay, as Bitcoin
Core's replacement rules ask, is for the backend to say at assembly (`WTC-26`), and a replacement
that this node signs can still be refused there. Without this clause a refresh could never be
fee-bumped: its first attempt, resident, would make its own inputs read as spent on every node.

**WTC-26** The acceptance test MUST be one call with one entry, the candidate (`WTC-23`), and MUST
require that entry allowed. A call that also lists a resident parent can never answer for the
candidate: `testmempoolaccept` stops at the first entry it refuses, the resident one with
`txn-already-in-mempool`, and gives the entries after it no `allowed` key. Residency of a parent is
`WTC-24`'s reading. For the candidate itself that reason says that it is resident already, which
`SPN-39` settles by its own reading. Any rejection is a verdict the sweep treats as inadmissible for
this pass (`DUR-32`), except that a refusal of the exact witnessed Escape for its fee alone is one half
of `DUR-37`'s below-floor result. A `Broadcast` Escape needs the acceptance of the exact witnessed
transaction.

**WTC-27** Broadcast MUST deserialise locally first, so malformed bytes are a clean error, then send
the canonical serialisation. Idempotency is not the backend's: the fire path recognises an
already-broadcast or already-mined candidate through the mempool-resident and confirmed reads before
it sends (`SPN-39`). An Escape absent from the mempool and the chain after an eviction or a reorg is
attempted again on each pass inside its window (`DUR-31`). An Escape parent with `DUR-37`'s
below-floor result is not broadcast: it leaves only by `ExportEscapeParent` (`DUR-38`).

## The composer's view of the chain

**WTC-28** The coordinator's confirmed inventory of spendable coins is every confirmed, mature (at
least 100 confirmations for a coinbase), mempool-unspent output paying the vault script at one
consistent tip, in canonical outpoint order. An immature coinbase is left out of it, not refused,
and is counted by `OPR-38`'s second coverage check (`OPR-33`). A scanned coin absent from the UTXO
set at the same tip follows `OPR-34`'s "MUST refuse the WHOLE inventory" outside the Spend case in
`OPR-39`. That path proves the one resident parent's unspent change output by a positive same-tip
observation, and reads every other mature coin individually at that tip. The Spend selects its
inputs from this inventory and that change under `OPR-83`; a coin it leaves out is still validated
and counted in its floor. `OPR-39` says a positive leaf tagged to a different tip “MUST invalidate
the entire bracket and trigger the shared fresh-bracket rule of `OPR-82`”. The node's own view and
floor remain under `WTC-10` and `DUR-22`.

**WTC-29** The composer MUST bound what it retains: the projected size of retained full parent
transactions at most 64 MiB, refused before allocation; each composed shape's maximum finalized
vsize at most 100 000 vB. `OPR-50` owns the deadlines, reply cap, framing and allocation of the
coordinator's HTTP client for the backend (`DEF-8`). That cap bounds the wire, not the heap a
decoded reply costs (`F1`). The Spend composition also runs within `OPR-84`'s budgets, which do
bound decoded data and peak live memory.

**WTC-30** The composer MUST verify the backend's chain identity exactly as a node does
(`WTC-3`) before it reads anything, refuse during initial block download, and read the backend's
authentication cookie per call from an owner-only file with the credential appearing in no
diagnostic.
