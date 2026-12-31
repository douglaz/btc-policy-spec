# 03 — Policy checks

The per-node PSBT checks every node runs before it signs, and the Hot budget. The pure half
(this document) takes a decoded PSBT and sealed parameters and returns one verdict; it has no
clock, no chain, no PIN and no node state, which is what lets every honest node reach the same
verdict. The stateful checks — freshness, replay, the Hold, the velocity window, refresh bounds —
are in `04-spend-lifecycle.md` and cite this document rather than restate it.

## Purity

**POL-1** Policy evaluation MUST be a pure function of the decoded PSBT and the sealed
parameters: the vault descriptor, the allowlist, the escape descriptor, `max_derivation_index`
and `hot_max_per_tx`. Same inputs, same verdict, on every node. It MUST NOT read a clock, a
chain, a PIN, a peer, or any mutable node state.

**POL-2** Evaluation MUST read each input's prevout script and value from the PSBT's
`witness_utxo`. It is the node's responsibility, before calling evaluation, to cross-check every
confirmed `witness_utxo` against its own chain backend (`SPN-25`); a `witness_utxo` that
disagrees with the chain is refused there, not here.

**POL-3** The only cryptography evaluation performs is script derivation. It does not verify
signatures (`CHN-12` happens before it), does not recompute sighashes, and does not decode
PSBT bytes (undecodable input is an HTTP 400 at the wire, `API-5`).

## The derivation primitive

**POL-4** Descriptor membership MUST be decided by **re-derivation and script equality**, never
by address string comparison and never by trusting a PSBT's `bip32_derivation` hint. For a
descriptor `d`, a script `s` and a bound `max`:

1. expand `d` into its single-path descriptors (a BIP389 `<0;1>` descriptor yields two, so both
   the external and the internal chain are scanned);
2. for each single descriptor, derive indices `0..=max` if it has a wildcard, or index 0 only
   if it is definite;
3. `s` matches iff some derived scriptPubKey equals `s` byte-for-byte.

The scan is inclusive of `max` and stops at the first match. An index the library cannot derive
is skipped. A definite descriptor ignores `max`.

The formal layer takes the set of derived scripts as given. BIP32 derivation, script construction and
cryptography remain an external boundary. Runtime evidence belongs to `CNF-15`.

**POL-5** Allowlist descriptors and the escape descriptor MUST use the public descriptor
grammar and rendering profile of `MAN-39`, which states: "A parser's customary display format
is not protocol authority." The destination grammar permits ranged keys with origin, BIP389
multipath, bare extended keys, or definite keys where the selected script context permits them.
The network-flavour check remains separate (`POL-8`); the vault descriptor is restricted to the
fixed template (`CHN-1`).

## Evaluation order

**POL-6** Evaluation MUST run these checks in this order and return the first failure. The order
is load-bearing: `DEST_NOT_ALLOWED` outranks `FEE_EXCEEDS_CAP`, and `FEE_EXCEEDS_CAP` outranks
`HOT_BUDGET_EXCEEDED`, so that a theft to a stranger is named as such and only a spend that passes
every earlier check takes the propagation path `SPN-19` gives an over-cap spend.

| # | Check | Refusal code | `check` string |
|---|---|---|---|
| 1 | PSBT consistency | `PSBT_INCONSISTENT` | `psbt_consistency` |
| 2 | Input ownership | `UNKNOWN_INPUT` | `input_ownership` |
| 3 | Destinations | `DEST_NOT_ALLOWED` or `CHANGE_NOT_DERIVABLE` | `destination_allowlist` / `verified_change` |
| 4 | Fee cap | `FEE_EXCEEDS_CAP` | `fee_cap` |
| 5 | Hot budget, per transaction | `HOT_BUDGET_EXCEEDED` | `hot_budget` |

**POL-7** **PSBT consistency** MUST refuse, in order: a transaction with no inputs; one with no
outputs; an input-map count that differs from the transaction's input count; an output-map
count that differs from its output count; any input without a `witness_utxo`. The two emptiness
rules exist because an empty transaction has fee zero and would vacuously pass every other check.
For diagnostics see `API-25`'s eligibility row: "Inputs missing `witness_utxo`, only after its
preceding emptiness and map-count rows pass".

**POL-8** **Network flavour** is checked once at load, not per request: every allowlist and
escape descriptor's extended keys MUST carry the flavour of the sealed network — main-kind
(`xpub`) for `bitcoin`, test-kind (`tpub`) for `signet` and `regtest` — and a definite key is
network-neutral. Signet versus regtest cannot be told apart from a key prefix and is a backend
identity check instead (`WTC-3`). The error names the role and the two flavours and never
prints key material.

**POL-9** **Input ownership**: every input's `witness_utxo` script MUST derive from the vault
descriptor within `max_derivation_index` (`POL-4`). A vault script past the bound is
`UNKNOWN_INPUT` exactly like a foreign script. `API-25` owns the list for "Inputs failing
vault ownership".

**POL-10** **Destinations**: every output MUST either derive from some allowlist descriptor, or
derive from the vault descriptor (verified change). An output that does neither is refused, and
the PSBT's untrusted `bip32_derivation` on that output decides only WHICH code: non-empty means
the coordinator claimed change, so `CHANGE_NOT_DERIVABLE` / `verified_change`; empty means
`DEST_NOT_ALLOWED` / `destination_allowlist`. `OP_RETURN`, dust to a stranger, and an
allowlisted wallet's address beyond the bound all fall here; there is no special case.
When several outputs do neither, the first such output in transaction order MUST decide the
refusal code from its own hint. The fault list follows `API-25`: "Each destination
entry uses its own output hint; the outer verdict still comes from the earliest failing output."

After successful verification, run classification separately (`CHN-30`). An output that
derives from nothing fails verification under this requirement, by its own hint. A spend with
individually allowlisted outputs can still fail classification.

**POL-11** **Hot budget, per transaction**: for a hot-class member, `hot_charge > hot_max_per_tx`
MUST be refused, where `hot_charge = hot_outflow + fee`, `hot_outflow` is the sum of every output's
value EXCEPT outputs that derive from the vault descriptor and outputs that derive from the escape
descriptor, with saturating addition, and `fee` is defined by `POL-12`: “`fee = total_in − total_out`”. Equality
passes. The hot charge is what the spend takes out of the vault, to its destinations and to miners.
An output no descriptor recognises counts, since over-counting can only refuse. Several hot outputs
are summed, never capped individually. The fee counts because `POL-12` lets a spend pay up to a
tenth of its inputs to miners, a destination no allowlist can see: left out, it would let a holder
of the normal PIN, or a coordinator compromised before the wrench, move that share of every Hot
input outside the budget. Refresh and the Escape are not hot-class and are not charged; their fees
are bounded by `POL-12`, `SPN-45`–`SPN-47` and `DUR-37`. `hot_max_per_tx` is mandatory sealed
configuration with no default. `S25.CheckedTx.hotCharge` defines the charge.
`S25.checkedHotCharge` proves the cap when `checkedMember cfg expiry .hot m coins unconfirmed = .ok c`.

**POL-12** **Fee cap**: with `total_in = Σ witness_utxo values` and `total_out = Σ output
values` in arithmetic that cannot overflow, `total_out > total_in` MUST be refused
`PSBT_INCONSISTENT` / `psbt_consistency`; otherwise `fee = total_in − total_out`, and `fee × 100 > 10 ×
total_in` MUST be refused `FEE_EXCEEDS_CAP`. Equality passes. The 10% is a fixed constant for
every class, not configuration, and it is a bug guard rather than a security control
(`ADR-0006`). The Hot budget is enforced separately by `POL-11` and `POL-16`. See
`SPN-45`–`SPN-47` for Refresh.

## The verdict

**POL-13** A refusal MUST carry `code`, `check` and `detail`, with the diagnostic member
governed by `API-25`: "An eligible refusal MUST carry `faults`; every other refusal MUST omit it."
The required fields are the code from the closed set in
`API-13`, the check string from the table above, and a human-readable detail. The same codes,
with `check` prefixed `escape:`, are emitted when the request's Escape fails the same
evaluation (`SPN-27`), so the full alphabet of check strings includes an `escape:` twin of every
row.

**POL-14** Evaluation MUST NOT emit `WRONG_DESCRIPTOR` or `FRAUD_SUSPECTED`; the first is
declared for completeness and never produced, the second belongs to Lockdown (`DUR-7`).

## What evaluation deliberately does not check

**POL-15** These are structural boundaries an implementation MUST preserve, so that the pure
half stays pure and the stateful half stays where its state is:

- no clock, so no expiry, Hold, fire time, `EXPIRY_TOO_SHORT` or `COMMITMENT_EXPIRED`;
- no chain, so no prevout existence, confirmation depth, balance, double-spend or mempool;
- no signature cryptography, no coordinator authentication, no nonce;
- no PIN, no duress, no arming, no Lockdown, no propagation — the per-transaction Hot cap is
  pin-independent by design, which is what lets it fire at ingress without becoming a duress
  oracle;
- no node state: no replay log, no candidate registry, no velocity window, no refresh interval
  or feerate, no subordination, no capacity;
- no feerate, weight, size, dust, standardness, input or output count, `nVersion`, `nLockTime` or
  `nSequence` rule — those are `CHN-14`, `CHN-15`, `CHN-18`, `CHN-19`, `SPN-26` and `SPN-27`;
- no descriptor template or network-flavour check per request — those are startup checks.

## The Hot budget

The per-transaction cap above is one half. The other half needs node state and lives at
ingress, but the bound they enforce together is stated here because it is a policy property.

**POL-16** A node MUST meter every hot-class spend it ACCEPTS — pending or broadcast — against a
rolling window: the sum of `POL-11`'s `hot_charge` over accepted hot spends whose reservation is
live MUST NOT exceed `hot_max_per_window`, or the spend is refused `HOT_VELOCITY_EXCEEDED` / `hot_budget_velocity`
before signing. The meter's unit is the commitment (`CHN-24`), not the transaction: each accepted
hot request is booked at its full `hot_charge`, fee included, once per commitment (`POL-18`).
`S25.registerSpendCharge` takes a row in the ledger after registration. The row was already
in the ledger, came from the supplied charges, or carries the Hot commitment id at its full charge. A re-quote of one
transaction with a later expiry is a fresh commitment (`CHN-27`) and is booked in full again while
the first booking stands. That second booking is an availability cost with no security reason
behind it, since one transaction confirms at most once; `ADR-0014` gives its reason and its cost.
The reservation ledger is bounded at 4 096 entries; a full ledger refuses with the
same code and a detail naming the capacity rather than the window. A reservation is held from its
placement until `POL-19` releases it or `POL-18` refunds it, and the sum this check compares is over
the ledger as this check's release leaves it; of a released reservation `POL-19` says "it is
released for good, and it is never re-created". A hot request refused for any reason — the budget,
the capacity, a registration conflict, Lockdown, a duplicate nonce — releases no reservation,
including one its own check found releasable: `SPN-14`'s "A refused request MUST mutate nothing"
extends to this ledger.

**POL-17** The three parameters MUST be sealed in the manifest preimage (`MAN-2`) and validated
at load: `hot_window_secs ≥ max_commitment_age_secs`, so no candidate outlives the window that
meters it; both caps strictly positive, because a zero silently disables every Spend ("disable the
hot wallet" is an empty allowlist, not a budget setting);
and `hot_max_per_tx ≤ hot_max_per_window`, equality meaning one maximal spend may consume the
whole window. The pinned hot allowlist, the escape descriptor and `max_derivation_index` are
sealed beside them because they decide what the sum counts.

**A vault with an empty hot allowlist has no Escape**, the automatic one after a Duress PIN included.
`CHN-32` says "A SpendRequest whose spend is any class other than hot MUST be refused", and with no
allowlisted destination no spend is hot. The Escape travels only inside that request (`CHN-14`), and
`DUR-5` says "A refused Carrier MUST NOT open any candidate". What is left is Refresh, and Recovery of
each coin once it matures (`OPS-26`). No theorem carries this.

**POL-18** A reservation is placed at acceptance, idempotently per commitment (a retry keeps the
original reservation time), and is refunded ONLY when the candidate reaches a terminal state without
ever having released its partial or broadcast — expired unbroadcast, or invalidated by a conflicting
confirmation while unexposed — and is no longer resident. The refund is a condition, not an event: a
reservation is refundable exactly when it is unexposed, its signed expiry has strictly passed on the
wall sample `POL-19`'s expiry disjunct reads, and its candidate is no longer resident, whether
`SPN-41`'s prune pass collected it or `NCH-24`'s lookup evicted it; never while the candidate is
resident. This is the raw wall sample. The predicate applies equally to frozen and ordinary
Hot candidates. Both terminal states wait for it. A resident candidate a conflicting confirmation
invalidates stays resident until it is collected or evicted as any other candidate is, `SPN-41`'s removal
included (`SPN-33`: "a terminal candidate stays resident until `SPN-41`'s pruning collects it or
`NCH-24`'s lookup evicts it, as either would any other candidate"); its
charge, like an expired candidate's, is not refundable before the candidate is gone and the wall
sample has passed its expiry, and `POL-19`'s release can come first: `POL-19` says it is "evaluated
only at `POL-16`'s admission check of a hot request". The refund is not that release, of which
`POL-19` says "a reservation is released when both disjuncts are false". A partial that has left the
node is finalizable authority in `t − 1` compromised hands and meters exactly as a broadcast does.
A charge becomes exposed when this node authorizes its own partial for the candidate (`DUR-29`), and
also when it hands the finalized transaction to its backend, even if the whole quorum came from
peers and even if the backend then rejects the transaction.
Exposure here is read off this commitment's own candidate, not off the world-level authority
`ADR-0023` decision 9 keys by sighash message, input and signer: where two commitments name one
transaction, the one whose partial never left the node is refundable under this rule after the
other has released, and the released one's charge stands until `POL-19` releases it. A node can
then charge nothing for a transaction its own signature still finalizes, a state `POL-19`'s
release reaches with one commitment as well (`F63`).
Mempool eviction and reorg are deliberately not tracked: over-counting refuses a later spend,
netting could admit a coerced one.

**POL-19** The window MUST age against a **monotonic** clock and the reservation MUST also be
held while the candidate's wall-clock expiry is live: `live ⇔ reserved_at ≥ now_mono −
window_secs ∨ wall_now ≤ expiry`, both boundaries inclusive. The predicate is the condition for
releasing a reservation, not a membership test re-run over the ledger: a reservation is released
when both disjuncts are false, it is released for good, and it is never re-created, whatever a
later wall sample reads. The release is evaluated only at `POL-16`'s admission check of a hot
request — never at a tick, a fire pass or a prune pass — and persists only with the acceptance that
check admits; a refused request releases nothing (`POL-16`). That acceptance is a hot acceptance,
and `DUR-7` says "at each such event `ratchet ← max(ratchet, effective time of that event)`"; its
effective time is at or above its wall sample (`SPN-13`: "`effective_now = max(high_water,
raw_now)`"), which is past the released reservation's expiry. So that expiry is strictly below
the ratchet, and the candidate the reservation charged — whose close `SPN-38` reads "at
`max(ratchet, effective)`" — is never due again while its expiry is unchanged, though a later wall
sample may fall back to or below that expiry. A forward
wall step would otherwise erase a whole window's reservations while their spends were still
broadcastable; a backward step would stretch a candidate past the monotonic window. The union can
only over-count.

**POL-20** The Hot budget provides an **acceptance-time admission bound**, not a rolling
completion-loss bound. Let `cap = hot_max_per_window` and `c < t` be the compromised signer
count. At any cut of the execution, let `now_i` be honest node `i`'s HotClock sample there and
its trailing interval `[now_i − hot_window_secs, now_i]`, both boundaries inclusive. Consider
the cohort of hot spends each of which at least `t − c` honest nodes accepted at a reservation
time inside that node's own interval, counting only reservations not refunded while unexposed
by the cut. Its admitted hot charge, destination outflow and miner fees together, is at most
`((n − c) / (t − c)) × cap`: at the cut each honest
ledger still charges its counted reservations, each ledger holds at most `cap`, and every
counted spend charges at least `t − c` honest ledgers. The intervals are per node and no two
are ever compared: each node ages its ledger against its own HotClock (`POL-22`), and this set
states no bound on how far two HotClocks' rates may differ, so one interval of physical time
across the federation is not an object this bound has (`F61`). For the production shape
`n = 2t − 1`, the coefficient at `c = 0` is `(2 − 1/t)`, below `2 × cap` in hot charge, and the
full `c = t − 1` tolerance admits at most `t × cap` for that cohort.

`S25.law5` carries the bound at the end of any run: for a list of distinct honest member nodes,
distinct commitment ids and `0 < q`, if each commitment is charged at `q` or more of those nodes in
their trailing windows, then `q × (sum of charges) ≤ (number of honest nodes) × hot_max_per_window`.
A commitment is charged at a node whose ledger holds a reservation for it, at its hot charge, placed
inside that node's trailing window. `S25.law5HotCharge` states the same over checked Hot members,
each charged at its outflow plus its fee, and `S25.federationSpendBound` gives the same cohort's admission
bound as `(number of honest nodes × hot_max_per_window) / q`. `S25.hotCoefficient` is the case of `2t − 1 − c` honest nodes,
`c < t` and `q = t − c`. `S25.hotCoefficientC0` is the case with no compromised node and `0 < t`:
the cohort's hot charge is at most `(2 − 1/t) × hot_max_per_window`.

The bound counts locally charged commitments. It is not a bound on confirmed outflow, and a node
restart loses that node's ledger. Acceptance, first partial release and completion can occur in
different windows. This formula MUST NOT be presented as a bound on funds completing or lost in an
arbitrary rolling window, and `cap ≤ tolerable per-window loss ÷ t` MUST NOT be offered as a
sufficient loss-sizing rule. No replacement rolling completion-loss formula is specified. Already
exposed signatures also remain valid after their reservations age out; detection and Recovery are
still necessary. The delayed-holder counterexample and the retained-accounting decision live in
`ADR-0014`; `CNF-58` exercises the distinction.

**POL-21** The ledger lives under the channel store lock beside the candidate registry (`DOM-21`) so
that a candidate's terminal removal and the refund it makes due are one atomic step. The duress
freeze MUST NOT touch the ledger because a refund that happened only under duress would be the
timing signal `DUR-1` forbids. Refund a charged row when its candidate is collected or
evicted if due under `POL-18`. Any charge left pending after removal MUST be refunded by the
first later prune pass at which it meets `POL-18`. Apply this even before Lockdown. A later Hot
check can use the resulting admission headroom. `DUR-11` says a frozen candidate "cannot
authorize a new partial or finalize, and is refused at the broadcast authorization even after
mempool acceptance passed".

**POL-22** The monotonic clock of `POL-19` is the node's **HotClock**: elapsed seconds since the
channel was constructed, never wall time, pinnable only in tests. It is the same clock that fixes
Carrier deadlines (`NCH-33`). It is also the clock of `SPN-38`'s HotClock check of a hot spend's
Hold, "`now_mono − reserved_at ≥ hold_secs`"; the cost of that check is stated at `NCH-41`.
