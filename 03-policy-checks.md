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

The formal homes are `BtcPolicy.Membership.matchesScript_iff` for successful derivation and
failure skipping, and `BtcPolicy.Membership.matchesScript_local` for locality through the
inclusive bound. `BtcPolicy.Membership.not_matches_beyond_max` covers a wildcard path's
successful script at `max + 1` when it differs from every derivation scanned in this descriptor;
it assumes no global injectivity or path separation. BIP32 derivation, script construction and
cryptography remain an external boundary. Runtime evidence belongs to `CNF-15`.

**POL-5** Allowlist descriptors and the escape descriptor MUST use the public descriptor
grammar and rendering profile of `MAN-39`, which states: "A parser's customary display format
is not protocol authority." The destination grammar permits ranged keys with origin, BIP389
multipath, bare extended keys, or definite keys where the selected script context permits them.
The network-flavour check remains separate (`POL-8`); the vault descriptor is restricted to the
fixed template (`CHN-1`).

## Evaluation order

**POL-6** Evaluation MUST run these checks in this order and return the first failure. The order
is load-bearing: `DEST_NOT_ALLOWED` outranks `HOT_BUDGET_EXCEEDED`, and `HOT_BUDGET_EXCEEDED`
outranks `FEE_EXCEEDS_CAP`, so that a theft to a stranger is named as such and an over-cap spend
takes the propagation path `SPN-19` gives it.

| # | Check | Refusal code | `check` string |
|---|---|---|---|
| 1 | PSBT consistency | `PSBT_INCONSISTENT` | `psbt_consistency` |
| 2 | Input ownership | `UNKNOWN_INPUT` | `input_ownership` |
| 3 | Destinations | `DEST_NOT_ALLOWED` or `CHANGE_NOT_DERIVABLE` | `destination_allowlist` / `verified_change` |
| 4 | Hot budget, per transaction | `HOT_BUDGET_EXCEEDED` | `hot_budget` |
| 5 | Fee cap | `PSBT_INCONSISTENT` or `FEE_EXCEEDS_CAP` | `fee_cap` |

The formal homes are `BtcPolicy.Evaluate.evaluate`,
`BtcPolicy.Evaluate.acceptance_exact` for exact acceptance,
`BtcPolicy.Evaluate.hints_never_admit` and
`BtcPolicy.Evaluate.hints_acceptance_iff` for hint independence, and
`BtcPolicy.Evaluate.first_failing_output` for the first failing destination.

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

Separately from the verdict, **classification** (`CHN-30`) runs the same output scan and refuses
a mixed-class or unclassifiable spend `PSBT_INCONSISTENT` / `transaction_class`. Evaluation does
not call classification: a mixed hot-plus-escape spend passes evaluation, because every output is
individually allowlisted, and is caught only by the class check. Both MUST run on every spend.

**POL-11** **Hot budget, per transaction**: `hot_outflow > hot_max_per_tx` MUST be refused,
where `hot_outflow` is the sum of every output's value EXCEPT outputs that derive from the vault
descriptor and outputs that derive from the escape descriptor, with saturating addition. Equality
passes. The check runs for every class with no class argument: refresh and escape sweeps have
zero outflow by construction and cannot trip it; an output no descriptor recognises counts,
since over-counting can only refuse. Several hot outputs are summed, never capped individually.
The fee is excluded — it pays miners, is already bounded by `POL-12`, and is not
attacker-extractable. `hot_max_per_tx` is mandatory sealed configuration with no default.

`BtcPolicy.Exhibits.non_hot_class_zero_outflow` proves zero saturating hot outflow for every
output list classified as escape or refresh, without an allowlist premise. Its abstract output
kinds retain the descriptor-membership boundary of `BtcPolicy.Classification.member`;
`BtcPolicy.Exhibits.non_hot_positive_outputs` supplies nonempty, positive-valued cases,
including escape with vault change. The recorded-class boundary lives at `SPN-28`.

**POL-12** **Fee cap**: with `total_in = Σ witness_utxo values` and `total_out = Σ output
values` in arithmetic that cannot overflow, `total_out > total_in` MUST be refused
`PSBT_INCONSISTENT` / `fee_cap`; otherwise `fee = total_in − total_out`, and `fee × 100 > 10 ×
total_in` MUST be refused `FEE_EXCEEDS_CAP`. Equality passes. The 10% is a fixed constant for
every class, not configuration, and it is a bug guard rather than a security control
(`ADR-0006`): the Hold and the PIN carry the burn defence for hot-class, and refresh has its own
bounds (`SPN-45`–`SPN-47`) precisely because it has neither.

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
- no feerate, weight, size, dust, standardness, input or output count, `nVersion`, `nLockTime`,
  `nSequence` or ladder rule — those are `CHN-14`–`CHN-19` and `SPN-27`;
- no descriptor template or network-flavour check per request — those are startup checks.

## The Hot budget

The per-transaction cap above is one half. The other half needs node state and lives at
ingress, but the bound they enforce together is stated here because it is a policy property.

**POL-16** A node MUST meter every hot-class spend it ACCEPTS — pending or broadcast — against a
rolling window: the sum of `hot_outflow` over accepted hot spends whose reservation is live MUST NOT
exceed `hot_max_per_window`, or the spend is refused `HOT_VELOCITY_EXCEEDED` / `hot_budget_velocity`
before signing. The meter's unit is the commitment (`CHN-24`), not the transaction: each accepted
hot request is booked at its full `hot_outflow`, once per commitment (`POL-18`). A re-quote of one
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
meters it; both caps strictly positive, because a zero silently reduces the vault to
escape-and-refresh-only ("disable the hot wallet" is an empty allowlist, not a budget setting);
and `hot_max_per_tx ≤ hot_max_per_window`, equality meaning one maximal spend may consume the
whole window. The pinned hot allowlist, the escape descriptor and `max_derivation_index` are
sealed beside them because they decide what the sum counts.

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
Exposure here is read off this commitment's own candidate, not off the world-level authority
`ADR-0023` decision 9 keys by sighash message, input and signer: where two commitments name one
transaction, the one whose partial never left the node is refundable under this rule after the
other has released, and the released one's charge stands until `POL-19` releases it. A node can
then charge nothing for a transaction its own signature still finalizes, a state `POL-19`'s
release reaches with one commitment as well (`BtcPolicy.Exhibits.HotLedger.f63_twins_end_charging_nothing`).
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
sample may fall back to or below that expiry (`BtcPolicy.Ledger.released_never_due`). A forward
wall step would otherwise erase a whole window's reservations while their spends were still
broadcastable; a backward step would stretch a candidate past the monotonic window. The union can
only over-count.

**POL-20** The Hot budget provides an **acceptance-time admission bound**, not a rolling
completion-loss bound. Let `cap = hot_max_per_window` and `c < t` be the compromised signer
count. At any cut of the execution, let `now_i` be honest node `i`'s HotClock sample there and
its trailing interval `[now_i − hot_window_secs, now_i]`, both boundaries inclusive. Consider
the cohort of hot spends each of which at least `t − c` honest nodes accepted at a reservation
time inside that node's own interval, counting only reservations not refunded while unexposed
by the cut. Its admitted outflow is at most `((n − c) / (t − c)) × cap`: at the cut each honest
ledger still charges its counted reservations, each ledger holds at most `cap`, and every
counted spend charges at least `t − c` honest ledgers. The accounting theorem is
`BtcPolicy.Ledger.bridge`, at one cut, with `hnd : (cohort.map (·.1)).Nodup`,
`hamt : ∀ k ∈ cuts, ∀ s ∈ cohort, ∀ r ∈ k.led, r.cid = s.1 → r.amount = s.2`,
`hinv : ∀ k ∈ cuts, liveSum k.led ≤ cfg.cap` and
`hcohort : ∀ s ∈ cohort, q ≤ cohortCount cfg.window cuts s.1`; its conclusion is
`q * Ledgers.outflow cohort ≤ cuts.length * cfg.cap`.
Identifying `cfg.cap` with `cap`, `cfg.window` with `hot_window_secs`, `q` with `t − c`,
and `cuts` with exactly one entry for each honest node, of length `n − c`, remain the
caller's premises about the federation. The cap invariant is `BtcPolicy.Ledger.liveSum_le_cap`:
for every finite `tr` of composed steps from `sys`, under `liveSum sys.led ≤ cfg.cap`,
it concludes `liveSum (sysRun g cfg r sys tr).1.led ≤ cfg.cap`.
For one node's count at the last sample, `BtcPolicy.Ledger.countsAt_of_sysRun` takes
`hs : g.settlement = .retainOnMempool`, `hr : g.release = .acceptedAdmission`,
`hm : MonotoneHotClock (pre ++ [last])`,
`hsplit : pre ++ [last] = a ++ (envR, .accept cid d E sp es) :: b`,
`ha : admitted (sysRun g cfg r sys a).1.world (sysStep g cfg r envR (sysRun g cfg r sys a).1 (.accept cid d E sp es)).1.world (.accept cid d E sp es) = true`,
`hfresh : holds (checked g.release envR cfg.window (sysRun g cfg r sys a).1.led (.accept cid d E sp es)) sp.id = false`,
`hwin : Mono.withinWindow envR.mono last.1.mono cfg.window = true` and
`hprune : pruneKeeps g cfg r sp.id envR.mono sys (pre ++ [last]) = true`;
it concludes `countsAt cfg.window sp.id { led := (sysRun g cfg r sys (pre ++ [last])).1.led, now := last.1.mono } = true`.
This is one node's count, not the federation's `hcohort`: which nodes are honest and that
at least `q` of them meet these premises remain the caller's claim.
Over a ledgered federation run, `BtcPolicy.Admission.fed_bridge` concludes
`q * Ledgers.outflow cohort ≤ honest.length * cfg.cap` at the honest nodes' ledgers at the end of one
schedule, with `hamt`, `hinv` and `hcohort` derived from the run. It takes `hs`, `hr`,
`h0 : ∀ i ∈ honest, F.leds i = []`, `hc : Ingress.CheckedTrace ctx (ltrace g cfg r t F ss)`,
`hid : ∀ a b, ctx.commitId a = ctx.commitId b → a = b`, `hnd`,
`hval : ∀ s ∈ cohort, ∃ fits qr sp es, Ingress.check ctx fits qr = .accepted sp es ∧ sp.id = s.1 ∧ sp.tx.outflow = s.2`,
`hclock : ∀ i ∈ honest, ∀ x ∈ nodeTrace i ss, x.1.mono.notAfter (now i) = true` and
`hcount : ∀ s ∈ cohort, ∃ acc : List Nat, acc.Nodup ∧ q ≤ acc.length ∧ ∀ i ∈ acc, i ∈ honest ∧ Counted g cfg r F ss i s.1 (now i)`.
`BtcPolicy.Admission.Counted` reads a spend's count at a node off the run: an admitted acceptance
over a check ledger not holding its commitment, at a HotClock sample inside the node's interval,
kept through every later prune pass. Which nodes are honest, and that `q` of them count each spend
so, stay the caller's.
Over supplied cuts, no theorem carries the rest of "at the cut each honest ledger still charges its counted reservations";
for a spend `Counted` at a node, `BtcPolicy.Admission.counts_at_cut` carries it, under `hs`, `hr` and that node's `hclock`.
`BtcPolicy.Ledger.cohortCount_le_charging` then proves, for every `window`, `cuts` and `id`,
`cohortCount window cuts id ≤ Ledgers.charging (cuts.map fun k => holds k.led) id`, at that cut.
Over supplied cuts, no theorem carries the rest of "every counted spend charges at least `t − c` honest ledgers"; `BtcPolicy.Admission.cohort_count` gives the count over a ledgered run. The intervals are per node and no two
are ever compared: each node ages its ledger against its own HotClock (`POL-22`), and this set
states no bound on how far two HotClocks' rates may differ, so one interval of physical time
across the federation is not an object this bound has (`F61`). The per-node representation
is given by the definitions `BtcPolicy.Ledger.NodeCut`, `BtcPolicy.Ledger.countsAt` and
`BtcPolicy.Ledger.cohortCount`; aging is defined by `BtcPolicy.Ledger.ageOut`.
No theorem carries "The intervals are per node and no two are ever compared".
No theorem carries "each node ages its ledger against its own HotClock".
No theorem carries "one interval of physical time across the federation is not an object this bound has". For the production shape
`n = 2t − 1`, the coefficient at `c = 0` is `(2 − 1/t)`, below `2 × cap` in outflow, and the
full `c = t − 1` tolerance admits at most `t × cap` for that cohort. The coefficient identity
is `BtcPolicy.Budget.coef_c0` under `ht : 1 ≤ t` and `h : n + 1 = 2 * t`;
`BtcPolicy.Budget.coef_c0_lt_two`, under those same premises, proves only
`coef n t 0 < upperMultiple`. At one cut, `BtcPolicy.Ledger.bridge_c0` proves
`t * Ledgers.outflow cohort ≤ (2 * t - 1) * cfg.cap` under
`hn : cuts.length + 1 = 2 * t`, the bridge's `hnd`, `hamt` and `hinv` above, and
`hcohort : ∀ s ∈ cohort, t ≤ cohortCount cfg.window cuts s.1`.
No theorem carries the rest of "below `2 × cap` in outflow".
The full-tolerance outflow conclusion is `BtcPolicy.Ledgers.full_tolerance_bound`,
under `hn : ledgers.length = t`, `hcap : ∀ l ∈ ledgers, charge cohort l ≤ cap` and
`hq : ∀ s ∈ cohort, 1 ≤ charging ledgers s.1`, at one cut; identifying these with the
honest ledgers charging this cohort remains the caller's premises.

Acceptance, first partial release and completion can occur in different windows. No theorem carries this. This formula
MUST NOT be presented as a bound on funds completing or lost in an arbitrary rolling window,
and `cap ≤ tolerable per-window loss ÷ t` MUST NOT be offered as a sufficient loss-sizing rule. The completion counterexample is
`BtcPolicy.Exhibits.HotLedger.adr0014_refutes_completion_bound`: for the fixed
`BtcPolicy.Exhibits.HotLedger.adr0014` trace from `BtcPolicy.Exhibits.HotLedger.sys0`,
with `BtcPolicy.Exhibits.HotLedger.plain`, `BtcPolicy.Exhibits.HotLedger.cfg`,
`BtcPolicy.Exhibits.HotLedger.V`, `BtcPolicy.Budget.params`, `BtcPolicy.Kernel.current`
and `BtcPolicy.Ledger.current`, it shows a completion window exceeding the withdrawn
`n / t` bound. It does not refute the separate loss-sizing rule:
`BtcPolicy.Exhibits.HotLedger.adr0014_hits_exactly_t_cap` shows only that the fixed trace's
completions in the window starting at `BtcPolicy.Budget.intervalStart`, whose length is the
value of `BtcPolicy.Budget.Params.window` applied to `BtcPolicy.Budget.params`, amount to
`t × cap` at its fixed `t`.
No replacement rolling completion-loss formula is specified. Already exposed signatures also
remain valid after their reservations age out; detection and Recovery are still necessary.
`BtcPolicy.Kernel.exposure_monotone` proves only
`∀ x ∈ w.exposure, x ∈ (step r env w e).1.exposure`, across one kernel step, for every
`r`, `env`, `w` and `e`. `BtcPolicy.Exhibits.HotLedger.f63_exposure_outlives_the_charges`
shows only `exposedQuorum twinExposure s1 = true` for the fixed
`BtcPolicy.Exhibits.HotLedger.twinExposure` and `BtcPolicy.Exhibits.HotLedger.s1`;
`BtcPolicy.Kernel.exposedQuorum` is a definition, not a theorem of signature validity.
For signature validity, the remainder starts at one state and continues through a kernel
or composed step to either kind of run.
No theorem carries the rest of "Already exposed signatures also remain valid after their reservations age out".
No theorem carries "detection and Recovery are still necessary".
The delayed-holder counterexample and the retained-accounting decision live in `ADR-0014`;
`CNF-58` exercises the distinction.

**POL-21** The ledger lives under the channel store lock beside the candidate registry (`DOM-21`) so
that a candidate's terminal removal and the refund it makes due are one atomic step. The duress
freeze MUST NOT touch the ledger because a refund that happened only under duress would be the
timing signal `DUR-1` forbids. Refund a charged row when its candidate is collected or
evicted if due under `POL-18`. Any charge left pending after removal MUST be refunded by the
first later prune pass at which it meets `POL-18`. Apply this even before Lockdown. A later Hot
check can use the resulting admission headroom. `DUR-11` says a frozen candidate "cannot
authorize a new partial or finalize, and is refused at the broadcast authorization even after
mempool acceptance passed".

`BtcPolicy.Ledger.prune_refunds_only_collected` takes `g.release = .acceptedAdmission`,
`g.refund = .onCollection`, a starting row and the absence of its charge after a prune. It
proves the row was unexposed, its raw expiry strictly passed and no candidate with that
commitment remains. `BtcPolicy.ReceiptExpiry.refund_only_permitted` takes the same guards, a
starting row and the absence of its charge after a receipt. It also proves eviction.

**POL-22** The monotonic clock of `POL-19` is the node's **HotClock**: elapsed seconds since the
channel was constructed, never wall time, pinnable only in tests. It is the same clock that fixes
Carrier deadlines (`NCH-33`). It is also the clock of `SPN-38`'s HotClock check of a hot spend's
Hold, "`now_mono − reserved_at ≥ hold_secs`"; the cost of that check is stated at `NCH-41`.
