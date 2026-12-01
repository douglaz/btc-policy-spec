# Select every eligible confirmed duress Escape

Status: accepted 2026-09-12. Specification-repository decision; the reference implementation
still carries the single-selector design this withdraws and has not been changed.

A duress SpendRequest carries an Escape: a user-signed sweep of the vault to the escape wallet.
When `t` nodes hold the Carrier the federation arms (`DUR-5`), and at `T` the Escape is combined
and broadcast (`DUR-19`–`DUR-31`). That firing is the entire purpose of the duress path — it is
what moves the coins beyond the coercer's reach in hours rather than the one hundred and eighty
days Recovery takes.

`DUR-10` had each node select **one** Escape to fire: "first-live-wins over confirmed duress
intents", where *first* meant first to reach its holder decision **at this node**. Carriers reach
different nodes in different orders, so with several distinct duress Carriers in flight — a
frightened user retrying after a timeout, or a post-wrench coordinator re-submitting with the PIN
it holds — honest nodes could split their selections. On 3-of-5, a 2/2/1 split leaves no Escape
with `t` partials. Nothing fires. Lockdown lands regardless (`DUR-2`), so the coins are frozen and
exit through Recovery: denial, never theft, and inside `SEC-21`'s "Censoring or selectively
delivering requests can suppress the sweep". This historical split selected different Escapes;
it was not a split of one Escape's ladder. But
it defeats the mechanism that exists for exactly the moment a scared person hits retry.

A deterministic tiebreak does not close it. "Every node fires the lowest commitment id" assumes
every node has *seen* that id; the confirmed sets differ by delivery timing, not only the choice
within them.

## Decisions

**1. The Armed overlay keeps the selected ids.** `DUR-10` adds the pair's Escape id at the
holder decision. The gate 20a narrowing (`bps-2egj`, comment 370) applies “only when its
Escape entry already exists or has a reserved selection slot”. At exhaustion an unreserved
Escape can stay unselected even though the refused intent still carries the spend mark.
Release enumerates resident Escape-role
candidates. The permanent accounting history keeps checked material independently of that
registry. `DUR-22` owns the per-target compatibility filter, the never-exposed retirement
mask and the counting restoration for a matching claw-back. Neither accounting exclusion nor
retirement deletes a selected id or gives another Escape priority.

**Gate 21, 2026-11-30.** The later amendment to `ADR-0028` decision 5 releases the gate 21
reservation. `DUR-10` now applies selection “only when its Escape entry already exists or has a
separately reserved selection slot”.

**2. Each target has its own release gates, ladder, latch and finalization.** The targets
share the checked view and complete applicable retained history. `DUR-21` says "It MUST
release nothing of it and advance no release bookkeeping if any step fails." Each eligible
target proceeds through its own gates, including the permit and egress fence of `DUR-29`.
A history or view problem can affect several targets in the same pass.
Even with one common selected target, enough nodes must authorize the same exact rung and
deliver the shares to a finalizer whose checks pass. `OVR-9` says “A common tip alone does not
promise agreement between nodes on admissibility, release or the actual rung.”

**3. Collection and retained-history work are PIN-uniform.** `DUR-10` inserts "the pair duress
bit" and requires "BOTH `sweep_active` AND that entry's own duress bit". Reservation, selection
and history work follow `STO-7`; the bits and window govern automatic Escape eligibility.
Submitting an ordinary claw-back keeps its pin-less role and fee rule under `DUR-36` and
`ADR-0022`. The authority journal includes both paths.

**4. One `T` for every Escape.** `DUR-13` says "the written `T'` satisfies `T' ≤ max(T, now)`"
of a holder decision on a node already armed. Inspection, retirement and egress outcomes give
no new clock authority.

## Rationale and residuals

A hot parent that spends an old Escape input and pays a different ordered script set can make
a child Escape incompatible with that old family, without waiting for retirement. An Escape
rung itself can be the child's parent and supplies no such exclusion at their shared input.
`DUR-22` requires a conflict "for every pair of variants in `F(e) × F(f)`". Other unrelated
live outputs remain protected unless the specified evidence independently excludes them.

`DUR-28` says "One honest node MUST NOT give automatic Escape partial authority to two distinct
co-confirmable transactions in its fixed first-authorization cohort". The argument takes the
two complete retained cohort records in both passes, stable grounded values, distinct actual
txids, one valid chain, sound exclusion, a permanent mask checked at every automatic
authorization and the coverage floor at `MAN-9`. Each automatic authorization faces at least
the two disjoint input totals. `DUR-24` owns the separate aggregate bound on actual inputs
moved, with signed-value grounding, correct authorization and validity, including recycled
value. Neither result depends on the ten-confirmation premise.

A raw id from a refused Carrier can be outside the first cohort, and an Escape materialized
later can still obtain this node's authority. Escapes authorized across different node subsets
and a matching ordinary claw-back alongside an automatic Escape can also confirm together.
`SEC-21` owns selective-delivery denial. The required retained storage can itself exhaust,
and a recorded ordinary claw-back can keep a matching record's floor indefinitely. See the
retained accounting finding in `16-open-findings.md`.

A frozen vault snapshot at arm was rejected. `DUR-3` says "Coverage, feerate and mempool
acceptance are fire-time sweep checks and MUST NEVER be arm gates". Refusing unseen inputs
at ingress and counting only resolved inputs were rejected because the check needs the
whole compatible family floor and currently seen coins can differ between passes. The
formal exhibits for those old paths remain pinned to their original accounting semantics.

## Alternatives rejected

**Leave it as the accepted residual it already was.** It was bounded — Lockdown holds, funds
route to Recovery, nothing is stolen — and it was documented. Rejected because the trigger is not
an attack; it is a retry, which is the expected behaviour of the person the duress path exists to
protect, and because the fix grants an attacker nothing beyond `SEC-21`'s "censor, selectively
deliver" power.

**A deterministic tiebreak** — lowest commitment id, earliest `first_seen`, any total order over
each node's confirmed set. Rejected because the sets differ, not only the order within them. A
node cannot select an Escape it never saw, and a rule that assumes it can produces the same split
with a different label.

**Converge the sets first** — gossip confirmed Escape ids between nodes before selecting.
Rejected on `NCH-1` and `NCH-3`: the channel carries signatures and assembly and never policy, and
a peer's "I confirmed this Escape" is exactly the kind of assertion no node may act on. It would
also add a round trip on the path whose latency `DUR-15` already declines to bound.

**Let the coordinator name the Escape to fire.** Rejected on `DOM-2`: the coordinator is hostile
from the wrench, and this is the moment after it.
