# The fee cap is a bug guard, not a security control

> **Amended 2026-12-20 by the specification owner (bead `bps-mwwj`).** A Hot spend's miner fee now
> counts against the Hot budget: `POL-11` caps a hot-class member's outflow plus its fee, and
> `POL-16` books that sum against the window. The 10% cap below stays what this record says it is,
> a bug guard. What changes is the claim that the burn defence for Hot spends rests on the Hold and
> the PIN alone: a holder of the normal PIN, or a coordinator compromised before the wrench, could
> pay up to a tenth of every Hot input to miners outside the budget, and the budget now bounds that
> share too. The historical reasoning below is kept as it was written.

Every transaction — all classes, including escape sweeps — is subject to a single generous cap: fee ≤ 10% of total input value (`max_fee_pct = 10`). There are no per-class fee caps and no tight absolute cap.

A reviewer would expect a vault to cap fees tightly, because the fee is an implicit output the allowlist cannot see (burn-to-miners theft). We deliberately don't: that attack requires getting transactions signed instantly and invisibly, and the design closes those elsewhere — the Hold makes hot-class spends visible for ~24h before signing, the mandatory PIN means a stolen user key alone cannot submit anything, and an escape-class burn is one-shot (after a single ≤10% fee, the whole vault sits in the cold escape wallet). The cap that remains exists to catch fee-calculation bugs and fat-fingered feerates, and is sized so it can never refuse a legitimate panic-priced escape sweep.

> **Correction per [ADR-0012](0012-model-b-spend-and-duress-architecture.md) (refresh section) + [ADR-0013](0013-concrete-protocol-schemas.md) §6:** the "Hold + mandatory PIN carry the burn defense" rationale is FALSE for the **REFRESH class**, which is pin-less AND has no Hold — so neither guard applies to it. The refresh class therefore needs its own bounds: a **minimum refresh interval** and a **tight refresh-specific fee cap** (a normal feerate, *not* 10%). The 10% cap remains only for **hot-class** spends, which do have the Hold.
