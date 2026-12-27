# Protocol v2: one Escape, no claw-back, two-tier silence

Status: accepted 2026-12-16 by the specification owner; decision 8 accepted 2026-12-17 by the
specification owner (`bps-vkoc`). It amends decisions 2–4 of `ADR-0016`, decisions 1–3 of
`ADR-0022`, the silence scope of `ADR-0012`, decision 6 (and its 2026-10-26 re-registration
addendum) of `ADR-0026`, and the recovery-lock rule of `CHN-4` and `OPR-78`. Every other ADR
decision stands.

Protocol v1 (schema revision `4`) reached a size at which its rules were hard to review and its
proofs harder. Its formal layer was 84,460 lines of Lean. Two features accounted for much of that:
the escape fee ladder, which turned one Escape into several signed transactions with their own
selection, release and storage rules, and the claw-back, a third request kind with its own handler.
Protocol v2 removes both, states what silence is proved and what is only measured, and closes a
recovery lock of zero length. Its numeric schema revision is `5`.

## Decisions

**1. No fee ladder** (`D-V2-1`, amends `ADR-0016` decisions 2–4). A Spend carries exactly one Escape:
`nVersion = 2`, `nLockTime = 0`, `nSequence = 0xfffffffd` on every input. There are no rungs, no
release cursor, no per-pass rung quota and no store keyed by variant, and `escape_bumps` and
`escape_bump_max_fee_pct` are gone from the wire and the manifest. `ADR-0016` decision 1, that the
Operator approves exactly two transactions per Spend, now holds for every vault.

When the Escape's own fee is too low to relay at `T`, the fee comes from a child the escape wallet
pays for. A finalizer hands the exact finalized parent to an authenticated escape-operator session
(`ExportEscapeParent`, `DUR-38`), and that operator submits parent and child as one package
(`OPR-86`). `DUR-37` owns the fee evidence for both delivery forms. The federation never submits a
below-floor parent alone.

**2. No claw-back** (`D-V2-2`, amends `ADR-0022` decisions 1–3). The request kinds are Spend and
Refresh. `CHN-32` still says "A SpendRequest whose spend is any class other than hot MUST be
refused", so the mandatory Escape inside a Spend is the only transaction that pays the escape wallet.
To stop a pending Hot spend, the Operator submits a Spend under the Duress PIN (`OPS-74`). That
freeze is terminal.

**3. Two-tier reasonable silence** (`D-V2-3`, amends `ADR-0012` and the scope of `DUR-1`). Tier 1 is
proved by `S25.law1` and `S25.law1Adaptive`. Take two initialized federations with nodes pairwise
related by `S25.ordinaryPinTwin`, driven by the same schedule or adaptive observer. Their semantic
observations are equal while both runs' `crossedCutoff` is false. `DUR-1` owns the observation
classes and the cutoff.
Tier 2 is engineering and measurement: memory wipes, Argon2id work that does not depend on which PIN
matched, channel payloads padded to fixed shapes (`NCH-43`), and the timing experiment of `F22`.
No theorem covers Tier 2, and no Tier 2 result may be cited as if one did. `DUR-1` holds the scope.

**4. A canonical recovery lock** (`D-V2-4`, amends `CHN-4` and `OPR-78`). The lock is
`0x00400000 | units` with no other bit set and `1 ≤ units ≤ 65535`. The default stays `4224679`.
`older(4194304)` carries no units, so the recovery branch opens at once; revision `4` accepted it.

**5. Schema revision `5`, with no upgrade in place.** The manifest, the coordinator request, the
endorsement and the channel envelope all carry revision `5`, and a node refuses any other. A live
revision `4` vault stays on its sealed profile (`ADR-0005`). Cold Recovery tools keep the parser that
reads older artifacts.

**6. A lock-free poison latch.** `DUR-9` says "That path, `poisonLatch`, sets the volatile poison and
Lockdown latches and waits for no persistence." The boundary is its return: after it, the node begins
no signing, no partial authorization and no handoff. A handoff that completed earlier is not
recalled. The RAM latch is set before the persistent write (`STO-4`).

**7. One formal layer, `S25Core`.** The rules are one executable step function in
`tools/formal/S25Core/`. `S25Proofs` proves six system laws about it, and `S25Exhibits` executes
named cases. `docs/research/proof-boundaries.md` states each law with its premises. `ADR-0023` still
governs: a formalized clause's home is its declaration, and a proof is not conformance.

**8. No re-registration of a collected Spend commitment** (`D-V2-5`, amends `ADR-0026` decision 6
and its 2026-10-26 re-registration addendum). Once this process has accepted a Spend commitment and
its pair has left the registry, a fresh request carrying that same spend commitment is refused
rather than admitted as a replacement pair. `SPN-32` says "So MUST a spend commitment this process
has already accepted and whose pair is no longer resident: a removed Hold is never revived, and the
owner composes a new spend with a new expiry", refusing `PSBT_INCONSISTENT` / `candidate_identity`.
Exact replay is unchanged: `SPN-23` says "a request whose acceptance key — the spend commitment and
bytes, and the Escape commitment and bytes — matches an acceptance key the replay log retains for
that commitment (`SPN-24`) returns the commitment's first `Accepted` on this node verbatim,
re-applies its schedule, records its own intent (`DUR-4`), and re-stages" without reviving the
removed pair. `S25.NodeState.registerSpend` enforces this against retained accepted Hot
commitments. `ADR-0026` decision 6's HotClock Hold check (`SPN-38`, `POL-18`) stands unchanged.

## Consequences

- A whole vault has no non-terminal route to the escape wallet or to a new vault. `ADR-0022`'s
  claw-back was that route. What remains is budgeted Hot spends, the terminal Duress-PIN Escape and
  cold Recovery after maturity. `F71` holds the question.
- At `MAN-7`'s default timings the interval in which a parent may be exported is empty, so a CPFP
  Escape cannot leave the federation as one. `F72` holds it. `F73` holds how the escape-operator
  session is configured and who holds it.
- The Operator who is not under coercion has no reversible way to stop a pending Hot spend.
- A spend commitment a process has accepted is never registered again once its pair has left the
  registry (`SPN-32`, decision 8, amending `ADR-0026` decision 6). Revision `4` allowed it.
- The fee cap now runs before the per-transaction Hot cap (`POL-6`), so a spend that breaks both is
  refused `FEE_EXCEEDS_CAP`, which does not stage.
- The identifiers of the removed rules are withdrawn (`docs/requirement-conventions.md`, *Withdrawn identifiers*) and are
  never reused.
- Protocol v1 is preserved at one commit, and `docs/archive/v1-protocol-rev4.md` says how to check
  it. `ADR-0001` to `ADR-0029` keep their text. Where one describes the ladder, the claw-back or a
  `BtcPolicy` declaration, it describes v1.

This decision does not open the multi-host transport that `OPS-51` holds (`F37`), the rollout to
signet, or any use of real funds. Each needs its own approval.

## Alternatives rejected

- **Keep the ladder as an opt-in, default zero.** The default vault then pays for rules it never
  runs: every store, quota, selection rule and proof still has to admit more than one variant. A
  ladder also fixes its highest fee at signing time, and a child does not.
- **Keep the claw-back for rotation.** It needs its own handler, replay rules, display and
  proofs, plus an answer for every case in which a PIN-less sweep races a Hot spend. Without it
  rotation has no route of its own, which `F71` states.
- **Claim that timing and memory are silent.** No model here measures either. A theorem over semantic
  observations beside a separately reported measurement says what each one supports.
- **Accept a zero-unit recovery lock with a warning.** The recovery keys would then be able to spend
  at any time, which is a different vault.
- **Keep revision 4's re-registration of a collected Spend commitment.** Allowing a fresh request
  to re-register an already-accepted spend commitment after collection reopens the replacement-pair
  response-bound edge cases `ADR-0026`'s 2026-10-26 addendum had to carve out, while composing a
  new spend with a fresh expiry handles legitimate retries cleanly.
