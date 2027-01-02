# 12 — Security requirements

Normative. The threat model, the load-bearing invariants, and the residual risks, each stated
as a requirement or as an explicitly accepted residual. This document cites the rule that
implements each property rather than restating it; where a sentence here and one in the owning
document disagree, the owning document is right and the disagreement is a defect to record.

## What is protected

**SEC-1** The protected asset is the coins, and the protected property is: **a spend happens only
when the user genuinely wants it, and a spend the user does not want can be stopped before it
settles — including when the user is being physically coerced.** No theorem carries this. Secondary
assets are the node signing keys, the two PIN digests, the coordinator auth key, and the escape and
recovery keys. The node keys and the PIN digests exist only in each guardian's memory (`MAN-15`).

## Adversaries

**SEC-2** The design MUST hold against each adversary below to the stated extent, and an
implementation MUST NOT claim more. The tables here and in `SEC-54` name the laws of the formal
layer. Each law is about the model and holds under its premises only; Bitcoin consensus and mempool,
cryptography, JSON and PSBT parsing, wall-clock honesty, the network and the operating system are
outside every theorem. A cell, or a part of one, that names no law is an argument, not a theorem.

- `S25.law1`, silence: `SEC-10` owns its scope and premises.
- `S25.law2`, freeze: for every step from a reachable node state, Lockdown, poison and the arm are
  sticky; an armed node emits no effect that authorizes a Hot transaction; a poisoned node emits no
  effect at all. It does not recall a signature that already left.
- `S25.law3`, authority: take any run and any transaction with a destination that is neither the
  vault nor the escape wallet. If no Normal opening at an honest node covers one of its input
  signing messages, then no set of `t` distinct signers is counted for it on any input, and no node
  hands it off with its exact input facts; a step that leaves the node armed is no Normal opening.
  It takes a positive threshold, at least one input with one fact for each, every node using the
  same signing-message function, and no other transaction having one of its signing messages at the
  same input. A counted signer is a compromised node's key or a signature an honest node exposed;
  the model compromises fewer than `t` keys, and signature unforgeability is an assumption.
- `S25.law4`, Escape: every Escape handoff from a reachable state has escape class, passes the
  coverage check on that step's chain view and retained history, and carries for every input exactly
  `t` verifying witnesses from distinct signers in descriptor order. See `DUR-28` for the
  eligibility and final handoff checks. Confirmation is outside the theorem.
- `S25.law5`, Hot bound: `POL-20` owns its formula and premises. It counts commitments charged at
  honest nodes. It is not a bound on confirmed outflow, and a node restart loses its ledger.
- `S25.law6`, witness: every transaction a reachable node authorizes or hands off was accepted by
  that node earlier and carries the user's valid signature on every input.

| # | adversary | holds | the design's answer |
|---|---|---|---|
| A1 | remote attacker or malware on the coordinator, pre-wrench | the relay, network position | a trust failure, not an adversary the design defeats: it can read the normal PIN and nullify duress (`SEC-42`); node validation still bounds what it can authorize (`S25.law5`, `S25.law6`), and it holds no federation key |
| A2 | thief with the user key | the key, no PIN, subject to `SEC-10`'s "digest premise" | cannot produce a valid request (`SPN-18`); the allowlist and Hot budget bound anything that does pass (`S25.law5`) |
| A3 | thief with the user key and the normal PIN | both | bounded, not prevented: allowlist, per-transaction cap, velocity window (`POL-16`–`POL-20`, `S25.law5`), and the Hold, which every Hot effect waits out (`S25.eligibleHotMature`, `S25.hotEffectsMature`), gives the user a window for the second-PIN freeze (`OPS-74`). That enough honest nodes freeze in time is an argument (`DUR-8`). The freeze is terminal for the vault, and the Hold has no positive minimum (`OPS-13`) |
| A4 | coercion — the wrench, on a coordinator holding "no history of the normal PIN" (`DOM-2`), subject to `SEC-10`'s "release-history premise" and "digest premise", with no record of either PIN from any source (`DUR-1`) | the user, and everything they know | Tier 1 gives equal semantic observations in the paired runs with `crossedCutoff` false in both, under `SEC-10` (`S25.law1`); Tier 2 has no theorem. The arm, deadline and Escape are governed by `DUR-5`, `DUR-7` and `DUR-28`. A wrench that begins mid-spend is covered by `SEC-42` (`SEC-54` row 17) |
| A5 | `c < t` compromised nodes | up to `t − 1` keys | cannot reach quorum for a spend no honest node opened under the normal PIN (`S25.law3`); the Hot bound is stated for `c < t` (`POL-20`, `S25.law5`); silence is NOT claimed against them (`SEC-10`) |
| A6 | `≥ t` compromised nodes plus the user key | a quorum and the key | **out of scope — this breaks the vault.** The threshold is the boundary |
| A7 | coordinator-auth-key thief | user key, PIN, and the auth key | can feed one node directly and let propagation arm the federation; bounded by allowlist, Hot budget and Hold (`S25.law5`, `S25.eligibleHotMature`); visible on every node's `/pending` (`API-21`) |
| A8 | chain-level adversary | miners, mempool, fee market | cannot steal; can delay: fee spikes, censorship and reorgs are met by re-broadcast, reorg handling and, on a test network alone, a child from the escape wallet (`OPR-86`, `MAN-42`), and every failure degrades to frozen funds and Recovery |
| A9 | supply chain | a dependency or the build | bounded by a small dependency set and a written policy (`OPS-46`); weakly defended (`SEC-46`) |

## The compromise-and-loss matrix

**SEC-54** `SEC-2` names adversaries by what they hold. This matrix names the outcome for every
combination of what the attacker holds and what the Operator still holds, so that a decision about
any path — a new pin-less class, a changed sweep rule — is made against the cells it moves rather
than against a story. The secrets are `DOM-10`'s: the **user key** `U`, the **coordinator
credential** `C`, a **node quorum** `N` (`t` node keys) or fewer `n<t`, **two recovery keys** `R`,
**escape-wallet signing authority** `E`, the **normal PIN** `P` and the **duress PIN** `D`. `E`
means spending authority under the supplied escape descriptor, including access through usable
backups; copies of one key count once. Losing the Operator's `E` does not imply that nobody retains
`E`. A law named in a cell is `SEC-2`'s, under the premises stated there.

The numeric threshold formulas apply only to a `k`-of-`m` escape wallet: `E` then means access to at
least `k` of its `m` distinct keys, and losing `E` means retaining fewer than `k` keys: more than `m
− k` keys and all their usable backups are lost. Fewer compromised keys do not give the attacker
`E`; losing at most `m − k` keys does not remove the Operator's `E`. These are escape threshold
variables, unrelated to the federation's `t` and `n`. `DOM-11` forbids `k = 1`. The rows still say what
follows from a wallet that breaks it.
For other descriptor policies, the set makes no threshold-based coercion, custody or loss claim.
Authority follows the supplied descriptor, including any non-key spending conditions; it is not
inferred from a count of keys. This notation describes the supplied wallet, not an additional escape
spending policy. "Attacker" is anyone acting against the Operator's wishes, the coercer included;
the coordinator host pre-wrench (`SEC-42`, `SEC-43`) holds `C`, reads `P` when it is entered, and
holds `U` while the user key is software. The PIN digests have no letter: they exist only in each
guardian's memory under `MAN-21`: “Both MUST be held in locked memory and MUST NOT be written
anywhere.” The standing requirement on PIN reuse is `OPS-73`: “An Operator's vaults MUST NOT
share either PIN, in either role, with one another”. A coercer who holds a copy anyway, or can test the PIN in another
vault that enrolled it anyway, can test the PIN offered before relaying it and withhold a duress
request, and once it has the normal PIN it nullifies duress as in row 8; silence is not claimed
against it (`SEC-10`). A coercer who holds a record of either PIN from any source can compare the
PIN offered with it in the same way (`DUR-1`). Rows 1 and 4 assume `SEC-10`'s "digest premise",
under which the thief holds no copy of either PIN digest. `SEC-10` says a holder of one "can test
offline whether a PIN it holds is the one enrolled in that digest's role", so it can search the copy
for that PIN; a thief who finds the normal PIN holds row 2's `U` `P`, and one who finds the duress
PIN holds row 4's `U` `D`.

The escape-operator credential (`MAN-42`, `DOM-10`) and the vault's read credential (`API-27`) also
have no matrix letter (`ADR-0031`). Neither signs a transaction or authorizes a spend, so neither
moves any row toward Theft or Loss: leaking the escape-operator credential allows an attacker to
answer as the escape operator and withhold the child, which is Denial (`DUR-38`, `SEC-34`), and
leaking the read credential grants read-only polling of `/pending`, `/events` and `/healthz`
(`SEC-20`).

Outcomes are exactly five words. **Nothing**: no valid request exists. **Bounded**: hot spends
inside the allowlist and Hot budget, which the Operator can stop inside the Hold with the second-PIN
freeze, at the cost of the vault and under `OPS-74`'s quorum condition and limits, for which no theorem establishes that a submission creates the required armed cohort. The
admission bound in Bounded uses the cohort and ledger premises of `POL-20`. Its maturity
claim takes a Hot candidate whose `eligible` check returns true (`S25.eligibleHotMature`). **Denial**: the coins reach the escape wallet or Recovery, under the
Operator's keys, later than wanted. **Theft**: coins reach a wallet the attacker controls. **Loss**:
coins reach a wallet nobody can spend. An Operator loss row is the exit that remains.

Recovery exclusivity and permanent loss are assessed per coin from a payment freeze or each node's
Lockdown, treating the stated key losses as permanent. They apply only when no already-signed
payment, in-flight Escape, user-signed refresh, or other permitted Normal-path spend can still move
that coin. Include later signing by an unlocked quorum with the required credentials (`DUR-11`,
`SPN-43`–`SPN-49`). Loss of `U` prevents fresh user signatures, not completion of earlier
user-signed transactions (`CHN-9`, `CHN-12`, `API-11`). A possible spend, including Recovery,
guarantees neither broadcast nor confirmation.

The combination rule: a cell's outcome is the worse of its attacker row and its loss row, ordered
Nothing < Denial < Bounded < Theft < Loss, except where a row below names the combination, and
undefined where the loss removes the attacker row's own defence. A lost `C` removes row 2's request
entirely (Nothing, then Recovery). A lost `D` removes Bounded's freeze, so the allowlist, the caps,
the window and the Hold are all that is left against a row-2 thief before Recovery matures, and no
quantified funds-loss rate is specified here (`POL-20`). Loss of the Operator's `E` leaves the
freeze able to stop Hot release, but the sweep it arms pays a wallet the Operator cannot spend. A
lost `U` removes fresh user signatures for row 14's refresh, not completion of earlier user-signed
refreshes; subject to the per-coin condition above, each remaining coin matures into the attacker's
reach. Loss at the escape destination requires that nobody retains `E`: if the attacker retains `E`,
a sweep is Theft even when the Operator has lost `E`. The decisions and their amendments are
recorded in `ADR-0021` and `ADR-0030`.

| # | attacker holds | Operator still holds | outcome today | where it is enforced | status |
|---|---|---|---|---|---|
| 1 | `U`, no PIN, subject to `SEC-10`'s "digest premise" | everything | Nothing | `SPN-18`: no PIN, no valid request | settled (`A2`) |
| 2 | `U` `P` | `D` `E` `C` `N` `R` | Bounded (`S25.law5`, `S25.eligibleHotMature`); the Operator's stop is the second-PIN freeze, whose blocking cohort is an argument (`DUR-8`) and which turns the rest of the vault into row 4's Denial | `POL-16`–`POL-20`, `OPS-74`, `OPS-19` | settled (`A3`); the stop is terminal since `ADR-0030` |
| 3 | `U` `P` `C` | `D` `E` `N` `R` | Bounded (`S25.law5`, `S25.eligibleHotMature`); the request reaches nodes directly and is visible on every `/pending` | `API-21`, `OPS-19` | settled (`A7`) |
| 4 | `U` `D` | `E` `N` `R` | Denial: an Escape handed off from a reachable state has escape class (`S25.law4`). If it confirms, it pays the escape wallet held by the Operator. A holder of `U` `P` `D` can send `P`, which is row 2 | `DUR-2`, `CHN-14` | settled |
| 5 | `U` + any PIN + `E` | `N` `R` | with `D`, **Theft**: a duress sweep pays the attacker's escape wallet. With `P` alone, row 2's Bounded until a sweep fires, the Operator's own freeze included; that sweep is then **Theft** | `OPS-60`, `ADR-0003` | settled: `E` custody is the whole defence |
| 6 | `U` `C` `E`, no PIN | `P` `D` `N` `R` | Denial: without a PIN only a refresh is valid, and a refresh pays the vault. The attacker can restart coins' Recovery locks, spend refresh fees from the vault and exhaust history (`SEC-21`). `E` gives nothing until a sweep fires, the Operator's own freeze included; that sweep is **Theft** | `SPN-18`, `SPN-43`–`SPN-49`, `OPS-60` | decided 2026-12-16 (`ADR-0030`): no pin-less request pays the escape wallet |
| 7 | `C` alone, or `C` + `n<t` | `U` `P` `D` `E` `R` | Nothing for fresh user-signing authority. Denial of fresh signing is possible under `SEC-21`'s “remaining lifetime history through fresh pin-less requests” conditions. Earlier signed material can commit history even when later checks refuse node signing | `STO-7` says “Commit the charge as soon as that verification succeeds”. `SPN-43` says “only as a RefreshRequest, pin-less” | availability residual |
| 8 | coordinator host pre-wrench (`C`, reads `P`, `U` while software) | `D` `E` `R` | Bounded theft: hot spends under the same admission bound as row 2 (`S25.law5`), and duress is nullified by PIN substitution, a second-PIN freeze sent through that host included | `SEC-42`, `SEC-43`, `ADR-0015`; `SEC-21` adds “remaining lifetime history through fresh pin-less requests” where the coordinator already holds valid user-signed material | settled, conditional theft |
| 9 | the wrench, on a coordinator holding "no history of the normal PIN" (`DOM-2`), subject to `SEC-10`'s "release-history premise" and "digest premise", with no record of either PIN from any source (`DUR-1`): the user, `U` `P` `D` `C` | `E` out of the coercer's reach, `N` `R` | Denial: Tier 1 gives equal semantic observations in the paired runs with `crossedCutoff` false in both, under `SEC-10` (`S25.law1`). A step from a reachable armed state emits no new Hot authority (`S25.law2`). An Escape handoff from reachable state has escape class (`S25.law4`), and pays the escape wallet if it confirms. Lockdown follows under `DUR-7` | `05`, `SEC-8`; `SEC-21` adds “remaining lifetime history through fresh pin-less requests” where the coordinator already holds valid user-signed material | settled (`A4`) |
| 10 | the wrench reaching `E` too (for a `k`-of-`m` escape wallet, at least `k` distinct keys, including access through usable backups) | `N` `R` | **Theft**, when the sweep fires at `T`; against this coercer duress buys nothing and the set claims nothing | `OPS-60`, `ADR-0003`, `ADR-0037` | amended 2027-01-01: `OPS-60` requires that "a coercer holding the user cannot move the coins of the escape wallet before its lock ends", so the theft waits for that lock; the failure-domain check is `OPS-33`; physical custody remains unverifiable |
| 11 | `n<t` node keys, with or without `U` `P` | the rest | Nothing beyond row 2's Bounded (`S25.law5`); no quorum for a spend no honest node opened under the normal PIN (`S25.law3`); silence not claimed against a node the attacker controls, which sees the PIN, or a holder of a PIN-digest copy (`SEC-10`); a copy of the keys that runs no node is inside `DUR-1`'s claim when the attacker also holds no record of either PIN from any source | `POL-20`, `SEC-10`, `DUR-1` | settled (`A5`); silence boundary for a copied key stated 2026-10-21 |
| 12 | `N` (a quorum) without `U` | `U` `P` `D` `E` `R` | Nothing: the Normal path needs the user signature | `CHN-1`, `CHN-11` | settled |
| 13 | `N` `U` | — | out of scope: the threshold is the boundary | `SEC-2` | settled (`A6`) |
| 14 | `R` (two recovery keys) | everything else | **Theft of every coin whose timelock has matured**; only refresh keeps a coin young, and Lockdown ends new refresh signing at locked nodes. Subject to the per-coin condition above, after Lockdown the recovery holders are the sole custody of every straggler the sweep left in the vault, until that coin's own timelock matures, counted from its confirmation (`CHN-4`), with only `OPS-3`'s alert against them | `SEC-35`, `OPS-26`, `OPS-33` | decided 2026-09-14: settled as is. Refresh cadence, `OPS-33`'s failure-domain rule and the alert are the defence; no stronger custody rule, because the holders must stay reachable for `OPS-60`'s drill, and a custody plan is judged against the post-Lockdown sentence, not against "a backstop" |
| 15 | miners, mempool, fee market | everything | Denial: delay, then Recovery | `SEC-38`, `A8` | settled |
| L1 | — | lost `U` | Recovery after each coin matures | `OPS-26` | settled |
| L2 | — | lost `C` and its backup | Normal path bricked; Recovery | `SEC-36`, `OPS-20` | settled |
| L3 | — | lost the node quorum (more than `n − t` nodes dead) | Recovery | `DUR-18`, `OPS-26` | settled |
| L4 | — | forgot `P` | Fresh normal-PIN Hot spend is unavailable. The exits are the terminal duress-PIN Escape, after which the escape wallet funds a successor, and Recovery after each coin matures | `OPS-30`, `OPS-26` | decided 2026-12-16 (`ADR-0030`); a non-terminal whole-vault exit is open as `F71` |
| L5 | — | forgot `D`, or both PINs | The duress path and the second-PIN freeze are unavailable until rotation. With `P`, Hot spends inside the budget still reach allowlisted destinations; every other coin, and every coin when both PINs are gone, waits for Recovery | `OPS-30`, `OPS-26` | decided 2026-12-16 (`ADR-0030`); a non-terminal whole-vault exit is open as `F71` |
| L6 | — | lost `E`, nobody else retains `E`, and a sweep fires (for a `k`-of-`m` escape wallet, more than `m − k` keys and all their usable backups are lost) | **Loss**: the coins sit in a wallet nobody can spend, and no node can tell a live escape wallet from a dead one | `OPS-60`, `OPS-61` | decided 2026-09-14, scope amended 2026-10-06: the custody drill is the whole defence; the protocol adds nothing, since a proof of possession at seal time says nothing about a backup a year later |
| L7 | — | lost two of the three `R` | no Recovery; subject to the per-coin condition above, vault coins stranded after any freeze or Lockdown are permanently lost, while coins a sweep reached under a retained `E` stay spendable | `OPS-33`, `OPS-26`, `OPS-30` | decided 2026-09-14: the custody drill is the defence, and one lost recovery key is a rotation trigger (`OPS-30`) while the Normal path still works, as a dead node is (`OPS-5`) |
| L8 | — | lost the descriptor backup | Recovery cannot be composed; the coins are unspendable once the federation is gone | `OPS-23` | settled: the backup is promiscuous by design |
| 16 | a later coercer holds coordinator history carrying an encoding left by a compromised node release, without earlier control of the coordinator or present control of a node | remaining keys and PINs | silence is not claimed for PINs entered while that release ran; at the wrench, holding the user, `U` `P` `D` `C`, with `E` out of the coercer's reach: at worst Bounded theft, as in row 8 (`S25.law5`). Where that history gives the coercer the normal PIN, it substitutes it, so the Escape never arms and no node locks down, and the coerced hot spend completes after the Hold, up to the budget; where it gives only the duress PIN, the coercer can test the PIN offered before relaying it and withhold a duress request, and once it has the normal PIN it nullifies duress as in row 8. Other holdings follow the applicable attacker and loss rows | `SEC-10` ("release-history premise"); `OPS-30` ("sweeps FIRST and builds the successor after"); `POL-20`; `SEC-21` adds “remaining lifetime history through fresh pin-less requests” where the coordinator already holds valid user-signed material | decided 2026-10-05: accepted boundary (`ADR-0021`); fund outcome decided 2026-10-21: conditional theft accepted, a case `SEC-42` does not count (`ADR-0021`) |
| 17 | the wrench beginning mid-spend, on a coordinator holding the normal PIN in RAM (`SEC-42`): the user, `U` `P` `D` `C` | `E` out of the coercer's reach, `N` `R` | Bounded theft, as in row 8 (`S25.law5`): the coordinator substitutes the normal PIN it holds, so the Escape never arms and no node locks down, and the coerced hot spend completes after the Hold, up to the budget; silence is not claimed against it (`SEC-10`) | `SEC-42`, `POL-20`, `SEC-10`; `SEC-21` adds “remaining lifetime history through fresh pin-less requests” where the coordinator already holds valid user-signed material | settled, conditional theft: `SEC-42` counts "a wrench that begins mid-spend while the normal PIN is in RAM" among the histories of a coordinator compromised before the wrench |

The attackers in rows 3 and 6 hold both `U` and `C` and can also use `SEC-21`'s “remaining lifetime
history through fresh pin-less requests” route. Each charge requires the earlier gates and principal
signature verification. Signing also requires the later role and policy checks.

## Trust boundaries

**SEC-3** **User to coordinator.** The coordinator is trusted before the wrench and hostile from it
(`DOM-2`). Its signature proves only "this vault's coordinator authored this request", never that
the request is legitimate. It MUST NOT persist the PIN (`DOM-4`), MUST hold it in RAM only, and MUST
never log it anywhere; the day a request is logged "for debugging", PIN substitution comes back.

**SEC-4** **Coordinator to node** is the hard boundary. Every node re-runs every gate in `SPN-5`'s
order and never signs because it was told to (`NCH-3`). Every transaction a reachable node
authorizes or hands off was accepted by that node earlier (`S25.law6`).

**SEC-5** **Node to node.** A peer is transport. Authority is cryptographic, rooted in the sealed
manifest: envelope signatures by endorsed channel keys (`NCH-5`, `NCH-11`), partials verified
against recomputed sighashes (`NCH-24`).

**SEC-6** **Node to chain.** Each node runs its own backend and is its own watchtower; a node that
cannot read the chain fails closed (`WTC-1`). For watchtower startup coverage, `WTC-13` says
"A spend confirmed before the start height raises no alert on startup." No theorem carries alert coverage.

**SEC-7** **The ceremony** is trusted (`MAN-37`). "Trusted until the wrench" describes the
operating coordinator, not the setup tool.

## Load-bearing invariants

Each is enforced by code, not convention; each is what a reviewer should try hardest to break.

**SEC-8** **SILENCE** (`DUR-1`). Before the horizon `T`, a duress ceremony is identical to a normal
one in every semantic observation a node emits (`S25.law1`, under the scope and premises of
`SEC-10`), and its physical side channels are engineered and measured, not proved. Break it and the
wrench attacker learns the duress PIN was used and escalates. This is the invariant most easily lost
to an innocuous new field or endpoint.

**SEC-9** **Signer/partial coupling and the release gate** (`DUR-8`). A new partial may leave only
through the release gate, after its role's release checks and exact-row authorization (`DUR-29`).
Automatic Escape release checks coverage and ancestry as ordered by `DUR-21`, and the fee evidence
of `DUR-37`. Ordinary Hot release uses its own current prevout evidence and release authority under
`DUR-8`, `SPN-38` and `DUR-29`. The `WTC-24` ancestry walk for Hot runs at assembly under `SPN-39`,
after share release can already have occurred. Refresh uses its applicable ordinary release checks
(`DUR-29`) and applicable replacement treatment at assembly (`WTC-25`). An honest partial is usable
authority. A recipient with the exact user signatures and valid partials from `t` distinct node
signers on every input of the exact transaction can assemble its Normal witness, including when a
releasing node would refuse assembly. A set of `t − 1` compromised peers with their valid partials
on every input can complete that quorum with one more valid partial from a different signer on each
input. `S25.law3` excludes a counted quorum, under the premises listed in `SEC-2`, only for a
transaction that no honest node opened under the normal PIN. `ADR-0010` keeps shares and
finalization off the coordinator's interface. `DUR-29` says “A recipient with enough authority can
use the earlier signature.” The ordinary Hot split between release and assembly is exercised in
`CNF-29` and `CNF-93`.

**SEC-10** The **scope of SILENCE** MUST be stated wherever it is claimed: silence against a
coordinator that turns hostile at the wrench, before the horizon `T`, in two tiers.

**Tier 1** is equality of every semantic observation: response code, detail and body fields,
`/pending`, `/healthz` but for the fields that `API-20` excepts, `/events` alert kinds, message kinds,
destinations and lengths, and the order of effects. `S25.law1` proves it. Take two federations whose nodes are pairwise related by
`S25.ordinaryPinTwin` (same policy, keys and limits; the Normal and Duress verdicts of every PIN
swapped, an invalid PIN invalid in both) and run them on the same schedule. They give equal
`observations` whenever neither run's `crossedCutoff` is set, which happens at the first step whose
acting node, entering or leaving it, is armed with its time at or past `T` (`DUR-1`). Past that step
nothing is claimed. `S25.law1Adaptive` is the same for an observer that chooses each next action
from what it has seen, for any number of steps. Clock, chain, transport and peer inputs are part of
the shared schedule.

**Tier 2** is engineering and measurement: memory wiping (`STO-11`), constant-work PIN evaluation
(`SEC-23`), fixed padding (`NCH-21`) and the timing experiment of `F22`. Bytes on the wire, time,
memory and lock counts belong here. They remain the implementation's duty in full under `DUR-1`. No
theorem carries Tier 2: it MUST be reported as engineered and as measured, never as proved equality.
End-to-end timing has no hard gate (`SEC-47`).

Application of both tiers is subject to two premises that no theorem establishes. The
**release-history premise** of this scope is that no node has run a compromised release while the
current PINs were in use. This covers their lifetime, not just the moment of coercion: an earlier
compromised release can leave an encoding of a PIN on an otherwise honest coordinator for a later
coercer to read. The party that compromised the release and the later coercer need not communicate
or be the same party. It is not a claim that no adversary can learn the PIN class: a compromised
node sees the PIN in plaintext, a coordinator compromised before the wrench reads and substitutes
it, a holder of a copy of either PIN digest can test offline whether a PIN it holds is the one
enrolled in that digest's role, and a holder of a record of either PIN from any source can compare
it with the PIN offered at the wrench (`DUR-1`). Its **digest premise** is that the adversary holds
no copy of either PIN digest and that neither PIN is enrolled in another vault, in either role. A
digest of a PIN enrolled in another vault is such a copy, whatever its salt, since `OPS-35` says
"each digest checks a PIN against its enrolled role in one Argon2 evaluation"; and whoever holds
that vault's coordinator auth key, a coordinator serving both vaults included, can test the PIN
against that vault's running nodes without coins: a request carrying a PIN not enrolled there is
refused `BAD_PIN` (`SPN-18`) before any coin is fetched (`SPN-5`), and a staged one carrying that
vault's duress PIN, accepted or refused, arms it once its holder set reaches `t` (`DUR-4`, `DUR-5`),
so it locks down at `T` (`DUR-7`). `OPS-30` forbids such enrolment for a rotation's successor,
`OPS-34` for a rollout stage's vaults and `OPS-73` for every pair of an Operator's vaults, and no
artifact holds a digest (`MAN-21`); these rules do not establish the premise. The claim does not
reach a copy read out of a guardian's memory: through provider access to a running host (`SEC-28`),
or by a compromised node, which sees the PIN anyway.

**SEC-11** **Unconditional Lockdown at `T`** (`DUR-7`), as a decision and never as a latency
(`DUR-15`). A deadline tick at or past the cutoff latches Lockdown, by definition of the tick
(`S25.tickLocks`), and `S25.law2` proves that the latch is sticky for every step from a reachable
node state. Neither says when a tick runs. Break it and duress becomes survivable for the attacker.

**SEC-12** **Determinism on equal applicable inputs** (`OVR-9`, `POL-1`). Honest nodes need not
supply equal relay-fee readings, mempool views, retained histories or admissibility results, so
equal tips alone do not promise equal decisions. Sweep progress takes a quorum of eligible exact
shares on one Escape (`DUR-28`) and the later checks of `SPN-39`. `SEC-21` records the short-quorum
residual.

**SEC-13** **Escape-key independence**: `DOM-11` requires "Each escape key MUST be generated
independently on a device that holds no other vault role"; the check is `MAN-28`. A breach that
gives the coercer `E` turns the sweep into theft; `SEC-54` defines it as "spending authority under
the supplied escape descriptor". Independence is required per key even when that key alone does not
give spending authority.

**SEC-14** **Policy purity** (`POL-1`). Break it and refusals stop being deterministic.

**SEC-15** **Fail closed** (`OVR-10`, `DUR-9`, `STO-10`). Every unknown, error or degraded state
refuses or locks down; funds route to Recovery rather than moving. A poisoned commit latches
Lockdown, by definition of the step (`S25.poisonLocks`), and `S25.law2` proves that a poisoned node
emits no effect, for every step from a reachable node state. No theorem carries the rest.

## Surfaces

**SEC-16** `/sign` is the main gate and its order is `SPN-5`. `S25.Exhibits.gateColumnsPasses` runs
one request per failing gate in the model and checks that gate's refusal, nonce, propagation and
staging columns. The nonce is consumed atomically under the sign lock; the memory-hard work and the
chain I/O are deliberately outside it, so neither lengthens the section a waiting Lockdown contends
for — but the acquisition delay itself remains unbounded (`DUR-15`).

**SEC-17** `/channel` is manifest-pinned, endorsed, quota'd and size-bounded (`06`). The diagnostic
it publishes to `/events` MUST be pin-independent (`NCH-16`).

**SEC-18** `/events` carries on-chain watchtower alerts and one channel diagnostic, and nothing
about pending or armed state (`API-18`).

**SEC-19** `/healthz` reads published values without a lock (`API-19`) and MUST stay free of
duress-dependent content (`API-20`). The residual is co-residency latency, which reflects what else the host is doing and is
equally present on every surface and on the TCP accept.

**SEC-20** `/pending` lists sorted opaque ids only (`API-21`). Its list is equal across normal and
duress and across armed-pre-`T` and idle twins (`S25.law1`, under the premises of `SEC-10`);
`CNF-41` compares the bytes. It is the one read surface that waits on the sign lock, and it is NOT
structurally isolated from arm-dependent work: the release pass holds the same lock. What keeps its
timing pin-uniform is dynamic `T` (`DUR-14`), which keeps the pre-`T` due set empty on armed and
idle nodes alike; if that ever stopped holding this would need re-analysis. That timing is Tier 2. A
separate, weaker residual: whoever can poll the route can
infer that a request was being processed, including one that was refused — a spend-activity timing
channel, not a duress oracle. On a loopback listener the route is unauthenticated and that is any
process on the machine. On a non-loopback listener, `API-27` says the node must answer the read
routes "only to an authenticated caller". A caller able to authenticate can observe this timing,
including during the Operator's poll (`OPS-2`). No theorem carries that perimeter.

**SEC-21** A post-wrench coordinator can censor, selectively deliver and compose the Escape
(`SEC-34`). Censoring or selectively delivering requests can suppress the sweep or influence which
selected Escape confirms, including by delivering a request with a complete retained selected Escape
record whose consistent claims raise the compatible floor (`DUR-22`). A retained claim that
disagrees with a grounded value refuses the applicable attempt. Lifetime exhaustion is an additional
availability cost described in `F70`.

A coordinator already holding valid user signatures on every input of an earlier nonempty vault
transaction can consume remaining lifetime history through fresh pin-less requests. The user's
signature covers the transaction under `CHN-11`'s “BIP143 P2WSH sighash computed with
`SIGHASH_ALL`”. It does not bind the request role. After authentication, nonce, freshness, size and
applicable preflight gates, earlier signed Refresh, Hot or Escape material can reach principal
verification as a Refresh where those gates permit, and commit history at that boundary. Class, fee,
Refresh age and other later checks can still refuse node signing. A fresh nonce is required for
admission. A still-valid changed expiry or admissible PSBT padding can miss the exact history index
while leaving the user's transaction signatures valid. `CHN-24` binds “the coordinator-proposed
`expiry`” into the commitment. Exact replay uses `STO-7`'s “Exact replay reuses its earlier charge.”
`STO-7` says “A later refusal keeps the committed charge even when its originating check is
ineligible for replay.” Spending and releasing signatures still require every applicable later gate.
A history charge does not grant the coordinator authority to sign as the user or change what the
user signed.

For a fresh Spend miss with all earlier checks passed, gate 20a is the first point where history
exhaustion is observable as `HISTORY_CAPACITY`. For Refresh, it is the reservation after the exact
replay lookup and before pruning and verification (`SPN-43`: “reservation of retained history on a
miss, pruning, verification”). The earlier shared nonce ceiling has its own outcome (`SPN-5` gate
8). If exhaustion of the shared history leaves fewer than `t` nodes eligible to sign, there is no
fresh emergency quorum even when `t` or more nodes are online, so the second-PIN freeze cannot
complete an Escape. A refusal at gate 20a still stages its Carrier (`SPN-23`), so it can still arm.
Older authority remains subject to its own gates and Lockdown still runs under its existing
conditions. `STO-7` says “There is no same-wallet history reset.” Recovery requires `OPS-26`'s “2 of
the 3 recovery keys after each coin's relative timelock matures”.

Even at the same tip with the same selected records, a difference in when retirement succeeds can
keep an old family counted at one node while another retires it. In a three-of-five wallet, take a
1,000,000-sat old input and a later unrelated 500,000-sat deposit. At 95 percent, two nodes that
retire the old family can authorize the later 499,000-sat Escape against a 475,000-sat floor. Three
nodes that still count the old input refuse against a 1,425,000-sat floor. The old spender must be
authorized, outside the old envelope and ten confirmations deep in the checked view. The new target
has no ancestor conflict excluding the old family, and no earlier share supplies the missing third
signer. Two eligible shares on its input are not a quorum (`DUR-28`). See `F70` for the accounting
scope. Lockdown is independent of this failure. Unspent vault coins remain subject to the existing
Recovery conditions and any authority already issued. This is an argument, not a theorem.

Two Escapes can confirm outside `DUR-28`'s fixed first-authorization cohort, including with late
checked material or signing sets without a common honest signer. The fixed-cohort guarantee covers
one honest node's automatic authorizations under its stated premises. Each transaction still needs
its own valid signatures and must pay the escape descriptor. `DUR-24` bounds the fees of the
automatic transactions in its scope. No theorem carries that aggregate bound, nor that an exclusion
`DUR-22` accepts is sound on a Bitcoin chain.

It cannot redirect funds, cause arbitrary bytes to be broadcast, create a new attacker-authorized
spend, or steal: a node authorizes only a transaction it accepted with the user's valid signature on
every input (`S25.law6`), and an Escape handoff has escape class (`S25.law4`), both from a reachable
node state. A pre-wrench-compromised one can substitute the PIN (`SEC-42`).

**SEC-22** The chain backend requires a synced transaction index and the sealed chain's identity
before any other check (`WTC-3`). The ceremony is the highest-consequence surface (`MAN-24`–
`MAN-38`, `MAN-43`, `MAN-49`, `MAN-50`). A node has no at-rest surface of its own: its keys, its PIN digests and its
configuration exist only in the guardian process (`MAN-15`).

## The PIN

**SEC-23** Both enrolled digests MUST be evaluated on every request and the verdict selected in
constant time (`SPN-16`); a short-circuit would cost a duress PIN one extra Argon2 evaluation,
measurable by the coordinator-controlling attacker and averageable over replays. A byte-compare
alone is not sufficient. This is Tier 2 of `SEC-10`.

**SEC-24** A valid duress PIN is a matching compare: it MUST never consume the attempt budget and
MUST arm regardless of lockout (`MAN-23`, `DUR-4`). The budget rate-limits wrong PINs only, so
flooding wrong PINs produces denial. A duress entry refused during the lockout is bound at gate 12
to the pair an exact retained lookup names (`SPN-23`), so a later holder decision on that pair
inherits its mark. The limits of that binding are `DUR-34`'s.

**SEC-25** The PIN is plaintext to the nodes — Direction 3 of `ADR-0012`, accepted permanently. A
device-bound coordinator-opaque token would need hardware beyond PSBT signing; a two-key
device-visible scheme closes substitution but sacrifices the hostage window. Direction 3 stands on
two reasons: silence protects the person, and the residual is honestly bounded. The allowlist
constrains WHERE coins go, never WHO controls the destination; that is what makes the Hot budget
enforceable, and it is a narrower property than "stops theft".

**SEC-26** Higher-entropy PINs are defence in depth, not load-bearing: the one-compromised-node
duress trigger is closed by coordinator request signing (`SPN-7`), and duress detection by a
compromised node is already accepted.

## Deployment

**SEC-27** Every federation node MUST run on its own host, with its own backend, on genuinely
independent infrastructure. A deployment in which one host holds more than `t − 1` signing keys is
not a `t`-of-`n` deployment whatever the descriptor says: the first thing an attacker should do is
take that host, and `OPS-52` is what makes that misprovisioning fail at deploy time.

**SEC-28** No correlation class — provider account, network block, physical location,
household, operator — MAY host `t` nodes (`ADR-0009`). From rollout stage 6 a deployment tool
MUST refuse such a topology; stages 2–5 run under `ADR-0015`'s test-only waiver with capped
funds, and any claim of compliance dates from stage 6. Sealing does not substitute for
diversity: a VPS is never sealed against its provider's console and rescue mode.

**SEC-29** The coordinator host MUST NOT itself become a correlation class: provider-console
sessions for the node hosts must not all live, logged in, on the machine that drives the vault
and sits beside the user under duress.

**SEC-30** Provider-account hygiene — strong second factor, no provider session on the
coordinator host — is part of the security perimeter of every sealed node (`ADR-0005`).

**SEC-31** A `/unseal` endpoint, a durable never-cleared Lockdown flag, and any location holding
material for `t` node keys are each individually rejected (`ADR-0007`, `ADR-0032`); they are the reasons node resurrection cannot
be safely revived, not a roadmap.

## Residuals — accepted, and named

Every residual below is accepted deliberately. An implementation MUST NOT claim to have closed
one without the change that closes it being recorded against the finding.

**SEC-32** **`t` compromised nodes plus the user key is unrecoverable** (A6). The mitigation is
operational — `SEC-28` — not cryptographic.

**SEC-33** **Censorship** (`DUR-34`). A hot spend pending before the wrench can finalize once it is
due (`SPN-38`) when the duress Carrier is kept from `t` nodes. User-authored and user-destined, so
attacker funds only with stolen hot keys. `POL-20` states: "The Hot budget provides an
**acceptance-time admission bound**, not a rolling completion-loss bound." A window of completions
can include admissions from different windows; the counterexample belongs to `ADR-0014` and the
conformance case is `CNF-58`. No theorem bounds completed outflow.

**SEC-34** **The hostile-at-wrench crippled Escape.** The coordinator can compose a compliant but
crippled Escape. Its coverage threshold applies to the checked protected value, with the
sampling limit in `WTC-10`: "the reads across keys need not all have been true at one instant."
Even a compliant Escape can leave coins for Recovery. It can also compose an Escape
below the current standalone fee requirement. With `DUR-37`'s below-floor result it leaves the
federation as an export to the escape operator (`DUR-38`), whose session the escape wallet's
custodian holds (`MAN-42`). If, at every node that finalizes the Escape, no such operator is present
in the window, or the node was provisioned with none, the sweep does not happen unless some node's
own backend accepts the parent inside the fire window (`DUR-37`). On mainnet that is every node
(`MAN-42`). The window's default length is `MAN-7`'s. Denial, not theft. `S25.law4` carries the coverage check at each Escape handoff from a
reachable node state; no theorem carries the stranded share.

**SEC-35** **Post-Lockdown stragglers versus stolen recovery keys.** After Lockdown a locked node
cannot sign new Normal-path transactions. For straggler coins no already-signed payment, in-flight
Escape, user-signed refresh, or other permitted Normal-path spend can still move (`SEC-54`'s
per-coin condition), recovery holders have sole custody until that coin's own timelock matures,
counted from its confirmation (`CHN-4`), with only an alert in opposition. Recovery-key custody is
the sole protection from Lockdown until that coin's own timelock matures.

**SEC-36** **Coordinator auth-key loss bricks the Normal path.** The pubkey is pinned in the
immutable manifest; rotation is a new vault, and the key is backed up separately for
that reason (`OPS-24`, `OPR-88`).

**SEC-37** **A hot spend accepted before the duress PIN can bring Lockdown forward to a moment a
coercer chooses.** A hot spend accepted before the first duress-PIN ingress, not broadcast, whose
fire window has not closed at the arm caps `T` at its `fire_at − epsilon_secs`, or at `now` when
`now` is later, whether or not it can still fire. It can therefore bring Lockdown forward to a
moment a coercer who knows the owner's payment times chooses. `DUR-14` says "a hot spend in the hot
domain at arm time whose `fire_at − epsilon_secs` has already passed collapses the window to now",
and `DUR-13` says "A settled or terminal hot candidate whose window has not closed stays in it".
`duress_delay_secs` is a ceiling. This residual is accepted, a spend settled (`SPN-33`) while its
window is open included, for the reason `ADR-0028` decision 3 gives.

The floor beside it, absent a backward wall step: once armed, `T` stays at or above `F +
min(duress_delay_secs, hold_secs − epsilon_secs)`, with `F` the effective time of the first
duress-PIN ingress and the subtraction saturating at zero, except through such a spend. Every later
hot spend's `fire_at` is at or after `F + hold_secs`, since `SPN-30` says "A hot-class spend's fire
time is `ingress_now + hold_secs`"; every start `DUR-13` computes after `F` is at or after it; and
every write of `T` is at or after its own `now`. A replay of a spend this node has broadcast, a hot
spend whose window has closed without this node broadcasting it, a refusal whose computed Escape id
is a resident hot spend's, which writes no hot `fire_at` (`DUR-13`), and a late ordinary decision
therefore leave `T` at or above the floor. Where `hold_secs − epsilon_secs` is the smaller arm and
the first duress-PIN ingress accepted a hot spend, that spend, while it is in `DUR-13`'s hot domain
at the arm, caps `T` at `F + hold_secs − epsilon_secs`, or at the arm's `now` when that is later;
where that spend is in the domain at an arm landing by then and no such spend caps it lower, `T`
lands on the floor. Either arm can be the smaller. Where `hold_secs < epsilon_secs` the floor is
`F`, which every write after `F` keeps. The cap, the floor and the limit on later changes to `T` are
arguments. No theorem carries this.

**SEC-38** **A sustained fee spike above the Escape's signed fee** leaves the Escape unconfirmed and
the coins frozen for Recovery, unless a child from the escape wallet pays for both (`OPR-86`). On
mainnet no such child exists (`MAN-42`), so the Escape's own fee is all there is. It is signed with the
spend and cannot be raised later. `OPR-38` prices it at that day's quote or at the sealed
`escape_feerate_floor`, whichever is higher, so that floor is the one way to prepare for a worse market,
and `POL-12` and the coverage of `CHN-21` bound it. A later fall of the market helps while the fire window
is open, and afterwards only an Escape that some mempool already took. Elsewhere that
child needs the escape operator, package acceptance at its own backend and a fee inside the
operator's cap; a CPFP Escape that is not exported inside its window has no child to build on
(`DUR-38`), and the window's default length is `MAN-7`'s. The spike interacts badly with
the 10% fee cap on small vaults.

**SEC-39** **A pre-positioned vault-authorized replacement of an Escape's unconfirmed parent**,
signed before the wrench and broadcast after it under full-RBF, removes the Escape's chained input;
the outcome matches accepted total censorship — funds safe, Lockdown, no theft.

**SEC-40** **No external human has reviewed this system** (`ADR-0017`, `F18`). One review, at
rollout stage 9, gates the lift of the dust caps; three capped mainnet rungs run before it with
the cap as the mitigation. Correlated automated review panels — including the reference
project's own — are not a substitute, and this set must not be read as evidence that a review
has happened.

**SEC-41** **The Recovery path is the only exit from Lockdown for coins no other permitted
Normal-path spend can still move (`SEC-54`), and it is not private.** A Recovery spend is
branch-identifiable on-chain by construction (`CHN-9`).

**SEC-42** **A coordinator compromised BEFORE the wrench nullifies duress.** Persistent malware, a
poisoned build, a tampered dependency, or a wrench that begins mid-spend while the normal PIN is in
RAM: any of these reads the normal PIN and substitutes it, so the Escape never arms, no node locks
down, and — because every observable is pin-uniform by design — the user sees exactly what a working
duress path would show. This is **conditional theft**, not mere nullification: the coerced hot spend
completes after the Hold, and an attacker who also holds the hot keys owns it. The mitigations map
vector by vector: reproducible builds close the poisoned-build and tampered-dependency vectors
(`OPS-47`); a hardened dedicated coordinator host reduces the probability of resident malware
without removing the capability; **nothing** addresses the mid-spend wrench. The residual is
likelihood-reduced but unclosed, and it would remain unclosed if both mitigations shipped. The
remaining controls are the Hot budget and velocity window, the Hold, the allowlist, and hardware
user signing; they do not justify a rolling loss budget (`POL-20`). The only true prevention is a
device-bound PIN, which is hardware-gated and unplanned.

*At the setup it is worse, because both PINs are typed there* (`MAN-20`). A coordinator that is infected at that
moment learns the Normal and the Duress PIN, and can send the guardians others than the ones typed, for example
the two exchanged. Cleaning the coordinator later undoes neither. The guardians' screens cannot show it: no
screen may print a PIN, and the check code covers none (`MAN-50`). The setup SHOULD therefore run on a freshly
installed machine that has done nothing else, and a user who suspects that machine afterwards rotates to a new
vault with new PINs (`OPS-30`). The owner chose this over typing the PINs at each guardian (`ADR-0040`).

**SEC-43** **The user key is software in every current driver**, on the coordinator host, which
merges A3 with `SEC-42`: an attacker who owns that host skips the wrench and signs. Hardware signing
is deliberately deferred past the dust-capped rollout rungs and MUST gate the lift of the caps
(`ADR-0015`, `OPS-37`). A vault is made ready for it at its ceremony (`MAN-47`). For what it leaves
open see `SEC-55`.

**SEC-44** **Reboot-death assumes that nobody copies a guardian's memory.** A guardian writes nothing, so a
restarted host finds nothing to start again (`STO-1`). A virtual machine's snapshot, its live migration, a
hibernation image or a memory dump holds the keys, the PIN digests and the latch as they were, and a guardian
restored from one before Lockdown does not know that it was locked. No guardian can detect it. The Operator MUST
NOT snapshot a running node host, and the sealed image has neither swap nor hibernation (`OPS-53`). Where a
provider can copy the machine's memory, the model's premise does not hold.

**SEC-45** **A wall clock already wrong at Carrier acceptance** makes `D` too early or too late
(`NCH-33`). Later excursions cannot delete or extend Carrier state, but no local stopwatch can prove
the admission sample was true. The ordinary outcome is denial; composed with `t − 1` compromised
nodes and stolen hot keys it is the same conditional theft as censorship, with the
admission/completion distinction recorded in `SEC-33`. Closing it needs external time authority and
is not part of this revision.

**SEC-46** **Supply chain is defended by a written policy and a build discipline**, not by
cryptographic provenance a user can check on the chain. `OPS-46` and `OPS-47` are the whole defence;
an implementation that has not met `OPS-47` is defended by policy alone.

**SEC-47** **End-to-end timing has no hard gate** (`F22`). The deterministic replacement compares
response bytes, ordered handler operations and pin-masked state projections across the request
shapes of `CNF-40`, ending at handler return; post-handler fan-out and arbitrary CPU cost are
exercised by live scenarios with no pass/fail on timing. SILENCE remains normative; this is the
evidence boundary of Tier 2 (`SEC-10`).

**SEC-48** **The delay before Lockdown at `T` has no finite bound** (`DUR-15`, `F13`).

**SEC-49** **The freshness high-water can blackhole an honest peer for unbounded real time**
(`NCH-38`, `F3`), and an unrelated Refresh can advance the coordinator-nonce high-water past a
live Carrier (`SPN-12`, `F4`).

**SEC-50** The full UTXO-set scan remains a fallback. `WTC-6` permits
"a bounded disconnect when the anchor is inactive" before the cold scan.
`WTC-9` says "Failure alone MUST NOT request another cold scan". Core can make a caller wait
for another scan and can leave an unowned operation uncancellable. The availability cost
includes the time to get a complete scan and catch up. Automatic Escape needs a current cache:
`WTC-5` says it "MUST refuse if the cache's anchor is not the current tip". A usable backend,
an available scan slot, a scan that eventually returns a valid result and enough time for
delta walks to reach the observed tip are premises of cold-path readiness. No theorem bounds that time.

**SEC-51** **Real-chain evidence is an implementation property.** Which paths an implementation
has exercised on a public chain, and which only on regtest, is recorded by that implementation;
this set claims none of it.

**SEC-55** **A hardware signer's screen shows neither the pair nor every output.** A BIP-388 device reviews
one transaction at a time and hides what it takes for change. A compromised coordinator can use both.

- **A signed Hot without its Escape.** The coordinator can hand the device the Hot alone, or withhold the
  Escape's file after the Hot is signed; nothing on the screen says that one is missing, and only the
  user can notice that the second review did not come (`OPR-31`). `spend submit` refuses such a Hot, but
  it runs on that same coordinator, so it stops a mistake and not the attacker. Every honest guardian
  refuses it by itself (`CHN-23`). The signature stays valid, though, and the coordinator can add any
  Escape the user
  signs over the same coins, before or after, until one of those coins moves: a user who gives up a
  payment and signs the next one over those coins can see the first complete in its place. Guardians
  judge that pair like any
  other, so with fewer than `t` compromised nodes the Hot can complete only beside a genuine Escape to
  the sealed escape wallet that passes their checks then. With the Normal PIN as well, this is `SEC-42`, limited to payments the user signed.
- **A hidden output.** BIP-388 gives each policy two branches and many indexes; the vault is one address,
  index 0 of the first branch. An output to the second branch is hidden as change and the device signs.
  The simulators of two devices did so at index 0 and at index 7 of that branch. No other index and no real
  device was tried. An address of the first branch at another index can carry the device's label for
  its own account. The keys are the vault's own, so this is no theft, but the coins have left the vault:
  no guardian signs for them, no command of this set finds them, and only the recovery keys can move
  them, after the timelock has run again, with tools from elsewhere.

In a Spend and a Refresh the validator before the device (`OPR-20`), `spend submit` or `refresh submit`,
and every honest guardian (`POL-10`) each refuse the hidden output. The guardians do so under any
coordinator, and their refusal holds while fewer than `t` nodes are compromised. **In a Recovery no guardian takes part.** There a compromised coordinator can compose a
file that pays the named destination a little and hides the rest, or leaves the rest to the fee, and only
the holder's own reading of the file (`OPR-73`) catches it. This residual is accepted (`ADR-0036`). No
theorem covers a device or
its screen.

## What a reviewer should attack first

**SEC-53** In order of damage if wrong: SILENCE — diff every observable between the two PIN classes,
hunting a length-preserving difference; the release gate — any path where a new partial leaves
before its role's release checks (`SEC-9`), or any second authority for egress; determinism —
different decisions from the same applicable inputs, especially across manifest-pinned fields, or a
progress claim that ignores the local inputs of `OVR-9`; Lockdown unconditionality — a failure that
skips it, since delay is already known and unbounded; the ceremony — a way to seal a vault whose
manifest, descriptor, keys or coordinator secret disagree, or an independence violation past
`MAN-28`; fail-closed-ness — an error path that moves coins or admits a spend.
