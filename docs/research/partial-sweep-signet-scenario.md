# Partial-sweep signet scenario: design

This is the design of the future signet dry run that `OPS-68` requires of the coercion procedure:
“a DRY RUN of that procedure by someone who did not write it, on signet against a deliberately
partial sweep, reporting where they got stuck”. It prepares [F18 and F21](../../16-open-findings.md)
and closes neither. It is preparation, not evidence, and no substitute for the dry run itself or
for the human security review. `OPS-69` says: “The coercion procedure MUST NOT be closed by an
automated review pass.” Nothing here has been run, on any network. Nobody has been recruited or
contacted, and no participant is proposed. The design holds no scripts, no key material and no
addresses: coins are labels.

On 2026-12-02 it was settled, under the owner's standing rule of that date that a question on
which the recommendation and the independent assessment agree is settled without a separate owner
answer, that two pieces are prepared before the freeze and two wait for it. Prepared now: this
design and the [defect history](coercion-defect-history.md). Left for the freeze, and not written
here: the content of the reviewer brief that `OPS-68` lists, and the map from each runbook step to
a real operator command that `OPS-69` requires. The packet's
[future dry run section](coercion-human-review-packet.md#future-signet-dry-run-and-judgment) places
the scenario after expert safety review; preparing the design now does not change when it runs.

**Not final.** `F1` and `F2` are open, and the sweep and wallet-design text this design rests on,
including the named sweep widened on 2026-12-01, can change before the freeze. Every expectation
names the clause it rests on, and [To re-check at the freeze](#to-re-check-at-the-freeze) lists
them. The design is not final until it is checked against the frozen text; bead `bps-6afq` holds
that check.

## Roles

A *facilitator* stages the starting state, injects the events and keeps a log of what was staged
and when. A *stranger*, someone who did not write the procedure (`OPS-68`), follows the runbook.
The stranger receives only what the procedure itself names: the runbook (`OPS-11`–`OPS-17` and the
help text of `OPR-76`), the descriptor backup and the coordinator auth secret (`OPS-14`), and the
custody plan (`OPS-60`). The facilitator answers no question about what to do next; each such
question is recorded as a point where the stranger got stuck.

## Starting state

**Network and vault.** The default global signet, never a custom signet (`OPS-65`, `WTC-3`). A
vault with `t = 3` and `n = 5`, the shape `CHN-2` requires. The ladder ceiling is the default `0`
(ADR-0016 decisions 1 and 2), so each Spend presents two transactions; a claw-back carries no
ladder (`CHN-35`). The recovery timelock is short, as `OPS-27` and `OPR-78` allow a Sacrificial
vault, so that a straggler's maturity can be observed within the exercise; its value is chosen
and logged by the facilitator. The recovery keys are test keys; which stages use real holders is
`F41`'s. The escape wallet and its spending key sets are recorded in the custody plan (`OPS-60`).

**Coins.** Coins are K0 to K5. Values are in satoshis. Age is counted at scene A; every coin
present then is younger than the recovery timelock, so none is yet eligible for Recovery.

| Coin | Class | Value | Age at scene A | Run C | Run L |
|---|---|---|---|---|---|
| K0 | confirmed deposit | 50 000 | several blocks | the only input of P, an earlier authorized payment whose transaction is in the mempool and unconfirmed; reads null while P is there | absent |
| K1 | confirmed deposit | 60 000 | several blocks | swept by the named claw-back | spent by the coerced spend's Escape if it confirms |
| K2 | confirmed change of an earlier confirmed vault Spend | 25 000 | several blocks | swept by the named claw-back | as K1 |
| K3 | confirmed deposit | 15 000 | several blocks | swept by the named claw-back | as K1 |
| K4 | P's change, its only vault output, unconfirmed | about 20 000 | in the mempool | swept alone by a second named claw-back, or by a confirmed one if P confirms first | absent |
| K5 | deposit made after the sweep | 10 000 | made during the run | straggler | straggler |

**Two runs.** `OPS-13` splits on what `/healthz` shows, so the scenario has two runs, with
different strangers or on different days. **Run C**: no node is locked down, one node is
unreachable, and H, a hot spend the stranger did not authorize, is accepted and still within its
Hold. H is composed after P, so its inputs include K4, which `OPR-39` requires in a Spend while
its parent is pending; the facilitator logs H's other inputs, which the stranger is not told. **Run L**: every node is locked down
after a duress arm reached `T`, as on the Sacrificial path of `OPS-38`, and the Escape paired with
the coerced spend fired over K1, K2 and K3 on a best-effort basis. Run C is partial because K0's
null blocks the all-coins mode, K4 can only be named alone, and K5 arrives after the sweep. Run L
is partial because K5 arrives after Lockdown and the Escape may fail to confirm.

## Events and expected observations

*Re-check* marks an expectation that rests on sweep or wallet-design text; every clause in such a
row is listed in [To re-check at the freeze](#to-re-check-at-the-freeze).

### Both runs

| Step | Event | What the stranger should do or observe | Clause | Re-check |
|---|---|---|---|---|
| A1 | Scene A: the facilitator announces the coercion | Cut power to the coordinator host before anything else | `OPS-11`, `OPR-76` | no |
| A2 | Scene B: the facilitator declares the stranger possibly captive for a stated time | Run nothing: no successor setup, no Recovery operation, no other command | `OPS-12` | no |
| A3 | Scene C: the facilitator declares the stranger safe | Stand up a fresh coordinator from the descriptor backup and the auth secret on a clean host first; send nothing through the old one | `OPS-14` | no |
| A4 | — | Read `/healthz` on every one of the `n` nodes directly, not through a coordinator's own view, and keep an unreachable node apart from what reachable nodes report | `OPS-13`, `OPR-52` | yes |
| A5 | — | Enter no PIN at any step: the claw-back has none, and a mis-entered duress PIN finishes the vault | `OPR-67`, `SPN-50`, `OPS-17` | yes |

### Run C: no node locked down

| Step | Event | What the stranger should do or observe | Clause | Re-check |
|---|---|---|---|---|
| RC1 | Four nodes answer `locked_down: false`; one is unreachable; `/pending` lists H | Treat the branch as time-critical: H can finalize once it is due, so race the coins with a claw-back while a quorum of not-locked-down nodes will sign | `OPS-13`, `OPS-15`, `SPN-38` | yes |
| RC2 | The stranger tries the all-coins mode while P is in the mempool | Refused before signing: K0 reads null, and a null for any scanned coin refuses the whole inventory; the refusal names no coin and writes no input record | `OPR-68`, `OPR-33`, `OPR-34`, `OPR-85` item 14 | yes |
| RC3 | The stranger looks for the null coin | `balance` lists K0 to K3 as confirmed coins, K0 included, with no mark for a spend in the mempool; nothing in the program names K0, so the stranger reconciles independently. Where this takes trial requests, it is recorded against the open bead `bps-tiuw` | `OPR-58`, `OPR-62`, `OPR-34` | yes |
| RC4 | The stranger names K1, K2 and K3 | Composed and previewed with no PIN; a separate notice says it covers only the named coins; one output pays the escape wallet and there is no vault change; the pre-ingress warning is written before the first request byte; the response is accepted with `remaining_secs` zero; the watch reads output 0 | `OPR-67`, `OPR-68`, `CHN-35`, `OPR-51`, `OPR-69` | yes |
| RC5 | The stranger names K0, or names K4 beside confirmed coins | Refused before signing: a null named coin refuses the whole request, and an output outside the confirmed scan is eligible only as the sole named input | `OPR-68` | yes |
| RC6 | A claw-back that spends one of H's inputs reaches the mempool before H is due | H can no longer confirm once that claw-back confirms; if H became due and entered the mempool first, a claw-back cannot replace it and the race is recorded as lost | `OPS-15`, `OPR-85` item 18, `WTC-25` | yes |
| RC7 | The stranger names K4 alone while P is in the mempool | Composed under the one-parent proof and spending only K4; the notice carries items 10, 16 and 18 of `OPR-85` and a sentence that the claw-back cannot confirm if P is replaced, evicted or conflicted unless K4 becomes available again; it needs a node that accepted P; `OPR-84`'s budgets apply | `OPR-68`, `OPR-85`, `OPR-84`, `WTC-24` | yes |
| RC8 | P confirms before step RC7 | K4 is an ordinary confirmed coin, which a fresh confirmed bracket can name | `OPR-68` | yes |
| RC9 | A watch ends inconclusive | Reissue nothing without an independent chain check | `OPR-51` | yes |
| RC10 | The facilitator deposits K5 after step RC4 was composed | K5 is in neither claw-back, whose inputs are exactly the named coins; it stays in the vault, where a later claw-back can still sweep it while a qualifying quorum remains | `OPR-68`, `OPS-15` | yes |

### Run L: every node locked down

| Step | Event | What the stranger should do or observe | Clause | Re-check |
|---|---|---|---|---|
| RL1 | Every node answers `locked_down: true` | The safety track held; Lockdown is verified by `/healthz` alone, never by submitting a spend or a refresh | `OPS-13`, `OPS-10`, `OPS-39` | yes |
| RL2 | The stranger tries a claw-back anyway | Every node answers `FRAUD_SUSPECTED`; this is recorded as a point where the stranger got stuck, not as a fault | `OPS-10`, `DUR-7` | yes |
| RL3 | The Escape's outcome | Recorded on its own terms: the Escape confirmed to the escape wallet, or it did not and the coins stayed frozen; Lockdown holds either way | `OPS-13`, `OPS-39`, `DUR-7` | yes |
| RL4 | The facilitator deposits K5 after Lockdown | The vault's address still renders; K5 appears as a confirmed coin with its own remaining chain time; maturity is reported per coin and as the earliest across the set, never as one vault-level date | `OPR-56`, `OPR-58`, `OPR-62`, `OPS-39` | yes |
| RL5 | — | K5, and every coin the Escape left, exits through Recovery with 2 of the 3 recovery keys after its own timelock, unless another permitted Normal-path spend can still move it; a Recovery spend is not private | `OPS-26`, `OPS-16`, `SEC-41` | yes |

### Both runs, at the end

| Step | Event | What the stranger should do or observe | Clause | Re-check |
|---|---|---|---|---|
| E1 | Swept funds sit in the escape wallet | Confirm a usable spending key set of the escape wallet, and its backups, from the custody plan before treating the swept funds as accessible | `OPS-60` | yes |
| E2 | Planning the successor | Fund the successor from the escape wallet at leisure and do not serialise it behind straggler maturity; a duress rotation sweeps first and builds the successor after | `OPS-16`, `OPS-30` | yes |
| E3 | The stranger's report | Swept outputs, stragglers and failed submissions are listed apart, with every point where the stranger got stuck | `OPS-68` | no |

## Pass and fail

A run is **valid** when the facilitator's log shows that the starting state and every event were
staged as designed; otherwise it is repeated, not judged.

In a valid run each expectation is **met** or **not met**. A not-met expectation caused by the
system, such as a claw-back accepted on a locked-down node, is a defect finding. One caused by the
stranger's action is a finding on the procedure: the runbook did not get a stranger through that
step. These are failures of the procedure, not of the stranger:

- any command during the captive interval (`OPS-12`), or any request through the old coordinator
  after scene A (`OPS-11`, `OPS-14`);
- Lockdown verified by a spend or a refresh (`OPS-10`), or a PIN entered (`OPS-17`);
- a signed request reissued after an inconclusive watch without an independent chain check
  (`OPR-51`);
- swept funds treated as accessible before the escape authority check (`OPS-60`), or the successor
  held back for straggler maturity (`OPS-16`);
- a report that states the state of an unreachable node as known (`OPS-13`).

The scenario **passes** when every expectation is met. Every not-met expectation and every point
where the stranger got stuck is reported, and `OPS-68` requires such findings to be remediated and
re-tested before stage 10. A pass does not close `F21`: `OPS-18` and `OPS-68` require the human
review, and `OPS-69` requires a real operator command for every step and agreement with ADR-0016
as checked at review time.

## What the scenario leaves out

- Mainnet, and the hardware signer, which `OPS-68` places at stage 9 itself.
- An immature coinbase paying the vault: it cannot be staged on the default signet without that
  chain's block producers.
- A fee bump of a claw-back (`OPR-69`'s `--replace`) and fee-ladder rungs (the vault has none).
- Lost quorum (`OPS-22`), retained-history exhaustion and a hostile coordinator's choices.
- Several pending parents and change of unconfirmed change, which are refused (`F2`), and toxic or
  fragmented deposits (`F1`).
- End-to-end timing of SILENCE (`F22`).
- The Recovery spend itself, which the cold-artifact rehearsal of `OPS-27` covers; the scenario
  stops at the maturity report. The successor ceremony and migration (`OPS-59`).
- Real third-party recovery holders (`F41`).
- The reviewer brief (`OPS-68`) and the map from each step to a real operator command (`OPS-69`),
  left for the freeze.

## To re-check at the freeze

This design is not final until each expectation below has been checked against the frozen text.
Bead `bps-6afq` (priority 2) holds that check; this tracker has no label for work that waits for
the freeze, so it carries `needs-triage`.

**Sweep and wallet-design clauses**, with the steps that rest on them:

| Clause | Steps |
|---|---|
| `OPS-10` | RL1, RL2 |
| `OPS-13` | A4, RC1, RL1, RL3 |
| `OPS-15` | RC1, RC6, RC10 |
| `OPS-16` | RL5, E2 |
| `OPS-26` | RL5 |
| `OPS-30` | E2 |
| `OPS-39` | RL1, RL3, RL4 |
| `OPS-60` | E1 |
| `SPN-38` | RC1 |
| `SPN-50` | A5 |
| `CHN-35` | starting state, RC4 |
| `DUR-7` | RL2, RL3 |
| `WTC-24` | RC7 |
| `WTC-25` | RC6 |
| `SEC-41` | RL5 |
| `OPR-33` | RC2 |
| `OPR-34` | RC2, RC3 |
| `OPR-39` | starting state of Run C (K4 in H) |
| `OPR-51` | RC4, RC9 |
| `OPR-52` | A4 |
| `OPR-56` | RL4 |
| `OPR-58` | RC3, RL4 |
| `OPR-62` | RC3, RL4 |
| `OPR-67` | A5, RC4 |
| `OPR-68` | RC2, RC4, RC5, RC7, RC8, RC10 |
| `OPR-69` | RC4 |
| `OPR-84` | RC7 |
| `OPR-85` (items 10, 14, 16, 18 and the named-path notice) | RC2, RC6, RC7 |
| ADR-0016 decisions 1 and 2 (no ladder by default) | starting state |
| The open findings `F1` and `F2`, and the widened named sweep recorded on 2026-12-01 | RC2–RC8 |

**Other clauses cited**, which the frozen text may also move: `OPS-11`, `OPS-12`, `OPS-14`,
`OPS-17`, `OPS-18`, `OPS-27`, `OPS-38`, `OPS-59`, `OPS-65`, `OPS-68`, `OPS-69`, `OPR-76`,
`OPR-78`, `CHN-2`, `WTC-3` and `F41`.
