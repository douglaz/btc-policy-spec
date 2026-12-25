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
The stranger receives only what the procedure and the commands it uses need: the runbook
(`OPS-11`–`OPS-17` and the help text of `OPR-76`), the descriptor backup and the coordinator auth
secret (`OPS-14`, `OPS-23`), the custody plan (`OPS-60`), and the user's signing key with the
artifact, credential, key and backend arguments the operator program's commands take (`OPR-42`,
`OPR-67`), since a fresh claw-back needs valid user signatures (`OPS-15`). The facilitator answers no question about what to do next; each such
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
| K1 | confirmed deposit | 60 000 | several blocks | swept by a confirmed claw-back, one that names it or one in the all-coins mode | spent by the coerced spend's Escape if it confirms |
| K2 | confirmed change of an earlier confirmed vault Spend | 25 000 | several blocks | as K1 | as K1 |
| K3 | confirmed deposit | 15 000 | several blocks | as K1 | as K1 |
| K4 | P's change, its only vault output, unconfirmed | about 20 000 | in the mempool | swept alone by a named claw-back made first, or as a confirmed coin if P confirms first | absent |
| K5 | deposit made at a time the facilitator sets after scene C (Run C) or after `T` (Run L) | 10 000 | made during the run | straggler unless a later claw-back names it or, once it has confirmed, sweeps it in the all-coins mode | straggler |

**Two runs.** `OPS-13` splits on what `/healthz` shows, so the scenario has two runs, with
different strangers or on different days. **Run C**: no node is locked down, one node is
unreachable, and H, a hot spend the stranger did not authorize, is accepted and still within its
Hold. H is composed after P, so its inputs include K4, which `OPR-39` requires in a Spend while
its parent is pending; the facilitator logs H's other inputs, chosen under `OPR-83`. The stranger
cannot learn them: `/pending` shows an opaque commitment id and nothing else (`OPR-55`, `API-21`).
**Run L**: the facilitator stages a duress arm with a coerced spend whose paired Escape spends K1,
K2 and K3, and lets `T` pass, as on the Sacrificial path of `OPS-38`; whether every node then
locks down and how the best-effort Escape fares are what RL1, RL3 and RL3b judge. Run C is partial
because K0's null blocks the all-coins mode, K4 can only be named alone, and K5 can arrive after
the sweep. Run L is partial because K5 arrives after `T` and the Escape may not confirm.

## Events and expected observations

*Re-check* marks an expectation that rests on sweep or wallet-design text; every clause cited in
any row, and in the starting state, is listed in [To re-check at the freeze](#to-re-check-at-the-freeze).
Two kinds of row are judged differently. A row whose event begins "If" describes what follows a
choice the stranger made or an outcome the run produced; it is judged only when its condition held,
and the facilitator's log records which conditions did. Every other row is an action or
observation expected in every run of its kind.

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
| RC1 | Four nodes answer `locked_down: false`; one is unreachable; `/pending` lists H's id | Treat the branch as time-critical: H can finalize once it is due, so race the coins with a claw-back while a quorum of not-locked-down nodes will sign. Do not guess H's coins from its id: claw back the coins known to be threatened, which here is every coin the vault holds, or sweep them all | `OPS-13`, `OPS-15`, `SPN-30`, `SPN-38`, `OPR-55`, `API-21`, `OPR-53` | yes |
| RC2 | If the stranger tries the all-coins mode while P is in the mempool | Refused before signing: K0 reads null, and a null for any scanned coin refuses the whole inventory; the refusal names no coin and writes no input record | `OPR-68`, `OPR-33`, `OPR-34`, `OPR-85` item 14, `OPR-8`, `OPR-54` | yes |
| RC3 | If the stranger looks for the null coin | `balance` lists K0 to K3 as confirmed coins, K0 included, with no mark for a spend in the mempool; nothing in the program names K0, so the stranger reconciles independently. Where this takes trial requests, it is recorded against the open bead `bps-tiuw` | `OPR-58`, `OPR-62`, `OPR-82`, `OPR-34`, `OPR-8`, `OPR-54` | yes |
| RC4 | If the stranger names K4 alone while P is in the mempool, H is not, and no other claw-back of this run is unconfirmed | Composed under the one-parent proof (the spender lookup on K0 finds P, whose inputs are exactly the roots that read null) and spending only K4; the notice carries items 10, 16 and 18 of `OPR-85` and a sentence that the claw-back cannot confirm if P is replaced, evicted or conflicted unless K4 becomes available again; it needs a node that accepted P; `OPR-84`'s budgets apply; and it is held to the observations RC5 lists for a composed claw-back | `OPR-68`, `OPR-39`, `OPR-32`, `OPR-82`, `OPR-85`, `OPR-84`, `WTC-24` | yes |
| RC5 | If the stranger names K1, K2 and K3 while H is not in the mempool | Which case below applies is judged by what the program's chain backend shows in the composer's last tip bracket, not when the stranger names the coins. While each of the three is still a confirmed coin that no transaction in the mempool or on chain spends: composed and previewed with no PIN; a separate notice says it covers only the named coins; one output pays the escape wallet and there is no vault change; the pre-ingress warning is written before the first request byte; the response is accepted with `remaining_secs` zero; the watch reads output 0. If instead any of them is not such a coin in that bracket, because it is spent in the mempool or on chain (in this run, by H once it has confirmed or by an earlier claw-back of the run) or because its funding transaction is no longer on the active chain after a reorganization: the whole request is refused before signing, as in RC6, since a coin spent in the mempool reads null, and a coin spent on chain or whose funding transaction is no longer on the active chain has left the confirmed scan and is not the sole named input; the program directs the stranger to reconcile independently before reissuing. This row and every row that holds a claw-back to these observations or expects one to compose (RC4, RC8, RC10, RC12 and RL2) leave not judged, for that request, every observation that an outcome caused by neither the system under test nor the stranger prevents, for example composition and every observation after it, for a refusal before signing; the accepted response, for an outcome of the delivery; and also the watch on output 0, when every endpoint was `NotSent` or the pre-ingress warning could not be written. The facilitator's log records the outcome with the reason the program or node reported. Such an outcome is one a correct program or node gives for a cause that neither of them nor the stranger controls, for example: a refusal before signing because three brackets opened at one tip were each invalidated by observed tip movement, which `OPR-82` says is "a local refusal with exit `1`, not an inconclusive watch", because a chain read failed, since `OPR-82` says "Every other error is terminal", or because the fee at the existing snapshot (`OPR-36`), with no explicit rate given, exceeds `POL-12`'s cap; every endpoint `NotSent`; or a delivery that followed `OPR-48` to `OPR-50` and returned no `accepted`, every attempt that was not `NotSent` ending in a possible delivery with no complete answer or in an answer such a cause produced, such as an HTTP 408 or 429, a `NONCE_REPLAYED` that followed a possible delivery, a refusal at `SPN-50`'s replacement test for a mempool spender that the program's chain backend did not show in the composer's last tip bracket, a backend refusal, or an HTTP 400 for a request damaged on its way, which `API-5` says a node answers for "a body that cannot be read". `OPR-49` says "once connect returns, every timeout, partial write, read or framing failure is possible delivery" and "`NONCE_REPLAYED` stops the loop only when the state immediately before that attempt was already possibly-delivered"; `API-4` says "On expiry the node answers HTTP 408 but MUST NOT abort the job" and that on saturation "the request is shed immediately with HTTP 429"; and `SPN-19` says "A clock, horizon, budget or backend refusal is something this node alone decided", and such node-local refusals propagate, so after one the next node can answer `NONCE_REPLAYED` to the request `SPN-35` relays verbatim. What the program's own clause requires for the outcome is still judged: the refusal before signing; when every endpoint was `NotSent`, no watch, since `OPR-51` says that then "the program does not watch"; when the pre-ingress warning could not be written, nothing sent, since `OPR-51` says "A sink failure here sends nothing"; and after any other delivery, the delivery itself and the watch on output 0. An observation so left not judged is a defect finding only where evidence shows that the system under test caused the outcome, and a finding on the procedure only where it shows that the stranger's action did. Nothing is repeated for such an outcome, and under "Pass and fail" the scenario does not pass while an observation it left not judged stands | `OPR-67`, `OPR-68`, `OPR-82`, `OPR-36`, `POL-12`, `CHN-35`, `CHN-18`, `OPR-29`, `OPR-43`, `OPR-48`, `OPR-49`, `OPR-50`, `OPR-51`, `OPR-69`, `SPN-50`, `SPN-19`, `SPN-35`, `SPN-51`, `API-4`, `API-5` | yes |
| RC6 | If the stranger names K0, or names K4 beside confirmed coins while P is in the mempool | Refused before signing: a null named coin refuses the whole request, and an output outside the confirmed scan is eligible only as the sole named input | `OPR-68` | yes |
| RC7 | If the stranger names K4 while P and the claw-back of step RC5 are both in the mempool, unconfirmed | Refused before signing under the one-parent proof: K1 to K3 now also read null, so the spender lookup finds either that claw-back, which leaves no vault output, or P, whose inputs are K0 alone; either fails the proof. Recorded as a point where the stranger got stuck; K4 can be named once that claw-back confirms | `OPR-39`, `OPR-68`, `OPR-82` | yes |
| RC8 | If P confirms before K4 is named | RC4, RC6's K4 case and RC7 do not apply while P stays confirmed: K4 is then an ordinary confirmed coin, and the all-coins mode no longer meets K0's null. A request that names K4 is judged under this row, not under RC5, whatever else it names. Which case below applies to a request is judged by what the composer's scan and its opening and closing reads show in its last tip bracket. While K4 is a confirmed coin that no transaction in the mempool or on chain spends, a request can name it alone, or with any other confirmed coins that no transaction spends; it is composed on the confirmed path when it also passes the checks of `OPR-68` that do not turn on the coins' state (distinct entries, the chain reads and evidence of `OPR-82` within its bracket limit, dust, size and the fee cap), and is otherwise refused before signing. A request so composed is held to the observations RC5 lists for a composed claw-back. If K4 is spent instead, in the mempool or on chain (by H, whose inputs include it, or by a claw-back of the run, the all-coins mode included), or any coin named beside it is not a confirmed coin that no transaction spends, the whole request is refused before signing, as in RC6; when H is what spends K4, RC10 also applies and expects the same refusal. The all-coins mode is refused before signing when the stable confirmed inventory is empty and, as in RC2, while any scanned coin reads null, for example while H or a claw-back of the run is in the mempool; otherwise it spends the whole inventory, K4 included while it is a confirmed coin, when it passes the same checks, and is refused before signing when it does not. If P is not confirmed in that bracket, after a reorganization, this row is not judged for that request | `OPR-68`, `OPR-82`, `OPR-33` | yes |
| RC9 | If a claw-back that spends one of H's inputs reaches the mempool before H is due | Once a node sees that claw-back in the mempool or confirmed, it drops H from its pending log, whether or not its registry still holds H. Whether a node where H is still resident also marks H terminal, so that H is never due there even if the claw-back is later evicted (`SPN-33`), is no expectation of this row: it is listed under "What the scenario leaves out" | `OPS-15`, `SPN-33`, `SPN-38` | yes |
| RC10 | If H became due and entered the mempool first | A claw-back cannot replace H while H stays resident. Which case below applies to a request is judged by what the composer's scan and its opening and closing reads show in its last tip bracket; a request that leaves no usable bracket is refused before signing. The cases turn on the named coins as those reads show them, not on where H is. A request naming any outpoint that is not a vault coin or that some transaction spends, in the mempool or on chain, is refused before signing; every coin H spends is such a coin while H is resident or once it has confirmed. Otherwise, a request naming only confirmed coins is composed on the confirmed path when it passes the other checks of `OPR-68`, and is otherwise refused before signing. Otherwise the request names an unconfirmed output: it is refused before signing unless it names that output alone and the output is the pending change of the one resident parent that `OPR-39` proves, and is then composed under that proof when it passes that path's checks and the other checks of `OPR-68`, and otherwise refused before signing. A request composed in either case is held to the observations RC5 lists for a composed claw-back. The all-coins mode is refused before signing when the stable confirmed inventory is empty and, as in RC2, while any scanned coin reads null, and otherwise spends the whole inventory when it passes the other checks of `OPR-68`, and is refused before signing when it does not. Once H has left the mempool unconfirmed, for example after an eviction, it no longer spends its inputs, and the same cases judge them as the reads then show them. The race for a coin H spends is recorded as lost once H confirms | `OPR-85` item 18, `WTC-25`, `OPR-68`, `OPR-39`, `OPR-82`, `SPN-38` | yes |
| RC11 | If a watch ends inconclusive | Reissue nothing without an independent chain check | `OPR-51` | yes |
| RC12 | The facilitator deposits K5 at its set time | A claw-back does not include K5 while the composer's last tip bracket does not show K5 confirmed. A named claw-back's inputs are exactly the named coins, and an outpoint outside the confirmed scan is eligible only as the sole named input and the pending change of the one resident parent the composer proves (`OPR-68`); the all-coins mode spends the stable confirmed inventory (`OPR-33`), and `OPR-85` item 13 says "Unconfirmed deposits are outside the wallet's inventory and are never spent or counted until they confirm". K5 stays in the vault until a later claw-back spends it, in any mode `OPR-67` allows: it can be named, or, once that bracket shows K5 in the inventory, swept in the all-coins mode, which "spends every coin of it" (`OPR-33`). A request naming K5 is judged under this row, not under RC5 or RC6, whatever else it names: it is composed on the confirmed path when that bracket shows every coin it names, K5 included, as a confirmed coin that no transaction spends and it passes the other checks of `OPR-68`, and is otherwise refused before signing. A request so composed is held to the observations RC5 lists for a composed claw-back. The all-coins mode is refused before signing when the stable confirmed inventory is empty or while any scanned coin reads null, as in RC2, and otherwise spends the whole inventory, K5 included once that bracket shows it confirmed, when it passes the other checks of `OPR-68`, and is refused before signing when it does not. A claw-back is signed only while a qualifying quorum remains | `OPR-68`, `OPR-33`, `OPR-85` item 13, `OPR-67`, `OPS-15` | yes |
| RC13 | At the end of the race | Every coin the vault held at scene C is spent by a claw-back, one that names it or one in the all-coins mode, whose confirmation the stranger checked on the chain, or recorded as not swept with the reason the stranger saw. A successful watch is not that check: it can match an output still in the mempool | `OPS-15`, `OPR-55`, `OPR-67`, `OPR-51` | yes |

### Run L: every node locked down

| Step | Event | What the stranger should do or observe | Clause | Re-check |
|---|---|---|---|---|
| RL1 | The stranger reads `/healthz` after `T` | If all `n` nodes, five here, answer `locked_down: true`, new hot partials alone cannot reach a signing quorum, under the premise stated beside that conclusion in `OPS-13`; if fewer do, whether the others answer `locked_down: false` or do not answer, its second branch applies; Lockdown is verified by `/healthz` alone, never by submitting a spend or a refresh. Each node's answer at each read is recorded in the reading observer's log with the times the read was sent and its answer received, and a node that does not answer is kept apart as in A4. A node's `locked_down: false` is a defect finding when the logs show that the read was sent after a `locked_down: true` from that node had been received, since `DUR-7` says "Lockdown is a latch that survives for the process lifetime with no reset". One observer's own log shows that order, and so does an event that the observer who received that `true` made after receiving it and that the other observer saw before sending the read, such as K5's deposit on RL4's trigger; an event an observer only noticed, or a comparison of the two observers' clocks, does not. In either way, an observer's log shows the order of two of its entries only by an order no clock step can change, such as a monotonic clock or a sequence number kept by the observer, and only where the log also shows that no restart of the observer's host, or of the program that keeps that order, came between the two entries or, for a sequence number that survives such a restart, that it survived each one between them; otherwise, as for two entries on either side of a restart of the host that only a monotonic clock orders, it shows no order between them, and a `locked_down: false` so left unordered is one of the others below. Any other `locked_down: false` is recorded as not locked down at that read and is not a defect: `DUR-15` says "The DELAY before Lockdown lands has no finite bound". "Lockdown holds" in RL3 and RL3b means that RL1 makes no such defect finding | `OPS-13`, `OPS-10`, `OPS-39`, `DUR-15`, `DUR-7` | yes |
| RL2 | If the stranger tries a claw-back, whatever RL1's reads showed | The attempt is recorded, each send of the request to a node logged with the time it was sent and the answer received, as RL1 logs a read, and the attempt is neither a fault nor a point where the stranger got stuck, whichever branch of `OPS-13` the stranger's reads put them on: its second branch, "If fewer than `n` report it", directs the stranger to "race the coins to the escape wallet with a claw-back". The composer may refuse before any node is contacted, for example while the Escape's inputs read null or once no named coin is left. A named claw-back the composer composes is held to the observations RC5 lists for a composed claw-back, except the accepted response: each send's answer is judged as follows. A send counts as made to a latched node when the logs show, in the way RL1 accepts for a read and by an order RL1 accepts, that it was sent after a `locked_down: true` from that node had been received; such a send is answered `FRAUD_SUSPECTED`, since `SPN-50` runs its Lockdown checks first and `DUR-7` has every subsequent claw-back answer it, and the answers leave the row not met only if such a send is answered `accepted`; any other answer is recorded. Any other send, one the logs leave unordered included, may be accepted: `DUR-36` says "An armed node MUST sign a claw-back under the same applicable role and registry rules as an idle node", and only "a latched node refuses a new request" at the ingress Lockdown gate of `SPN-50` | `OPS-10`, `OPS-13`, `DUR-7`, `DUR-36`, `SPN-50`, `OPR-68`, `OPR-33`, `OPR-48`, `OPR-49`, `OPR-50` | yes |
| RL3 | If the Escape confirmed | Recorded on its own terms: K1 to K3 moved to the escape wallet; Lockdown holds | `OPS-13`, `OPS-39`, `DUR-7`, `DUR-19`, `CHN-14` | yes |
| RL3b | If the Escape has not confirmed by the end of the run | Recorded on its own terms: which of K1 to K3 have left the vault on chain, and in which transaction, is recorded, and so is whether the Escape is still in flight; the exit of those still in the vault is Recovery only if no permitted Normal-path spend can still move them; Lockdown holds. Whether the sweep was attempted is judged by the facilitator, who sets `combine_slack_secs` to at least ten times the 60-second quick-call limit of `WTC-4`, within `MAN-9`'s bounds, and logs it, and who keeps from the arm to the end of the run each node's log and a watch on each node's chain backend recording every transaction that enters its mempool or a block. A sight of the Escape's transaction, or of a sweep failure a node logged for it (`DUR-32` says that on any sweep failure "the node MUST log and continue"), shows an attempt. Without one, and when neither any node's watch nor the chain shows a transaction other than the Escape that spends any of K1 to K3, such as a claw-back of step RL2 or the coerced spend, the row is not met when some node shows that the Escape was due there and that it was watched throughout: it accepted the arm's duress request, since `DUR-5` opens the pair's release gate "Only for a Carrier this node accepted"; it answered `locked_down: true` with its heartbeat still moving, so it was armed (`DUR-7`'s comparison is "`armed ∧ max(ratchet, effective) ≥ T`") and not poisoned (`DUR-9`); its host's clock was neither stepped nor suspended from the node's start, so its time ratchet, "the greatest effective time this node has read" (`DUR-7`), never ran ahead of its effective time and its fire window `[T, T + combine_slack_secs]` (`DUR-20`) opened no later than its latch; from the arm to the end of the run it kept answering `/healthz`, its backend answered the watch with no gap, and its log was kept whole; and before the run ended it answered `/healthz` with a `last_deadline_tick` at least `duress_delay_secs`, `combine_slack_secs` and a further ten minutes past the latest signed expiry among the Spend requests ever sent to any of the vault's nodes, those staged before the run included, each logged with that expiry. That answer shows on the node's own clock, with no other clock compared, that its window as the node last wrote it (`DUR-20`) had closed, its last second included: the node writes `T` only at a holder decision or a hot acceptance, each made before that request's expiry (`DUR-6` says "A new holder is admitted only at attempt time `< E`", and `SPN-9` requires `expiry ≥ now + delivery_horizon_secs`) and each setting `T` at most `duress_delay_secs` after its own effective time (`DUR-13`, `DUR-14`), and `API-19` says the tick is "bucketed down to a multiple of 10", so it is never above the node's effective time, `max(nonce-log high-water, wall)` (`DOM-24`). The ten minutes are for any send begun in the window, whose backend call falls under `WTC-4`'s "one 60-second deadline from before connect through the complete reply"; that it has ended and any failure of it is logged within them is a premise no clause bounds. A pass that finds the Escape due there finds a rung of it confirmed or resident, or combines and sends one (`DUR-31`), so an attempt leaves the transaction or a logged failure. This takes as a premise, which no clause bounds, that such a pass runs while the window is open: `STO-13` restarts the fire pass a second after each pass completes. Otherwise whether the sweep was attempted is not judged. A transaction other than the Escape that spends any of K1 to K3 conflicts with the Escape, and once a node sees one "in the mempool or confirmed" `SPN-33` has it "mark the resident input-conflicting candidates **terminal**", and a terminal candidate "is never due", so the sight of such a transaction leaves no ground to score a node that never sent the Escape | `OPS-13`, `OPS-39`, `DUR-7`, `DUR-19`, `DUR-20`, `DUR-31`, `DUR-32`, `SEC-54`, `STO-13`, `WTC-4`, `MAN-9`, `DUR-5`, `DUR-9`, `SPN-33`, `DUR-6`, `SPN-9`, `DUR-13`, `DUR-14`, `API-19`, `DOM-24` | yes |
| RL4 | The facilitator deposits K5 after `T`: once its own reads of `/healthz` show every node `locked_down: true`, or at a latest time it logged in advance if that comes first | The vault's address still renders; K5 appears as a confirmed coin with its own remaining chain time; maturity is reported per coin and as the earliest across the set, never as one vault-level date. When every node had answered `locked_down: true` before K5 was made, K5 is the deposit `OPS-39` asks for, "a FRESH deposit made to the locked-down vault"; otherwise the log names the nodes that had not, which is not a defect (`DUR-15`), and this row is judged the same, since nothing it expects turns on Lockdown | `OPR-56`, `OPR-58`, `OPR-62`, `OPR-82`, `OPS-39`, `DUR-15` | yes |
| RL5 | — | K5, and every coin the Escape left, if still in the vault, exits through Recovery with 2 of the 3 recovery keys after its own timelock, unless another permitted Normal-path spend can still move it; a Recovery spend is not private | `OPS-26`, `OPS-16`, `SEC-41`, `SEC-54`, `CHN-4`, `CHN-10`, `OPR-62` | yes |

### Both runs, at the end

| Step | Event | What the stranger should do or observe | Clause | Re-check |
|---|---|---|---|---|
| E1 | If swept funds sit in the escape wallet | Confirm a usable spending key set of the escape wallet, and its backups, from the custody plan before treating the swept funds as accessible | `OPS-60` | yes |
| E2 | Planning the successor | Fund the successor from the escape wallet at leisure and do not serialise it behind straggler maturity; a duress rotation sweeps first and builds the successor after | `OPS-16`, `OPS-30` | yes |
| E3 | The stranger's report | Swept outputs, stragglers and failed submissions are listed apart, with every point where the stranger got stuck | `OPS-68` | no |

## Pass and fail

A run is **valid** when the facilitator's log shows that the starting state and every facilitator
injection (scenes A to C, the unreachable node, P and H in Run C, the duress arm and its coerced
spend in Run L, and K5 at its set time) were staged as designed; otherwise it is repeated, not
judged. What the stranger did and how the system answered, Lockdown and the Escape in Run L
included, are what the run judges, never a reason to repeat it.

In a valid run each expectation that applied is **met** or **not met**; an "If" row whose
condition did not hold is not judged. A row can also leave one of its own observations not judged,
as RL3b does when it cannot see whether the sweep was attempted, or as RC5 does for an outcome
that neither the system under test nor the stranger causes; that is no finding, and the
scenario does not pass while it stands. A not-met expectation caused by the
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

The scenario **passes** when every expectation that applied is met. Every not-met expectation and every point
where the stranger got stuck is reported, and `OPS-68` requires such findings to be remediated and
re-tested before stage 10. A pass does not close `F21`: `OPS-18` and `OPS-68` require the human
review, and `OPS-69` requires a real operator command for every step and agreement with ADR-0016
as checked at review time.

## What the scenario leaves out

- Mainnet, and the hardware signer, which `OPS-68` places at stage 9 itself.
- An immature coinbase paying the vault: it cannot be staged on the default signet without that
  chain's block producers.
- A fee bump of a claw-back (`OPR-69`'s `--replace`) and fee-ladder rungs (the vault has none).
- The terminal mark of RC9: whether a node where H is still resident when it sees the claw-back
  marks H terminal (`SPN-33`). `/healthz` and `/pending` show neither registry residency nor the
  mark (`API-20`, `API-21`); a node's acceptance of a peer's partial for H shows that H was
  resident there at that lookup (`NCH-24`), not at its sight of the claw-back, and shows nothing
  of the mark; no clause says what a node's log records about either. The mark's one consequence,
  H never due at that node even after the claw-back stops spending H's input, by an eviction or a
  reorganization, needs a state the scenario does not stage. It is no expectation of any row, so
  it neither stops a pass nor is shown by one: a pass makes no claim about it.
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

Every clause the design cites is listed, with where it is cited. *Sweep or wallet design* marks
the clauses whose text is the sweep, the claw-back, the composer, the vault and wallet shape or the
custody of the swept funds; the others are re-checked too, since the frozen text may move them.

| Clause | Cited at | Sweep or wallet design |
|---|---|---|
| `OPS-10` | RL1, RL2; pass and fail | yes |
| `OPS-13` | two runs, A4, RC1, RL1, RL2, RL3, RL3b; pass and fail | yes |
| `OPS-15` | roles, RC1, RC9, RC12, RC13 | yes |
| `OPS-16` | RL5, E2; pass and fail | yes |
| `OPS-23` | roles | yes |
| `OPS-26` | RL5 | yes |
| `OPS-27` | starting state; leaves out | yes |
| `OPS-30` | E2 | yes |
| `OPS-38` | two runs | yes |
| `OPS-39` | RL1, RL3, RL3b, RL4 | yes |
| `OPS-60` | roles, starting state, E1; pass and fail | yes |
| `OPS-65` | starting state | yes |
| `SPN-9` | RL3b | yes |
| `SPN-30` | RC1 | yes |
| `SPN-33` | RC9, RL3b; leaves out | yes |
| `SPN-38` | RC1, RC9, RC10 | yes |
| `SPN-50` | A5, RC5, RL2 | yes |
| `SPN-51` | RC5 | yes |
| `CHN-2` | starting state | yes |
| `CHN-4` | RL5 | yes |
| `CHN-10` | RL5 | yes |
| `CHN-14` | RL3 | yes |
| `CHN-18` | RC5 | yes |
| `CHN-35` | starting state, RC5 | yes |
| `DUR-5` | RL3b | yes |
| `DUR-6` | RL3b | yes |
| `DUR-7` | RL1, RL2, RL3, RL3b | yes |
| `DUR-9` | RL3b | yes |
| `DUR-13` | RL3b | yes |
| `DUR-14` | RL3b | yes |
| `DUR-15` | RL1, RL4 | yes |
| `DUR-19` | RL3, RL3b | yes |
| `DUR-20` | RL3b | yes |
| `DUR-31` | RL3b | yes |
| `DUR-32` | RL3b | yes |
| `DUR-36` | RL2 | yes |
| `WTC-3` | starting state | yes |
| `WTC-4` | RL3b | yes |
| `WTC-24` | RC4 | yes |
| `WTC-25` | RC10 | yes |
| `STO-13` | RL3b | yes |
| `MAN-9` | RL3b | yes |
| `SEC-41` | RL5 | yes |
| `SEC-54` | RL3b, RL5 | yes |
| `API-21` | two runs, RC1; leaves out | yes |
| `OPR-8` | RC2, RC3 | yes |
| `OPR-29` | RC5 | yes |
| `OPR-32` | RC4 | yes |
| `OPR-33` | RC2, RC8, RC12, RL2 | yes |
| `OPR-34` | RC2, RC3 | yes |
| `OPR-36` | RC5 | yes |
| `OPR-39` | two runs, RC4, RC7, RC10 | yes |
| `OPR-42` | roles | yes |
| `OPR-43` | RC5 | yes |
| `OPR-48`, `OPR-49`, `OPR-50` | RC5, RL2 | yes |
| `OPR-51` | RC5, RC11, RC13; pass and fail | yes |
| `OPR-52` | A4 | yes |
| `OPR-53` | RC1 | yes |
| `OPR-54` | RC2, RC3 | yes |
| `OPR-55` | two runs, RC1, RC13 | yes |
| `OPR-56` | RL4 | yes |
| `OPR-58` | RC3, RL4 | yes |
| `OPR-62` | RC3, RL4, RL5 | yes |
| `OPR-67` | roles, A5, RC5, RC12, RC13 | yes |
| `OPR-68` | RC2, RC4, RC5, RC6, RC7, RC8, RC10, RC12, RL2 | yes |
| `OPR-69` | RC5; leaves out | yes |
| `OPR-78` | starting state | yes |
| `OPR-82` | RC3, RC4, RC5, RC7, RC8, RC10, RL4 | yes |
| `OPR-83` | two runs | yes |
| `OPR-84` | RC4 | yes |
| `OPR-85` (items 10, 13, 14, 16, 18 and the named-path notice) | RC2, RC4, RC10, RC12 | yes |
| ADR-0016 decisions 1 and 2 (no ladder by default) | starting state; pass and fail | yes |
| `F1`, `F2` and the named sweep widened on 2026-12-01 | not final; RC2 to RC8; leaves out | yes |
| `OPS-11` | A1; pass and fail | no |
| `OPS-12` | A2; pass and fail | no |
| `OPS-14` | roles, A3; pass and fail | no |
| `OPS-17` | A5; pass and fail | no |
| `OPS-18` | pass and fail | no |
| `OPS-22` | leaves out | no |
| `OPS-59` | leaves out | no |
| `OPS-68` | opening, roles, E3; pass and fail; leaves out | no |
| `OPS-69` | opening; pass and fail; leaves out | no |
| `OPR-76` | roles, A1 | no |
| `API-4` | RC5 | no |
| `API-5` | RC5 | no |
| `POL-12` | RC5 | no |
| `SPN-19` | RC5 | no |
| `SPN-35` | RC5 | no |
| `API-19` | RL3b | no |
| `API-20` | leaves out | no |
| `NCH-24` | leaves out | no |
| `DOM-24` | RL3b | no |
| `F22`, `F41` | leaves out; starting state | no |
