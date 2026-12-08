# Milestone 3 decision register

This record consolidates decisions and queues work; it changes no rule and closes no finding.
Evidence links below are pinned to repository base
`36d37d6e001209d9a058e1d4b04a9aec49b6e7db`; the original evidence baseline is
`8b123b35ce3ae69f793f99f72781db15f902683a`. Later direct owner authority for F48,
F1, F2 and retained-floor design is recorded below. Earlier records' pending-choice language
and historical comparisons must be interpreted through this register, not as current authority.

## Recorded authority

The F48 pick is the owner's direct decision of 2026-11-24, withdrawing the prior
option-1 pick. The direct scope answers of 2026-11-24 and 2026-11-25 on
`bps-xmq1.9`, comment 364, strengthen the earlier F1/F2 scope record in comment 360.
The unconfirmed-change direction was deferred pending retained-floor design and is now
recorded in `bps-xmq1.9`, comment 373.
The F3/F4/F13 pick retains its acceptance under the owner's standing panel rule of
2026-11-05; the owner may overrule it before landing. Authority extends only to the
stated scope. On 2026-12-02 the owner scheduled `bps-xmq1.10` for the text-only change
that states the F3, F4 and F13 premises, recorded under those findings below.
On 2026-12-02 `bps-xmq1.9` was scheduled for the F48 amendment under the owner's standing rule of
that date that a question on which the recommendation and the independent assessments agree is
settled without a separate owner answer; the amendment is recorded in the table and under F48 below. The owner has chosen the retained-floor direction and authorized drafting
under the conditions below. The final text goes back to the owner before landing.

| Pick | Authority and record | Exclusions |
| --- | --- | --- |
| F48: forbid `non_witness_utxo` in node `/sign` PSBTs at existing decode steps; accept absence subject to other checks. | **Direct owner decision, 2026-11-24:** “yes”; reason “I don't see why it's hard to refuse a syntatically invalid request”; “follow rec” on keeping decode step 17. Prior option-1 pick (`bps-xmq1.9`, comment 359) withdrawn. | Post-nonce, post-PIN for Spend, with no reordered or new pre-PIN check. Normative/API amendment and formal correspondence pending; diagnostics and parser mechanics unchosen. |
| F1: document supported states and design bounded coin selection. | **Direct owner answer, 2026-11-24:** “follow rec”. `bps-xmq1.9`, comment 364, strengthens comment 360. | OPR-33 reopened for design only. Skipped coins still count; DUR-22 unchanged. No algorithm, topology, proof carrier, amendment or implementation chosen; no completed supported-state promise. |
| F2: discover and build over resident vault-authorized change with existing backend calls and unchanged node ingress. Keep a strict view for one confirmed root, one resident parent and one unspent vault change leaf. | **Accepted under the owner's 2026-11-05 panel rule, 2 of 3.** `bps-xmq1.9`, comments 373 and 374. The owner requested support for unconfirmed coins on 2026-11-24 in comment 364 and approved the tenth call on 2026-12-01 in comment 374. | No new pre-sign ancestry gate or backend epoch call. See `OPR-39` for the narrow Spend case and F2 below for the remaining decisions. |
| Retained floor: exclude ancestry conflicts from protected value. Retire an Escape only if this node never released a partial for it and a node-authorized transaction outside its family has spent one of its inputs and reached ten confirmations. | **Direct owner answers, 2026-11-25 and 2026-11-29.** `bps-xmq1.9`, comment 365, and `bps-2egj`, comment 366. | The guarantee covers this node's automatic Escape signatures for the protected cohort of checked records. The certificate proof and the owner’s reading of final text are required before landing. The separate unconfirmed-change direction is recorded under F2. |
| F3/F4/F13: conditional progress with named enabling and bounded-service premises. | **Three of three readers.** `bps-xmq1.10`, comment 358. | Scope only; no mechanism, service bound, requirement or ADR change. No residual is newly accepted. |
| F3/F4/F13 premises: F3's receipt-only exception meets the scope, its premise named in full; F4 keeps the one shared nonce high-water; F13's service and enabling premises are stated in slots. | **F3 and both F13 premises accepted under the owner's 2026-11-05 panel rule, 4 of 4 each. F4: direct owner decision, 2026-12-02.** `bps-xmq1.10`, comment 398. | Text only, at `NCH-36`, `NCH-37`, `NCH-38`, `DUR-15` and the three findings. No mechanism, theorem, ADR decision or finding closure. The raw-sample receipt reading is design candidate `bps-7d6q`. |
| F48 amendment: the rule's home is `SPN-8`, pointed to by `SPN-5` gates 17 and 18, `API-5`, `SPN-43` and `SPN-50`; the existing undecodable-PSBT HTTP 400 with an error body, no detail text specified; a fourth formal reading, current, with a paired exhibit; `NCH-27` answers a relayed copy that fails a peer's gate 17 or 18 decode `ACCEPTED`, receipt only; refresh strips its wire PSBTs after the signer's verification (`OPR-65`). | **Error detail and formal correspondence accepted under the owner's 2026-11-05 panel rule, 3 of 4 each; the relayed copy, 4 of 4. Refresh stripping: direct owner decision, 2026-12-02 (three of four assessments had recommended it; the fourth stated the same rule). Scheduling: under the owner's standing rule of 2026-12-02 described above, not a separate owner answer.** `bps-xmq1.9`, comments 399 and 400. | No new pre-PIN check, reordering, error name, error detail, wire field or replay-log entry; no ADR decision change. `OPR-33` and `bps-5o4v` untouched. F48 closes; `bps-xmq1.9` stays open for F1 and F2. |
| Refresh size bound (`bps-5o4v`): the whole-inventory size preflight does not apply to `refresh`; `OPR-35`'s 100 000 vB bound applies to each batch of at most 24 inputs, which no batch can reach at a permitted shape (`BtcPolicy.Feasibility.refresh_batch_fits`). | **Accepted under the owner's 2026-11-05 panel rule, 3 of 4 (the fourth assessment argued for the same rule and could accept it). No new limit, and the scheduling: under the owner's standing rule of 2026-12-02 described above, not a separate owner answer.** `bps-5o4v`, comment 407. | No new limit, error name, wire field or exit code; no node rule or ADR decision change. The whole-inventory evidence requirement and `OPR-65`'s strip and request size check are unchanged. How the retained-parent bound counts a refresh stays open (`bps-j5la`). |
| `clawback --all` size bound (`bps-2ojv`): the size preflight before any candidate or parent read measures no shape for `clawback --all`; `OPR-35`'s 100 000 vB bound applies to its one sweep over `U`, checked once the accepted pass has fixed `U`, so an immature coinbase left out of `U` causes no size refusal. | **Accepted under the owner's 2026-11-05 panel rule, 3 of 3.** `bps-2ojv`, comments 412 and 413. | No new limit, error name, wire field or exit code; no node rule or ADR decision change. `clawback --all` keeps no size refusal before the reads, so a vault too large to sweep in one transaction is refused after every scanned coin's evidence is read. The whole-scan evidence requirement, the named and `--replace` claw-backs' preflight and the retained-parent bound are unchanged. |
| Claw-back ingress for an input spent in a block (`bps-2se8`): at `SPN-50`'s replacement test a resident is a transaction in this node's mempool, found by a batched mempool spender read (`WTC-2`); an absent input with no mempool spender keeps `SPN-25`'s tolerance, so a claw-back over coins a confirmed claw-back already spent, over the same ordered outpoints or an overlapping set, is signed and answered `Accepted`, and `WTC-24` refuses its assembly while that block stays in the active chain. | **Settled under the owner's standing rule of 2026-12-02 for questions with rough agreement, not a separate owner answer: the recommendation and two of three assessments supported this reading, the third the registry reading. The owner may still overrule it.** `bps-2se8`, comment 434. | No new refusal code, wire field or confirmation lookup; `ADR-0022` decision 3's ingress tolerance is unchanged. A spender this node never accepted fails the test; `API-13` says "a mempool-spent input fails `WTC-25`'s replacement test". The same question for a refresh under `SPN-43` is open (`bps-abvw`). |
| A duress entry refused at the lockout or clock checks (`bps-gxdr`, `bps-ws5c`): the arm hook at gate 12 looks every request up once in `SPN-23`'s exact index and binds the intent to the pair a match names, so a refusal at gate 13, 14 or 16 after a match stages a bound intent and a later holder decision on that pair inherits its mark. The lookup reads the retained entries gates 19 and 20 read: a retained acceptance over the base64-decoded spend, Escape and every rung, or a recorded Spend refusal whose incoming Escape has an exact retained binding, with vault, expiry and policy version and no PSBT parse; a decode failure or a ladder of more than 3 rungs is a miss and the refusal stands. The index and nonce space stay under the sign lock and the intent under the store lock inside it; decoding runs in `SPN-16`'s lock-free window, and the added hold is stated as work, with no time figure. | **Direct owner decisions, 2026-12-03:** a refused duress entry marks the exact payment it names, amending the 2026-10-02 binding rule recorded on `bps-8s0.34` and `ADR-0023` decision 12's refused-Carriers sentence on decoding and gate order; the mark is written once at gate 12; and a recorded refusal counts as a match as well as a retained acceptance. **The exact-match key and the locks: accepted under the panel rule, two of two. Direct owner confirmation, 2026-12-03, after two of two assessments recommended the same: the mark stays at the two non-staged exits at gates 15 and 18, extending the binding to them.** `bps-gxdr`, comment 436. | No other gate, ADR decision or authority changes: a refused Carrier still opens nothing, selection at gates 13, 14 and 16 takes `DUR-10`'s existing-entry-or-reserved-slot rule, and nothing reads the PIN verdict. A request that matches at gate 12 carries that pair from gate 12, readable by another Carrier's holder decision before the request retires; one that matches and leaves by a non-staged exit, at gate 15 when Lockdown latched during it or at gate 18 when a rung fails after a recorded-refusal match, keeps the pair and its duress bit in its tombstone, with the effects `SPN-23` lists. The limits stated at `DUR-34` stay open: a retained key pruned before gate 12 looks, changed PSBT bytes, a re-quoted expiry (`bps-v6on`), and a gate 10 refusal or a request never received. |
| Which `OPS-13` branch governs when some nodes do not answer (`bps-xgb7`), and what its first branch claims (`bps-1aa2`, `bps-yafh`, `bps-tz7f`): the first branch applies only when all `n` nodes report `locked_down: true`; with fewer, whether the other nodes answer `locked_down: false` or do not answer, the Operator races with a claw-back (`OPS-15`). Beside the first branch's conclusion, `OPS-13` says "no theorem carries this, and it rests on the premise that fewer than `t` of the vault's node identities are compromised", each counted once whether it reports `locked_down: true` falsely, its signing key has been extracted, or a reply can be made in its name. The first branch's sweep-outcome sentence is replaced by an on-chain check of which vault coins the Escape spent, which another transaction spent and which remain, since a partial an honest node released before it armed is not revoked (`DUR-8`) and can still count toward the signing quorum for a coerced hot spend. | **All `n`: direct owner decision, 2026-12-04, after two of two assessments picked it; it replaces the count of at least `t` that the owner decided earlier the same day after two of two assessments recommended it.** `bps-xgb7`, comments 536 and 604. **The premise and the on-chain check: accepted under the panel rule, two of two, by the owner's direction of 2026-12-04 to settle them that way.** `bps-1aa2`, comment 606; `bps-yafh`, comment 607. **The first branch's result named by what the reports bear on, new hot partials: direct owner decision, 2026-12-05, after two of two assessments picked renaming.** `bps-tz7f`, comment 628. | The Recovery sentence and its `SEC-54` qualification, the time-critical warning and the race's quorum condition are unchanged; no node rule, ADR decision or formal declaration changes. The earlier count needed no counted node to be compromised, a premise it did not state, while `SEC-2` keeps A5, "`c < t` compromised nodes", in scope for the design; at that count one latched node and `t − 1` false reports reach `t`. Not chosen: keeping the count of `t` with that premise stated; keeping the two-outcome sweep sentence, alone or with the coerced hot spend as an exception, since an already-signed payment, an in-flight claw-back or a user-signed refresh (`OPS-10`) moves coins in none of those ways. The first branch's result is named by what the reports bear on, new hot partials (`bps-tz7f`): a node latched only because it was poisoned (`DUR-9`) did not run the safety track, which `DUR-2` says "is keyed on the duress PIN alone plus `t`-of-`n` confirmation", and such a node "MUST release nothing" (`DUR-9`), so its report still bears on new partials. |
| The terminal mark in step RC9 of the signet scenario design (`bps-tdy0`): whether a node where H is still resident when it sees the claw-back marks H terminal (`SPN-33`) is not judged by the scenario; RC9 judges the pending-log removal, the mark is listed under the design's "What the scenario leaves out", and a pass makes no claim about it. | **Accepted under the panel rule, two of two.** `bps-tdy0`, comment 562. | Design text only; no node rule, node surface, ADR decision or formal declaration changes. Not chosen: a staged resident case, for which no evidence of the mark exists, since `/healthz` and `/pending` show neither residency nor the mark (`API-20`, `API-21`), a node's acceptance of a peer's partial for H shows residency only at that lookup and nothing of the mark (`NCH-24`), and the mark's one consequence needs the claw-back to stop spending H's input, by an eviction or a reorganization, which the scenario does not stage; and recording the mark as not judged in each run, which under the design's "Pass and fail" would keep it from passing in every run where RC9's condition holds. |
| How the signet scenario design scores an outcome that neither the system under test nor the stranger causes (`bps-jbes`): in RC5 and every row that holds a claw-back to RC5's observations or expects one to compose, the observations such an outcome prevents are not judged for that request and the outcome is logged with the reason the program or node reported; what the program's own clause requires for it is still judged, such an observation is a defect finding or a finding on the procedure only where evidence shows that the system or the stranger caused the outcome, nothing is repeated, and the scenario does not pass while such an observation stands. One rule in RC5 replaces its two earlier exceptions for the rows that borrow its observations. | **Accepted under the panel rule, two of two.** `bps-jbes`, comment 587. | Design text only; no node rule, operator-program rule, ADR decision or formal declaration changes. Not chosen: leaving those observations not expected, so that a run could pass, which would let a program or node whose behaviour looks like such an outcome pass; judging a repeat of the request, which the design's "Pass and fail" rules out ("never a reason to repeat it"); and not expected only where logs that do not come from the system under test show the cause, which would decide what shows a definite no-delivery (`bps-ys73`) and whether a lost reply can be told from a dropped one (`bps-wxjq`). |

All other protocol and semantic choices remain **open with the owner**. Future design,
service and evidence authors own the corresponding proposals and evidence, not authority
to change those choices. F48 closed with its 2026-12-02 normative amendment; the other
selected findings remain open. There is no fresh triage here.

## Findings, evidence and completion

Each entry gives the smallest next change and evidence required to complete that change,
not criteria claimed satisfied by this writing pass.

**F48 — closed by the 2026-12-02 amendment.**
[The decided format/decode form](f48-node-prevtx-decision.md#decided-formatdecode-form)
owns the assessment, quotations, earlier-failure effects, replay condition and excluded
observations. Presence is invalid request format at the existing decode steps, distinct
from the historical late policy check and from `ParentRule.refuse`'s refusal of absence.
Completion required the named SPN-5/SPN-8/API-5 and variant-decode amendment, preserved cache
eligibility, and formal correspondence. All three are met. The rule's home is `SPN-8`, and
`SPN-5` gates 17 and 18, `API-5`, `SPN-43` and `SPN-50` point to it. A decode failure is not an origin
the replay log records, and `SPN-24`'s cache-eligibility text is unchanged. The decided reading
`ParentRule.refusePresent`, selected by `currentParentRule`, has its paired exhibit
`Exhibits.Feasibility.f48_presence_refused_under_current` and a CI control that flips it back.
The formal model reads the rule as part of the bytes a node measures, not its gate placement or
its nonce, relay and staging effects. The record still supplies only a PIN-outcome argument
conditional on reaching decode, not a byte-length, timing, intent-equality or production
theorem. `NCH-27` and `OPR-65` were amended with it; no ADR decision changed. F48 moves to the
withdrawn findings.

**F1 — supported-state documentation and bounded-selection design authorized.**
[Conditional feasibility, F1](conditional-spend-feasibility.md#f1-confirmed-value-can-exceed-construction-or-existence-bounds)
separates `Exhibits.Feasibility.dust_stops_composer_only` from
`fragments_infeasible` and `toxic_infeasible`, under that section's explicit abstract
cost, retention and coverage assumptions. `OPR-33` once said “there is no coin selection and no
omission.” The owner's “follow rec” of 2026-11-24 (`bps-xmq1.9`, comment 364)
authorizes both the supported-state/refusal contract and bounded-selection design,
reopening OPR-33 for design only and strengthening comment 360. At that decision DUR-22 said
“What the coordinator composes over (`OPR-33`) never changes this denominator.”
The F1 authorization left the rule in force at the time untouched. Coin selection still
cannot narrow the signer's own floor (DUR-22). No algorithm, topology, proof carrier,
adoption or implementation is chosen. Completion requires a stated domain,
construction-versus-existence distinction and boundary refusals, without a universal exit
promise, plus a bounded-selection proposal for owner approval before any amendment.

**F2 — strict view, ordinary release, retry, parent loss and joint design scope recorded.**
[Conditional feasibility, F2](conditional-spend-feasibility.md#f2-authorization-and-a-bounded-view-are-separate-obligations)
pins `Exhibits.Feasibility.prior_spend_composer_refuses` and `deep_chain_infeasible` to
their confirmed-inventory refusal and over-depth fixtures. OPR-39 says
“prove authorization from the vault-spend ancestry — never merely from a script paying
the vault”. The owner's 2026-11-24 answer was “We should review this limitation of
unconfirmed coins. Call a panel to design support for it” (`bps-xmq1.9`, comment 364).
The owner rejected keeping one Spend in flight as the permanent limit.
The direction is to discover and build over resident vault-authorized change using existing
backend calls, with node ingress unchanged. SPN-25 says an absent or unconfirmed prevout
“is tolerated here”. The direction adds no pre-sign ancestry gate or new backend epoch call.
Accepted under the owner's 2026-11-05 panel rule, 2 of 3 (`bps-xmq1.9`, comment 373).

OPR-39 requires “one bounded internally consistent backend view”. Agreeing opening and
closing reads can still combine observations from different views. If a parent disappears
after a child was accepted, the pending child can hold Hot budget and block refresh until
the applicable collection or ledger rules release it. The current node checks and
protected-value floor still govern.

Keep the strict view. Support one mature confirmed root, a resident vault-authorized
parent spending it and one unspent change leaf. A positive `gettxout` with mempool included
must witness that leaf at the scan's tip. Refuse every other unconfirmed shape. Wait for
confirmation and reconcile before making a new request. Accepted under the owner's
2026-11-05 panel rule, 2 of 3 (`bps-xmq1.9`, comment 374).

On 2026-12-01 the owner answered “Yes, add gettxspendingprevout as the tenth call.”
This authorizes widening `OPR-32` to the targeted read-only mempool spender lookup returning the
spending transaction within the existing reply bound. “No generic method string, no batch”
continues to apply. The owner also answered “Yes, clean the old bps-xmq1.9 comments (wording only).”

Keep ordinary Hot release as it stands. Add no pre-release ancestry check to the node
or the composer. `WTC-24` says “Before assembling, a node MUST validate the candidate's
ancestry”. A node can release an ordinary share for live change whose parent it never accepted
locally, then refuse assembly. A holder of a full quorum can still complete the exact
user-signed transaction. An exposed Hot booking is not refunded at collection, and the
wallet's 24-ancestor cap is not enforced by the backend on the wallet's behalf. This gap
alone does not pay a destination the user did not sign for, authorize an under-floor automatic
Escape on an honest node, or expose the PIN class before `T`. Accepted under the owner's
2026-11-05 panel rule, 2 of 3 (`bps-xmq1.9`, comment 375, 2026-12-01).
The owner also approved removing the internal label from the bead description, wording only,
on 2026-12-01 (comment 375).

The strict composer takes only one verified parent and refuses additional spendable coins
or ancestry. It requires neither a composer record nor a replacement rule.

Keep the landed single-root behavior and disclose the extra-deposit block. Design wider F2
discovery and F1 bounded selection together. Accepted under the owner's 2026-11-05 panel
rule, 3 of 3 (`bps-xmq1.9`, comment 376). First decide the supported states and what the wider
view must prove. Then decide topology, exact work and storage budgets, omission policy
and refusal reasons for the wider shape. F1 stays approved for design only.
No selection or omission rule is adopted. The landed decisions and the release freeze
remain in force, and F2 stays open for the wider supported states.

Treat a well-formed positive leaf at a different tip as observed tip movement. Discard the
entire bracket. Use fresh reads, at most three brackets total across both triggers, the
existing per-call limits, and no new invocation deadline or diagnostic read. A fresh complete
confirmed bracket can take the confirmed path. A null, malformed reply or unsupported
shape still terminates the attempt. Confirmation before the tipless spender lookup can
leave no retry evidence. Accepted under the owner's 2026-11-05 panel rule, 2 of 3
(`bps-xmq1.9`, comment 377).

Keep the parent-loss behavior and disclose its limit. An Escape misses its sweep window if
the parent change stays unavailable. Lockdown still applies on armed nodes. The child can
keep its slot and booking, and released shares can still be used if the exact input returns.
The operator program gains no channel for broadcasting the parent. Accepted under the
owner's 2026-11-05 panel rule, 3 of 3 (`bps-xmq1.9`, comment 377).

On 2026-12-01 the owner agreed to finish the five smaller unconfirmed-change decisions
before starting the joint design. The owner has
been told of the retry and parent-loss picks and can overrule them.

On 2026-12-01 the owner kept the one-output watch. A null can mean the parent vanished,
the child never appeared or the change was already spent. The operator reconciles
independently before reissue. There is no second read of the parent output
(`bps-xmq1.9`, comment 378).

On 2026-12-01 the owner approved both named claw-back paths directly because they amend
ADR-0022 decision 3. The strict named unconfirmed path together with the named confirmed
fix had support from 2 of 3; the named confirmed fix had support from all 3. Retain the full
scan and chain evidence and check mempool liveness only for the named confirmed inputs.
Alternatively sweep exactly one named unconfirmed leaf under the one-root proof, pricing
the sweep alone. The ten methods, node rules, Spend rules and all-coins mode continue to
govern. This decision left composer records and the leaf fee bump open. Wider discovery
and bounded selection follow jointly. Mixed inputs, more roots and a parent-inclusive fee
target belong there
(`bps-xmq1.9`, comment 378).

Both remaining questions tied on the first ballot and went to one consensus round.
The private authorization record gains one versioned ordered-outpoint field for Spend
and claw-back, 36 raw bytes per input plus framing, retained through authorization and
written before the first request byte. It adds no signing authority or permission to
reissue from a null watch. Accepted under the owner's 2026-11-05 panel rule, 3 of 3
(`bps-xmq1.9`, comment 379).

On 2026-12-01 the owner approved confirmed-now fee bumps, supported 3 of 3 in the
consensus round. The owner made the choice directly because it replaces the scan-skip
sentence in ADR-0022 decision 3. A bump selects one earlier claw-back record and runs a
fresh complete confirmed scan. Its recorded inputs must be confirmed and mature now
with both mempool-inclusive reads null. Independent block-qualified evidence covers
every scanned coin, supported 2 of 3 in the final round. The explicit rate still
governs. A leaf bump can pass only after the parent confirms. The ten methods, their
caller permissions and the node verdicts stay as specified. This closes the smaller
unconfirmed-change decisions. Wider search and bounded coin selection come next as a
joint design (`bps-xmq1.9`, comment 379).

**Joint discovery and bounded-selection design — supported states and proof scope.**

Three exact rules tied at one vote each. After one consensus round, the optional-change
variant with a wider named sweep drew two of three votes. The required-change variant
with the existing named sweep drew one. The current limits, several independent
pending parents and chains drew none. A subsequent check verified a P1 in omitting
change. On 2026-12-01 the owner made all three decisions directly. They reopen the
strict view in ADR-0012 and `bps-xmq1.9` comment 374 and the named sweep in ADR-0022
decision 3 and comment 378.

1. Support one pending parent consuming one or more mature confirmed roots and
   leaving exactly one vault output. Its change can be used beside other mature confirmed
   coins, with bounded selection. Read the other coins individually at the scan tip.
   Separate same-tip reads do not establish that the coins were live together. Disclose
   that several independent pending parents and change of unconfirmed change are unsupported.
2. Require the change in the Spend, paired Escape and every rung, with the same exact
   input set. In the verified case, a 100,000-sat root funds a parent leaving 40,000 sat
   of change, then a 1,000,000-sat deposit confirms. An Escape over the deposit alone
   delivers 997,850 sat and passes the composer's 988,000-sat floor. A node still
   counting the earlier Escape requires 1,083,000 sat and withholds its share. The required
   input means the signed pair fails if the parent leaves the mempool, even when the confirmed
   coins would suffice. The operator reconciles independently and composes again when eligible.
3. Use the same one-parent proof for a claw-back that names one unconfirmed change
   output, including a parent spending several roots or other mature confirmed coins
   in the scan. The named output is its only input. A node can assemble only if it
   accepted the parent itself. The `--all` and named-confirmed modes remain as specified.
   The confirmed-now bump still waits for parent confirmation.

These decisions belong to the joint design opened by comment 376. `OPR-33`, `OPR-34`,
`OPR-39`, `OPR-68`, ADR-0012 and ADR-0022 decision 3 stay as landed until the joint
design is complete. Dated amendment notes will accompany the affected text then.
The remaining decisions, in order, are the selection rule and its coverage rule,
discovery and transaction budgets, refusal reasons and retry, then watch and parent-loss handling.

**Joint discovery and bounded-selection design — selection, budgets, refusals, retry, watch and
disclosures.**

Four more review rounds ran on 2026-12-01 and 2026-12-02. The second tied at one vote each
for three exact selection rules. The owner asked for the third with two additional
assessments, six in all. The points below are accepted under the owner's 2026-11-05 panel
rule, design only. Counts are over four assessments, with the third round's six-assessment
count in parentheses. `bps-xmq1.9` comment 381 holds the full lists.

1. Selection. Every Spend compares the required change alone when a parent is pending, the
   all-input set, and the prefixes of fixed search orders, 4 of 4 (6 of 6). Every candidate
   passes every check: payment and dust change, the fee cap, the 598-input release screen,
   100,000 vB, the 64 MiB projection, the ladder derived as landed with each rung's
   coverage disclosed, the wire projection and base Escape coverage of the whole floor.
   Passing candidates rank by greatest base Escape delivery, then more inputs, then the
   smallest canonical outpoint list, 3 of 4 (5 of 6). The floor is the sealed coverage
   percentage of the whole known value: every mature confirmed coin other than the parent's
   spent roots, whether selected or left out, every verified immature coinbase, and the
   required change once. This changes which inputs are used in
   wallets that compose today. At 2-of-3 and 95%, forty 100,000-sat coins at 1 sat/vB still
   use all forty and deliver 3,993,506 sat against 3,800,000. A 100,000,000-sat coin with
   100 deposits of 330 sat at 232 sat/vB is spent alone for a 57,072-sat fee instead of
   3,792,272, and delivers 99,952,904 sat instead of 96,250,704. A 10,000,000-sat coin with
   699 deposits of 546 sat at 1 sat/vB, refused today at 700 inputs, uses 598 inputs if the
   wire check passes, delivering 10,229,628 sat against 9,862,572.
2. Budgets apply to the new Spend composition and the widened named sweep only. They never
   apply to the landed all-coins, named-confirmed or bump modes, or to the watch after
   dispatch. The budgets are 1,024 scanned rows per bracket, 21,524 backend calls, 1 GiB
   cumulative raw replies, 128 MiB unique parent evidence per bracket and 512 MiB peak live,
   each 4 of 4 (6 of 6). Cumulative decoded is 256 MiB, 3 of 4 (4 of 6); a third bracket
   can then refuse a wallet the first admitted. Each budget is charged before its call or
   allocation. Exhaustion is a typed refusal before key, PIN and ingress, never a
   truncated view. No new overall deadline is added; comment 377 stays.
3. One spender lookup per pending parent, from the first null mature root in canonical
   order. That transaction's own inputs must be exactly the mature roots that read null,
   4 of 4.
4. Refusals follow the typed list of comment 381, 4 of 4. The reason for a second spender is
   deleted, and "vault coin unavailable" covers a null root the proved parent does not
   spend. Every refusal comes before the preview, key, PIN and ingress and names no coin.
   "This search found no covering set", "no covering set exists" and "the payment cannot
   be funded" are distinct.
5. A fresh bracket redoes the scan, proof and selection from fresh reads, and the preview
   is the final bracket's. A parent that confirmed between brackets leaves an ordinary
   confirmed coin, 4 of 4.
6. After signing there is no new read, report or action, and the one-output watch stays as
   landed (comment 378), 4 of 4. `OPR-51` will gain the words that another spent input is
   also a possible cause of a null.
7. Former change after its parent confirms gets disclosure only, no rule, 4 of 4. Forcing it
   in can refuse a payment that works.
8. Disclosures: eighteen items in the documentation, listed in comment 381, two of them
   first included 3 of 4 and the rest 4 of 4. A separate preview notice carries the items that apply,
   3 of 4, by a mapping settled item by item.

Still open, for the owner or for drafting: the third search order (two variants that
differ in one constant) and the bound for "no covering set exists" (the size count, 598, or
the smaller of the two), each tied 2 of 4 although 4 of 6 favored one option; the
disclosure that the next Spend is refused while a payment over pending change is in the
mempool (2 of 4 each way); the reason label for a parent input whose coin read live at the
first read (2 of 4 each way); the named pending sweep's own notice; whether to raise the
cumulative decoded budget from 256 MiB to 384 MiB, which removes the third-bracket refusal;
one notice sentence proposed by one assessment; and the final wording of the disclosure on
the parent's earlier Escape. `OPR-33`, `OPR-34`, `OPR-35`,
`OPR-38`, `OPR-39`, `OPR-43`, `OPR-46`, `OPR-51`, `OPR-68`, `WTC-28/29`, `CHN-18`,
ADR-0012 and ADR-0022 decision 3 stay as landed until the amendment, which follows the
open points.

**Joint discovery and bounded-selection design — owner answers, drafting ballot and the
amendment.**

On 2026-12-02 the owner answered the four open questions (`bps-xmq1.9`, comment 382). The
third search order uses the fixed constant 100,000. "No covering set exists" is said only when
the required change and the K − 1 highest-value optional coins (without a required change, the
K highest), at zero fee, fall strictly below the floor, K being the `CHN-34` size count: 620 at
2-of-3 and 268 at 8-of-15. Otherwise the refusal is "this search found no covering set". The
next-Spend disclosure goes in as item 19, with the Hold defined where it stands. A parent input
whose root read live at the opening read is refused as "vault coin unavailable". The
cumulative decoded budget stays 256 MiB, 3 of 4 in the third round; a third bracket after two
tip movements can refuse a wallet the first admitted. The owner has been told and may still
raise it.

A drafting ballot of four assessments followed. Item 17's wording, naming the parent's own
Escape and saying the wallet cannot see when a node stops counting it, was accepted under the
panel rule, 3 of 4. The named pending claw-back's notice carries items 10, 16 and 18 and the
sentence on a replaced, evicted or conflicted parent, accepted under the panel rule, 4 of 4.
Showing item 5's counts-once sentence when nothing is left out tied 2 of 4. Every assessment
accepts either reading, so the notice leaves it out and the point stays open.

The design of comments 376, 380 and 381, with these answers, is now requirement text in
`OPR-33`, `OPR-34`, `OPR-35`, `OPR-38`, `OPR-39`, `OPR-43`, `OPR-46`, `OPR-51`, `OPR-68`,
`WTC-28`, `WTC-29`, `CHN-18` and the new `OPR-83` (selection), `OPR-84` (budgets) and `OPR-85`
(disclosures and notices). ADR-0012 and ADR-0022 decision 3 carry dated amendment notes. `F1`
and `F2` are narrowed and stay open, and the release freeze stays.

A further ballot kept the order of `OPR-39`'s refusal reasons, 4 of 4, accepted under the
panel rule (`bps-xmq1.9`, comment 393). The first reason in the list applies, so the owner's
`vault coin unavailable` label for a parent input whose root read live applies when no earlier
reason in the list does, for example a parent that also leaves two vault outputs.

Four more points were settled, each accepted under the panel rule (`bps-xmq1.9`, comment 396,
which supersedes the item 19 wording recorded in comment 382). Item 19 now also ends when
the payment over pending change leaves the mempool on its own, 4 of 4; the earlier wording
omitted that case. The Spend notice carries item 19 whenever the Spend requires pending
change, 4 of 4. On such a Spend it also carries "This wallet's floor counts the change once
for the roots its parent spent.", even when nothing is left out, 4 of 4 after one consensus
round; this settles the counts-once point above. The search and funding refusals carry no
sum of mature confirmed coins left out, which has no defined set when no candidate is
selected, 3 of 4.

**Retained-Escape floor — owner chose the direction and authorized drafting.**
The preexisting availability defect is recorded on `bps-2egj`. The owner answered
“E, with the value of 10” on 2026-11-25 and gave the remaining answers on 2026-11-29.
The full answers are recorded on `bps-xmq1.9`, comment 365, and `bps-2egj`, comment 366.

- Exclude a predecessor's restored inputs from protected value when ancestry proves
  that it and the Escape under evaluation cannot confirm on one branch. Retire an
  Escape only if a node-authorized transaction outside its family spends one of its
  inputs and reaches ten confirmations, and this node has never released any partial
  for that Escape, including a partial from an earlier rung or alias.
- Protect the selected Escapes with complete checked accounting records when this honest
  node first releases a controlled partial. This honest node must never supply
  automatic Escape signatures for two competing Escapes within that cohort. The
  cross-node promise may be reopened separately.
- Claw-backs stay exempt from the new coverage rule under ADR-0022 decisions 1 and 3.
  Automatic Escape and claw-back authority can still let two transactions confirm.
  Disclose that residual.
- Count the authorized conflicting transaction's confirming block as one. At ten
  confirmations the retirement argument
  assumes that every later canonical chain preserves the certifying tip’s original
  prefix through height `H0 − 9`, where `H0` is the certifying tip's height. This is a
  new safety premise.
- Reserve bounded history before exposing authority. The approved ceilings are 4,096
  accounting records, 262,144 input references, 65,536 variant and lineage entries,
  262,144 lineage edges and 128 MiB. On exhaustion fail closed and preserve recorded
  authority.
- Use bounded existing backend calls only if they prove that the certificate's block
  and depth are coherent with the named tip. If the proof fails, stop that amendment
  and return to the owner for a decision. On 2026-11-29 the owner answered
  “Yes, keep 256 per pass; existing calls stay.” The first look fixes the list of at
  most 256 distinct transaction ids. The one whole-view retry rechecks only those ids
  within the shared pass-wide budget.
- On 2026-11-29 the owner answered “Yes, scope the new rule; the after-window behaviour
  stays as it is today.” New claw-back history work is equal when applicable role,
  registry and Lockdown gate results are equal. The whole-result claim does not extend
  past the concealment horizon. SPN-41 and SPN-51 continue to govern.
- On 2026-11-30 the owner answered “Yes, the budget rule wins: a claw-back clean-up skips frozen spends.” The answer assumed landed collection and refund already waited for Lockdown. That premise was wrong. The later answer below replaces it (`bps-2egj`, comment 368).
- On 2026-11-30, asked “Do you agree to the same expiry-and-refund rule for frozen and ordinary spends?”, the owner answered “Yes: use the same expiry-and-refund rule for frozen and ordinary spends.” The rule includes receipt lookup and preserves freeze and atomic refund when due. A design panel supported it 4 of 4 (`bps-2egj`, comment 369).
- Under the owner's 2026-11-05 decision rule, a design panel supported joint removal 4 of 4. The first armed prune strictly after the effective Escape window closes removes both members even with the latch clear. An unexposed charge is refunded once its raw expiry passes, atomically with collection if due then. ADR-0027 decision 1 stands (`bps-2egj`, comment 369).
- Under the same decision rule, a design panel supported journal-eligible exact quorum ranking 4 of 4. The finalizer counts the same eligible witnesses it can select per input. The release prefix and fee latch are unchanged. An eligible top rung that fails a later check still blocks the base for that pass (`bps-2egj`, comment 369).
- Under the owner's 2026-11-05 decision rule, a design panel supported binding despite history refusal 3 of 4. Gate 20a binds both canonical ids in the admitted nonce slot under either PIN. Narrow standing Escape selection to an existing entry or a reserved slot on this refusal. With neither, the Escape may stay unselected, a P2 cost. The bound refusal gains no opening or signature authority (`bps-2egj`, comment 370).
- Under the owner's 2026-11-05 decision rule, a design panel supported narrowing the landed OVR-9 wording 4 of 4. The same tip already did not fix local selections and mempool observations. Each Escape decision uses the node's own checked view, release state and retained history. The same tip does not promise agreement or a quorum. Local claw-back exposure and retirement timing can prevent a fast exit. The fixed same-node cohort guarantee and its multiple-confirmation limit govern (`bps-2egj`, comment 371).
- Asked about transport of already-authorized rows, the owner answered “Call a panel
  to analyze it.” All three answering seats of a design panel chose the exact recorded
  row on its existing schedule with no fresh transport permit, with two seats missing
  and no rated break of that option. The choice was accepted under the owner's standing
  panel rule of 2026-11-05. A new authorization needs a fresh permit. A previously
  authorized row can arrive after the sender would decline fresh authorization, and the
  finalizer's own checks still apply. These answers are on `bps-2egj`, comment 367.
  The owner will read the final amendments before landing.

- On 2026-11-30, asked “Do you agree to B?”, the owner answered “No, A: release it too”
  (`bps-7sru`, comment 372). A keeps nothing from a refusal before valid user signatures and retains
  the existing check order. B would also keep the selection slot for a refusal staged
  at the backend check. The owner chose A knowing that releasing the slot amends
  ADR-0028 decision 5. A later holder decision can use an existing Escape entry or an
  independently reserved slot, and cannot use the released slot to add an entry.
- On 2026-12-01, release on a missing Escape binding under a recorded Spend refusal was
  accepted under the owner's 2026-11-05 panel rule, 3 of 3. If the provisional binding fits,
  store the actual pair in the admitted nonce, release the entire reservation and return the
  recorded refusal without staging. A retry with a fresh nonce needs its own reservation unless
  an exact binding exists independently. If the reservation fails, the bound staged refusal
  in comment 370 applies. The change withdraws the earlier promise to keep a new exact binding
  and selection slot on this path (`bps-7sru`).

At recording, [DUR-10](../../05-duress-and-lockdown.md) inserted “under either
PIN” and said “An entry whose duress bit remains clear therefore sits in the set present
and never released.” The then-operative DUR-22 counted “every distinct input outpoint
of EVERY selected Escape counted once at its `witness_utxo` value whatever the read says
of it — unspent, resident, confirmed spent or unconfirmed” and said “a counted input
takes precedence over every exclusion”.
DUR-24 requires “`delivered × 100 ≥ protected_value × escape_coverage_pct`”.
In the bead's worked example under that former floor, on correctly progressing clocks
with timely holder evidence and enough configured budget and capacity, the first Spend consumes 1,000,000 sat
and leaves 900,000 sat confirmed vault change. While its old Escape remains resident and
selected with a clear bit, the second Spend can pass the composer, but its selected Escape
delivers only 899,000 sat. The retained selected records give protected value
`D = 1,900,000` sat; 95% coverage requires 1,805,000 sat. The old Escape's input is confirmed
spent, so it cannot provide the exit either. This is fast-exit availability loss, not
demonstrated theft or principal loss, and applies while the old record counts; it is not
inevitable for all later spends. This records the bead's history, not a newly proved lifecycle
result; no selected-alone feasibility exhibit proves sequential lifecycle success.

The owner authorized writing the normative and formal amendments and asked to read
the final text before it lands. The rules in force at the recording decision govern
until the amendment lands. The defect stays open on `bps-2egj`. At that point the separate
unconfirmed-change choice was deferred. See F2 above for the later direction.

**F3 — progress scope and premise recorded; no admission mechanism.**
[Clock record, F3](clock-fault-decisions.md#f3-channel-freshness-after-a-forward-excursion)
pins `BtcPolicy.Progress.f3_blackhole` to a forward latch and corrected traffic delivered
every slot; quota and outer-stale answers are outside the model. NCH-38 says “A receiver's
wall-clock correction MUST NOT lower the freshness high-water”. The owner must decide
whether existing receipt-only exceptions meet the chosen scope before any broader design.
Completion requires named enabling premises and replay, quota, refusal-nonmutation and
PIN-independent observation evidence; lowering the latch **needs an owner decision**.

On 2026-12-02 the existing receipt-only exception was found to meet the conditional
scope, so no admission mechanism is designed and `NCH-38` names the premise in full:
`Progress.envelopeFits` (the stamp within the past and future bounds of the larger of the
guard's high-water and the raw sample, and an unseen nonce, for every envelope granted in
the window) under bounded delivery, the
quota admitting, NCH-34's attempt time below `E` and `mono_now < D`, and NCH-36's
coordinator-nonce high-water below `E`; arming takes `Progress.armed_within`'s premises.
This narrows the first statement of the premise, which named `envelopeFits` alone and
folded the quota, `E` and `D` into it. `Progress.received_within` concludes only that the
guard took a nonce, not that a holder was counted, and the outer-stale path counts no
holder (NCH-37). Accepted under the owner's 2026-11-05 panel rule, 4 of 4 (`bps-xmq1.10`,
comment 398). F3 stays open.

**F4 — progress scope recorded; shared expiry authority kept.**
[Clock record, F4](clock-fault-decisions.md#f4-a-pruned-refresh-poisons-attempt-authority)
gives the accepting-prune trace and `BtcPolicy.Progress.f4_no_arming` with resident
Carrier expiry at or below the nonce latch, despite continuous relays.
`f4_log_outage` additionally needs an expiry signed against the excursion.
SPN-12 says “one shared non-decreasing high-water mark”; SPN-10 says “expiry > effective_now”.
Splitting authority or sampling raw time **needs an owner decision**. The next author must
scope that choice; completion requires rollback, capacity, refusal-nonmutation, immutable
accepted-`D` and PIN-uniform evidence, without changing F3's latch.

On 2026-12-02 the owner decided to keep the one shared nonce high-water. Every recovery
claim states beside it that a live Carrier recovers only while that high-water is still
below its signed expiry (NCH-36, NCH-37, F4). Three of four assessments recommended this;
the fourth preferred reading the raw wall sample on the receipt path only and could accept
keeping the shared high-water. At the owner's request that reading is design candidate
`bps-7d6q`, priority 2. It would restore the holder count and arming, not a spend or
Escape candidate SPN-41 has already pruned (`Kernel.exemptEscape`), and it holds nothing
(`bps-xmq1.10`, comment 398). F4 stays open.

**F13 — progress scope and premises recorded; no service mechanism.**
[Clock record, F13](clock-fault-decisions.md#f13-lockdown-needs-service-and-an-enabled-comparison)
pins `BtcPolicy.Progress.f13_starved` and `f13_postponed` to competing signed work and
delayed driver service. DUR-15 says “The DELAY before Lockdown lands has no finite bound
and this set claims none”. A future service author must propose enabling and service
premises for owner acceptance. Completion requires evidence for both; eventual fairness
alone supplies no finite bound. Changing ratchet updates **needs an owner decision** under
ADR-0026 decision 1: “Nothing else moves it”.

On 2026-12-02 both premises were stated in DUR-15, in slots, with no mechanism. Service:
the deadline driver is granted the sign lock within `B` slots of every instant; a
post-wrench flood can make it false, and does in F13's own trace. Enabling: the comparison
holds at every driver sample from `t0` to `t0 + B` (`Progress.latch_within`) or the time
ratchet has read `T` on the armed node at `t0` (`Progress.latch_within_of_read`); a wall
stepped back below `T` before either holds is outside it. Each accepted under the owner's 2026-11-05 panel rule, 4 of 4 (`bps-xmq1.10`,
comment 398). No ratchet update changes and F13 stays open.

**F18 — blocked on named human evidence.**
[Stage-9 evidence](coercion-human-review-packet.md#stage-9-evidence-still-needed) and
[ADR-0017](../adr/0017-one-external-review-at-stage-9.md) retain “FREEZE, then REVIEW,
then CAPS LIFT”. The future evidence author must identify the frozen artifact and collect
the external human review and dispositions. Completion requires that review's sign-off
and remediation evidence before caps lift; no theorem supplies it. Reordering needs the owner.

**F21 — blocked on named human evidence.** The same packet's stage-9 section owns the
brief. OPS-18 says “has not been read by a human security reviewer and MUST be, before it
is relied on”; OPS-69 says “every step names a real operator command”. The future
evidence author must assemble the defect history and matching runbook, then obtain the
human reading and stranger's dry run. Completion requires their reports and remediated,
re-tested dispositions under ADR-0017, not this register or a theorem.

**F22 — analysis complete; evidence and decisions pending.**
[The observation boundary and premise ledger](silence-observation-inventory.md#surfaces-beyond-that-proof)
identify `ReceiptLifecycle.xvapply`, `LifecycleSilence.XVObs` and the missing assembly
relation. SEC-10 says “The **scope of SILENCE** MUST be stated wherever it is claimed”.
The [wire experiment's dependencies](silence-wire-experiment.md#dependencies-and-consequence)
require an authorized serializer harness, fresh states and reproducible controls, whose
availability remains unconfirmed. The evidence author must establish those first.
Completion of a sample means interpretable paired captures and explicit exclusions;
it cannot close end-to-end timing. No deployed timing theorem is claimed.

## Ordered follow-up work

1. F48's decode-format/API amendment and formal correspondence are done (2026-12-02); the
   refusal is the existing HTTP 400 with an error body and no detail text is specified. Draft the chosen retained-floor amendments subject
   to the certificate proof, then return the final text to the owner. Finish the three
   remaining smaller decisions under F2 before designing F1 bounded selection and wider
   F2 discovery together. Start that joint design with the supported states and what the
   wider view must prove.
2. Independently scope F3 admission, F4 expiry authority and F13 service/enabling evidence.
   Each mechanism follows its own decision; none waits for the other findings. Their
   conditional premises are stated (2026-12-02) and no mechanism is chosen; the raw-sample
   receipt reading waits as design candidate `bps-7d6q`. Evidence
   preparation for F18/F21/F22 can proceed without selecting those mechanisms.
3. Queue existing evidence/record tasks from [the receipt lifecycle boundaries](proof-boundaries.md#30-the-expiry-aware-receipt-on-the-lifecycle-run):

| Existing task | Next deliverable |
| --- | --- |
| `bps-xmq1.21` | Add the missing ladder-pass base-possession exhibit on §33's layer. |
| `bps-xmq1.22` | Reconcile per-request `ReceiptLifecycle.reregister_refused` with the contract's stronger *Lifetimes* wording; stop for a semantic conflict. |
| `bps-xmq1.23` | Derive §33's supplied envelope labels under named premises, or record the obstruction. |
| `bps-xmq1.24` | Supply split-signer evidence above the fixture threshold, retaining `Exhibits.Ladder.split_across_rungs`. |
| `bps-xmq1.25` | Exhibit §32's `ReceiptQuota.inputs_inv` and `pass_count_checked` on checked runs. |

These tasks need their named layer/premise inputs before evidence changes. Keep `.20`
closed; its premise correction is recorded in the second milestone review. Local review
items remain local. `bps-8bbx.2`'s landed receipt scope and `bps-xmq1.11`'s deferred
evidence boundary confer no deployment assurance.

At the recording decision, the DUR-22 per-pass denominator included restored selected inputs:
“every distinct input outpoint of EVERY selected Escape counted once” and “a counted input
takes precedence over every exclusion”. F1 selection must still leave the signer's applicable
floor independent of which coins the composer skips. The owner authorized drafting the
retained-floor amendments under the conditions above. The
owner’s reading of the final text precedes landing. The existing duties include SPN-25's backend comparison quoted above,
CHN-11's “`SIGHASH_ALL`”, CHN-23's “validate a
request's complete transaction group and build every sighash before signing any”, and
its pair over “the same non-empty coin set”, plus CHN-16's “same ordered input set”.
OPR-35 says “refused BEFORE allocation”; OPR-51 watches
“output 1 of the primary — its vault change”; SPN-32 registers “as one **pair** in the
candidate registry atomically”. Shape changes must preserve those watch/registration duties.

F69 stays separate under [the maturity record, §15](proof-boundaries.md#15-the-composers-immature-coinbase).
Its open deployment question belongs to the owner; the next evidence author must assess
whether waiting suffices, with deployment evidence. No theorem establishes adequacy.
ADR-0022 decision 3, “No minimum input count and no disjointness”, keeps consolidation closed.

## One prepared independent review

Historical preparation for the withdrawn F48 option-1 pick: not run or sent, no longer a
current review instruction, and no replacement for F18/F21 human evidence.
Review the selected claim that F48 option 1 can coexist with unchanged signer full-parent
duties and independent backend authority. Use the pinned F48 option-4 analysis and
recommendation, conditional-feasibility evidence section, CHN-22, OPR-46 and SPN-25.
Premises are verified signer parents, stripped authenticated wire requests, and independent
node backend comparisons. Can a missing-parent or supplied-mismatch case force weakening
any of those duties? Report a concrete counterexample or bounded compatibility argument
with exact owner quotations. Stop at an unstated decode/error/cache choice or normative
conflict and return it to the owner; do not select a mechanism or expand into an audit.

## Formal admission and separate next-tranche estimate

The smallest proposed tranche is one paired assembly-transition observation relation,
not whole-lifecycle SILENCE. Its specific uncertainty is whether common
`Assembly.guard_pub` inputs can be justified from paired `ReceiptLifecycle.Execution`
assembly transitions. Those are the owning declarations; SEC-10 (scope quoted above),
DUR-1's “Every observable a node emits MUST be identical” and SPN-3's “identical operations
in the identical order” own the requirements. Receipt-step equality does not fill this gap.

Admission requires an explicit transition/observer domain, justified guard coupling and the
[receipt premise ledger](silence-observation-inventory.md#receipt-step-evidence), including
`mk = .committed`, traversal `always`, dynamics `dynamic`, `Registration.preserve`, ratchet
close/driver, `VCoupled`, both `FInv`, common parameters and the shared admitted schedule
within its sticky horizon. The receipt examples `lifecycle_cases`, `lifecycle_horizon` and
`expired_decisions_leak` are background only. Admission of the proposed assembly tranche was
**blocked on named missing evidence**: a paired assembly-transition history with a defined
observer and concrete observable outcome, and a concrete assembly-level limiting
counterexample, both required before admitting work on this tranche. Both are now recorded,
as decided exhibits with no theorem behind them: the paired history
`Exhibits.AssemblyPair.pair_observed_alike`, with `Exhibits.AssemblyPair.pair_on_layer`,
`Exhibits.AssemblyPair.pair_walk` and `Exhibits.AssemblyPair.pair_outcome`; and the limiting
counterexample, three decided cases together: a common refusal of the package step on the same
prefix, through the layer's chain-view read and not a package verdict, after which the send
submits nothing (`Exhibits.AssemblyPair.view_refused`, with `Exhibits.AssemblyPair.view_refused_alike`
and `Exhibits.AssemblyPair.view_sends_nothing`); a common refusal one input earlier, for
possession below the threshold (`Exhibits.AssemblyPair.package_refused`, with
`Exhibits.AssemblyPair.package_refused_alike` and `Exhibits.AssemblyPair.refused_sends_nothing`);
and the comparison stopping at the horizon (`Exhibits.AssemblyPair.assembly_horizon`). A refusal
by a package verdict is not exhibited: the backend's verdict is the subject of an existing planted
control that expects a fixed list of failing exhibits, and on that prefix the ancestry verdict
admits the claw-back under every setting. The three cases were accepted, through the repository's
owner decision process, as meeting this requirement of a concrete assembly-level limiting
counterexample;
[the proof record, section 40](proof-boundaries.md#40-evidence-for-the-assembly-tranche-a-paired-history-and-a-limiting-case)
says what each decides and what it does not. Admission itself is not decided here, and the
other admission conditions above still stand. No wider theorem is asserted.

Estimate this future tranche separately at **2–4 working days**, conditional on those
inputs and later authorization for proof/check work. Completion means the scoped relation,
success and limiting exhibits, premise-aligned prose and a negative control rejecting a
planted PIN-dependent assembly guard/public-output branch in the covered transition.
No such control is added or run now. A weaker theorem, dropped coverage, altered progress
meaning or contradiction **needs an owner decision**. There is no proof or normative work here.
