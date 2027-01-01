# What the formal layer proves, and what it does not

This record says what each system law of Protocol v2 states, what it takes as premises, and what no
theorem covers. A declaration owns its statement and a requirement owns its claim; neither is
restated here as a rule. The record of the Protocol v1 layer is
[`docs/archive/research/proof-boundaries.md`](../archive/research/proof-boundaries.md).

## The layer

| Library | Holds |
|---|---|
| `S25Core` | One executable step function per node, `S25.Node.step`, and the federation that runs it, `S25.Federation.run` |
| `S25Proofs` | The laws, over every action list or every reachable node state |
| `S25Exhibits` | Named cases run through the same functions, each a theorem that the case holds |
| `S25Gate` | The axiom gate and the emitters for the tables and figures the documents carry |

A federation run starts at `S25.Federation.initial` and applies a list of actions. The list, the
clock samples, the chain views and the delivery order are inputs. A law quantifies over them, so it
assumes nothing about who chose them beyond the premises named below.

`tools/check_formal_controls.py` breaks the core one rule at a time and checks that the named
exhibit fails. That is the evidence that an exhibit can fail. It says nothing about a rule with no
plant.

## The system laws

A status uses three terms. *Carried*: proved over the run or state named, under the premises named.
*By definition*: the proof only unfolds a definition. *No theorem*: an argument, or nothing.

| Law | What is proved | Premises | Status |
|---|---|---|---|
| 1. Silence (`DUR-1`, `SEC-10`) | `S25.law1`: two federations run on one action list give equal observations. `S25.law1Adaptive`: the same when an observer picks each action from the observations so far, for any number of steps | Nodes are related pairwise by `S25.ordinaryPinTwin`: the same policy, member, limits and cryptographic functions, with the Normal and Duress verdicts of every PIN swapped and an invalid PIN invalid in both. Neither run has passed its cutoff (`crossedCutoff` is false in both) | Carried over every federation run |
| 2. Freeze and Lockdown (`DUR-7`, `DUR-9`, `DUR-11`) | `S25.law2`: over one step, Lockdown, poison and the arm stay set. An armed node emits no effect that authorizes a Hot transaction. A poisoned node emits no effect | The node state is reachable | Carried. `S25.tickLocks`, that a tick at or past the cutoff latches Lockdown, and `S25.poisonLocks`, that a poisoned commit does, hold by definition |
| 3. Threshold safety (`SPN-37`, `SEC-2`) | `S25.law3`: for a transaction with an output outside the vault and the escape wallet, on no input is a list of `t` distinct signers counted, and no node hands it off with its exact input facts | A positive threshold; at least one input with one fact for each; no Normal opening at an honest node covers one of its signing messages, where a step that leaves the node armed is no Normal opening (`S25.NormalOpening`); every node uses the same signing-message function; no other transaction has one of its signing messages at the same input (`S25.BindsInputs`) | Carried over every federation run. `S25.extractedBelow` keeps the copied keys of a run below `t`, which is a rule of the model |
| 4. Escape destination (`DUR-28`, `DUR-22`) | `S25.law4`: every Escape handoff uses a resident with the same checked member. At that handoff's effective-time sample and after retirement, the resident passes `S25.Candidate.eligible` and the exact handed-off transaction passes `S25.Candidate.finalHandoff` for the emitted handoff kind. The transaction has escape class, passes the coverage check on the step's chain view and retained history, and carries exactly `t` verifying witnesses per input from distinct signers in descriptor order (`S25.Finalized.quorumOk`) | The node state is reachable | Carried at each Escape handoff of a reachable run of `S25.Node.step`. The eligibility and final handoff checks carry the window and fee evidence premises. For an `ExportEscapeParent` handoff they also carry the export interval and the session binding, which `S25.exportedInWindow` states over one step from any state |
| 5. Hot admission bound (`POL-20`) | `S25.law5`: if each of a list of commitments is charged at `q` or more of a list of nodes inside their trailing windows, `q` times their total charge is at most the number of nodes times `hot_window_max`. `S25.law5HotCharge` states it over checked Hot members, each charged at its outflow plus its miner fee, and `S25.federationSpendBound` divides it out to `honest / q` window budgets. `S25.hotCoefficient` and `S25.hotCoefficientC0` give the published coefficient | Distinct member nodes, distinct commitment ids, `0 < q`, and each commitment charged at the stated amount at `q` or more of those nodes inside their trailing windows. The coefficient specializes the count to `2t − 1 − c` honest nodes and `q = t − c`, where `c < t` | Carried over every federation run. It counts local charges, not confirmed outflow, and a restart loses the ledger |
| 6. Witness before authority (`CHN-12`, `SPN-26`) | `S25.law6`: every transaction a node authorizes or hands off was accepted by that node earlier and carries a verifying user signature on every input, and a handoff carries those same signatures | The node state is reachable | Carried |

Law 5 uses `POL-11`'s “`hot_charge = hot_outflow + fee`”. `S25.checkedHotCharge` proves the
per-transaction cap given `checkedMember cfg expiry .hot m coins unconfirmed = .ok c`.
`S25.registerSpendCharge` takes a row in the ledger after registration from any state and proves
it was in the old ledger, was among the supplied charges, or has the Hot member's commitment id
and full charge. These establish the amount at checking and the row provenance at registration.
`S25.law5HotCharge`, `S25.federationSpendBound`, `S25.threeOfFiveSpendBound` and
`S25.twoExtractedSpendBound` carry the admission bound over a federation run with the table's
premises. The last two take five honest nodes and at least three charges per member, and three
honest nodes and at least one charge per member, respectively.

Two more theorems support the claims around law 5: `S25.eligibleHotMature`, that an eligible Hot
candidate has aged `hold_secs` on the HotClock, and `S25.hotEffectsMature`, that every effect
authorizing a Hot transaction has such a candidate behind it. The first takes a Hot candidate
whose `eligible` check returns true. The second takes an emitted effect whose authorized member
is Hot. Law 4's coverage check rests on
`S25.lineageBounded`, `S25.countableIncomplete` and `S25.consumedIncomplete`: a lineage walk stays
inside its limits, and one that stops early excludes nothing. `S25.sweepIncomplete` proves that
the sweep itself returns every unmasked selected record when the target walk is incomplete, and
`S25.countableIncomplete` gives the same of the count, by definition of `S25.NodeState.countable`. `S25.protectedValueNormative` ties the
check to `STO-7`'s limits by definition.

For law 4, `S25.law4` uses `S25.stepAuthorityHasOrigin` over a step from reachable state to carry
the eligible resident and witnessed handoff check through to each emitted Escape in the run.

Two fee theorems stand beside law 4 and feed no law (`DUR-37`, `WTC-15`): law 4 speaks of handoffs, and
its `S25.Candidate.finalHandoff` decides the fee again. They are needed for the texts, `WTC-15`'s
rounding and `DUR-25`'s claim that the check before the witness "still holds once the missing
signatures land". Each is over one call. `S25.relayFeeMet` takes any rate in whole sat/kvB, any size
and any fee: the fee is at least `S25.relayFee`, which rounds up, exactly when `rate × size ≤ 1000 ×
fee`. The export's fee test is stated with that declaration. `S25.preWitnessHolds` takes a passing
`S25.CheckedTx.preWitnessFee` and a size at or below the member's checked upper bound: at that size
the fee meets the sealed floor, so the floor test of the handoff cannot fail for a partial that was
granted. That the exact size is at or below the bound is `CHN-34`'s, a premise here. The grant reads
no requirement, and nothing is proved about one.

The export theorems open up law 4's handoff check for `ExportEscapeParent` (`DUR-38`, `MAN-9`,
`MAN-7`; `ADR-0031` decisions 4 and 5). They feed law 4, over one step of `S25.Node.step`.
`S25.exportBound` reads the session binding and the lower end of the interval out of
`S25.Candidate.finalHandoff`, and `S25.escapeWindow` reads the two ends of the fire window out of
`S25.Candidate.eligible`; both hold by definition. `S25.exportedInWindow` joins them through
`S25.stepAuthorityHasOrigin`: every `ExportEscapeParent` a step emits lies strictly past `T +
delivery_horizon_secs` and at or before `T + combine_slack_secs` at the step's effective-time
sample, and names a present, authenticated, authorized session bound to the vault, the provisioned
recipient, the exported parent's txid and the provisioned link. It takes any node state.
`S25.exportLive` is the other direction at one node. It takes `S25.ExportReady`, which lists every
check of the export other than the clock, and four facts about the state: the candidate is opened,
the node is armed, the node is not poisoned, and a duress selection names the candidate. Under them
the candidate is eligible and the export is offered exactly inside the interval.
`S25.exportWindowOpen` and `S25.exportInstant` take a configuration that passed `S25.Policy.valid`
and provisions an escape operator, and give an interval that is not empty.
`S25.Figures.defaultExportWindow` calculates the default interval's length.
`S25.Figures.defaultWindowOpen` proves the default horizon is strictly below default slack.
`S25.defaultExportLive` takes the premises of `S25.exportLive` and equality of the node's slack and
horizon with their defaults. With those premises, no export is offered at or before the default
horizon.
None of them says that a session exists or that the escape operator can be reached.

The deadline theorems feed law 2 (`DUR-9`, `DUR-11`), over one step and over any list of steps of
`S25.Node.step`. `S25.ratchetMonotone` says that no step lowers the deadline ratchet or either
high-water mark, from any state and under any reported clocks. `S25.dueStaysDue` takes an armed
node whose ratchet has reached its deadline and keeps both facts after every step, and
`S25.dueTickLocks` takes the same and gives a deadline tick that sets Lockdown after any further
steps, a rolled-back wall clock included. Neither covers a wall clock rolled back before the ratchet
or a tick reached the deadline, which is `ADR-0026`'s clock-fault family.
`S25.residentScheduleImmutable` and `S25.holdNeverShortened` take a reachable state: a candidate
present before and after one step with the same generation keeps its checked member, fire time,
reservation time, pair sibling and withheld share. Across any list of steps, the second theorem
takes a candidate present before and a candidate of the same generation present after, with Hot
role and a passing eligibility check. It bounds the elapsed monotonic time from the original
reservation by the full Hold. Both support law 5's maturity claim.

The freeze theorems feed laws 2 and 3 (`DUR-11`, `SPN-39`, `SPN-37`) over a composed federation run
`pre ++ post`. `S25.duressFreezeBlocksQuorum` takes a blocking list of members with distinct signing
keys. The matching node states are armed at the end of `pre`. The blocking signers' keys are
unextracted in `pre ++ post` and their authority for the given input and signing message is
unexposed in `pre`. The blocking list's size plus the threshold exceeds the membership. Each
local configuration uses the same signing-message function, for which no other transaction has a
message of this one at the same input (`S25.BindsInputs`). The input index is one of the transaction's,
and the transaction has a destination outside the vault and escape wallet. Under these premises every list of distinct counted signers for that input and
message remains below threshold. `S25.holderQuorumBlocks` derives the size premise given
`cfg.policy.valid = true` and a blocking list with length equal to the threshold.

`S25.duressFreezeBlocksHandoff` excludes handoffs of that transaction with the specified input
and index under two additional premises: federation members also have distinct signing keys,
and at every prefix of `pre ++ post`, each resident partial's signer is counted for its message
and input index. The latter is the model's supplied unforgeability premise.

`S25.peerCannotCloseEscapeWindow` supports law 2 over one peer step from any state. It takes a
channel action, an armed node, an opened resident with Escape role, and a selected slot marked
duress. The coordinator high-water mark, wall time and every registration wall sample must be
at or below a bound that lies at or before both the old deadline plus slack and the slot's
window close. The node stays armed and keeps an opened resident of the same generation and
checked member with a duress-selected slot. `S25.refusedDuressDecisionArms` supports law 2 at
the holder decision: given `i.localDuress = true` and `i.localAccepted = false`, it sets the
arm and preserves the candidate list.

`S25.lockdownEscapePaysSealed` supports laws 2 and 4 over one step. Given a reachable,
locked-down pre-state and an emitted handoff, its member has Escape class, classifies as Escape
under the sealed policy, passes the coverage check after retirement on that step's chain view
and carries a full quorum.

`S25.settleBounded` and `S25.proposeKeepsSettlementBound` feed no law. They record the local effect-journal size invariant that checked settlement and proposal issuance preserve: a settlement leaves its
journal listing no more settled effect ids than there are live proposals, from any journal, and a
new proposal keeps that bound from a state that holds it.

## Theorems that feed no law

The transport-identity theorems (`NCH-44`, `ADR-0031` decision 1) feed none of the six laws. They
are needed because the laws are stated over the messages a node receives and are silent on which
connection may deliver one. The link the transport authenticates is an input to these checks.

A federation run is not limited to loopback. The link is the field `S25.StepEnv.link`, whose
default value is loopback, and each `S25.FederationAction.attempt` and
`S25.FederationAction.deliver` of a run takes an environment of its own. The laws carried over
every federation run (1, 3 and 5) take no premise about the link or the manifest's transport form,
so they cover every link value, mutual TLS on routable endpoints included. Two limits remain:

- No exhibit executes a federation run on routable endpoints. `S25.Exhibits.linkIdentity` runs
  single steps of `S25.Node.step`.
- `S25.FederationAction.deliver` does not require the link to be one admitted for the message's
  sender. The laws also cover a run that delivers on a link not admitted for that sender; that
  step emits no effects, by `S25.unadmittedChannelInert`. No theorem composes the theorems below over a run.

- `S25.admittedLinkPinned` says what `S25.Policy.admitsLink` accepts, by definition: loopback under
  the loopback form, or TLS at one of this node's pinned endpoints with a certificate bound to the
  channel key sealed for the sender.
- `S25.linkRefusedInert` takes an action that `S25.Action.linkRefused` rejects. One
  `S25.Node.step` from any state has status 0, emits no effects and leaves the state as it was but
  for the returned channel permit. From a reachable state its body is the drop.
- `S25.unboundEnvelopeRefused` takes an envelope whose declared sender fails
  `S25.Policy.bindsSender`. `S25.NodeState.checkChannel` returns a refusal other than stale
  timestamp with the same state. It may refuse at an earlier check.
- `S25.unadmittedChannelInert` takes a relay or partial naming a sender and a link that
  `S25.Policy.admitsLink` refuses for that sender. One `S25.Node.step` from any state emits no
  effects and changes only the returned channel permit, for all poison and framing outcomes.
- `S25.channelAdmissionBound` takes a relay or partial naming a sender whose `S25.Node.step`
  emits an effect or changes anything but that permit. Its link is admitted for that sender.
  The theorem concerns effects and state. A pinned connection can receive a poison answer
  before the envelope's sender is read.

## Observations in law 1

An observation is a semantic record: a response's code, check, detail and fields; `/pending`;
`/events` alert kinds; each message's kind, destination and length; and the order of effects. It is
not bytes on the wire, elapsed time, memory, allocation or lock counts. Those are Tier 2 of
`DUR-1`, and no theorem covers them. `S25.Figures.padsDerived`, `S25.Figures.payloadFits` and
`S25.Figures.wireFigures` fix the padded sizes as arithmetic. They do not show that an
implementation sends them.

## Outside every theorem

- Bitcoin consensus, script execution, relay policy and mempools. The model takes a chain view.
- Cryptography. Signature checks, hashes and PIN verdicts are functions the configuration supplies.
  Unforgeability is an assumption (`ADR-0025` point 3).
- JSON, PSBT and descriptor decoding. The model starts from decoded requests.
- Wall-clock honesty, the network, the disk, the operating system and process isolation.
- Progress. No theorem says that a Carrier arrives, that a quorum forms, or that a transaction is
  relayed or confirmed.
- Recovery. The recovery lock's canonical form is `S25.Figures.canonicalLockIff`, and
  `S25.recoverySequenceMatchesLock` proves that a Recovery transaction the model composes is
  version 2 and carries the descriptor's canonical lock as every input's sequence, provided
  `recoveryTransaction lock coins outputs = some tx`. It feeds no
  law: Recovery is outside the federation the laws are stated over. That a recovery spend is valid
  after its lock and invalid before it is a matter of script execution.

## Where the model is narrower than the text

- `SPN-25` tolerates an input whose prevout the backend reports absent or unconfirmed. The model
  refuses an input that is neither among the confirmed coins nor in the view's
  `unconfirmedClaims`, so a caller must place every such input in that list. Building the list is
  outside the model.
- `SPN-32`'s `candidate_registration` refusal, for a candidate that cannot be built from its
  accepted specification, cannot arise in the model: a member that passed ingress is already built.
- `.ingressSpend` takes a request through ingress gates 12 to 16 in one step, so no holder decision for
  another Carrier runs between the gate 12 write and the end of gate 16. `.rulingSpend` splits a request:
  `.commit` is gate 12 and `.finish` is gates 13 to 30, and any step can fall between them. The laws hold for
  every order and number of the phases, so they do not say that a caller runs `.commit`, or runs it once.
  What a decision reads in that interval is for the programs to test (`SPN-23`, `CNF-158`).
- What gates 13 and 14 decided under the commit hold reaches `.finish` as an input of the step
  (`S25.StepEnv.committed` and the PIN budget). The model does not check that it is what the gates gave.
- The relay-rate reading that `DUR-37` compares fees against is an input to the model, in whole
  sat/kvB. A backend's own acceptance of a transaction, and its refusal for the fee alone, are two more
  inputs, `S25.FinalEvidence.standaloneAccepted` and `S25.FinalEvidence.belowFloor`. No theorem says
  that they agree with the reading. `DUR-37` owns the delivery when they do not.
- The exact vsize of a witnessed transaction is an input too, held between the member's two bounds. The
  model serializes no transaction, so it derives no size from the signatures and can give one witness
  two sizes.
- The link a message arrives on (`NCH-44`) and the escape-operator session (`DUR-38`) are inputs to
  the model. It contains no TLS handshake, certificate, HMAC or nonce. That the peer on an admitted
  link holds the sealed key, and that a session's proof verifies only over the values it binds, are
  premises.
- The model decides the handshake once per message and has no connection that carries several
  requests. It does not model the sending side of `NCH-44`, the caller authentication of `API-27` or
  the peer-delivery report of `OPS-75`: a read action carries no caller.
- `MAN-7`'s timings and `[escape_operator]` are node-local in the text. In a federation of the model
  every node reads them from one policy, so the federation laws are stated for nodes that share
  them.

- `S25.Node.step` decides a request in one step. Seven more steps split one so that an
  implementation can release its hold between the halves: `S25.Node.stepChannelGuard`,
  `S25.Node.stepAdmittedRelay`, `S25.Node.stepAdmittedPartial`, `S25.Node.stepBeginRefresh`,
  `S25.Node.stepEndRefresh`, `S25.Node.stepReleaseRelay` and `S25.Node.stepMarkRelayed`. No action
  of `S25.Node.step` runs them, so no law speaks of a run in which another step falls between two
  halves. An implementation that uses them owes its own evidence for that.
- `S25.Policy.valid` holds the part of `MAN-9`'s refusals that a law reads. It accepts policies that a
  node refuses at load, and the laws hold for them too. It leaves out: `combine_slack_secs < 20`;
  `hold_secs ≥ max_commitment_age_secs` and `hold_secs + combine_slack_secs > max_commitment_age_secs`;
  a zero `refresh_min_interval_secs` or `refresh_max_feerate`; the upper bounds of `epsilon_secs` and
  `duress_delay_secs`; a zero or over-long `delivery_horizon_secs`; and `MAN-28`'s independence check,
  so that one script can stand among the vault's, the escape wallet's and the hot wallets' at once. No
  theorem says that a node refuses any of these.

## Changing a theorem

A change that adds a theorem or moves a status updates the table above in the same change
(`AGENTS.md`, *Gates*).
