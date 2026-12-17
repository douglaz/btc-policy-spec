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
| 3. Threshold safety (`SPN-37`, `SEC-2`) | `S25.law3`: for a transaction with an output outside the vault and the escape wallet, no list of `t` distinct signers is counted on every input, and no node hands it off | A positive threshold; at least one input; no Normal opening at an honest node covers one of its signing messages; every node uses the same signing-message function; that function is injective on transactions | Carried over every federation run. `S25.extractedBelow` keeps the copied keys of a run below `t`, which is a rule of the model |
| 4. Escape destination (`DUR-28`, `DUR-22`) | `S25.law4`: every Escape handoff uses a resident with the same checked member. At that handoff's effective-time sample and after retirement, the resident passes `S25.Candidate.eligible` and the exact handed-off transaction passes `S25.Candidate.finalHandoff` for the emitted handoff kind. The transaction has escape class, passes the coverage check on the step's chain view and retained history, and carries exactly `t` verifying witnesses per input from distinct signers in descriptor order (`S25.Finalized.quorumOk`) | The node state is reachable | Carried at each Escape handoff of a reachable run of `S25.Node.step`. The eligibility and final handoff checks carry the window and fee evidence premises |
| 5. Hot admission bound (`POL-20`) | `S25.law5`: if each of a list of commitments is charged at `q` or more of a list of nodes inside their trailing windows, `q` times their total outflow is at most the number of nodes times `hot_window_max`. `S25.hotCoefficient` and `S25.hotCoefficientC0` give the published coefficient | Distinct member nodes, distinct commitment ids, `0 < q`. The coefficient also takes `n = 2t − 1` and fewer than `t` compromised nodes | Carried over every federation run. It counts local charges, not confirmed outflow, and a restart loses the ledger |
| 6. Witness before authority (`CHN-12`, `SPN-26`) | `S25.law6`: every transaction a node authorizes or hands off was accepted by that node earlier and carries a verifying user signature on every input, and a handoff carries those same signatures | The node state is reachable | Carried |

Two more theorems support the claims around law 5: `S25.eligibleHotMature`, that an eligible Hot
candidate has aged `hold_secs` on the HotClock, and `S25.hotEffectsMature`, that every effect
authorizing a Hot transaction has such a candidate behind it. The first takes a Hot candidate
whose `eligible` check returns true. The second takes an emitted effect whose authorized member
is Hot. Law 4's coverage check rests on
`S25.lineageBounded`, `S25.countableIncomplete` and `S25.consumedIncomplete`: a lineage walk stays
inside its limits, and one that stops early excludes nothing. `S25.protectedValueNormative` ties the
check to `STO-7`'s limits by definition.

For law 4, `S25.law4` uses `S25.stepAuthorityHasOrigin` over a step from reachable state to carry
the eligible resident and witnessed handoff check through to each emitted Escape in the run.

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
- Recovery. The recovery lock's canonical form is `S25.Figures.canonicalLockIff`. That a recovery
  spend is valid after its lock and invalid before it is a matter of script execution.

## Where the model is narrower than the text

- `SPN-25` tolerates an input whose prevout the backend reports absent or unconfirmed. The model
  refuses an input that is neither among the confirmed coins nor in the view's
  `unconfirmedClaims`, so a caller must place every such input in that list. Building the list is
  outside the model.
- `SPN-32`'s `candidate_registration` refusal, for a candidate that cannot be built from its
  accepted specification, cannot arise in the model: a member that passed ingress is already built.
- The relay-rate reading that `DUR-37` compares fees against is an input to the model.

## Changing a theorem

A change that adds a theorem or moves a status updates the table above in the same change
(`AGENTS.md`, *Gates*).
