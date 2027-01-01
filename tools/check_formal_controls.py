#!/usr/bin/env python3
"""Planted controls for the formal layer (ADR-0030).

Each plant breaks one rule of the state machine in `S25Core` and must make exactly the exhibits
it names fail, and no other. A plant that fails nothing is an exhibit that protects nothing; a
plant that fails more than it names is a rule this file misdescribes. Both are red.

Every plant compiles the mutated core and the exhibits in a package of its own under
`tools/formal/.lake/`. It reads no proof: a mutated core breaks its proofs too, and those are
checked by `check_formal.sh`.

`check_formal_controls.py [--shard I/N] [LAW...]` runs the plants of one shard, or of the laws
named. With neither, every plant runs. Run under `nix develop`. A plant's first field is the
system law its rule feeds; `TR` marks the transport-identity rules of `NCH-44` and `RC` the
Recovery transaction rule of `CHN-4`, which feed none.

Exit 0 = every plant was caught as named, 1 = one was not.
"""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory, mkdtemp


ROOT = Path(__file__).resolve().parent / "formal"


@dataclass(frozen=True)
class Plant:
    law: str
    rule: str
    module: str
    original: str
    mutation: str
    assertion: str
    premises: tuple[str, ...] = ()
    # Existing end-to-end assertions can exercise the same guard independently.
    related: tuple[str, ...] = ()


PLANTS = (
    Plant("L1", "STO-6 expiry removes the replay index", "Lifecycle",
          "s.replayKeys.filter (·.live env.nowEff)", "s.replayKeys", "replayIndexExpiry"),
    Plant("L1", "STO-7 exact replay and retained history bytes", "Ingress",
          "f.bytes ≤ limits.historyBytes", "true", "historyReservation"),
    Plant("L1", "STO-16 a relay leaves the share of the partials free", "Ingress",
          "NodeState.relayCost cfg r ≤ cfg.limits.relayBytes",
          "NodeState.relayCost cfg r ≤ cfg.limits.outboxBytes",
          "partialsPassFullRelays",
          related=("sharedOutboxCapacityPasses", "rulingFanoutReservationPasses", "relayOutboxRetryPasses",
                   "refusalCapacityDetailsPasses", "gateColumnsPasses")),
    Plant("L4", "STO-16 a partial may use the whole queue", "Release",
          "next.queueBytes + reservedRelayBytes > cfg.limits.outboxBytes",
          "next.queueBytes + reservedRelayBytes > cfg.limits.relayBytes",
          "partialsPassFullRelays"),
    Plant("L1", "SPN-34 registration clock and ingress first-seen", "Ingress",
          "else env.nowEff + cfg.policy.hold",
          "else i.firstSeen + cfg.policy.hold",
          "registrationClock"),
    Plant("L1", "DUR-1 pending projection", "Node",
          ".pending (pendingCommitments s.pendingLog",
          "if s.armed then .pending [s.ratchet] else .pending (pendingCommitments s.pendingLog",
          "silentPrefix"),
    Plant("L1", "DUR-13 terminal unbroadcast Hot cap", "Lifecycle",
          "if c.inHotDomain cfg now then min deadline",
          "if c.inHotDomain cfg now && !c.terminal then min deadline",
          "settledStillCaps"),
    Plant("L1", "SPN-41 ordinary expiry on armed nodes", "Lifecycle",
          "(env.nowEff ≤ c.checked.expiry || s.delayedKeep c env.nowEff)",
          "(s.armed || env.nowEff ≤ c.checked.expiry || s.delayedKeep c env.nowEff)",
          "expiredRefreshCapacity", related=("frozenRefreshBlindPasses",)),
    Plant("L1", "SPN-23 the pair is bound at gate 12", "Ingress",
          "{ i with spendCommitId := binding.map Prod.fst, boundPair := binding }", "i",
          "bindsAtCommit", related=("refusedPairPremisesPasses", "bindsRefusedSpendPasses",
                                    "countsInLockdownPasses")),
    Plant("L1", "SPN-23 the commit phase runs gate 12", "Node",
          "      | .commit => s.commitRuling cfg token req", "      | .commit => ⟨s, .ok, []⟩",
          "bindsAtCommit"),
    Plant("L1", "SPN-6 a Lockdown before the commit hold stops gate 12", "Ingress",
          "if s.refusesSigning || !admitted then", "if !admitted then",
          "bindsAtCommit"),
    Plant("L1", "SPN-5 gate 12 writes only for the body that was admitted", "Ingress",
          "if s.refusesSigning || !admitted then", "if s.refusesSigning then",
          "bindsAtCommit"),
    Plant("L1", "SPN-23 the finish step does not look the pair up again", "Ingress",
          "  let finish := admitted.publishSpend cfg req intent\n",
          "  let intent := admitted.bindIntent cfg req intent\n  let finish := admitted.publishSpend cfg req intent\n",
          "bindsAtCommit"),
    Plant("L1", "SPN-18 a refusal under the commit hold precedes gate 15", "Ingress",
          "if s.refusesSigning && !refusedAtCommit then", "if s.refusesSigning then",
          "refusedBeforeLockdown"),
    Plant("L1", "SPN-6 a Lockdown under the commit hold precedes gate 13", "Ingress",
          "env.committed.any (fun clock =>", "(some (env.committed.getD none)).any (fun clock =>",
          "refusedBeforeLockdown"),
    Plant("L1", "SPN-5 the finish step does not decide gate 13 again", "Ingress",
          "    clock.isSome || pin",
          "    (clock.or (spendClockGate cfg (env.effective s) req.auth.expiry)).isSome || pin",
          "refusedBeforeLockdown"),
    Plant("L1", "SPN-23 gate 12 reads what gate 20 reads", "Ingress",
          "    if (s.cachedRefusal key).isSome && s.retainedHistory.evaluated.contains key then",
          "    if false then", "bindsRefusedSpend"),
    Plant("L6", "SPN-26 no signature over a value the node supplies", "Transaction",
          "m.missingWitness.isEmpty && userWitnessesOk", "userWitnessesOk",
          "refusalFaultPrecedence"),
    Plant("L6", "SPN-26 the signature check precedes policy evaluation", "Transaction",
          "if m.tx.inputs.isEmpty || m.facts.length != m.tx.inputs.length then throw .txShape",
          "if m.tx.inputs.isEmpty || m.tx.outputs.isEmpty || m.facts.length != m.tx.inputs.length then throw .txShape",
          "refusalFaultPrecedence"),
    Plant("L6", "SPN-26 policy evaluation precedes the shape", "Transaction",
          "  if output > total then throw .txShape\n",
          "  if output > total || !m.tx.outputs.all p.aboveDust then throw .txShape\n",
          "policyBeforeShape"),
    Plant("L3", "CHN-30 a vault fan-out has no class", "Transaction",
          "decide (classified = some role ∧ (m.tx.outputs.filter p.vault).length ≤ m.tx.inputs.length)",
          "decide (classified = some role)", "fanOutIsClass"),
    Plant("L6", "CHN-19 equality with the dust threshold passes", "Transaction",
          "dustThreshold p.dustRelay o.script ≤ o.amount", "dustThreshold p.dustRelay o.script < o.amount",
          "dustThresholds"),
    Plant("L6", "CHN-19 each script type has its own threshold", "Transaction",
          "if witnessProgram script then 32 + 4 + 1 + 107 / 4 + 4 else 32 + 4 + 1 + 107 + 4",
          "32 + 4 + 1 + 107 / 4 + 4", "dustThresholds"),
    Plant("L3", "WTC-25 a replacement pays a higher fee", "Ingress",
          "old.inputs == member.inputs && old.fee < member.fee", "old.inputs == member.inputs",
          "refreshReplacement"),
    Plant("L1", "SPN-45 PIN-blind Refresh", "State",
          "|| !s.inFlightTokens.isEmpty",
          "|| !s.inFlightTokens.isEmpty || s.armed",
          "frozenRefreshBlind", related=("expiredRefreshCapacityPasses", "lockdownOnlyEscapePasses")),
    Plant("L2", "DUR-11 handoff arm fence", "Release",
          "!s.lockedDown && !s.armed && !c.terminal",
          "!s.lockedDown && !c.terminal",
          "hotArmRace", related=("partitionFreezePasses", "exposedShareFinalizesPasses")),
    Plant("L2", "DUR-7 deadline independent of backend", "Node",
          "s.lockedDown || s.cutoff env.nowEff",
          "s.lockedDown || (s.cutoff env.nowEff && env.preflight.fresh)",
          "tickWithoutBackend", related=(
              "standaloneEscapePasses", "stickyLockdownPasses",
              "retirementAndFaultPasses",
          )),
    Plant("L2", "DUR-7 Lockdown monotonic latch", "Node",
          "s.lockedDown || s.cutoff env.nowEff",
          "s.cutoff env.nowEff",
          "stickyLockdown"),
    Plant("L2", "DUR-7 arm required at cutoff", "Node",
          "s.lockedDown || s.cutoff env.nowEff",
          "s.lockedDown || max s.ratchet env.nowEff ≥ s.overlayDeadline",
          "unarmedTickSafe"),
    Plant("L3", "SPN-37 Hot opening", "Release",
          "c.opened && !s.poisoned",
          "(c.opened || c.role == .hot) && !s.poisoned",
          "closedQuorumDenied", ("closedQuorumPremises",)),
    Plant("L3", "DUR-5 refused Carrier cannot open", "Lifecycle",
          "i.localAccepted && (s.pair hot escape).isSome",
          "(s.pair hot escape).isSome",
          "refusedNeverOpens", ("refusedPairPremises",), related=("countsInLockdownPasses",)),
    Plant("L3", "SPN-25 checked input grounding", "Transaction",
          "unconfirmed.contains f.point",
          "true",
          "uncheckedGroundingDenied", related=("missingPrevoutRefusedPasses",)),
    Plant("L4", "CHN-30 Escape class gate", "Transaction",
          "decide (classified = some role ∧",
          "decide ((role = .escape ∨ classified = some role) ∧",
          "otherDestinationDenied"),
    Plant("L4", "SPN-39 per-input witness quorum", "Release",
          "if eligible.length ≥ cfg.policy.threshold then some",
          "if true then some",
          "insufficientQuorumDenied", related=("partitionFreezePasses",)),
    Plant("L4", "DUR-24 protected value denominator", "Escape",
          "let total := inputValue restored + inputValue live",
          "let total := inputValue c.inputFacts",
          "restoredValueDenied", related=("protectedValueBoundaryPasses", "exactAncestryCoveragePasses",
                                         "lineageWorkBoundPasses")),
    Plant("L4", "DUR-22 incomplete lineage supplies no exclusion", "Escape",
          "if lc.complete && lf.complete && cost ≤ budget && envelopesConflict c f lc lf then",
          "if cost ≤ budget && envelopesConflict c f lc lf then",
          "lineageWorkBound"),
    Plant("L4", "STO-7 256 proper ancestors per lineage proof", "Escape",
          "if found.ancestors.length ≥ bounds.ancestors || edges > bounds.edges then",
          "if edges > bounds.edges then",
          "lineageWorkBound"),
    Plant("L4", "STO-7 sweep comparison ceiling", "Escape",
          "lc.complete && lf.complete && cost ≤ budget &&",
          "lc.complete && lf.complete &&",
          "lineageWorkBound"),
    Plant("L4", "DUR-37 export needs current pre-witness evidence", "Release",
          "          v.preWitness == some ⟨c.gen, c.checked, v.stamp⟩ && v.packageChecked &&\n",
          "",
          "cpfpExport"),
    Plant("L4", "DUR-37 the partial does not wait for this node's own delivery", "Release",
          "v.packageChecked && c.fee ≥ cfg.policy.escapeFloor * c.sizeUpper",
          "v.packageChecked && c.fee ≥ cfg.policy.escapeFloor * c.sizeUpper &&\n"
          "    (cfg.policy.escapeOperator.isSome || v.standaloneRate.any (fun rate => c.fee ≥ relayFee rate c.sizeUpper))",
          "peerExportsForAll", related=("floorFeeGrantedPasses",)),
    Plant("L4", "DUR-37 sealed floor at the upper size bound", "Release",
          "c.fee ≥ cfg.policy.escapeFloor * c.sizeUpper",
          "c.fee ≥ cfg.policy.escapeFloor * c.sizeLower",
          "floorFeeGranted"),
    Plant("L4", "WTC-15 the required fee rounds up", "Release",
          "(rate * size + 999) / 1000", "rate * size / 1000",
          "deliveryDecided"),
    Plant("L4", "DUR-37 the exact size decides the export", "Release",
          "c.checked.fee < relayFee rate final.size",
          "c.checked.fee < relayFee rate c.checked.sizeUpper",
          "deliveryDecided"),
    Plant("L4", "DUR-37 the backend's acceptance decides the broadcast", "Release",
          "    else if final.standaloneAccepted then some .broadcast\n",
          "    else if final.standaloneAccepted &&\n"
          "        !v.standaloneRate.any (fun rate => c.checked.fee < relayFee rate final.size) then some .broadcast\n",
          "deliveryDecided"),
    Plant("L4", "DUR-37 only a refusal for the fee exports", "Release",
          "final.belowFloor && final.spendableEscapeOutput", "final.spendableEscapeOutput",
          "deliveryDecided"),
    Plant("L4", "DUR-38 export strictly past the local horizon", "Release",
          "nowEff > s.overlayDeadline + cfg.policy.deliveryHorizon",
          "nowEff ≥ s.overlayDeadline + cfg.policy.deliveryHorizon",
          "cpfpExport", related=("defaultWindowExportPasses",)),
    Plant("L4", "DUR-38 authenticated escape-operator session", "Release",
          "session.wallet == cfg.policy.wallet && session.authenticated && session.authorized",
          "session.authorized",
          "cpfpExport"),
    Plant("L5", "SPN-39 only a successful broadcast marks the member broadcast", "Release",
          "c.role != .escape && result == .broadcast && c.gen == proposal.gen",
          "c.role != .escape && c.gen == proposal.gen",
          "separateBackendResult"),
    Plant("L3", "SPN-33 repeated settlement records one entry per live proposal", "Lifecycle",
          "settlements := (j.proposals.filter present).map Proposal.id",
          "settlements := j.settlements ++ (j.proposals.filter present).map Proposal.id",
          "repeatedSettlementKeepsOneEntry"),
    Plant("L3", "SPN-33 terminal ordinary candidates stay terminal", "Lifecycle",
          "then { c with terminal := true } else c)",
          "then { c with terminal := true } else { c with terminal := false })",
          "terminalSurvivesLaterSettlement"),
    Plant("L5", "DUR-31 answered proposals leave the journal", "Release",
          "let live := j.proposals.filter (j.awaitingAnswer s.candidates)",
          "let live := j.proposals",
          "retriesStayBounded"),
    Plant("L5", "POL-11 the per-transaction Hot cap counts the miner fee", "Transaction",
          "if classified == some .hot && outflow + fee > p.hotMaxTx then throw .hotBudget",
          "if classified == some .hot && outflow > p.hotMaxTx then throw .hotBudget",
          "hotFeeBurnRefused"),
    Plant("L5", "POL-16 a reservation books the whole charge", "Ingress",
          "⟨hotId, hot.hotCharge, hot.expiry, env.nowMono, false⟩",
          "⟨hotId, hot.outflow, hot.expiry, env.nowMono, false⟩",
          "hotFeeBurnWindow"),
    Plant("L5", "POL-18 raw wall refund", "Lifecycle",
          ".refund env.rawWall",
          ".refund env.nowEff",
          "rawClockRefund", ("rollbackRefundPremises",)),
    Plant("L5", "POL-18 remote-only Hot exposure", "Release",
          "let s := if c.role == .hot then s.markExposed c.id else s\n"
          "  let s := if c.role != .escape && result == .broadcast then",
          "let s := if c.role == .hot && !c.withheldShare.isEmpty &&\n"
          "      j.rows.any (fun row => row.gen == c.gen) then s.markExposed c.id else s\n"
          "  let s := if c.role != .escape && result == .broadcast then",
          "remoteOnlySubmission"),
    Plant("L5", "SPN-39 HotClock Hold at handoff", "Release",
          "|| !c.eligible cfg s env then",
          "|| !c.eligible cfg s env (checkHold := false) then",
          "handoffChecksHold", ("localHoldPremises",)),
    Plant("L6", "CHN-12 ordered checked user witnesses", "Transaction",
          "if !m.userSigOk cfg then throw .userSignature",
          "if false then throw .userSignature",
          "badUserWitnessDenied", related=("exactDecodedReplayPasses", "refusalFaultPrecedencePasses")),
    Plant("L6", "DUR-29 finalized user witness identity", "Release",
          "return ⟨c.checked, c.checked.userSigs, rows⟩",
          "return ⟨c.checked, [], rows⟩",
          "finalizedWitnessIdentity", related=(
              "normalHotPasses", "checkedSettlementRefreshPasses",
              "standaloneEscapePasses", "cpfpExportPasses",
              "hotArmRacePasses", "remoteOnlySubmissionPasses",
              "localHoldPremisesPasses", "handoffChecksHoldPasses",
              "separateBackendResultPasses", "repeatedSettlementKeepsOneEntryPasses",
              "retriesStayBoundedPasses",
              "custodianExportPasses", "defaultWindowExportPasses",
              "exposedShareFinalizesPasses", "deliveryDecidedPasses", "peerExportsForAllPasses",
          )),
    Plant("L1", "NCH-40 ruling owner stops at the monotonic deadline", "Ingress",
          "(env.registrationSample s).nowMono ≥ i.deadlineMono",
          "(env.registrationSample s).nowMono > i.deadlineMono",
          "rulingOwnerHandoff"),
    Plant("L3", "NCH-39 ordinary alternate signature resolves the Carrier", "Carrier",
          "if cfg.crypto.carrierHash work.request == i.carrierHash then Alternate.resolved",
          "if claim.outerStale && cfg.crypto.carrierHash work.request == i.carrierHash then Alternate.resolved",
          "alternateDecision", related=("countsInLockdownPasses",)),
    Plant("L3", "NCH-29 a receipt counts after Lockdown", "Carrier",
          "if s.poisoned || receipt.peer", "if s.refusesSigning || receipt.peer",
          "countsInLockdown"),
    Plant("L3", "NCH-37 the outer-stale path stops at Lockdown", "Carrier",
          "(outerStale && s.lockedDown) || ", "",
          "countsInLockdown"),
    Plant("L3", "NCH-42 a derivation that ends in Lockdown keeps its result", "Carrier",
          "if (released.carrierNonce r env).isNone then return quiet",
          "if released.lookupCarrier cfg env r claim.outerStale != .busy then return quiet",
          "countsInLockdown"),
    Plant("L1", "NCH-39 one active, zero queued derivations", "Carrier",
          "if s.alternateWork.isSome then return ⟨s, .rateLimited 1, []⟩",
          "if false then return ⟨s, .rateLimited 1, []⟩",
          "alternateCapacity"),
    Plant("L1", "NCH-37 outer-stale coordinator high-water equality", "Carrier",
          "outerStale && s.coordHighWater ≥ receipt.expiry",
          "outerStale && s.coordHighWater > receipt.expiry",
          "outerStaleReceipt"),
    Plant("L1", "NCH-42 exact pending claim ownership", "Carrier",
          "if work.claim != claim then",
          "if work.claim.key != claim.key then",
          "outerPendingClaim"),
    Plant("L1", "API-25 fault prefix truncation", "Public",
          "return some ⟨tx, entries.reverse, true⟩",
          "return some ⟨tx, entries.reverse, false⟩",
          "refusalFaultPrefix"),
    Plant("L1", "API-14 outbox refusal detail", "Public",
          '(.HISTORY_CAPACITY, "relay_outbox_capacity")',
          '(.HISTORY_CAPACITY, "retained_history_capacity")',
          "refusalCapacityDetails"),
    Plant("L1", "NCH-18 revision rejection precedes signature verification", "Node",
          "else if h.revision != 5 then some .protocolVersion",
          "else if h.revision != 5 && h.authOk then some .protocolVersion",
          "channelRefusalDetails"),
    Plant("L1", "SPN-5 gate 23 refuses locally", "Ingress",
          "    return s.publishSpend cfg req i (.refused reason) false false\n  | .ok hot",
          "    return s.publishSpend cfg req i (.refused reason) true true\n  | .ok hot",
          "gateColumns"),
    Plant("L2", "SPN-27 an Escape over other coins", "Ingress",
          "      if !hot.sameCoins escape then return s.publishSpend cfg req i (.refused .txShape true) false false\n",
          "", "pairCoins", related=("gateColumnsPasses",)),
    Plant("L2", "SPN-27 an Escape over one more coin", "Transaction",
          "hot.tx.inputs.length == paired.length && hot.tx.inputs.all", "hot.tx.inputs.all",
          "pairCoins", related=("gateColumnsPasses",)),
    Plant("L2", "SPN-27 a pair in another order", "Transaction",
          "hot.tx.inputs.length == paired.length && hot.tx.inputs.all fun i => paired.contains i.point",
          "hot.tx.inputs.map Input.point == paired", "pairCoins", related=("gateColumnsPasses",)),
    Plant("L2", "SPN-26 a Hot that names one coin twice", "Transaction",
          "decide ((m.facts.map InputFact.point).Nodup)", "true", "repeatedCoin"),
    Plant("L1", "SPN-5 gate 10 relays without staging", "Ingress",
          "    if req.auth.expiry < env.nowEff + cfg.policy.deliveryHorizon then\n"
          "      return admitted.relay cfg request (.refused .horizon)",
          "    if req.auth.expiry < env.nowEff + cfg.policy.deliveryHorizon then\n"
          "      return .refuse admitted .horizon",
          "gateColumns"),
    Plant("L1", "SPN-8 canonical envelope fit", "Ingress",
          "r.padLength ≤ Figures.maxPayload cfg.policy.maxMessage",
          "r.padLength ≤ cfg.policy.maxMessage",
          "gateColumns"),
    Plant("L2", "DUR-9 the poison latch is sticky and stops effects", "Node",
          "  let poisoned := match action with\n    | .poisonLatch => true",
          "  let poisoned := match action with\n    | .poisonLatch => false",
          "hotArmRace", related=("channelHeaderPrecedencePasses", "linkIdentityPasses")),
    Plant("L3", "DUR-5 holder quorum", "Lifecycle",
          "if holders.length ≥ cfg.policy.threshold then some",
          "if holders.length + 1 ≥ cfg.policy.threshold then some",
          "alternateDecision", related=("countsInLockdownPasses",)),
    Plant("L4", "DUR-38 session names the provisioned recipient", "Release",
          "session.recipient == operator.recipient && session.parent == parent &&",
          "session.parent == parent &&",
          "custodianExport"),
    Plant("L4", "DUR-38 session names the exported parent", "Release",
          "session.parent == parent && decide (session.link = operator.link)",
          "decide (session.link = operator.link)",
          "custodianExport", related=("cpfpExportPasses",)),
    Plant("L4", "DUR-38 session runs on the provisioned link", "Release",
          " && decide (session.link = operator.link)",
          "",
          "custodianExport"),
    Plant("L4", "DUR-38 export through the last second of the combine slack", "Release",
          "s.overlayDeadline ≤ env.nowEff && env.nowEff ≤ s.overlayDeadline + cfg.policy.slack",
          "s.overlayDeadline ≤ env.nowEff && env.nowEff < s.overlayDeadline + cfg.policy.slack",
          "defaultWindowExport", related=("standaloneEscapePasses",)),
    Plant("L4", "MAN-9 a provisioned escape operator needs an open export window", "Transaction",
          "(p.escapeOperator = none ∨ p.deliveryHorizon < p.slack)",
          "True",
          "closedWindowRefused"),
    Plant("L4", "MAN-9 a duress delay of zero is refused", "Transaction",
          " ∧ 0 < p.duressDelay)",
          ")",
          "zeroDelayRefused"),
    Plant("RC", "CHN-4 every Recovery input carries the descriptor's lock", "Recovery",
          "coins.map (fun point => ⟨point, lock⟩)",
          "coins.map (fun point => ⟨point, 0xfffffffd⟩)",
          "recoveryLockOnEveryInput"),
    Plant("RC", "CHN-4 no Recovery under a lock outside the canonical form", "Recovery",
          "if recoveryLock lock && !coins.isEmpty",
          "if !coins.isEmpty",
          "recoveryLockFormRefused"),
    Plant("TR", "NCH-44 an unpinned connection is dropped before the poison answer", "Node",
          "    if action.linkRefused cfg.policy cfg.member.node env.link then some (0, .drop)\n"
          "    else if action.channel && s.poisoned then",
          "    if action.channel && s.poisoned then",
          "linkIdentity"),
    Plant("TR", "NCH-44 the envelope's sender is the certificate's member", "Node",
          " ||\n      !cfg.policy.bindsSender h.peer link then",
          " then",
          "linkIdentity"),
    Plant("TR", "NCH-44 certificate bound to the sender's sealed channel key", "Transaction",
          "pin.node == sender && pin.channelKey == key",
          "pin.channelKey == key",
          "linkIdentity"),
    Plant("TR", "NCH-44 certificate bound to a sealed channel key at the handshake", "Transaction",
          " &&\n        pins.any (fun pin => pin.channelKey == key && p.members.any (fun member => member.node == pin.node))",
          "",
          "linkIdentity"),
    Plant("TR", "NCH-44 a handshake pin must name a federation member", "Transaction",
          " && p.members.any (fun member => member.node == pin.node)",
          "",
          "linkIdentity"),
    Plant("TR", "NCH-44 connection ends at this node's pinned endpoint", "Transaction",
          "pin.node == self && pin.endpoints.contains endpoint",
          "pin.endpoints.contains endpoint",
          "linkIdentity"),
    Plant("TR", "NCH-44 no loopback message on routable endpoints", "Transaction",
          "| .loopback => decide (p.transport = .loopback)",
          "| .loopback => true",
          "linkIdentity"),
    Plant("TR", "NCH-44 no TLS message on loopback endpoints", "Transaction",
          "    | .loopback => false\n",
          "    | .loopback => true\n",
          "linkIdentity"),
)


LAKEFILE = """name = "s25-plants"

[[lean_lib]]
name = "S25Core"

[[lean_lib]]
name = "S25Exhibits"

[[lean_lib]]
name = "S25Plant"
"""


def build(work, target):
    return subprocess.run(
        ("lake", "--rehash", "build", target),
        cwd=work, env=os.environ | {"LEAN_NUM_THREADS": "2"},
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=90,
    )


def exhibit_cases():
    source = (ROOT / "S25Exhibits/Assertions.lean").read_text(encoding="utf-8")
    imports = re.findall(r"^import \S+$", source, re.M)
    assertions = re.findall(r"^theorem (\w+) : (\w+) = true :=", source, re.M)
    if not assertions or len(assertions) != len(re.findall(r"^theorem ", source, re.M)):
        raise ValueError("exhibit inventory is incomplete")
    header = "prelude\n" + "\n".join(imports) + "\n\nnamespace S25.Exhibits\n"
    cases = {case for _, case in assertions}
    if len(cases) != len(assertions):
        raise ValueError("exhibit assertions reuse a case")
    rows = ",\n  ".join(f'("{name}", {case})' for name, case in assertions)
    evaluation = (f"#eval ([{rows}] : List (String × Bool)).filterMap "
                  "(fun (name, passes) => if passes then none else some name)\n")
    return header, evaluation, {case: name for name, case in assertions}


def check_plant(seed, folder, plant, exhibits):
    header, evaluation, assertions = exhibits
    # Several plants can share one assertion.
    work = Path(mkdtemp(prefix=f"{plant.assertion}-", dir=folder))
    shutil.copytree(seed, work, dirs_exist_ok=True)
    source = work / "S25Core" / f"{plant.module}.lean"
    original = source.read_text(encoding="utf-8")
    if original.count(plant.original) != 1:
        raise ValueError(f"{plant.rule}: expected exactly one source match")
    premises = "".join(f"example : {name} = true := by decide +kernel\n" for name in plant.premises)
    assertion = f"theorem {plant.assertion}Plant : {plant.assertion} = true := by decide +kernel\n"
    driver = header + evaluation + premises + assertion + "\nend S25.Exhibits\n"
    (work / "S25Plant.lean").write_text(driver, encoding="utf-8")
    source.write_text(original.replace(plant.original, plant.mutation), encoding="utf-8")
    failed = build(work, "S25Plant")
    errors = re.findall(r"^error: (.*?\.lean:\d+:\d+:.*)$", failed.stdout, re.M)
    missing = f"{plant.assertion} = true" not in failed.stdout
    observed = re.findall(r"^info: S25Plant\.lean:\d+:\d+: (\[[^\]]*\])$", failed.stdout, re.M)
    if failed.returncode != 1 or len(errors) != 1 or not errors[0].startswith("S25Plant.lean:") or missing:
        raise ValueError(f"{plant.law} {plant.rule}: expected only {plant.assertion}Plant\n{failed.stdout}")
    expected = {assertions[plant.assertion], *plant.related}
    if len(observed) != 1 or sorted(json.loads(observed[0])) != sorted(expected):
        raise ValueError(f"{plant.rule}: exhibit failure inventory differs: {observed}\n{failed.stdout}")
    inventory = (f"{len(plant.related)} known related exhibit failures"
                 if plant.related else "all other exhibits passed")
    print(f"OK {plant.law} {plant.rule}: {plant.assertion}Plant failed, {inventory}", flush=True)


def controls(plants):
    exhibits = exhibit_cases()
    with TemporaryDirectory(prefix="s25-plants-", dir=ROOT / ".lake") as directory:
        folder = Path(directory)
        seed = folder / "seed"
        seed.mkdir()
        for library in ("S25Core", "S25Exhibits"):
            shutil.copytree(ROOT / library, seed / library)
        shutil.copy2(ROOT / "S25Core.lean", seed)
        shutil.copy2(ROOT / "lean-toolchain", seed)
        (seed / "lakefile.toml").write_text(LAKEFILE, encoding="utf-8")
        # The cases alone: a plant reads no theorem of Assertions.lean, and check_formal.sh proves them.
        (seed / "S25Exhibits.lean").write_text(exhibits[0] + "\nend S25.Exhibits\n", encoding="utf-8")
        ready = build(seed, "S25Exhibits")
        if ready.returncode:
            raise ValueError(f"could not compile unmodified fixtures\n{ready.stdout}")
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = [pool.submit(check_plant, seed, folder, plant, exhibits) for plant in plants]
            failures = []
            for result in results:
                try:
                    result.result()
                except (ValueError, subprocess.TimeoutExpired) as error:
                    failures.append(str(error))
            if failures:
                raise ValueError("\n".join(failures))
    print(f"formal controls: {len(plants)} planted failure(s) caught", flush=True)


def select(args):
    plants = PLANTS
    if args[:1] == ["--shard"]:
        index, total = map(int, args[1].split("/"))
        if not 1 <= index <= total:
            raise ValueError(f"no shard {args[1]}")
        return plants[index - 1::total]
    laws = {plant.law for plant in plants}
    if set(args) - laws:
        raise ValueError(f"no plants for {sorted(set(args) - laws)}; laws: {sorted(laws)}")
    return tuple(plant for plant in plants if not args or plant.law in args)


if __name__ == "__main__":
    try:
        controls(select(sys.argv[1:]))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        sys.exit(f"FAIL: {error}")
