prelude
import S25Exhibits.CarrierCases

namespace S25.Exhibits

/-- The smallest and the largest federation, `2` of `3` and `8` of `15`, whose sealed floor is the
    rate the Escape was composed at. -/
def feePolicy (largest operator : Bool) : Policy :=
  let threshold := if largest then Figures.maxT else Figures.minT
  { policy with
    threshold, escapeFloor := 10
    members := (List.range (Figures.nOf threshold)).map (fun i => ⟨i + 1, i + 11⟩)
    escapeOperator := if operator then policy.escapeOperator else none }

def feeConfig (largest operator : Bool) : Config :=
  ⟨feePolicy largest operator, ⟨1, 11⟩, {}, crypto true,
    by cases largest <;> cases operator <;> decide, by cases largest <;> cases operator <;> exact .head _⟩

def feeCoin : InputFact := coin 10 100000

/-- `CHN-34`'s bounds for an Escape of one input and one output, 82 bytes without its witness, whose
    user signature takes 72 bytes. -/
def feeSizes (p : Policy) : Nat × Nat :=
  let vsize (witness : Nat) := (4 * 82 + 2 + witness + 3) / 4
  let n := p.members.length
  (vsize (10 * p.threshold + 72 + 34 * n + 160), vsize (73 * p.threshold + 34 * n + 232))

/-- A Spend whose Escape pays 10 sat for each vbyte of its upper bound, less `short` sat. -/
def feeSpend (cfg : Config) (short := 0) : SpendRequest :=
  let (sizeLower, sizeUpper) := feeSizes cfg.policy
  { auth := auth 1 150, pin := [7]
    hot := member [feeCoin] [out hotScript 800, out vaultScript 99150] 1
    escape := { member [feeCoin] [out escapeScript (100000 - 10 * sizeUpper + short)] 2 with sizeLower, sizeUpper } }

/-- `rate` is in sat/kvB. -/
def feeView (rate : Nat) : ChainView :=
  { chain with standaloneRate := some rate, prevouts := [⟨feeCoin, some 80⟩], watched := [feeCoin] }

def feePeers (cfg : Config) : List Member := (cfg.policy.members.drop 1).take (cfg.policy.threshold - 1)

/-- Node 1 armed by `t` holders and at its cutoff, asked for its Escape partial at `rate`. -/
def feeAsked (cfg : Config) (req : SpendRequest) (rate : Nat) : StepResult :=
  let staged := (directSpend cfg (timeEnv 100 5 (feeView 1000)) req).state
  let armed := (feePeers cfg).foldl (fun s m =>
    (relayAt cfg s (timeEnv 105 10) m.node (40 + m.node).toUInt8 105 req).state) staged
  let locked := (Node.step cfg armed (timeEnv 117 22 {}) .deadlineTick).state
  let id := req.escape.identity cfg req.auth.expiry
  let preWitness := (Candidate.find locked id).map (fun c => ⟨c.gen, c.checked, 1⟩)
  Node.step cfg locked (timeEnv 117 22 { feeView rate with preWitness }) (.authorizePartial id .localWitness)

def feeGranted (result : StepResult) : Bool :=
  replyIs result 200 .ok && result.state.effectJournal.rows.length == 1

def feeRefused (result : StepResult) : Bool :=
  result.obs.body == .reply (.error .evidence) && result.state.effectJournal.rows.isEmpty

/-- The handoff of the Escape finalized at `size`, with Core's own verdict on it at `rate`. -/
def feeHandoff (cfg : Config) (rate size : Nat) : List Handoff :=
  let req := feeSpend cfg
  let id := req.escape.identity cfg req.auth.expiry
  let asked := (feeAsked cfg req rate).state
  match Candidate.find asked id with
  | none => []
  | some c =>
    let message := fixtureMessage c.checked.tx feeCoin 0
    let full := (feePeers cfg).foldl (fun s m =>
      (Node.step cfg s (timeEnv 118 23) (.receivePartial (channelHeader m.node (60 + m.node).toUInt8 118)
        ⟨wallet, id, c.checked.txid, c.checked.userSigHash, true, 0, m.node, fixtureSignature m.signer message⟩)).state) asked
    let standalone := decide (rate * size ≤ 1000 * c.checked.fee)
    let finalEvidence := ((Candidate.find full id).bind (full.finalize cfg)).map (fun tx => ⟨1, tx, size, true, standalone, !standalone, true⟩)
    let view := { feeView rate with
      finalEvidence, preWitness := some ⟨c.gen, c.checked, 1⟩
      operator := some ⟨wallet, 70, c.checked.txid, .loopback, true, true⟩ }
    let proposed := (Node.step cfg full (timeEnv 122 27 view) (.proposeAssemble id)).state
    let sent := Node.step cfg proposed (timeEnv 122 27 view) (.handoffEffect proposed.effectJournal.cursor)
    sent.state.effectJournal.handoffs.map Prod.snd

/-- `DUR-37`: with an escape operator the partial leaves with the requirement at the Escape's own
    rate, one sat/kvB above it and at twice it. One satoshi under the sealed floor it does not. -/
def operatorFeeGranted : Bool :=
  [false, true].all fun largest =>
    let cfg := feeConfig largest true
    [10000, 10001, 20000].all (fun rate => feeGranted (feeAsked cfg (feeSpend cfg) rate)) &&
      feeRefused (feeAsked cfg (feeSpend cfg 1) 10000)

/-- `DUR-37`, `WTC-15`: without one the fee has to meet the requirement at the upper bound. One
    sat/kvB above the Escape's rate the fee is short by a fraction of a satoshi, which counts. -/
def standaloneFeeRequired : Bool :=
  [false, true].all fun largest =>
    let cfg := feeConfig largest false
    feeGranted (feeAsked cfg (feeSpend cfg) 10000) &&
      [10001, 20000].all (fun rate => feeRefused (feeAsked cfg (feeSpend cfg) rate))

/-- `DUR-37`: at one requirement above the Escape's rate, the exact size alone chooses the delivery. -/
def exactSizeDecides : Bool :=
  [false, true].all fun largest =>
    let cfg := feeConfig largest true
    let (lower, upper) := feeSizes cfg.policy
    feeHandoff cfg 11000 lower == [.broadcast] && feeHandoff cfg 11000 upper == [.exportParent 70]

end S25.Exhibits
