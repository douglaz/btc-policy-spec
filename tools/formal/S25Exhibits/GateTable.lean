prelude
import S25Exhibits.Fixtures

/-! `SPN-5`'s table, read off the state machine. Each row runs the request that fails at that gate
and records the refusal, whether the nonce was consumed, whether a relay left, and whether the node
staged the Carrier as its first holder. A row without a case is a marker or a step that never fails. -/

namespace S25.Exhibits

structure GateOutcome where
  status : Nat
  refusal : Option (SignCode × String)
  accepted : Bool
  consumed : Bool
  propagates : Bool
  stages : Bool
  deriving DecidableEq, Repr

structure GateCase where
  cfg : Config := config
  state : NodeState → NodeState := id
  /-- Applied after the ingress hold released, for the gates behind the PIN evaluation. -/
  later : Option (NodeState → NodeState) := none
  /-- Applied with `later`, but before the commit hold. -/
  early : NodeState → NodeState := id
  env : StepEnv := timeEnv 100 5
  finishEnv : StepEnv := timeEnv 100 5
  req : SpendRequest := spend

def GateCase.run (g : GateCase) : GateOutcome :=
  let owner := token 1
  let ready := g.state { Node.initial g.cfg with inFlightTokens := [owner] }
  let result := match g.later with
    | none => Node.step g.cfg ready g.env (.ingressSpend owner g.req)
    | some change =>
      let begun := (Node.step g.cfg ready g.env (.rulingSpend owner g.req .begin)).state
      let bound := (Node.step g.cfg (g.early begun) g.env (.rulingSpend owner g.req .commit)).state
      Node.step g.cfg (change bound) g.finishEnv (.rulingSpend owner g.req .finish)
  let nonce := g.req.auth.nonce
  { status := result.obs.status
    refusal := match result.obs.body with
      | .reply (.refused value) => some (value.code, value.check)
      | _ => none
    accepted := match result.obs.body with
      | .reply (.accepted ..) => true
      | _ => false
    consumed := result.state.nonceLog.any (fun n => n.key == nonce) && !ready.nonceLog.any (fun n => n.key == nonce)
    propagates := result.effects.any (fun e => match e with | .relay .. => true | _ => false)
    stages := result.state.intents.any (fun i =>
      i.nonceKey == nonce && !i.retired && i.holders.contains g.cfg.member.node) }

def limited (limits : Limits) : Config := config false limits

def edit (change : AuthFields → AuthFields) : SpendRequest := { spend with auth := change spend.auth }

def noSigner : Config := { config with crypto := { crypto false with signShare := fun _ _ => none } }

def locked (s : NodeState) : NodeState := { s with lockedDown := true }

def charged (s : NodeState) : NodeState :=
  { s with ledger := (HotLedger.check policy.hotMaxWindow [⟨1, 1000, 400, 5, true⟩]).getD s.ledger }

def accepted (s : NodeState) : NodeState :=
  (Node.step config s (timeEnv 100 5) (.ingressSpend (token 1) (sameBytesNewNonce spend 9))).state

def ownerAgain (s : NodeState) : NodeState := { s with inFlightTokens := [token 1] }

def uncovered (req : SpendRequest) : SpendRequest :=
  { req with escape := member [firstCoin] [out escapeScript 940, out vaultScript 1] 2 }

/-- An Escape valid on its own, over the coins given and not the Hot's. -/
def unpaired (coins : List InputFact) : SpendRequest :=
  { spend with escape := member coins [out escapeScript (950 * coins.length)] 2 }

/-- A pair over two coins, named in the other order by the Escape. -/
def reordered : SpendRequest :=
  { spend with
    hot := member [firstCoin, nextCoin] [out hotScript 800, out vaultScript 1150] 1
    escape := member [nextCoin, firstCoin] [out escapeScript 1900] 2 }

/-- The Hot names one coin twice. The Escape has as many inputs, that coin among them. -/
def repeated : SpendRequest :=
  { reordered with hot := member [firstCoin, firstCoin] [out hotScript 800, out vaultScript 1150] 1 }

def wrongDestination : SpendRequest :=
  { spend with hot := member [firstCoin] [out [9] 800, out vaultScript 150] 1 }

/-- The label and the cases that fail there, in table order. -/
def gateCases : List (String × List GateCase) := [
  ("1", [{ env := { timeEnv 100 5 with framing := .oversized } }]),
  ("2", [{ env := { timeEnv 100 5 with framing := .invalid } }]),
  ("3", [{ state := locked }]),
  ("4", [{ req := edit ({ · with coordSig := [1] }) }, { req := edit ({ · with policyVersion := 8 }) }]),
  ("5", [{ req := edit ({ · with nonce := [] }) }]),
  ("6", [{ req := edit ({ · with expiry := 100 }) }]),
  ("7", [{ state := fun s => { s with nonceLog := [⟨[1], 150, some 55, none, 0⟩] } }]),
  ("8", [{ cfg := limited { nonceSlots := 0 } }]),
  ("consume", []),
  ("9", [{ req := edit ({ · with shapeBytes := 800000 }) }, { cfg := limited { relayBytes := 0 } }]),
  ("10", [{ req := edit ({ · with expiry := 103 }) }]),
  ("release", []),
  ("11", [{ later := some id, early := locked }]),
  ("12", []),
  ("13", [{ later := some id, finishEnv := timeEnv 150 5 }, { later := some id, finishEnv := timeEnv 148 5 }]),
  ("14", [{ req := { spend with pin := [9] } }, { env := { timeEnv 100 5 with pinBudgetOk := false } }]),
  ("preflight", []),
  ("15", [{ later := some locked }]),
  ("16", [{ env := { timeEnv 100 5 with registration := some ⟨150, 150, 5, 150⟩ } },
    { env := { timeEnv 100 5 with registration := some ⟨148, 148, 5, 148⟩ } }]),
  ("17", [{ req := { spend with hot := { spend.hot with hasNonWitnessUtxo := true } } }]),
  ("18", []),
  ("19", [{ state := ownerAgain ∘ accepted }]),
  ("20", [{ state := fun s => (Node.step config s (timeEnv 100 5) (.ingressSpend (token 1)
      (sameBytesNewNonce wrongDestination 9))).state |> ownerAgain, req := wrongDestination }]),
  ("20a", [{ cfg := limited { historySlots := 0 } }]),
  ("21", [{ env := timeEnv 100 5 { chain with fresh := false } }]),
  ("22", [{ req := spending 1 7 851 }, { req := wrongDestination }]),
  ("23", [{ req := { spend with hot := member [firstCoin] [out vaultScript 950] 1 } }]),
  ("24", [{ state := charged }]),
  ("25", [{ req := uncovered spend }, { req := unpaired [nextCoin] }, { req := unpaired [firstCoin, nextCoin] }]),
  ("26", []),
  ("27", [{ req := edit ({ · with expiry := 127 }) }]),
  ("28", [{ cfg := noSigner }]),
  ("29", [{ state := ownerAgain ∘ accepted, req := { spend with escape := member [firstCoin] [out escapeScript 960] 2 } },
    { cfg := limited { candidates := 0 } }]),
  ("30", [{}, { req := reordered }])]

def gateOutcomes : List (String × List GateOutcome) :=
  gateCases.map fun (label, cases) => (label, cases.map GateCase.run)

def columns (o : GateOutcome) : Bool × Bool × Bool := (o.consumed, o.propagates, o.stages)

/-- Staging implies propagating, and nothing propagates before the nonce is consumed. -/
@[req "SPN-5"]
def stagingImpliesPropagating : Bool :=
  gateOutcomes.all fun row => row.2.all fun o =>
    (!o.stages || o.propagates) && (!o.propagates || o.consumed)

/-- What a guardian answers to a pair over other coins, one coin more or one coin fewer, and to a pair in
another order. -/
@[req "SPN-27"]
def pairCoins : Bool :=
  let answer := fun req => (GateCase.run { req }).refusal
  let fewer := { reordered with escape := spend.escape }
  [unpaired [nextCoin], unpaired [firstCoin, nextCoin], fewer].map answer ==
    List.replicate 3 (some (.PSBT_INCONSISTENT, "escape:psbt_consistency")) &&
  (GateCase.run { req := reordered }).accepted

@[req "SPN-26"]
def repeatedCoin : Bool :=
  (GateCase.run { req := repeated }).refusal == some (.PSBT_INCONSISTENT, "psbt_consistency")

/-- Every case's three columns. -/
@[req "SPN-5"]
def gateColumns : Bool :=
  let local_ := (true, false, false)
  let before := (false, false, false)
  let relayed := (true, true, false)
  let staged := (true, true, true)
  gateOutcomes.map (fun row => (row.1, row.2.map columns)) ==
    [("1", [before]), ("2", [before]), ("3", [before]), ("4", [before, before]), ("5", [before]),
     ("6", [before]), ("7", [before]), ("8", [before]), ("consume", []), ("9", [local_, local_]),
     ("10", [relayed]), ("release", []), ("11", [local_]), ("12", []), ("13", [staged, staged]),
     ("14", [staged, staged]), ("preflight", []), ("15", [local_]), ("16", [staged, staged]),
     ("17", [local_]), ("18", []), ("19", [staged]), ("20", [local_]), ("20a", [staged]),
     ("21", [staged]), ("22", [staged, local_]), ("23", [local_]), ("24", [staged]), ("25", [local_, local_, local_]),
     ("26", []), ("27", [staged]), ("28", [local_]), ("29", [staged, staged]), ("30", [staged, staged])]

end S25.Exhibits
