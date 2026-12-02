import BtcPolicy.Coverage

/-! The bounded observations used by `OPR-39`, the named-leaf path of `OPR-68` and
the replacement reads in `OPR-69`.
The backend's completeness and atomic positive
coin read, derivation of outpoints from full transaction bytes and cryptographic verification
are inputs to this model. The retry projection takes earlier chain-read verdicts and complete
confirmed inventory checks as inputs. It checks composition, not later node release. -/

namespace BtcPolicy.ComposerView

inductive Method where
  | chainInfo | tip | scan | coin | blockHash | blockTransaction | blockHeader | feeEstimate
  | mempoolInfo | mempoolSpender
  deriving DecidableEq, Repr

inductive MethodInventory where
  | targeted | confirmedOnly

def currentMethods : MethodInventory := .targeted

@[req "OPR-32"]
def methods (inventory : MethodInventory) : List Method :=
  [.chainInfo, .tip, .scan, .coin, .blockHash, .blockTransaction, .blockHeader,
   .feeEstimate, .mempoolInfo] ++
    (match inventory with | .targeted => [.mempoolSpender] | .confirmedOnly => [])

inductive SpenderCaller where
  | spendChange | namedClawChange | other
  deriving DecidableEq

@[req "OPR-32"]
def mayReadSpender (caller : SpenderCaller) : Bool :=
  caller == .spendChange || caller == .namedClawChange

abbrev Outpoint := Coverage.Outpoint

structure Coin where
  outpoint : Outpoint
  value : Nat
  script : Nat
  deriving DecidableEq, Repr

structure Spender where
  echoedRoot : Outpoint
  announcedTxid : Nat
  computedTxid : Nat
  inputs : List Outpoint
  outputs : List Coin
  replyBytes : Nat
  emptyScriptSig : Bool
  normalWitness : Bool
  deriving DecidableEq, Repr

structure LeafRead where
  coin : Coin
  tip : Nat
  confirmations : Nat
  deriving DecidableEq, Repr

/-- `openingNull` is the coin's opening mempool-inclusive read. The scan is in canonical outpoint
order without duplicates. -/
structure ScannedCoin where
  coin : Coin
  mature : Bool
  openingNull : Bool
  deriving DecidableEq, Repr

structure Observations where
  scan : List ScannedCoin
  completeScan : Bool
  openingTip : Nat
  scanTip : Nat
  closingTip : Nat
  groundedScan : Bool
  spender : Option Spender
  leaf : Option LeafRead
  deriving DecidableEq, Repr

inductive ChangeView where
  | confirmedOnly | sameTip | unanchored

def currentView : ChangeView := .sameTip

/-- `oneParent` is the 2026-12-02 amendment: one resident parent over every mature root that
read null, beside other mature coins read live. `oneRoot` is the earlier single-root view. -/
inductive ParentShape where
  | oneParent | oneRoot

def currentParentShape : ParentShape := .oneParent

/-- `optional` holds the mature coins read live, which selection may use or leave out. -/
structure Change where
  leaf : Coin
  immatureValue : Nat
  optional : List Coin
  deriving DecidableEq, Repr

private def parentOutput (shape : ParentShape) (read : Observations) : Option Coin := do
  guard (read.completeScan && read.groundedScan && read.openingTip == read.scanTip)
  let mature := read.scan.filter ScannedCoin.mature
  let roots := (mature.filter ScannedCoin.openingNull).map ScannedCoin.coin
  let first :: _ ← some roots | none
  let shapeOk : Bool := match shape with
    | .oneParent => true
    | .oneRoot => mature.length == 1
  guard shapeOk
  let parent ← read.spender
  guard (parent.echoedRoot == first.outpoint && parent.announcedTxid == parent.computedTxid &&
    parent.inputs.length == roots.length &&
    roots.all (fun root => parent.inputs.contains root.outpoint) &&
    decide (parent.replyBytes ≤ 16 * 1024 * 1024) &&
    parent.emptyScriptSig && parent.normalWitness)
  let [output] ← some (parent.outputs.filter fun coin => coin.script == first.script) | none
  guard (decide (0 < output.value))
  pure output

private def leafMatches (output : Coin) (leaf : LeafRead) : Bool :=
  leaf.coin == output && leaf.confirmations == 0

private def inventoryChange (read : Observations) (output : Coin) : Change :=
  ⟨output, read.scan.foldl (fun total entry =>
    if entry.mature then total else total + entry.coin.value) 0,
   (read.scan.filter fun entry => entry.mature && !entry.openingNull).map ScannedCoin.coin⟩

@[req "OPR-39"]
def change (rule : ChangeView) (read : Observations) (shape : ParentShape := currentParentShape) :
    Option Change := do
  guard (read.closingTip == read.scanTip)
  let output ← parentOutput shape read
  let leaf ← read.leaf
  guard (leafMatches output leaf &&
    (match rule with
     | .confirmedOnly => false
     | .sameTip => leaf.tip == read.scanTip
     | .unanchored => true))
  pure (inventoryChange read output)

inductive RetryRule where
  | chainOnly | changedLeaf | changedLeafOrNull
  deriving DecidableEq

def currentRetry : RetryRule := .changedLeaf

/-- Each item supplies one new bracket. Earlier chain movement and other terminal failures
are classified by the caller. A confirmed item is a complete independently checked inventory.
An unconfirmed item supplies a decoded leaf or a null. Malformed replies are terminal inputs. -/
inductive Bracket where
  | chainMoved | refused
  | confirmed (coins : List Coin)
  | unconfirmed (read : Observations)

inductive ReplacementRead where
  | null | malformed | positive (tip : Nat)

inductive ReplacementRetry where
  | changedTip | terminalPositive | earlyClosing

def currentReplacementRetry : ReplacementRetry := .changedTip

private def afterReplacementReads (rule : ReplacementRetry) (scanTip : Nat) (next : Unit → Bracket) :
    List ReplacementRead → Bracket
  | [] => next ()
  | .null :: rest => afterReplacementReads rule scanTip next rest
  | .malformed :: _ => .refused
  | .positive tip :: _ =>
    match rule with
    | .terminalPositive => .refused
    | .changedTip | .earlyClosing => if tip = scanTip then .refused else .chainMoved

/-- The caller supplies normalized observations. Scan membership is checked before any
target reads. The independent chain and maturity checks must pass after the opening reads
and before the closing reads. The final tip is used only after all applicable reads are null. -/
@[req "OPR-69"]
def replacementBracket (rule : ReplacementRetry) (scanTip : Nat) (allRecordedScanned : Bool)
    (opening : List ReplacementRead) (evidence : Bracket)
    (closing : List ReplacementRead) (closingTip : Option Nat) : Bracket :=
  if !allRecordedScanned then .refused else
  let finish : Unit → Bracket := fun _ =>
    match evidence with
    | .confirmed coins =>
      match closingTip with
      | some tip => if tip = scanTip then .confirmed coins else .chainMoved
      | none => .refused
    | .chainMoved => .chainMoved
    | _ => .refused
  afterReplacementReads rule scanTip (fun _ =>
    match rule, evidence with
    | .earlyClosing, _ | _, .confirmed _ => afterReplacementReads rule scanTip finish closing
    | _, _ => finish ()) opening

inductive Inventory where
  | confirmed (coins : List Coin)
  | unconfirmed (change : Change)
  deriving DecidableEq

inductive BracketVerdict where
  | accept (inventory : Inventory) | tipMoved | refuse
  deriving DecidableEq

inductive ClawLeafProof where
  | namedLeaf | anyLeaf

def currentClawLeaf : ClawLeafProof := .namedLeaf

inductive Scope where
  | spend | namedClawback (outpoint : Outpoint)

private def Scope.permitsLeaf (scope : Scope) (output : Coin) : Bool :=
  match scope with
  | .spend => true
  | .namedClawback outpoint =>
    match currentClawLeaf with
    | .namedLeaf => output.outpoint == outpoint
    | .anyLeaf => true

private def Scope.permitsConfirmed (scope : Scope) (coins : List Coin) : Bool :=
  match scope with
  | .spend => true
  | .namedClawback outpoint => coins.map Coin.outpoint == [outpoint]

@[req "OPR-39"]
def evaluateBracket (rule : RetryRule) (scope : Scope := .spend) : Bracket → BracketVerdict
  | .chainMoved => .tipMoved
  | .refused => .refuse
  | .confirmed coins =>
    if scope.permitsConfirmed coins then .accept (.confirmed coins) else .refuse
  | .unconfirmed read =>
    match parentOutput currentParentShape read with
    | none => .refuse
    | some output =>
      if !scope.permitsLeaf output then .refuse else
      match read.leaf with
      | none => if rule = .changedLeafOrNull then .tipMoved else .refuse
      | some leaf =>
        if leaf.tip ≠ read.scanTip then
          if rule = .chainOnly then .refuse else .tipMoved
        else if !leafMatches output leaf then .refuse
        else if read.closingTip ≠ read.scanTip then .tipMoved
        else .accept (.unconfirmed (inventoryChange read output))

inductive CompositionResult where
  | accept (inventory : Inventory) | refuse | exhausted | awaitingBracket
  deriving DecidableEq

private def tryBrackets (rule : RetryRule) (scope : Scope) : Nat → List Bracket → CompositionResult
  | 0, _ => .exhausted
  | _ + 1, [] => .awaitingBracket
  | remaining + 1, bracket :: rest =>
    match evaluateBracket rule scope bracket with
    | .accept inventory => .accept inventory
    | .refuse => .refuse
    | .tipMoved => tryBrackets rule scope remaining rest

/-- The retry budget is shared. No inventory from an invalidated bracket crosses this boundary. -/
@[req "OPR-82"]
def compose (rule : RetryRule) (reads : List Bracket) : CompositionResult :=
  tryBrackets rule .spend 3 reads

/-- The unconfirmed claw-back path is for one named input. A confirmed fallback supplies the
result for that same named coin from a fresh checked pass, including independent evidence
for the complete scan. Neither path supplies a replacement record. -/
@[req "OPR-68"]
def composeClawLeaf (rule : RetryRule) (targets : List Outpoint) (reads : List Bracket) :
    CompositionResult :=
  match targets with
  | [outpoint] => tryBrackets rule (.namedClawback outpoint) 3 reads
  | _ => .refuse

end BtcPolicy.ComposerView
