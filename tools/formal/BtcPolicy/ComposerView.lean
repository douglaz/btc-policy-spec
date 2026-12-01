import BtcPolicy.Coverage

/-! The bounded observation used by `OPR-39`. The backend's completeness and atomic positive
coin read, derivation of outpoints from full transaction bytes and cryptographic verification
are inputs to this model. It checks which evidence the composer may use, not later node release. -/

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
  disablesRelativeLock : Bool
  deriving DecidableEq, Repr

structure LeafRead where
  coin : Coin
  tip : Nat
  confirmations : Nat
  deriving DecidableEq, Repr

structure Observations where
  scan : List Coin
  completeScan : Bool
  openingTip : Nat
  scanTip : Nat
  closingTip : Nat
  matureAndGrounded : Bool
  rootReadNull : Bool
  spender : Option Spender
  leaf : Option LeafRead
  deriving DecidableEq, Repr

inductive ChangeView where
  | sameTip | unanchored

def currentView : ChangeView := .sameTip

@[req "OPR-39"]
def change (rule : ChangeView) (read : Observations) : Option Coin := do
  guard (read.completeScan && read.matureAndGrounded && read.rootReadNull &&
    read.openingTip == read.scanTip && read.closingTip == read.scanTip)
  let [root] ← some read.scan | none
  let parent ← read.spender
  guard (parent.echoedRoot == root.outpoint && parent.announcedTxid == parent.computedTxid &&
    parent.inputs == [root.outpoint] && decide (parent.replyBytes ≤ 16 * 1024 * 1024) &&
    parent.emptyScriptSig && parent.normalWitness && parent.disablesRelativeLock)
  let [output] ← some (parent.outputs.filter fun coin => coin.script == root.script) | none
  let leaf ← read.leaf
  guard (decide (0 < output.value) && leaf.coin == output && leaf.confirmations == 0 &&
    (match rule with | .sameTip => leaf.tip == read.scanTip | .unanchored => true))
  pure output

end BtcPolicy.ComposerView
