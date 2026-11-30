import BtcPolicy.Watchtower
import BtcPolicy.Kernel

/-! Retirement evidence from a confirming-block reply and a linked watched-spend scan.
Block hashes identify immutable, authenticated block contents, including their parent link.
The coherent vault-unspent view is `WTC-10`'s contract. The checks here do not implement that
contract, and equality of endpoint observations alone does not establish it. -/

namespace BtcPolicy.Retirement

open BtcPolicy.Chain

/-- The transaction id and block returned by the confirming-block operation. -/
structure Confirmation where
  txid : Nat
  block : Anchor
  deriving DecidableEq

/-- One bounded enumeration for the whole pass. Reuse one reserved scan buffer across looks. -/
@[req "WTC-10"] def candidateCap : Nat := 256
@[req "WTC-10"] def anchorHashBytes : Nat := 32

@[req "WTC-10"]
def candidates (txids : List Nat) : List Nat := txids.eraseDups.take candidateCap

structure Pass where
  private mk ::
  ids : List Nat
  bytes : Nat
  bounded : ids.length ≤ candidateCap
  distinct : ids.Nodup

@[req "WTC-10"]
def start (freeBytes : Nat) (txids : List Nat) : Pass :=
  ⟨candidates txids, freeBytes, by simp [candidates, Nat.min_le_left],
    (Kernel.nodup_eraseDups _).take⟩

@[req "WTC-10"]
def rangeRoom (freeBytes : Nat) : Nat := freeBytes / candidateCap / anchorHashBytes

@[req "WTC-10"]
def rangeLength (tip block : Height) : Nat := tip - block + 1

/-- Both looks share the allowance fixed before the first look. Two slots account for the
initial call plan and the one possible retry, using the same range-buffer reservation. -/
@[req "WTC-10"]
def passRpcBound (pass : Pass) : Nat := 2 * (candidateCap * (4 + 2 * rangeRoom pass.bytes))

@[req "WTC-10"]
def planRange (pass : Pass) (tip : Height) (reply : Confirmation) : Option Nat :=
  let len := rangeLength tip reply.block.height
  if pass.ids.contains reply.txid && reply.block.height ≤ tip && len ≤ rangeRoom pass.bytes
  then some len else none

structure RangeRead where
  parent : Option Hash
  scan : Watchtower.Scan

structure Look where
  tip : Anchor
  eligible : List Nat
  confirm : Nat → Option Confirmation
  read : Height → Nat → Option RangeRead
  /-- Result of checking the completed whole view against its starting observation. -/
  coherent : Bool

structure Charge where
  txid : Nat
  charged : Nat

structure Observed extends Charge where
  evidence : Option (Confirmation × RangeRead) := none

/-- Charge a failed confirmation its fixed allowance too. An admitted range pays its full
planned cost even if the scan callback fails. The charge bounds the existing calls only if
confirmation uses at most two RPCs and the admitted scan uses at most two bounding hash
reads plus one hash and block read per height. Buffer use is checked by the backend. -/
@[req "WTC-10"]
def observeCandidate (pass : Pass) (look : Look) (txid : Nat) : Observed :=
  if !look.eligible.contains txid then ⟨⟨txid, 0⟩, none⟩ else
    match look.confirm txid with
    | none => ⟨⟨txid, 4⟩, none⟩
    | some reply =>
      if reply.txid != txid then ⟨⟨txid, 4⟩, none⟩ else
        match planRange pass look.tip.height reply with
        | none => ⟨⟨txid, 4⟩, none⟩
        | some len =>
          ⟨⟨txid, 4 + 2 * len⟩, (look.read reply.block.height len).map (reply, ·)⟩

@[req "WTC-10"]
def observeRanges (pass : Pass) (look : Look) : List Observed :=
  pass.ids.map (observeCandidate pass look)

structure Result where
  private mk ::
  pass : Pass
  first : List Charge
  retry : Option (List Charge)
  acceptedTip : Option Anchor
  accepted : List Observed

/-- Walk the first enumeration in both looks. Only a coherent whole look supplies evidence.
Coherence is the existing WTC-10 check; this driver consumes its verdict. -/
@[req "WTC-10"]
def drive (pass : Pass) (first : Look) (retry : Option Look) : Result :=
  let firstRows := observeRanges pass first
  let firstCharges := firstRows.map (·.toCharge)
  if first.coherent then ⟨pass, firstCharges, none, some first.tip, firstRows⟩ else
    match retry with
    | none => ⟨pass, firstCharges, none, none, []⟩
    | some latest =>
      let rows := observeRanges pass latest
      ⟨pass, firstCharges, some (rows.map (·.toCharge)),
        if latest.coherent then some latest.tip else none, if latest.coherent then rows else []⟩

def charges (rows : List Charge) : Nat := (rows.map (·.charged)).sum

@[req "WTC-10"]
theorem range_reservation_bound (freeBytes : Nat) :
    candidateCap * (rangeRoom freeBytes * anchorHashBytes) ≤ freeBytes := by
  have per := Nat.div_mul_le_self (freeBytes / candidateCap) anchorHashBytes
  have total := Nat.div_mul_le_self freeBytes candidateCap
  exact Nat.le_trans (Nat.mul_le_mul_left _ per) (by simpa [Nat.mul_comm] using total)

@[req "WTC-10"]
theorem plan_bounds {pass : Pass} {tip : Height}
    {reply : Confirmation} {len : Nat} (ok : planRange pass tip reply = some len) :
    reply.txid ∈ pass.ids ∧ len ≤ rangeRoom pass.bytes := by
  unfold planRange at ok
  dsimp only at ok
  split at ok
  · rename_i checked
    cases ok
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at checked
    exact ⟨checked.1.1, checked.2⟩
  · contradiction

private theorem observeCandidate_id (pass : Pass) (look : Look) (id : Nat) :
    (observeCandidate pass look id).txid = id := by
  unfold observeCandidate
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

private theorem observeCandidate_bound (pass : Pass) (look : Look) (id : Nat) :
    (observeCandidate pass look id).charged ≤ 4 + 2 * rangeRoom pass.bytes := by
  unfold observeCandidate
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split
        · simp
        · rename_i len admitted
          have fit := (plan_bounds admitted).2
          dsimp
          omega

private theorem observeRanges_ids (pass : Pass) (look : Look) :
    ((observeRanges pass look).map (·.toCharge)).map (·.txid) = pass.ids := by
  simp [observeRanges, List.map_map, Function.comp_def, observeCandidate_id]

private theorem observeRanges_budget (pass : Pass) (look : Look) :
    charges ((observeRanges pass look).map (·.toCharge)) ≤ candidateCap * (4 + 2 * rangeRoom pass.bytes) := by
  have perList (ids : List Nat) :
      charges ((ids.map (observeCandidate pass look)).map (·.toCharge)) ≤
        ids.length * (4 + 2 * rangeRoom pass.bytes) := by
    induction ids with
    | nil => simp [charges]
    | cons id ids ih =>
      simp only [charges, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at *
      have one := observeCandidate_bound pass look id
      omega
  exact Nat.le_trans (perList _) (Nat.mul_le_mul_right _ pass.bounded)

/-- The actual driver draws both call plans from exactly the original enumeration. The sum
includes all charged failed confirmations and scans. The two-look allowance is fixed by start;
actual RPC internals, buffer use and whole-view coherence are independent backend contracts. -/
@[req "WTC-10"]
theorem drive_enumeration_budget (pass : Pass) (first : Look) (retry : Option Look) :
    let result := drive pass first retry
    pass.ids.Nodup ∧ pass.ids.length ≤ candidateCap ∧ result.first.map (·.txid) = pass.ids ∧
      (∀ rows, result.retry = some rows → rows.map (·.txid) = pass.ids) ∧
      charges result.first + (result.retry.map charges).getD 0 ≤ passRpcBound pass := by
  have budget := observeRanges_budget pass first
  refine ⟨pass.distinct, pass.bounded, ?_⟩
  unfold drive
  dsimp only
  split
  · refine ⟨observeRanges_ids .., by simp, ?_⟩
    simp only [Option.map_none, Option.getD_none, Nat.add_zero, passRpcBound]
    omega
  · cases retry with
    | none =>
      refine ⟨observeRanges_ids .., by simp, ?_⟩
      simp only [Option.map_none, Option.getD_none, Nat.add_zero, passRpcBound]
      omega
    | some latest =>
      refine ⟨observeRanges_ids .., ?_, ?_⟩
      · intro rows h
        cases h
        exact observeRanges_ids ..
      · have next := observeRanges_budget pass latest
        simp only [Option.map_some, Option.getD_some, passRpcBound]
        omega

/-- All scan observations are checked against the same named tip as the vault-unspent view.
`room` is the number of blocks that fit in the reserved scan budget. -/
@[req "WTC-12"]
def linkedTo (room : Nat) (view : View) (parent : Option Hash)
    (reply : Confirmation) (scan : Watchtower.Scan) : Bool :=
  scan.blocks.length ≤ room &&
    (reply.block.height == 0 || parent.isSome) &&
    scan.blocks.head?.map Block.anchor == some reply.block &&
    scan.blocks.getLast?.map Block.anchor == some view.tip &&
    scan.after.tip == view.tip &&
    Watchtower.rangeFrom reply.block.height scan.blocks && Watchtower.linked parent scan

/-- Authenticity of an observed block's parent link in the named chain. An active hash
identifies exactly that block, so its header supplies the active hash one height below it. -/
def Authentic (view : View) (blocks : List Block) : Prop :=
  ∀ b ∈ blocks, 0 < b.height → view.activeAt b.height = some b.hash →
    view.activeAt (b.height - 1) = some b.prev

private theorem head_active (view : View) (b : Block) (rest : List Block) (h : Height)
    (hr : Watchtower.rangeFrom h (b :: rest) = true)
    (hl : Watchtower.laterLinks (b :: rest) = true)
    (ha : Authentic view (b :: rest))
    (ht : ∀ last, (b :: rest).getLast? = some last → view.activeAt last.height = some last.hash) :
    view.activeAt b.height = some b.hash := by
  induction rest generalizing b h with
  | nil => exact ht b (by simp)
  | cons c rest ih =>
    simp only [Watchtower.rangeFrom, Bool.and_eq_true, beq_iff_eq] at hr
    simp only [Watchtower.laterLinks, Bool.and_eq_true, Block.linksTo, beq_iff_eq] at hl
    have hc := ih c (h + 1) (by simpa [Watchtower.rangeFrom] using hr.2)
      (by simpa [Watchtower.laterLinks, Block.linksTo] using hl.2)
      (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (by simpa using ht)
    have hch := hr.2.1
    have hbh := hr.1
    have hh : c.height - 1 = b.height := by simp only [Height] at *; omega
    have hp := ha c (by simp) (by simp only [Height] at *; omega) hc
    rwa [hh, hl.1] at hp

/-- Under authenticated block links and an active named tip, the existing scan checks bind the
confirming hash to that tip even if unrelated reads switched forks in between. -/
@[req "WTC-12"]
theorem confirming_hash_at_tip {room : Nat} {view : View} {parent : Option Hash}
    {reply : Confirmation} {scan : Watchtower.Scan}
    (checked : linkedTo room view parent reply scan = true)
    (authentic : Authentic view scan.blocks)
    (tipActive : view.activeAt view.tip.height = some view.tip.hash) :
    view.activeAt reply.block.height = some reply.block.hash := by
  cases he : scan.blocks with
  | nil => simp [linkedTo, he] at checked
  | cons b rest =>
    simp only [linkedTo, Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, first⟩, last⟩, _⟩, range⟩, linked⟩ := checked
    simp only [he, List.head?_cons, Option.map_some, Option.some.injEq] at first
    rw [he] at last range authentic
    have later : Watchtower.laterLinks (b :: rest) = true := by
      simp only [Watchtower.linked, Bool.and_eq_true] at linked
      simpa [he] using linked.1.2
    have active := head_active view b rest reply.block.height range later authentic (by
      intro z hz
      rw [hz] at last
      simp only [Option.map_some, Option.some.injEq] at last
      simpa [← last, Block.anchor] using tipActive)
    simpa [← first, Block.anchor] using active

/-- Block-local inclusion is the contract of the confirming-block operation. This joins that
fact to ancestry derived from the checked scan; inclusion is keyed by hash and exact txid. -/
@[req "WTC-2"]
theorem transaction_on_named_chain {room : Nat} {view : View} {parent : Option Hash}
    {reply : Confirmation} {scan : Watchtower.Scan} {included : Hash → Nat → Prop}
    (checked : linkedTo room view parent reply scan = true)
    (authentic : Authentic view scan.blocks)
    (tipActive : view.activeAt view.tip.height = some view.tip.hash)
    (inBlock : included reply.block.hash reply.txid) :
    ∃ b, view.activeAt reply.block.height = some b ∧ included b reply.txid :=
  ⟨reply.block.hash, confirming_hash_at_tip checked authentic tipActive, inBlock⟩

inductive Boundary | inclusiveTen | eleven
  deriving DecidableEq, Repr

@[req "WTC-10"] def current : Boundary := .inclusiveTen

@[req "WTC-10"]
def deepEnough (rule : Boundary) (tip block : Height) : Bool :=
  let threshold := match rule with
    | .inclusiveTen => 10
    | .eleven => 11
  block ≤ tip && threshold ≤ tip - block + 1

/-- Inclusive confirmation threshold with a height check to make the subtraction explicit. -/
@[req "WTC-10"]
def tenDeep (tip block : Height) : Bool := deepEnough .inclusiveTen tip block

@[req "WTC-10"]
theorem ten_deep_iff (tip block : Height) : tenDeep tip block = true ↔ 9 ≤ tip ∧ block ≤ tip - 9 := by
  simp only [tenDeep, deepEnough, Bool.and_eq_true, decide_eq_true_eq, Height]
  omega

/-- T10 assumes each future chain keeps the original named tip's prefix through `H₀ − 9`.
The backend proves current ancestry only. -/
@[req "WTC-10"]
theorem t10_preserves_transaction {room : Nat} {view future : View} {parent : Option Hash}
    {reply : Confirmation} {scan : Watchtower.Scan} {included : Hash → Nat → Prop}
    (checked : linkedTo room view parent reply scan = true)
    (authentic : Authentic view scan.blocks)
    (tipActive : view.activeAt view.tip.height = some view.tip.hash)
    (inBlock : included reply.block.hash reply.txid)
    (deep : tenDeep view.tip.height reply.block.height = true)
    (retainedPrefix : ∀ k, k ≤ view.tip.height - 9 → future.activeAt k = view.activeAt k) :
    ∃ b, future.activeAt reply.block.height = some b ∧ included b reply.txid := by
  rw [retainedPrefix _ ((ten_deep_iff ..).mp deep).2]
  exact transaction_on_named_chain checked authentic tipActive inBlock

end BtcPolicy.Retirement
