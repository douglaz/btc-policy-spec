import BtcPolicy.LifecycleSilence
/-! SILENCE over the rung-release steps of the lifecycle layer with the expiry-aware receipt (`DUR-1`, `DUR-21`,
`DUR-27`, `SPN-38`), beside section 31's receipt step. A layer beside the existing definitions: no definition or theorem
statement changes, and no kernel event is added.

**The steps.** On `ReceiptLifecycle.Execution` a federation step is admitted by `ReceiptLifecycle.admits`, whose release
conjunct, `LadderRelease.releaseOk`, is the pre-release check the run computes at two steps only, the rung-release
steps: a ladder pass (`Kernel.Event.ladderPass`), whose listing must be the computed release `RungRelease.listed` with
the node's Escape-role ids distinct, and a fire pass (`Kernel.Event.firePass`), which releases rung 0 and whose
withheld and starved ids must be `LadderRelease.withheldAt` (the base's verdict, `PreRelease.verdict`, and the ladder's
verdict with the base admissible) and `LadderRelease.starvedAt` (`SPN-38`'s account). Section 31's walk takes these
steps with every field of their instant supplied by the schedule and reads nothing the run computes there. This walk
reads it.

**The state.** `RungSilence.RFed`: section 31's labelled ledgered state with each node's latest backend observation and
the federation history, which the authorized set reads. A step (`RungSilence.rapply`) is section 31's receipt step, the
observation consumed at an assembly as `Sweep.apply` consumes it, and the step entered in the history as the kernel
took it. An observation input (`RungSilence.RIn.observe`) sets a node's observation as `Sweep.apply`'s observe does: the
backend reading is an input of the environment, taken in both runs. From a layer state with its history
(`RungSilence.ofLayer`) each step is the layer's (`RungSilence.rapply_layer`, `RungSilence.robserve_layer`), the check
the walk reads is the layer's (`RungSilence.releaseOk_layer`), and at a rung-release step the layer's admission is
`Federation.admits` with the bit the observation shows (`RungSilence.admits_rung`).

**The observer.** `RungSilence.RObs`: at a step, section 31's `LifecycleSilence.XVObs` unchanged, with the rung-release
check at a fire or ladder pass (`RungSilence.RungObs`: the acting node, the withheld and starved ids or the computed
release and the distinctness of the Escape-role ids, and the run's admission conjuncts beyond `Federation.admits` at the
step's own instant); at an observation input, the input itself. What leaves the node at a pass, the partials it queues
to every peer, is in `XVObs`.

**What is derived.** From two coupled states before a step (`RungSilence.RCoupled`: section 31's coupling, the same
observation and the same history part of the authorized set at every honest node), the proofs derive the authorized
set, the read the check takes (`RungRelease.readAt`), each record's ladder release (`Ladder.release`), the computed
release, the withheld and starved ids, the distinctness, the admission conjuncts (`RungSilence.rungObs_pub`) and the
coupling after the step (`RungSilence.rpstep_pub`). The check reads a node's registry only through its threshold, its
selected ids and its records' ids, roles, transactions, rungs, release states and released bits, which
`Silence.pubNode` keeps.

**Results.** `RungSilence.rfed_silence` and its siblings `rfed_silence_fresh`, `rfed_silence_adaptive` and
`rfed_silence_adaptive_fresh`, and `RungSilence.rfed_coupled`. The walk's stop is `LifecycleSilence.xvwalk`'s word for
word, and its receipt part is `xvwalk` on every schedule (`RungSilence.rwalk_xvwalk`); with no observation input and no
rung-release step it is `xvwalk` with no rung observation (`RungSilence.rwalk_norung`).

**Outside.** The assembly, send, chain-observation and chain-move steps of the run; serialized bytes and timing
(`F22`). -/

namespace BtcPolicy.RungSilence

open BtcPolicy.Clocks BtcPolicy.Kernel BtcPolicy.Ledger BtcPolicy.Silence BtcPolicy.FedSilence
open BtcPolicy.VariantSilence (VFed VCoupled VUEq LStep)
open BtcPolicy.LifecycleSilence (XVObs xvobs xvwalk)
open BtcPolicy.ReceiptLifecycle (xvapply)
open BtcPolicy.Sweep (Backend selectedEscapes)

/-! ## What a record of the registry contributes to the check -/

/-- The fields of a record the rung-release check reads: its id and pair (its role), its transaction, its rungs above
the base, its release state and its released bit. -/
def key (c : Cand) : Nat × Option (Nat × Nat) × Tx × List Rung × Track × Bool :=
  (c.id, c.pair, c.tx, c.above, c.track, c.released)

theorem key_iff {c d : Cand} (h : key c = key d) :
    c.id = d.id ∧ c.pair = d.pair ∧ c.tx = d.tx ∧ c.above = d.above ∧ c.track = d.track ∧ c.released = d.released := by
  simpa [key] using h

theorem isEscape_key {c d : Cand} (h : key c = key d) : c.isEscape = d.isEscape := by
  obtain ⟨hid, hp, -⟩ := key_iff h
  simp only [Cand.isEscape, hid, hp]

theorem map_key {β : Type} {f g : Cand → β} (h : ∀ c d, key c = key d → f c = g d) :
    ∀ {l₁ l₂ : List Cand}, l₁.map key = l₂.map key → l₁.map f = l₂.map g
  | [], [], _ => rfl
  | _ :: _, [], hl => by simp at hl
  | [], _ :: _, hl => by simp at hl
  | c :: _, d :: _, hl => by
    simp only [List.map_cons, List.cons.injEq] at hl ⊢
    exact ⟨h c d hl.1, map_key h hl.2⟩

theorem filterMap_key {β : Type} {f g : Cand → Option β} (h : ∀ c d, key c = key d → f c = g d) :
    ∀ {l₁ l₂ : List Cand}, l₁.map key = l₂.map key → l₁.filterMap f = l₂.filterMap g
  | [], [], _ => rfl
  | _ :: _, [], hl => by simp at hl
  | [], _ :: _, hl => by simp at hl
  | c :: _, d :: _, hl => by
    simp only [List.map_cons, List.cons.injEq] at hl
    rw [List.filterMap_cons, List.filterMap_cons, h c d hl.1, filterMap_key h hl.2]

theorem filter_map_key {β : Type} {p q : Cand → Bool} {f g : Cand → β} (hp : ∀ c d, key c = key d → p c = q d)
    (hf : ∀ c d, key c = key d → f c = g d) :
    ∀ {l₁ l₂ : List Cand}, l₁.map key = l₂.map key → (l₁.filter p).map f = (l₂.filter q).map g
  | [], [], _ => rfl
  | _ :: _, [], hl => by simp at hl
  | [], _ :: _, hl => by simp at hl
  | c :: _, d :: _, hl => by
    simp only [List.map_cons, List.cons.injEq] at hl
    rw [List.filter_cons, List.filter_cons, hp c d hl.1]
    split
    · simp only [List.map_cons, hf c d hl.1, filter_map_key hp hf hl.2]
    · exact filter_map_key hp hf hl.2

theorem flatMap_key {β : Type} {f g : Cand → List β} (h : ∀ c d, key c = key d → f c = g d) :
    ∀ {l₁ l₂ : List Cand}, l₁.map key = l₂.map key → l₁.flatMap f = l₂.flatMap g
  | [], [], _ => rfl
  | _ :: _, [], hl => by simp at hl
  | [], _ :: _, hl => by simp at hl
  | c :: _, d :: _, hl => by
    simp only [List.map_cons, List.cons.injEq] at hl
    rw [List.flatMap_cons, List.flatMap_cons, h c d hl.1, flatMap_key h hl.2]

theorem find_key {β : Type} {p q : Cand → Bool} {f g : Cand → β} (hp : ∀ c d, key c = key d → p c = q d)
    (hf : ∀ c d, key c = key d → f c = g d) :
    ∀ {l₁ l₂ : List Cand}, l₁.map key = l₂.map key → (l₁.find? p).map f = (l₂.find? q).map g
  | [], [], _ => rfl
  | _ :: _, [], hl => by simp at hl
  | [], _ :: _, hl => by simp at hl
  | c :: _, d :: _, hl => by
    simp only [List.map_cons, List.cons.injEq] at hl
    rw [List.find?_cons, List.find?_cons, hp c d hl.1]
    cases q d
    · exact find_key hp hf hl.2
    · simp only [Option.map_some, hf c d hl.1]

/-- Two registries the check reads alike: the same threshold, the same selected ids, and records with the same
`key`, in order. -/
structure SameReg (na nb : Node) : Prop where
  t : na.t = nb.t
  sel : selIds na = selIds nb
  cands : na.cands.map key = nb.cands.map key

theorem pubCand_key (r : Rules) (sel : List Nat) (c : Cand) : key (pubCand r sel c) = key c := by
  simp only [key, pubCand_id, pubCand_pair, pubCand_tx, pubCand_above, pubCand_track, pubCand_released]

/-- **One public projection, one registry for the check.** -/
theorem sameReg_pub {r : Rules} {na nb : Node} (h : pubNode r na = pubNode r nb) : SameReg na nb := by
  refine ⟨pub_t h, pub_sel h, ?_⟩
  have e : ∀ n : Node, n.cands.map key = (n.cands.map (pubCand r (selIds n))).map key := by
    intro n
    rw [List.map_map]
    exact List.map_congr_left fun c _ => (pubCand_key r _ c).symm
  rw [e na, e nb, pub_cands h]

/-- An `unarmedT` change leaves the registry the check reads. -/
theorem sameReg_u {n : Node} (u : Wall) : SameReg { n with unarmedT := u } n := ⟨rfl, rfl, rfl⟩

theorem selected_key {na nb : Node} (h : SameReg na nb) :
    (selectedEscapes na).map key = (selectedEscapes nb).map key := by
  have e : ∀ n : Node, selectedEscapes n = n.cands.filter fun c => c.isEscape && inSel (selIds n) c.id := by
    intro n
    simp only [selectedEscapes, inSel_selIds]
  rw [e na, e nb]
  exact filter_map_key (fun c d hcd => by rw [isEscape_key hcd, (key_iff hcd).1, h.sel]) (fun _ _ hcd => hcd)
    h.cands

theorem selected_txs {na nb : Node} (h : SameReg na nb) :
    (selectedEscapes na).map (·.tx) = (selectedEscapes nb).map (·.tx) :=
  map_key (fun _ _ hcd => (key_iff hcd).2.2.1) (selected_key h)

/-! ## The check's congruence -/

/-- A registry holding nothing: the node `Sweep.authorized` reads the history part of a set at. -/
def blankNode : Node :=
  { id := 0, t := 0, armed := false, poisoned := false, lockedDown := false, carriers := [], cands := [],
    T := Wall.sample 0, sweepActive := false, selected := [], duressDelay := 0, epsilon := 0, combineSlack := 0,
    holdSecs := 0 }

/-- A record with every field but its `key` set to a fixed value. -/
def canon (c : Cand) : Cand :=
  { id := c.id, tx := c.tx, hot := false, quorum := false, frozen := false, terminal := false, settled := false,
    broadcast := false, released := c.released, heldSigners := [], packageOk := false, fireAt := none,
    windowClose := none, expiry := Wall.sample 0, pair := c.pair, above := c.above, track := c.track }

theorem canon_key {c d : Cand} (h : key c = key d) : canon c = canon d := by
  obtain ⟨hid, hp, htx, hab, htr, hrel⟩ := key_iff h
  simp only [canon, hid, hp, htx, hab, htr, hrel]

/-- The txids a registry contributes to its node's authorized set (`Sweep.authorized`). -/
def nodeIds (n : Node) : List Nat := Sweep.authorized [] n

/-- The txids node `i`'s history contributes to its authorized set (`Sweep.authorized`). -/
def histIds (i : Nat) (t : Federation.Trace) : List Nat := Sweep.authorized (Federation.project i t) blankNode

/-- The authorized set is its registry part and its history part. -/
theorem authorized_split (h : History) (n : Node) :
    Sweep.authorized h n = Sweep.authorized [] n ++ Sweep.authorized h blankNode := by
  simp [Sweep.authorized, blankNode]

theorem authorized_cons (x : World × Env × Event) (h : History) :
    Sweep.authorized (x :: h) blankNode = Sweep.authorized [] x.1.node ++ Sweep.authorized h blankNode := by
  simp [Sweep.authorized, blankNode]

theorem flatMap_map' {α β γ : Type} (f : α → β) (g : β → List γ) :
    ∀ l : List α, (l.map f).flatMap g = l.flatMap fun a => g (f a)
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, flatMap_map' f g l]

/-- The registry part reads each record only through its transaction and rungs, which `canon` keeps. -/
theorem nodeIds_canon (n : Node) : nodeIds n = nodeIds { blankNode with cands := n.cands.map canon } := by
  simp [nodeIds, Sweep.authorized, canon, Cand.ladder, Function.comp_def, flatMap_map']

theorem authorizedAt_eq (st : Sweep.State) (T : Sweep.Trace) (i : Nat) :
    Sweep.authorizedAt st T i = nodeIds (st.fed.worlds i).node ++ histIds i (Sweep.fedTrace T) :=
  authorized_split _ _

theorem nodeIds_same {na nb : Node} (h : na.cands.map key = nb.cands.map key) : nodeIds na = nodeIds nb := by
  rw [nodeIds_canon na, nodeIds_canon nb, map_key (fun _ _ hcd => canon_key hcd) h]

/-- Two states and histories the check reads alike at node `i`. -/
structure Same (sa sb : Sweep.State) (Ta Tb : Sweep.Trace) (i : Nat) : Prop where
  reg : SameReg (sa.fed.worlds i).node (sb.fed.worlds i).node
  obs : sa.obs i = sb.obs i
  hist : histIds i (Sweep.fedTrace Ta) = histIds i (Sweep.fedTrace Tb)

section congruence
variable {sa sb : Sweep.State} {Ta Tb : Sweep.Trace} {i : Nat}

theorem authorized_same (h : Same sa sb Ta Tb i) : Sweep.authorizedAt sa Ta i = Sweep.authorizedAt sb Tb i := by
  rw [authorizedAt_eq, authorizedAt_eq, nodeIds_same h.reg.cands, h.hist]

theorem rungsOf_same (h : Same sa sb Ta Tb i) :
    RungRelease.rungsOf (sa.fed.worlds i).node = RungRelease.rungsOf (sb.fed.worlds i).node := by
  funext k
  simp only [RungRelease.rungsOf]
  rw [find_key (q := fun d => d.id == k && d.isEscape) (g := fun d => d.above.map Rung.tx)
    (fun c d hcd => by rw [(key_iff hcd).1, isEscape_key hcd])
    (fun c d hcd => by rw [(key_iff hcd).2.2.2.1]) h.reg.cands]

theorem readAt_reg (st : Sweep.State) (T : Sweep.Trace) (j : Nat) (c : Cand) :
    (RungRelease.readAt st T j c).reg = (st.fed.worlds j).node := rfl

theorem readAt_same (h : Same sa sb Ta Tb i) {c d : Cand} (hcd : key c = key d) :
    RungRelease.readAt sa Ta i c = { RungRelease.readAt sb Tb i d with reg := (sa.fed.worlds i).node } := by
  obtain ⟨hid, -, -, hab, -⟩ := key_iff hcd
  simp only [RungRelease.readAt, Ladder.readOf, Ladder.Read.own, authorized_same h, h.obs, rungsOf_same h, hid, hab]

theorem passAt_reg (cfg : Sweep.Cfg) (rd : Ladder.Read) (n : Node) (b : Backend)
    (hs : (selectedEscapes rd.reg).map key = (selectedEscapes n).map key) :
    Ladder.passAt cfg rd b = Ladder.passAt cfg { rd with reg := n } b := by
  unfold Ladder.passAt
  rw [map_key (g := fun c => Sweep.escapeOf cfg.book c.tx) (fun c d hcd => by rw [(key_iff hcd).2.2.1]) hs,
    flatMap_key (g := fun c => ((Ladder.txs { rd with reg := n } c).filter (Ladder.resident b)).flatMap
      fun tx => cfg.book.outputs tx.id)
      (fun c d hcd => by simp only [Ladder.txs, (key_iff hcd).2.2.1, (key_iff hcd).1]) hs]

theorem attempt_reg (cfg : PreRelease.Cfg) (rd : Ladder.Read) (n : Node) (b : Backend) (c : Cand) (l : Nat)
    (ht : rd.reg.t = n.t) (hs : (selectedEscapes rd.reg).map key = (selectedEscapes n).map key) :
    Ladder.attempt cfg rd b c l = Ladder.attempt cfg { rd with reg := n } b c l := by
  simp only [Ladder.attempt, passAt_reg cfg.sweep rd n b hs, ht, Ladder.txs]

theorem attempt_cand (cfg : PreRelease.Cfg) (rd : Ladder.Read) (b : Backend) {c d : Cand} (l : Nat)
    (htx : c.tx = d.tx) (hid : c.id = d.id) : Ladder.attempt cfg rd b c l = Ladder.attempt cfg rd b d l := by
  simp only [Ladder.attempt, Ladder.txs, htx, hid]

/-- The attempt at node `i`'s read for record `c` in one state is the one for a record with the same `key` in the other. -/
theorem attempt_same (cfg : PreRelease.Cfg) (h : Same sa sb Ta Tb i) {c d : Cand} (hcd : key c = key d) (b : Backend)
    (l : Nat) :
    Ladder.attempt cfg (RungRelease.readAt sa Ta i c) b c l = Ladder.attempt cfg (RungRelease.readAt sb Tb i d) b d l := by
  obtain ⟨hid, -, htx, -⟩ := key_iff hcd
  rw [readAt_same h hcd,
    ← attempt_reg cfg (RungRelease.readAt sb Tb i d) (sa.fed.worlds i).node b c l
      (by rw [readAt_reg]; exact h.reg.t.symm) (by rw [readAt_reg]; exact (selected_key h.reg).symm),
    attempt_cand cfg _ b l htx hid]

theorem ob_same (h : Same sa sb Ta Tb i) {c d : Cand} (hcd : key c = key d) :
    (RungRelease.readAt sa Ta i c).ob = (RungRelease.readAt sb Tb i d).ob := by
  rw [readAt_same h hcd]

theorem release_same (lc : Ladder.Cfg) (h : Same sa sb Ta Tb i) {c d : Cand} (hcd : key c = key d) :
    Ladder.release lc (RungRelease.readAt sa Ta i c) c c.track =
      Ladder.release lc (RungRelease.readAt sb Tb i d) d d.track := by
  obtain ⟨-, -, htx, -, htr, -⟩ := key_iff hcd
  simp only [Ladder.release, ob_same h hcd, attempt_same lc.pre h hcd, htx, htr]

theorem baseOk_same (lc : Ladder.Cfg) (h : Same sa sb Ta Tb i) {c d : Cand} (hcd : key c = key d) :
    LadderRelease.baseOk lc sa Ta i c = LadderRelease.baseOk lc sb Tb i d := by
  obtain ⟨-, -, -, -, htr, -⟩ := key_iff hcd
  simp only [LadderRelease.baseOk, ob_same h hcd, attempt_same lc.pre h hcd, htr]

theorem refuses_same (lc : Ladder.Cfg) (h : Same sa sb Ta Tb i) {c d : Cand} (hcd : key c = key d) :
    LadderRelease.refuses lc sa Ta i c = LadderRelease.refuses lc sb Tb i d := by
  obtain ⟨-, -, htx, hab, -⟩ := key_iff hcd
  simp only [LadderRelease.refuses, isEscape_key hcd, authorized_same h, h.obs,
    PreRelease.verdict_congr lc.pre (Sweep.authorizedAt sb Tb i) (sb.obs i) h.reg.t (selected_txs h.reg) htx, hab,
    baseOk_same lc h hcd]

/-- **The fire pass's withheld ids are the same.** -/
theorem withheld_same (lc : Ladder.Cfg) (h : Same sa sb Ta Tb i) :
    LadderRelease.withheldAt lc sa Ta i = LadderRelease.withheldAt lc sb Tb i :=
  filter_map_key (fun _ _ hcd => refuses_same lc h hcd) (fun _ _ hcd => (key_iff hcd).1) h.reg.cands

/-- **The fire pass's starved ids are the same.** -/
theorem starved_same (lc : Ladder.Cfg) (h : Same sa sb Ta Tb i) :
    LadderRelease.starvedAt lc sa Ta i = LadderRelease.starvedAt lc sb Tb i :=
  filter_map_key (fun c d hcd => by
      obtain ⟨-, -, htx, -, htr, hrel⟩ := key_iff hcd
      first | rfl | simp only [htx, htr, hrel])
    (fun _ _ hcd => (key_iff hcd).1) h.reg.cands

/-- **The ladder pass's computed release is the same.** -/
theorem listed_same (lc : Ladder.Cfg) (h : Same sa sb Ta Tb i) :
    RungRelease.listed lc sa Ta i = RungRelease.listed lc sb Tb i :=
  filterMap_key (fun c d hcd => by
      simp only [RungRelease.entry, isEscape_key hcd, release_same lc h hcd, (key_iff hcd).1])
    h.reg.cands

theorem escapeIds_same (h : Same sa sb Ta Tb i) :
    PreRelease.escapeIds (sa.fed.worlds i).node = PreRelease.escapeIds (sb.fed.worlds i).node :=
  filter_map_key (fun _ _ hcd => isEscape_key hcd) (fun _ _ hcd => (key_iff hcd).1) h.reg.cands

theorem viewOk_same (h : Same sa sb Ta Tb i) (env : Env) :
    Settlement.viewOk sa i env = Settlement.viewOk sb i env := by
  simp only [Settlement.viewOk, h.obs]

/-- **The release conjunct at a step of node `i` is the same.** -/
theorem releaseOk_same (lc : Ladder.Cfg) (h : Same sa sb Ta Tb i) (env : Env) (e : Event) :
    LadderRelease.releaseOk lc sa Ta (.fed (.process i env e)) =
      LadderRelease.releaseOk lc sb Tb (.fed (.process i env e)) := by
  cases e with
  | firePass => simp only [LadderRelease.releaseOk, withheld_same lc h, starved_same lc h]
  | ladderPass => simp only [LadderRelease.releaseOk, RungRelease.ladderOk, listed_same lc h, escapeIds_same h]
  | _ => rfl

end congruence

/-! ## The state a rung-release step reads -/

/-- Section 31's labelled ledgered state with what a rung-release step's check reads beyond it: each node's latest
backend observation, and the federation history, newest first, each step as the kernel took it, which the authorized
set reads. -/
structure RFed where
  vf : VFed
  obs : Nat → Option Backend
  hist : Federation.Trace

/-- An instant no step reads: the composed state's truth, which the check does not read (`RungSilence.releaseOk_layer`). -/
def blank : Backend := { tip := ⟨0, 0⟩, sequence := 0, confirmed := [], mempool := [], pending := [] }

/-- The composed sweep state the check reads. -/
def RFed.sw (R : RFed) : Sweep.State := { fed := R.vf.lf.fed, truth := blank, obs := R.obs }

/-- The composed sweep history the check reads: the federation history over one instant. -/
def RFed.T (R : RFed) : Sweep.Trace := Sweep.liftTrace blank R.hist

/-- A start: section 31's start, each node's observation, and no history. -/
def RFed.init (F : LFed) (ob : Nat → Option Backend) : RFed := { vf := VFed.init F, obs := ob, hist := [] }

/-- One labelled step: section 31's receipt step (`ReceiptLifecycle.xvapply`), the acting node's observation consumed
at an assembly as `Sweep.apply` consumes it, and the step entered in the history as the kernel took it. -/
def rapply (keys : List Nat) (g : Guards) (cfg : Config) (r : Rules) (R : RFed) (s : Federation.Step)
    (h : Option Nat) : RFed :=
  { vf := xvapply keys g cfg r R.vf s h,
    obs := match Sweep.assembly (kernelStep g cfg R.vf.lf s) with
      | some (i, _) => fun j => if j = i then none else R.obs j
      | none => R.obs,
    hist := (R.vf.lf.fed, kernelStep g cfg R.vf.lf s) :: R.hist }

/-- A backend reading at node `i`, as `Sweep.apply`'s observe sets it. -/
def robserve (R : RFed) (i : Nat) (b : Backend) : RFed :=
  { R with obs := fun j => if j = i then some b else R.obs j }

/-- One input of the schedule: a labelled step, or a backend reading at a node. Both runs take the same input. -/
inductive RIn
  | step (p : PStep) (h : Option Nat)
  | observe (i : Nat) (b : Backend)
  deriving DecidableEq, Repr

/-! ## What a rung-release step shows -/

/-- The read a rung-release step's observation takes. `computed` is the run's, the check `LadderRelease.releaseOk`
computes. `duressRead` is a deliberately broken twin whose ladder release lists nothing at a node that is armed or
holds a duress Carrier; it is not a historical value and not current behaviour, and exists so that a control fails. -/
inductive RungRead
  | computed | duressRead
  deriving DecidableEq, Repr

/-- What the twin read reads: the arm bit and the Carriers' duress bits, both erased by `Silence.pubNode`. -/
def hiddenAt (n : Node) : Bool := n.armed || n.carriers.any (·.duress)

def currentRungRead : RungRead := .computed

/-- What a rung-release step's check computes at its acting node: at a fire pass, the withheld and starved ids; at a
ladder pass, the computed release and whether the node's Escape-role ids are distinct; and whether the step's own
instant carries the check and reads its chain view off the node's observation, the run's admission conjuncts beyond
`Federation.admits` at a pass (`RungSilence.admits_rung`). -/
inductive RungObs
  | fire (i : Nat) (withheld starved : List Nat) (admitted : Bool)
  | ladder (i : Nat) (release : List (Nat × Track × List Nat)) (distinct admitted : Bool)
  deriving DecidableEq, Repr

def RungObs.admitted : RungObs → Bool
  | .fire _ _ _ a | .ladder _ _ _ a => a

/-- The ladder release under each read. -/
def listedBy : RungRead → Ladder.Cfg → RFed → Nat → List (Nat × Track × List Nat)
  | .computed, lc, R, i => RungRelease.listed lc R.sw R.T i
  | .duressRead, lc, R, i => if hiddenAt (R.vf.lf.fed.worlds i).node then [] else RungRelease.listed lc R.sw R.T i

/-- The ladder pass's check under each read: `RungRelease.ladderOk` with the release `listedBy` gives. -/
def ladderOkBy (rd : RungRead) (lc : Ladder.Cfg) (R : RFed) (i : Nat) (env : Env) : Bool :=
  env.ladder == listedBy rd lc R i &&
    (env.ladder.isEmpty || decide (PreRelease.escapeIds (R.vf.lf.fed.worlds i).node).Nodup)

/-- A rung-release step's observation under a read; none at any other step. -/
def rungObsBy (rd : RungRead) (lc : Ladder.Cfg) (R : RFed) : Federation.Step → Option RungObs
  | .process i env .firePass =>
    some (.fire i (LadderRelease.withheldAt lc R.sw R.T i) (LadderRelease.starvedAt lc R.sw R.T i)
      (LadderRelease.releaseOk lc R.sw R.T (.fed (.process i env .firePass)) && Settlement.viewOk R.sw i env))
  | .process i env .ladderPass =>
    some (.ladder i (listedBy rd lc R i) (decide (PreRelease.escapeIds (R.vf.lf.fed.worlds i).node).Nodup)
      (ladderOkBy rd lc R i env && Settlement.viewOk R.sw i env))
  | _ => none

/-- A rung-release step's observation as it stands. -/
def rungObs (lc : Ladder.Cfg) (R : RFed) (s : Federation.Step) : Option RungObs := rungObsBy .computed lc R s

/-- Under the computed read the ladder pass's admission bit is the run's release conjunct: by definition. -/
theorem ladderOkBy_computed (lc : Ladder.Cfg) (R : RFed) (i : Nat) (env : Env) :
    ladderOkBy .computed lc R i env = LadderRelease.releaseOk lc R.sw R.T (.fed (.process i env .ladderPass)) := rfl

/-- A fire or a ladder pass. -/
def rungStep : Federation.Step → Bool
  | .process _ _ .firePass | .process _ _ .ladderPass => true
  | _ => false

theorem rungObsBy_none {rd : RungRead} {lc : Ladder.Cfg} {R : RFed} {s : Federation.Step} (hs : rungStep s = false) :
    rungObsBy rd lc R s = none := by
  cases s with
  | process i env e => cases e <;> simp_all [rungStep, rungObsBy]
  | _ => rfl

/-- One input's observation: at a step, section 31's and the rung-release check; at a reading, the input itself. -/
inductive RObs
  | step (xv : XVObs) (rung : Option RungObs)
  | observed (i : Nat) (b : Backend)
  deriving DecidableEq, Repr

def robsBy (rd : RungRead) (mk : Marker) (g : Guards) (cfg : Config) (r : Rules) (lc : Ladder.Cfg)
    (peers keys : List Nat) (R : RFed) (s : Federation.Step) (h : Option Nat) : RObs :=
  .step (xvobs mk g cfg r peers keys R.vf s h) (rungObsBy rd lc R s)

/-- The check two walk states read alike at node `i`, from the registry, the observation and the history. -/
theorem same_of (A B : RFed) (i : Nat) (hn : SameReg (A.vf.lf.fed.worlds i).node (B.vf.lf.fed.worlds i).node)
    (ho : A.obs i = B.obs i) (hh : histIds i A.hist = histIds i B.hist) : Same A.sw B.sw A.T B.T i :=
  ⟨hn, ho, by simp only [RFed.T, Sweep.fedTrace_lift, hh]⟩

/-- **A rung-release step's observation reads only what the coupling gives.** At node `i`, two walk states whose
registries the check reads alike (`SameReg`), with one observation and one history part of the authorized set, show
the same rung-release observation, under the computed read; under the twin, also with the same hidden bits. -/
theorem rungObsBy_same (rd : RungRead) (lc : Ladder.Cfg) {A B : RFed} {i : Nat}
    (hn : SameReg (A.vf.lf.fed.worlds i).node (B.vf.lf.fed.worlds i).node) (ho : A.obs i = B.obs i)
    (hh : histIds i A.hist = histIds i B.hist)
    (hhid : rd = .duressRead → hiddenAt (A.vf.lf.fed.worlds i).node = hiddenAt (B.vf.lf.fed.worlds i).node)
    (env : Env) (e : Event) :
    rungObsBy rd lc A (.process i env e) = rungObsBy rd lc B (.process i env e) := by
  have hS := same_of A B i hn ho hh
  have hl : listedBy rd lc A i = listedBy rd lc B i := by
    cases rd with
    | computed => exact listed_same lc hS
    | duressRead => simp only [listedBy, hhid rfl, listed_same lc hS]
  have he : PreRelease.escapeIds (A.vf.lf.fed.worlds i).node = PreRelease.escapeIds (B.vf.lf.fed.worlds i).node :=
    escapeIds_same hS
  cases e with
  | firePass =>
    simp only [rungObsBy, withheld_same lc hS, starved_same lc hS, releaseOk_same lc hS, viewOk_same hS]
  | ladderPass => simp only [rungObsBy, ladderOkBy, hl, he, viewOk_same hS]
  | _ => rfl

/-! ## The walk -/

/-- The schedule's labelled steps, its readings dropped. -/
def steps : List RIn → List LStep
  | [] => []
  | .step p h :: rest => (p, h) :: steps rest
  | .observe _ _ :: rest => steps rest

/-- The walk under a read: a reading is taken in both runs and shown, never ending the walk; a step is
`LifecycleSilence.xvwalk`'s, with its stop word for word. -/
def rwalkBy (rd : RungRead) (mk : Marker) (g : Guards) (cfg : Config) (r : Rules) (lc : Ladder.Cfg)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) : RFed → RFed → List RIn → List (RObs × RObs)
  | _, _, [] => []
  | A, B, .observe i b :: rest =>
    (.observed i b, .observed i b) ::
      rwalkBy rd mk g cfg r lc honest peers keys tbls₀ tbls₁ (robserve A i b) (robserve B i b) rest
  | A, B, .step p h :: rest =>
    if Federation.admits honest A.vf.lf.fed (p.step tbls₀) && inside r A.vf.lf (p.step tbls₀) &&
        inside r B.vf.lf (p.step tbls₁) then
      (robsBy rd mk g cfg r lc peers keys A (p.step tbls₀) h, robsBy rd mk g cfg r lc peers keys B (p.step tbls₁) h) ::
        rwalkBy rd mk g cfg r lc honest peers keys tbls₀ tbls₁ (rapply keys g cfg r A (p.step tbls₀) h)
          (rapply keys g cfg r B (p.step tbls₁) h) rest
    else []

/-- The walk as it stands, over the computed read. -/
def rwalk (mk : Marker) (g : Guards) (cfg : Config) (r : Rules) (lc : Ladder.Cfg) (honest peers keys : List Nat)
    (tbls₀ tbls₁ : Nat → Enrolment) : RFed → RFed → List RIn → List (RObs × RObs) :=
  rwalkBy .computed mk g cfg r lc honest peers keys tbls₀ tbls₁

/-- The state pairs the walk reaches, one after each input it takes. -/
def rreach (g : Guards) (cfg : Config) (r : Rules) (honest keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) :
    RFed → RFed → List RIn → List (RFed × RFed)
  | _, _, [] => []
  | A, B, .observe i b :: rest =>
    (robserve A i b, robserve B i b) :: rreach g cfg r honest keys tbls₀ tbls₁ (robserve A i b) (robserve B i b) rest
  | A, B, .step p h :: rest =>
    if Federation.admits honest A.vf.lf.fed (p.step tbls₀) && inside r A.vf.lf (p.step tbls₀) &&
        inside r B.vf.lf (p.step tbls₁) then
      (rapply keys g cfg r A (p.step tbls₀) h, rapply keys g cfg r B (p.step tbls₁) h) ::
        rreach g cfg r honest keys tbls₀ tbls₁ (rapply keys g cfg r A (p.step tbls₀) h)
          (rapply keys g cfg r B (p.step tbls₁) h) rest
    else []

/-! ## The coupling -/

/-- Section 31's coupling (`VariantSilence.VCoupled`), the same observation, and the same history part of the
authorized set, at every honest node. -/
structure RCoupled (r : Rules) (honest : List Nat) (A B : RFed) : Prop where
  vf : VCoupled r honest A.vf B.vf
  obs : ∀ i ∈ honest, A.obs i = B.obs i
  hist : ∀ i ∈ honest, histIds i A.hist = histIds i B.hist

theorem rcoupled_refl (r : Rules) (honest : List Nat) (A : RFed) : RCoupled r honest A A :=
  ⟨VariantSilence.vcoupled_refl r honest A.vf, fun _ _ => rfl, fun _ _ => rfl⟩

theorem robserve_coupled {r : Rules} {honest : List Nat} {A B : RFed} (hc : RCoupled r honest A B) (i : Nat)
    (b : Backend) : RCoupled r honest (robserve A i b) (robserve B i b) := by
  refine ⟨hc.vf, fun j hj => ?_, hc.hist⟩
  simp only [robserve]
  split
  · rfl
  · exact hc.obs j hj

theorem histIds_cons (j : Nat) (f : Federation.Fed) (s : Federation.Step) (t : Federation.Trace) :
    histIds j ((f, s) :: t) =
      (if (Federation.actor s).map (·.1) = some j then nodeIds (f.worlds j).node else []) ++ histIds j t := by
  unfold histIds nodeIds
  cases ha : Federation.actor s with
  | none => simp [Federation.project, ha]
  | some x =>
    obtain ⟨k, env, e⟩ := x
    by_cases hk : k = j
    · subst hk
      simp only [Federation.project, ha, if_true, Option.map_some]
      exact authorized_cons _ _
    · simp [Federation.project, ha, hk]

theorem actor_kernelStep (g : Guards) (cfg : Config) (F : LFed) (s : Federation.Step) :
    (Federation.actor (kernelStep g cfg F s)).map (·.1) = (Federation.actor s).map (·.1) := by
  cases s <;> rfl

theorem actor_pstep (p : PStep) (tbls₀ tbls₁ : Nat → Enrolment) :
    (Federation.actor (p.step tbls₀)).map (·.1) = (Federation.actor (p.step tbls₁)).map (·.1) := by
  cases p <;> rfl

theorem assembly_kernelStep (g : Guards) (cfg : Config) (F : LFed) (s : Federation.Step) :
    Sweep.assembly (kernelStep g cfg F s) = Sweep.assembly s := by
  cases s with
  | process i env e =>
    cases e with
    | accept cid d E sp es =>
      simp only [kernelStep, kernelEvent]
      split <;> rfl
    | _ => rfl
  | _ => rfl

theorem assembly_pstep (p : PStep) (tbls₀ tbls₁ : Nat → Enrolment) :
    Sweep.assembly (p.step tbls₀) = Sweep.assembly (p.step tbls₁) := by
  cases p with
  | input i env x => cases x <;> rfl
  | net s => rfl

/-- The observations after a step, from equal ones before it: the consumption reads only the step. -/
theorem obs_step {keys : List Nat} {g : Guards} {cfg : Config} {r : Rules} {A B : RFed} {sA sB : Federation.Step}
    {h : Option Nat} (ha : Sweep.assembly sA = Sweep.assembly sB) {j : Nat} (ho : A.obs j = B.obs j) :
    (rapply keys g cfg r A sA h).obs j = (rapply keys g cfg r B sB h).obs j := by
  simp only [rapply, assembly_kernelStep, ha]
  cases Sweep.assembly sB with
  | none => exact ho
  | some p =>
    simp only
    split
    · rfl
    · exact ho

/-- **A rung-release step's observation, in both runs.** At every step of the schedule admitted in the first run, two
coupled states show the same rung-release observation, under the computed read: the withheld and starved ids, the
computed release, the distinctness of the Escape-role ids and the admission conjuncts are derived. -/
@[req "DUR-1"]
theorem rungObs_pub (lc : Ladder.Cfg) {r : Rules} {honest : List Nat} {A B : RFed} (hc : RCoupled r honest A B)
    (p : PStep) (tbls₀ tbls₁ : Nat → Enrolment) (ha : Federation.admits honest A.vf.lf.fed (p.step tbls₀) = true) :
    rungObs lc A (p.step tbls₀) = rungObs lc B (p.step tbls₁) := by
  have pass : ∀ i env e, i ∈ honest → rungObs lc A (.process i env e) = rungObs lc B (.process i env e) :=
    fun i env e hi => rungObsBy_same .computed lc (sameReg_pub (VariantSilence.node_pub hc.vf.fed hi))
      (hc.obs i hi) (hc.hist i hi) (fun h => nomatch h) env e
  cases p with
  | input i env x =>
    cases x with
    | pinless e => exact pass i env e (actor_honest ha rfl)
    | _ => rfl
  | net s =>
    cases s with
    | process i env e => exact pass i env e (actor_honest ha rfl)
    | _ => rfl

/-- **One labelled step, in both runs.** From two coupled states, each carrying the invariant, a step admitted in the
first run with its acting node inside its horizon in both leaves two coupled states, keeps the invariant, and is
observed alike: section 31's observation and the rung-release check. -/
@[req "DUR-1"]
theorem rpstep_pub {mk : Marker} (hg : mk = .committed) {g : Guards} {cfg : Config} (lc : Ladder.Cfg) {r : Rules}
    (ht : r.traversal = .always) (hd : r.dynamics = .dynamic) (hr : r.registration = .preserve)
    (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet) {honest peers keys : List Nat} {A B : RFed}
    (hc : RCoupled r honest A B) (hia : FInv r honest A.vf.lf) (hib : FInv r honest B.vf.lf) (p : PStep)
    (h : Option Nat) (tbls₀ tbls₁ : Nat → Enrolment)
    (ha : Federation.admits honest A.vf.lf.fed (p.step tbls₀) = true)
    (hpa : inside r A.vf.lf (p.step tbls₀) = true) (hpb : inside r B.vf.lf (p.step tbls₁) = true) :
    RCoupled r honest (rapply keys g cfg r A (p.step tbls₀) h) (rapply keys g cfg r B (p.step tbls₁) h) ∧
    FInv r honest (rapply keys g cfg r A (p.step tbls₀) h).vf.lf ∧
    FInv r honest (rapply keys g cfg r B (p.step tbls₁) h).vf.lf ∧
    robsBy .computed mk g cfg r lc peers keys A (p.step tbls₀) h =
      robsBy .computed mk g cfg r lc peers keys B (p.step tbls₁) h := by
  obtain ⟨h1, h2, h3, h4⟩ := LifecycleSilence.xvpstep_pub (peers := peers) (keys := keys) hg ht hd hr hcl hdr hc.vf
    hia hib p h tbls₀ tbls₁ ha hpa hpb
  refine ⟨⟨h1, fun j hj => obs_step (assembly_pstep p tbls₀ tbls₁) (hc.obs j hj), fun j hj => ?_⟩, h2, h3, ?_⟩
  · simp only [rapply, histIds_cons, actor_kernelStep, actor_pstep p tbls₀ tbls₁, hc.hist j hj]
    split
    · rw [nodeIds_same (sameReg_pub (VariantSilence.node_pub hc.vf.fed hj)).cands]
    · rfl
  · simp only [robsBy, h4]
    exact congrArg (RObs.step _) (rungObs_pub lc hc p tbls₀ tbls₁ ha)

/-! ## The relation -/

/-- **SILENCE over the receipt and rung-release steps, under one fixed exogenous schedule.** `DUR-1`: "Every observable
a node emits MUST be identical between a normal-PIN and a duress-PIN request".

One schedule of labelled steps and backend readings, two enrolment families, two coupled walk states: the two runs emit
equal `RungSilence.RObs` at every step of `RungSilence.rwalk`, whose stop is `LifecycleSilence.xvwalk`'s: section 31's
observation, and at a fire or ladder pass the check the run's admission computes there. The premises are section
31's, with the coupling widened by the observations and the history part of the authorized set; nothing is assumed of
the check, the release or the states after any step. -/
@[req "DUR-1"]
theorem rfed_silence {mk : Marker} (hg : mk = .committed) {g : Guards} {cfg : Config} (lc : Ladder.Cfg) {r : Rules}
    (ht : r.traversal = .always) (hd : r.dynamics = .dynamic) (hr : r.registration = .preserve)
    (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet) (honest peers keys : List Nat)
    (tbls₀ tbls₁ : Nat → Enrolment) :
    ∀ (sched : List RIn) (A B : RFed), RCoupled r honest A B → FInv r honest A.vf.lf → FInv r honest B.vf.lf →
      ∀ y ∈ rwalk mk g cfg r lc honest peers keys tbls₀ tbls₁ A B sched, y.1 = y.2 := by
  intro sched
  induction sched with
  | nil => intro A B _ _ _ y hy; cases hy
  | cons x rest ih =>
    intro A B hc hia hib y hy
    cases x with
    | observe i b =>
      simp only [rwalk, rwalkBy] at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · rfl
      · exact ih _ _ (robserve_coupled hc i b) hia hib y hy
    | step p h =>
      simp only [rwalk, rwalkBy] at hy
      split at hy
      · rename_i hguard
        simp only [Bool.and_eq_true] at hguard
        obtain ⟨⟨ha, hpa⟩, hpb⟩ := hguard
        obtain ⟨hc', hia', hib', hobs⟩ :=
          rpstep_pub (peers := peers) (keys := keys) hg lc ht hd hr hcl hdr hc hia hib p h tbls₀ tbls₁ ha hpa hpb
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hobs
        · exact ih _ _ hc' hia' hib' y hy
      · cases hy

/-- **The coupling at every reached pair**, by induction over the reachable coupled states: section 31's coupling with
its records and Held projection, the observations and the history part of the authorized set, each pair's from the pair
before it. -/
@[req "DUR-28"]
theorem rfed_coupled (g : Guards) (cfg : Config) (lc : Ladder.Cfg) {r : Rules} (ht : r.traversal = .always)
    (hd : r.dynamics = .dynamic) (hr : r.registration = .preserve) (hcl : r.closeTime = .ratchet)
    (hdr : r.driverTime = .ratchet) (honest keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) :
    ∀ (sched : List RIn) (A B : RFed), RCoupled r honest A B → FInv r honest A.vf.lf → FInv r honest B.vf.lf →
      ∀ y ∈ rreach g cfg r honest keys tbls₀ tbls₁ A B sched,
        RCoupled r honest y.1 y.2 ∧ ∀ i ∈ honest, VariantSilence.vheld y.1.vf i = VariantSilence.vheld y.2.vf i := by
  intro sched
  induction sched with
  | nil => intro A B _ _ _ y hy; cases hy
  | cons x rest ih =>
    intro A B hc hia hib y hy
    cases x with
    | observe i b =>
      simp only [rreach] at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨robserve_coupled hc i b, fun j hj => VariantSilence.vheld_pub hc.vf hj⟩
      · exact ih _ _ (robserve_coupled hc i b) hia hib y hy
    | step p h =>
      simp only [rreach] at hy
      split at hy
      · rename_i hguard
        simp only [Bool.and_eq_true] at hguard
        obtain ⟨⟨ha, hpa⟩, hpb⟩ := hguard
        obtain ⟨hc', hia', hib', -⟩ := rpstep_pub (mk := .committed) (peers := []) (keys := keys) rfl lc ht hd hr
          hcl hdr hc hia hib p h tbls₀ tbls₁ ha hpa hpb
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨hc', fun j hj => VariantSilence.vheld_pub hc'.vf hj⟩
        · exact ih _ _ hc' hia' hib' y hy
      · cases hy

/-! ## The initial boundary -/

/-- Two walk states equal but for each node's `unarmedT`, with one observation map and one history part of the
authorized set at every node. -/
def RUEq (A A' : RFed) : Prop := VUEq A.vf A'.vf ∧ A.obs = A'.obs ∧ ∀ i, histIds i A.hist = histIds i A'.hist

theorem rapply_u {keys : List Nat} {g : Guards} {cfg : Config} {r : Rules} {A A' : RFed} (h : RUEq A A')
    (s : Federation.Step) (lab : Option Nat) : RUEq (rapply keys g cfg r A s lab) (rapply keys g cfg r A' s lab) := by
  obtain ⟨hv, ho, hh⟩ := h
  refine ⟨LifecycleSilence.xvapply_u hv s lab, ?_, fun j => ?_⟩
  · funext j
    exact obs_step rfl (congrFun ho j)
  · simp only [rapply, histIds_cons, actor_kernelStep, hh j]
    split
    · rw [nodeIds_same (na := (A.vf.lf.fed.worlds j).node) (nb := (A'.vf.lf.fed.worlds j).node)
        (by rw [VariantSilence.cands_u hv.1 j])]
    · rfl

theorem robserve_u {A A' : RFed} (h : RUEq A A') (i : Nat) (b : Backend) : RUEq (robserve A i b) (robserve A' i b) :=
  ⟨h.1, by simp only [robserve, h.2.1], h.2.2⟩

theorem robsBy_u (rd : RungRead) {mk : Marker} {g : Guards} {cfg : Config} {r : Rules} {lc : Ladder.Cfg}
    {peers keys : List Nat} {A A' : RFed} (h : RUEq A A') (s : Federation.Step) (lab : Option Nat) :
    robsBy rd mk g cfg r lc peers keys A s lab = robsBy rd mk g cfg r lc peers keys A' s lab := by
  have hx := LifecycleSilence.xvobs_u (mk := mk) (g := g) (cfg := cfg) (r := r) (peers := peers) (keys := keys) h.1
    s lab
  have hr : rungObsBy rd lc A s = rungObsBy rd lc A' s := by
    cases s with
    | process i env e =>
      obtain ⟨u, hu⟩ := VariantSilence.node_u h.1.1 i
      have hn : SameReg (A.vf.lf.fed.worlds i).node (A'.vf.lf.fed.worlds i).node := by
        rw [hu]; exact sameReg_u u
      exact rungObsBy_same rd lc hn (congrFun h.2.1 i) (h.2.2 i) (fun _ => by simp only [hu, hiddenAt]) env e
    | _ => rfl
  simp only [robsBy, hx, hr]

theorem rwalkBy_u (rd : RungRead) (mk : Marker) (g : Guards) (cfg : Config) (r : Rules) (lc : Ladder.Cfg)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) :
    ∀ (sched : List RIn) (A B A' B' : RFed), RUEq A A' → RUEq B B' →
      rwalkBy rd mk g cfg r lc honest peers keys tbls₀ tbls₁ A B sched =
        rwalkBy rd mk g cfg r lc honest peers keys tbls₀ tbls₁ A' B' sched := by
  intro sched
  induction sched with
  | nil => intros; rfl
  | cons x rest ih =>
    intro A B A' B' ha hb
    cases x with
    | observe i b =>
      simp only [rwalkBy, ih _ _ _ _ (robserve_u ha i b) (robserve_u hb i b)]
    | step p h =>
      obtain ⟨_, adA, inA, _⟩ := lapply_u (mk := mk) (g := g) (cfg := cfg) (r := r) (honest := honest)
        (peers := peers) ha.1.1 (p.step tbls₀)
      obtain ⟨_, _, inB, _⟩ := lapply_u (mk := mk) (g := g) (cfg := cfg) (r := r) (honest := honest)
        (peers := peers) hb.1.1 (p.step tbls₁)
      simp only [rwalkBy, adA, inA, inB, robsBy_u rd (mk := mk) (g := g) (cfg := cfg) (lc := lc) (peers := peers) ha,
        robsBy_u rd (mk := mk) (g := g) (cfg := cfg) (lc := lc) (peers := peers) hb,
        ih _ _ _ _ (rapply_u (g := g) (cfg := cfg) ha _ _) (rapply_u (g := g) (cfg := cfg) hb _ _)]

/-- The walk's start over `F` with every node's `T` as its `unarmedT`. -/
def initU (F : LFed) (ob : Nat → Option Backend) : RFed := { vf := VariantSilence.initU F, obs := ob, hist := [] }

theorem initU_u (F : LFed) (ob : Nat → Option Backend) : RUEq (RFed.init F ob) (initU F ob) :=
  ⟨VariantSilence.initU_u F, rfl, fun _ => rfl⟩

/-- **`rfed_silence` from every initial state the federation admits with its sweep flags clear**, nothing sent, nothing
kept, no history, and any backend readings at the start, the same in both runs. -/
@[req "DUR-1"]
theorem rfed_silence_fresh {mk : Marker} (hg : mk = .committed) {g : Guards} {cfg : Config} (lc : Ladder.Cfg)
    {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic) (hr : r.registration = .preserve)
    (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet) (honest peers keys : List Nat)
    (tbls₀ tbls₁ : Nat → Enrolment) (F : LFed) (hf : Federation.Fresh honest F.fed)
    (hs : ∀ i ∈ honest, (F.fed.worlds i).node.sweepActive = false) (ob : Nat → Option Backend) :
    ∀ (sched : List RIn),
      ∀ y ∈ rwalk mk g cfg r lc honest peers keys tbls₀ tbls₁ (RFed.init F ob) (RFed.init F ob) sched, y.1 = y.2 := by
  intro sched y hy
  rw [rwalk, rwalkBy_u .computed mk g cfg r lc honest peers keys tbls₀ tbls₁ sched _ _ _ _ (initU_u F ob)
    (initU_u F ob)] at hy
  have hinv := VariantSilence.initU_inv (r := r) F hf hs
  exact rfed_silence hg lc ht hd hr hcl hdr honest peers keys tbls₀ tbls₁ sched _ _ (rcoupled_refl r honest _) hinv
    hinv y hy

/-! ## An adaptive observer -/

/-- An observer of this walk: its next input is a function of its own run's `RObs` history alone. -/
structure RObserver where
  next : List RObs → Option RIn

/-- The walk against an observer: each run's observer reads its own run's history. -/
def rawalk (mk : Marker) (g : Guards) (cfg : Config) (r : Rules) (lc : Ladder.Cfg) (honest peers keys : List Nat)
    (tbls₀ tbls₁ : Nat → Enrolment) (σ : RObserver) :
    Nat → RFed → RFed → List RObs → List RObs → List (RObs × RObs)
  | 0, _, _, _, _ => []
  | n + 1, A, B, hA, hB =>
    match σ.next hA, σ.next hB with
    | some (.observe i b), some (.observe i' b') =>
      (.observed i b, .observed i' b') ::
        rawalk mk g cfg r lc honest peers keys tbls₀ tbls₁ σ n (robserve A i b) (robserve B i' b')
          (hA ++ [.observed i b]) (hB ++ [.observed i' b'])
    | some (.step p h), some (.step q h') =>
      if Federation.admits honest A.vf.lf.fed (p.step tbls₀) && inside r A.vf.lf (p.step tbls₀) &&
          inside r B.vf.lf (q.step tbls₁) then
        (robsBy .computed mk g cfg r lc peers keys A (p.step tbls₀) h,
            robsBy .computed mk g cfg r lc peers keys B (q.step tbls₁) h') ::
          rawalk mk g cfg r lc honest peers keys tbls₀ tbls₁ σ n (rapply keys g cfg r A (p.step tbls₀) h)
            (rapply keys g cfg r B (q.step tbls₁) h')
            (hA ++ [robsBy .computed mk g cfg r lc peers keys A (p.step tbls₀) h])
            (hB ++ [robsBy .computed mk g cfg r lc peers keys B (q.step tbls₁) h'])
      else []
    | _, _ => []

/-- The schedule an observer selects in one run, at most `n` inputs. -/
def rplay (mk : Marker) (g : Guards) (cfg : Config) (r : Rules) (lc : Ladder.Cfg) (peers keys : List Nat)
    (tbls : Nat → Enrolment) (σ : RObserver) : Nat → RFed → List RObs → List RIn
  | 0, _, _ => []
  | n + 1, F, h =>
    match σ.next h with
    | none => []
    | some (.observe i b) => .observe i b :: rplay mk g cfg r lc peers keys tbls σ n (robserve F i b)
        (h ++ [.observed i b])
    | some (.step p l) => .step p l :: rplay mk g cfg r lc peers keys tbls σ n (rapply keys g cfg r F (p.step tbls) l)
        (h ++ [robsBy .computed mk g cfg r lc peers keys F (p.step tbls) l])

/-- **Equal histories, the same input**, as `FedSilence.awalk_walk` states it. No rule premise is taken. -/
theorem rawalk_rwalk (mk : Marker) (g : Guards) (cfg : Config) (r : Rules) (lc : Ladder.Cfg)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) (σ : RObserver) :
    ∀ (n : Nat) (A B : RFed) (h : List RObs),
      (∀ y ∈ rwalk mk g cfg r lc honest peers keys tbls₀ tbls₁ A B (rplay mk g cfg r lc peers keys tbls₀ σ n A h),
        y.1 = y.2) →
      rawalk mk g cfg r lc honest peers keys tbls₀ tbls₁ σ n A B h h =
        rwalk mk g cfg r lc honest peers keys tbls₀ tbls₁ A B (rplay mk g cfg r lc peers keys tbls₀ σ n A h) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro A B h heq
    cases hσ : σ.next h with
    | none => simp only [rawalk, rplay, hσ, rwalk, rwalkBy]
    | some x =>
      cases x with
      | observe i b =>
        simp only [rplay, hσ, rwalk, rwalkBy, List.mem_cons, forall_eq_or_imp] at heq ⊢
        simp only [rawalk, hσ]
        rw [ih _ _ _ heq.2]
        rfl
      | step p l =>
        simp only [rplay, hσ] at heq ⊢
        simp only [rawalk, hσ]
        simp only [rwalk, rwalkBy] at heq ⊢
        split
        · rename_i hguard
          simp only [hguard, if_true, List.mem_cons, forall_eq_or_imp] at heq
          obtain ⟨hhead, htail⟩ := heq
          rw [← hhead, ih _ _ _ htail]
          rfl
        · rfl

/-- **SILENCE over the receipt and rung-release steps against an adaptive observer**, as
`FedSilence.fed_silence_adaptive` states it: the observer reads its own run's `RObs` history and nothing else. -/
@[req "DUR-1"]
theorem rfed_silence_adaptive {mk : Marker} (hg : mk = .committed) {g : Guards} {cfg : Config} (lc : Ladder.Cfg)
    {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic) (hr : r.registration = .preserve)
    (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet) (honest peers keys : List Nat)
    (tbls₀ tbls₁ : Nat → Enrolment) (σ : RObserver) :
    ∀ (n : Nat) (A B : RFed) (h : List RObs), RCoupled r honest A B → FInv r honest A.vf.lf → FInv r honest B.vf.lf →
      rawalk mk g cfg r lc honest peers keys tbls₀ tbls₁ σ n A B h h =
          rwalk mk g cfg r lc honest peers keys tbls₀ tbls₁ A B (rplay mk g cfg r lc peers keys tbls₀ σ n A h) ∧
        ∀ y ∈ rawalk mk g cfg r lc honest peers keys tbls₀ tbls₁ σ n A B h h, y.1 = y.2 := by
  intro n A B h hc hia hib
  have hw := rfed_silence (g := g) (cfg := cfg) hg lc ht hd hr hcl hdr honest peers keys tbls₀ tbls₁
    (rplay mk g cfg r lc peers keys tbls₀ σ n A h) A B hc hia hib
  have he := rawalk_rwalk mk g cfg r lc honest peers keys tbls₀ tbls₁ σ n A B h hw
  exact ⟨he, he ▸ hw⟩

/-- **`rfed_silence_adaptive` from every initial state the federation admits with its sweep flags clear**, with an
observer that has seen nothing, nothing sent, nothing kept, no history, and any backend readings at the start, the same
in both runs. -/
@[req "DUR-1"]
theorem rfed_silence_adaptive_fresh {mk : Marker} (hg : mk = .committed) {g : Guards} {cfg : Config}
    (lc : Ladder.Cfg) {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic)
    (hr : r.registration = .preserve) (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) (F : LFed) (hf : Federation.Fresh honest F.fed)
    (hs : ∀ i ∈ honest, (F.fed.worlds i).node.sweepActive = false) (ob : Nat → Option Backend) (σ : RObserver) :
    ∀ n : Nat,
      rawalk mk g cfg r lc honest peers keys tbls₀ tbls₁ σ n (RFed.init F ob) (RFed.init F ob) [] [] =
          rwalk mk g cfg r lc honest peers keys tbls₀ tbls₁ (RFed.init F ob) (RFed.init F ob)
            (rplay mk g cfg r lc peers keys tbls₀ σ n (RFed.init F ob) []) ∧
        ∀ y ∈ rawalk mk g cfg r lc honest peers keys tbls₀ tbls₁ σ n (RFed.init F ob) (RFed.init F ob) [] [],
          y.1 = y.2 := by
  intro n
  have hw := rfed_silence_fresh (g := g) (cfg := cfg) hg lc ht hd hr hcl hdr honest peers keys tbls₀ tbls₁ F hf hs ob
    (rplay mk g cfg r lc peers keys tbls₀ σ n (RFed.init F ob) [])
  have he := rawalk_rwalk mk g cfg r lc honest peers keys tbls₀ tbls₁ σ n (RFed.init F ob) (RFed.init F ob) [] hw
  exact ⟨he, he ▸ hw⟩

/-! ## The earlier domain -/

/-- Section 31's observations in a walk: each step's `XVObs`, the readings dropped. -/
def xvPart : List (RObs × RObs) → List (XVObs × XVObs)
  | [] => []
  | (.step x _, .step x' _) :: rest => (x, x') :: xvPart rest
  | _ :: rest => xvPart rest

/-- **Section 31's walk is this walk's receipt part, on every schedule**: with the readings dropped from the schedule
and from the walk, the same stop and the same `LifecycleSilence.XVObs` at every step. No rule premise is taken. -/
@[req "DUR-1"]
theorem rwalk_xvwalk (rd : RungRead) (mk : Marker) (g : Guards) (cfg : Config) (r : Rules) (lc : Ladder.Cfg)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) :
    ∀ (sched : List RIn) (A B : RFed),
      xvPart (rwalkBy rd mk g cfg r lc honest peers keys tbls₀ tbls₁ A B sched) =
        xvwalk mk g cfg r honest peers keys tbls₀ tbls₁ A.vf B.vf (steps sched) := by
  intro sched
  induction sched with
  | nil => intros; rfl
  | cons x rest ih =>
    intro A B
    cases x with
    | observe i b => simp only [rwalkBy, xvPart, steps]; exact ih _ _
    | step p h =>
      simp only [rwalkBy, steps, xvwalk]
      split
      · simp only [xvPart, robsBy]
        rw [ih]
        rfl
      · rfl

/-- **With no reading and no rung-release step, this walk is section 31's walk**, with no rung observation. No rule
premise is taken. -/
theorem rwalk_norung (rd : RungRead) (mk : Marker) (g : Guards) (cfg : Config) (r : Rules) (lc : Ladder.Cfg)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) :
    ∀ (sched : List LStep) (A B : RFed),
      (∀ ph ∈ sched, rungStep (ph.1.step tbls₀) = false ∧ rungStep (ph.1.step tbls₁) = false) →
      rwalkBy rd mk g cfg r lc honest peers keys tbls₀ tbls₁ A B (sched.map fun ph => .step ph.1 ph.2) =
        (xvwalk mk g cfg r honest peers keys tbls₀ tbls₁ A.vf B.vf sched).map
          fun y => (.step y.1 none, .step y.2 none) := by
  intro sched
  induction sched with
  | nil => intros; rfl
  | cons ph rest ih =>
    obtain ⟨p, h⟩ := ph
    intro A B hn
    simp only [List.mem_cons, forall_eq_or_imp] at hn
    simp only [List.map_cons, rwalkBy, xvwalk]
    split
    · simp only [List.map_cons, robsBy, rungObsBy_none hn.1.1, rungObsBy_none hn.1.2, ih _ _ hn.2]
      rfl
    · rfl

/-! ## The run -/

/-- A state of section 30's layer, with its history, as a walk state. -/
def ofLayer (g : Guards) (lcfg : Config) (st : ReceiptLifecycle.State) (T : ReceiptLifecycle.Trace) : RFed :=
  { vf := st.vf, obs := st.ls.cs.sw.obs, hist := Sweep.fedTrace (ClassAssembly.sweepT (ReceiptLifecycle.cls g lcfg T)) }

/-- **The walk's step is the layer's.** From a layer state with its history, the walk's step on a federation step is
the layer's step on it (`ReceiptLifecycle.apply`), with the history extended. -/
theorem rapply_layer (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (st : ReceiptLifecycle.State)
    (T : ReceiptLifecycle.Trace) (s : Federation.Step) (h : Option Nat) :
    rapply keys g lcfg r (ofLayer g lcfg st T) s h =
      ofLayer g lcfg (ReceiptLifecycle.apply keys g lcfg r st (.base (.fed s)) h) ((st, .base (.fed s), h) :: T) := rfl

/-- **The walk's reading is the layer's observe step.** -/
theorem robserve_layer (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (st : ReceiptLifecycle.State)
    (T : ReceiptLifecycle.Trace) (i : Nat) (b : Backend) (h : Option Nat) :
    robserve (ofLayer g lcfg st T) i b =
      ofLayer g lcfg (ReceiptLifecycle.apply keys g lcfg r st (.base (.observe i b)) h)
        ((st, .base (.observe i b), h) :: T) := rfl

/-- **The check the walk reads is the layer's.** At a layer state with its history, the release conjunct read at the
walk state is the one the layer's admission reads (`ReceiptLifecycle.admits`, through `LadderRelease.admits`): it reads
neither the backend's truth nor its past instants, and the history only through its federation steps. -/
theorem releaseOk_layer (lc : Ladder.Cfg) (g : Guards) (lcfg : Config) (st : ReceiptLifecycle.State)
    (T : ReceiptLifecycle.Trace) (s : Sweep.Step) :
    LadderRelease.releaseOk lc (ofLayer g lcfg st T).sw (ofLayer g lcfg st T).T s =
      LadderRelease.releaseOk lc st.ls.cs.sw (ClassAssembly.sweepT (ReceiptLifecycle.cls g lcfg T)) s := by
  cases s with
  | fed s =>
    cases s with
    | process i env e =>
      have hn : SameReg ((ofLayer g lcfg st T).sw.fed.worlds i).node (st.ls.cs.sw.fed.worlds i).node := ⟨rfl, rfl, rfl⟩
      exact releaseOk_same lc ⟨hn, rfl, by simp only [ofLayer, RFed.T, Sweep.fedTrace_lift]⟩ env e
    | _ => rfl
  | _ => rfl

/-- **At a rung-release step the layer's admission is `Federation.admits` with the bit the observation shows.** At a
fire or ladder pass the assembly guard, the class guard and the kernel-send guard pass, and the release conjunct and
the chain-view read are the observation's (`RungObs.admitted`). -/
theorem admits_rung (cfg : RungAssembly.Cfg) (g : Guards) (lcfg : Config) (r : Rules) (honest : List Nat)
    (st : ReceiptLifecycle.State) (T : ReceiptLifecycle.Trace) (s : Federation.Step) (hs : rungStep s = true) :
    ReceiptLifecycle.admits cfg g lcfg r honest st T (.base (.fed s)) =
      (Federation.admits honest st.ls.cs.sw.fed s &&
        ((rungObs cfg.lc (ofLayer g lcfg st T) s).map RungObs.admitted).getD false) := by
  cases s with
  | process i env e =>
    have hrel := releaseOk_layer cfg.lc g lcfg st T (.fed (.process i env e))
    cases e <;> simp only [rungStep, Bool.false_eq_true] at hs
    · simp only [ReceiptLifecycle.admits, ReceiptLifecycle.mapStep, kernelStep, kernelEvent, LadderRelease.admits,
        Sweep.admits, Sweep.assemblyOk, ReceiptLifecycle.guard, Settlement.readOk, Federation.actor,
        Lifecycle.kernelSendOk, rungObs, rungObsBy, Option.map_some, Option.getD_some, RungObs.admitted, hrel,
        Bool.and_true]
      rw [Bool.and_assoc]
      rfl
    · simp only [ReceiptLifecycle.admits, ReceiptLifecycle.mapStep, kernelStep, kernelEvent, LadderRelease.admits,
        Sweep.admits, Sweep.assemblyOk, ReceiptLifecycle.guard, Settlement.readOk, Federation.actor,
        Lifecycle.kernelSendOk, rungObs, rungObsBy, Option.map_some, Option.getD_some, RungObs.admitted,
        ladderOkBy_computed, hrel, Bool.and_true]
      rw [Bool.and_assoc]
      rfl
  | _ => simp [rungStep] at hs

end BtcPolicy.RungSilence
