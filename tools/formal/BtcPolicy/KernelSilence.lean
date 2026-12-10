import BtcPolicy.RungSilence
/-! SILENCE over the kernel's package step and the kernel's send on the lifecycle layer with the expiry-aware receipt
(`DUR-1`, `SPN-39`, `DUR-29`, `DUR-31`), beside section 37's rung-release walk. A layer beside the existing definitions:
no definition or theorem statement changes, and no kernel event is added.

**The steps.** On `ReceiptLifecycle.Execution` a federation step is admitted by `ReceiptLifecycle.admits`. At two step
constructors it reads more than `Federation.admits`: the kernel's package step
(`.process i env (.packageAccepted cid)`), whose admission reads `Sweep.assemblyOk` (`Sweep.check` on each Escape-role
resident under the id, over the legacy possession `Federation.held`) and the layer's guard `ReceiptLifecycle.guard`
(`ReceiptLifecycle.candOk` on each resident under the id: the finalization of rung 0 with rung 0's
`Assembly.rungCheck` for an Escape-role resident, `Assembly.checkAt` for every other one, both over the layer's
possession), with the chain-view read `Settlement.readOk`; and the kernel's send (`.process i env (.send cid)`), whose
admission reads `Lifecycle.kernelSendOk` and the chain-view read, and which adds the submission entry
`Lifecycle.sentAt`. Section 37's walk takes both steps, with `Federation.admits` and the horizon only.

**The observer.** `KernelSilence.KO`: section 37's `RungSilence.RObs` unchanged, and at a package step or a send the
kernel part (`KernelSilence.KObs`): at a package step, for each resident under the id its role, its
`ReceiptLifecycle.candOk` decision and, for an Escape-role resident, its `Sweep.check` decision, and the admission
conjuncts beyond `Federation.admits`; at a send, those conjuncts and the submission entry the admitted send makes, none
where they refuse it. The conjuncts are read on the offered step, before any filtering by admission: the walk's stop is section 37's, so a step the layer refuses is still
compared.

**What is derived.** From two coupled walk states (`KernelSilence.KCoupled`: section 37's coupling, the history part of
the registered claw-backs `Assembly.clawTxsAt` reads, and the records the legacy possession keeps, at every honest node),
the proofs derive the authorized set, the registered claw-backs, both possessions, the read `RungRelease.readAt`, each
resident's decisions, the admission conjuncts and the submission entry (`KernelSilence.kobs_pub`), and the coupling
after the step (`KernelSilence.kpstep_pub`). No equality of executions, Held sets, authorization sets or decisions is
assumed. The send's first resident and its transaction are read through the projection `Silence.pubNode` keeps, and its
broadcast is the kernel's effect, which `FedSilence.advance_pub` derives inside the horizon.

**Results.** `KernelSilence.kfed_silence` and its siblings `kfed_silence_fresh`, `kfed_silence_adaptive` and
`kfed_silence_adaptive_fresh`, and `KernelSilence.kfed_coupled`. The walk's stop is section 37's word for word, its
`RObs` part is section 37's walk on every schedule (`KernelSilence.kwalk_rwalk`), and with no package step and no send
it is that walk with no kernel part (`KernelSilence.kwalk_nokernel`). At a layer state with its history the observed
conjuncts are the layer's (`KernelSilence.admits_kernel`) and the observed decisions are the layer's
(`KernelSilence.checks_layer`); every state pair the walk reaches is the families' runs of a prefix of the schedule
(`KernelSilence.rreach_runIn`), which from a layer state is the layer's run of it (`KernelSilence.runIn_layer`), and from
an execution, with the configuration's keys and the schedule legal there, an execution's (`KernelSilence.runIn_execution`).
The walk does not stop at a step the layer refuses: past one, its states are those of a run that took the step. At a
send the conjuncts refuse, no submission entry is shown.

**Outside.** The rung assembly and the rung send, permits, `used` and `assembled`; the chain-move and chain-observation
steps; serialized bytes and timing (`F22`). -/

namespace BtcPolicy.KernelSilence

open BtcPolicy.Clocks BtcPolicy.Kernel BtcPolicy.Ledger BtcPolicy.Silence BtcPolicy.FedSilence
open BtcPolicy.VariantSilence (VFed VCoupled VUEq LStep)
open BtcPolicy.LifecycleSilence (XVObs xvobs xvwalk)
open BtcPolicy.ReceiptLifecycle (xvapply)
open BtcPolicy.Sweep (Backend selectedEscapes)
open BtcPolicy.RungSilence (RFed RIn RObs RCoupled RUEq rapply robserve robsBy rwalk rwalkBy rreach blank histIds
  SameReg Same key ofLayer)

/-! ## The layer's reads at a walk state -/

/-- A walk state read as a state of section 30's layer: its sweep state (`RungSilence.RFed.sw`), its ledgers, envelopes
and kept records. -/
def layerOf (R : RFed) : ReceiptLifecycle.State :=
  { ls := { cs := { sw := R.sw } }, leds := R.vf.lf.leds, envs := R.vf.envs, store := R.vf.store }

/-- A walk state's history read as the layer's classed history: each federation step over one instant. -/
def histL (R : RFed) : ClassAssembly.LTrace :=
  R.hist.map fun x => ({ sw := { fed := x.1, truth := blank } }, .base (.fed x.2), none)

theorem sweepT_map (t : Federation.Trace) :
    ClassAssembly.sweepT (t.map fun x => (({ sw := { fed := x.1, truth := blank } } : RungAssembly.State),
      (RungAssembly.Step.base (.fed x.2)), (none : Option Nat))) = Sweep.liftTrace blank t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨f, s⟩ := x
    simp only [List.map_cons, ClassAssembly.sweepT, ClassAssembly.forget, RungAssembly.sweepTrace, Sweep.liftTrace]
    simp only [ClassAssembly.sweepT, ClassAssembly.forget] at ih
    rw [ih]

/-- The classed history's sweep steps are the walk's. -/
theorem sweepT_histL (R : RFed) : ClassAssembly.sweepT (histL R) = R.T := sweepT_map R.hist

theorem fedTrace_histL (R : RFed) : Sweep.fedTrace (ClassAssembly.sweepT (histL R)) = R.hist := by
  rw [sweepT_histL, RFed.T, Sweep.fedTrace_lift]

/-- The layer's assembly decision on resident `c` at node `i`, read at a walk state. -/
def candOkAt (kc : RungAssembly.Cfg) (R : RFed) (i : Nat) (c : Cand) : Bool :=
  ReceiptLifecycle.candOk kc (layerOf R) (histL R) i c

/-- The sweep's check on resident `c` at node `i`, read at a walk state. -/
def sweepCheckAt (kc : RungAssembly.Cfg) (R : RFed) (i : Nat) (c : Cand) : Bool :=
  Sweep.check kc.lc.pre.sweep R.sw R.T i c

/-! ## What a node's registry contributes, through the projection -/

/-- Two registries alike through the projection `Silence.pubNode` keeps of them: the same id, threshold and selected ids,
and the same projected records. Two nodes with one `Silence.pubNode` are alike (`sameNode_pub`), and so are two nodes
that differ in their `unarmedT` alone (`sameNode_u`). -/
structure SameNode (r : Rules) (na nb : Node) : Prop where
  id : na.id = nb.id
  t : na.t = nb.t
  sel : selIds na = selIds nb
  cands : na.cands.map (pubCand r (selIds na)) = nb.cands.map (pubCand r (selIds nb))

theorem sameNode_pub {r : Rules} {na nb : Node} (h : pubNode r na = pubNode r nb) : SameNode r na nb :=
  ⟨pub_id h, pub_t h, pub_sel h, pub_cands h⟩

theorem sameNode_u (r : Rules) (n : Node) (u : Wall) : SameNode r { n with unarmedT := u } n := ⟨rfl, rfl, rfl, rfl⟩

section inv
variable {r : Rules} {na nb : Node}

theorem map_inv (h : SameNode r na nb) {β : Type} (f : Cand → β) (hf : ∀ sel c, f (pubCand r sel c) = f c) :
    na.cands.map f = nb.cands.map f := by
  have e : ∀ n : Node, n.cands.map f = (n.cands.map (pubCand r (selIds n))).map f := by
    intro n
    rw [List.map_map]
    exact List.map_congr_left fun c _ => (hf _ c).symm
  rw [e na, e nb, h.cands]

theorem any_map_id {α : Type} (l : List α) (p : α → Bool) : l.any p = (l.map p).any id := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.any_cons, List.map_cons, ih, id]

theorem all_map_id {α : Type} (l : List α) (p : α → Bool) : l.all p = (l.map p).all id := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons, List.map_cons, ih, id]

theorem filterMap_map_id {α β : Type} (l : List α) (f : α → Option β) : l.filterMap f = (l.map f).filterMap id := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.map_cons, List.filterMap_cons, ih]
    rfl

theorem flatMap_map_flatten {α β : Type} (l : List α) (f : α → List β) : l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]

theorem any_inv (h : SameNode r na nb) (p : Cand → Bool) (hp : ∀ sel c, p (pubCand r sel c) = p c) :
    na.cands.any p = nb.cands.any p := by
  rw [any_map_id, any_map_id nb.cands, map_inv h p hp]

theorem all_inv (h : SameNode r na nb) (p : Cand → Bool) (hp : ∀ sel c, p (pubCand r sel c) = p c) :
    na.cands.all p = nb.cands.all p := by
  rw [all_map_id, all_map_id nb.cands, map_inv h p hp]

theorem filterMap_inv (h : SameNode r na nb) {β : Type} (f : Cand → Option β)
    (hf : ∀ sel c, f (pubCand r sel c) = f c) : na.cands.filterMap f = nb.cands.filterMap f := by
  rw [filterMap_map_id, filterMap_map_id nb.cands, map_inv h f hf]

theorem flatMap_inv (h : SameNode r na nb) {β : Type} (f : Cand → List β) (hf : ∀ sel c, f (pubCand r sel c) = f c) :
    na.cands.flatMap f = nb.cands.flatMap f := by
  rw [flatMap_map_flatten, flatMap_map_flatten nb.cands, map_inv h f hf]

theorem find_inv (h : SameNode r na nb) {β : Type} (p : Cand → Bool) (g : Cand → β)
    (hp : ∀ sel c, p (pubCand r sel c) = p c) (hg : ∀ sel c, g (pubCand r sel c) = g c) :
    (na.cands.find? p).map g = (nb.cands.find? p).map g := by
  have e : ∀ n : Node, (n.cands.find? p).map g = ((n.cands.map (pubCand r (selIds n))).find? p).map g := by
    intro n
    rw [← find?_comm (pubCand r (selIds n)) p n.cands p (fun c _ => (hp _ c).symm), Option.map_map]
    congr 1
    funext c
    exact (hg _ c).symm
  rw [e na, e nb, h.cands]

theorem sameReg_of (h : SameNode r na nb) : SameReg na nb :=
  ⟨h.t, h.sel, map_inv h key fun sel c => RungSilence.pubCand_key r sel c⟩

theorem classOf_pub (sel : List Nat) (c : Cand) : Assembly.classOf (pubCand r sel c) = Assembly.classOf c := by
  simp only [Assembly.classOf, pubCand_isEscape, pubCand_pair, pubCand_hot]

end inv

/-! ## The registered claw-backs, and the legacy possession -/

/-- The claw-backs a registry holds: the registry part of `Assembly.clawTxs`. -/
def clawReg (n : Node) : List Nat := (n.cands.filter fun c => Assembly.classOf c == .clawback).map (·.tx.id)

/-- The claw-backs node `i`'s history contributes to `Assembly.clawTxs`. -/
def clawHist (i : Nat) (t : Federation.Trace) : List Nat := Assembly.clawTxs (Federation.project i t) RungSilence.blankNode

theorem clawTxs_split (h : History) (n : Node) :
    Assembly.clawTxs h n = clawReg n ++ Assembly.clawTxs h RungSilence.blankNode := by
  simp [Assembly.clawTxs, clawReg, RungSilence.blankNode]

theorem clawHist_cons (j : Nat) (f : Federation.Fed) (s : Federation.Step) (t : Federation.Trace) :
    clawHist j ((f, s) :: t) =
      (if (Federation.actor s).map (·.1) = some j then clawReg (f.worlds j).node else []) ++ clawHist j t := by
  unfold clawHist
  cases ha : Federation.actor s with
  | none => simp [Federation.project, ha]
  | some x =>
    obtain ⟨k, env, e⟩ := x
    by_cases hk : k = j
    · subst hk
      simp [Federation.project, ha, Assembly.clawTxs, clawReg, RungSilence.blankNode]
    · simp [Federation.project, ha, hk]

theorem clawReg_same {r : Rules} {na nb : Node} (h : SameNode r na nb) : clawReg na = clawReg nb := by
  have e : ∀ n : Node, clawReg n =
      n.cands.filterMap fun c => if Assembly.classOf c == .clawback then some c.tx.id else none := by
    intro n
    unfold clawReg
    induction n.cands with
    | nil => rfl
    | cons c l ih =>
      rw [List.filter_cons, List.filterMap_cons]
      split <;> simp_all
  rw [e na, e nb]
  exact filterMap_inv h _ fun sel c => by simp only [classOf_pub, pubCand_tx]

/-- The records node `i`'s legacy possession keeps (`Federation.kept`), over the walk's history. -/
def keptAt (i : Nat) (R : RFed) : List (Nat × Authority.Sig) :=
  Federation.kept (Federation.project i R.hist) (R.vf.lf.fed.worlds i).node

theorem ownSigs_same {r : Rules} {na nb : Node} (h : SameNode r na nb) : Federation.ownSigs na = Federation.ownSigs nb := by
  unfold Federation.ownSigs
  rw [h.id]
  exact flatMap_inv h _ fun sel c => by simp only [pubCand_tx]

theorem storable_same {r : Rules} {na nb : Node} (h : SameNode r na nb) (m : Sighash) (k cid : Nat) :
    Federation.storable na m k cid = Federation.storable nb m k cid :=
  any_inv h _ fun sel c => by simp only [pubCand_id, pubCand_tx]

theorem resident_same {r : Rules} {na nb : Node} (h : SameNode r na nb) (q : Nat) :
    na.cands.any (·.id == q) = nb.cands.any (·.id == q) :=
  any_inv h _ fun sel c => by simp only [pubCand_id]

/-- The legacy possession `Sweep.check` reads: its own signatures and the kept records' signatures. -/
theorem held_eq (R : RFed) (i : Nat) :
    Federation.held i (Sweep.fedTrace R.T) R.sw.fed =
      Federation.ownSigs (R.vf.lf.fed.worlds i).node ++ (keptAt i R).map Prod.snd := by
  simp only [Federation.held, Federation.received, keptAt, RFed.T, Sweep.fedTrace_lift]
  rfl

/-! ## The decisions' congruence -/

/-- Two walk states a kernel step of node `i` reads alike: the registry through the projection, the observation, the
history parts of the authorized set and of the registered claw-backs, the records the legacy possession keeps, and the
records the layer's possession keeps. -/
structure KSame (r : Rules) (A B : RFed) (i : Nat) : Prop where
  node : SameNode r (A.vf.lf.fed.worlds i).node (B.vf.lf.fed.worlds i).node
  obs : A.obs i = B.obs i
  hist : histIds i A.hist = histIds i B.hist
  claw : clawHist i A.hist = clawHist i B.hist
  kept : keptAt i A = keptAt i B
  store : A.vf.store i = B.vf.store i

theorem rungCheck_reg (ac : Assembly.Cfg) (rd : Ladder.Read) (n : Node) (b : Backend) (c : Cand)
    (R : List Authority.Sig) (m : Nat) (ht : rd.reg.t = n.t)
    (hs : (selectedEscapes rd.reg).map key = (selectedEscapes n).map key) :
    Assembly.rungCheck ac rd b c R m = Assembly.rungCheck ac { rd with reg := n } b c R m := by
  simp only [Assembly.rungCheck, RungSilence.passAt_reg ac.pre.sweep rd n b hs, ht, Ladder.txs]

theorem rungCheck_cand (ac : Assembly.Cfg) (rd : Ladder.Read) (b : Backend) {c d : Cand} (R : List Authority.Sig)
    (m : Nat) (htx : c.tx = d.tx) (hid : c.id = d.id) :
    Assembly.rungCheck ac rd b c R m = Assembly.rungCheck ac rd b d R m := by
  simp only [Assembly.rungCheck, Ladder.txs, htx, hid]

theorem checkAt_same {r : Rules} (ac : Assembly.Cfg) (A C : List Nat) (R : List Authority.Sig) (b : Backend) (c : Cand)
    {na nb : Node} (h : SameNode r na nb) : Assembly.checkAt ac A C na R b c = Assembly.checkAt ac A C nb R b c := by
  have hp := PreRelease.passAt_congr ac.pre.sweep A b (RungSilence.selected_txs (sameReg_of h))
  simp only [Assembly.checkAt, Assembly.exactOk, Sweep.covered, Sweep.possessed, hp, h.t]

/-- The layer's decision at a walk state, written over the walk's own fields. -/
theorem candOkAt_eq (kc : RungAssembly.Cfg) (R : RFed) (i : Nat) (c : Cand) :
    candOkAt kc R i c =
      match R.obs i with
      | none => false
      | some b =>
        if c.isEscape then
          Ladder.finalize kc.lc.pre.sweep.keys (R.vf.lf.fed.worlds i).node.t c.ladder (VariantSilence.vheld R.vf i)
              c.track.latch == some 0 &&
            Assembly.rungCheck kc.asm (RungRelease.readAt R.sw R.T i c) b c (VariantSilence.vheld R.vf i) 0
        else
          Assembly.checkAt kc.asm (Sweep.authorizedAt R.sw R.T i) (Assembly.clawTxsAt R.sw R.T i)
            (R.vf.lf.fed.worlds i).node (VariantSilence.vheld R.vf i) b c := by
  simp only [candOkAt, ReceiptLifecycle.candOk, ReceiptLifecycle.finalAt, ClassAssembly.readAt, sweepT_histL]
  rfl

section same
variable {r : Rules} {A B : RFed} {i : Nat}

theorem KSame.same (h : KSame r A B i) : Same A.sw B.sw A.T B.T i :=
  RungSilence.same_of A B i (sameReg_of h.node) h.obs h.hist

theorem authorizedAt_same (h : KSame r A B i) : Sweep.authorizedAt A.sw A.T i = Sweep.authorizedAt B.sw B.T i :=
  RungSilence.authorized_same h.same

theorem clawTxsAt_same (h : KSame r A B i) : Assembly.clawTxsAt A.sw A.T i = Assembly.clawTxsAt B.sw B.T i := by
  unfold Assembly.clawTxsAt
  rw [clawTxs_split, clawTxs_split]
  simp only [RFed.T, Sweep.fedTrace_lift, RFed.sw]
  rw [clawReg_same h.node]
  exact congrArg _ h.claw

theorem vheld_same (h : KSame r A B i) : VariantSilence.vheld A.vf i = VariantSilence.vheld B.vf i := by
  simp only [VariantSilence.vheld, h.store]
  congr 1
  unfold RungIngress.ownSigs
  rw [h.node.id]
  exact flatMap_inv h.node _ fun sel c => by simp only [VariantSilence.pubCand_ladder]

theorem heldF_same (h : KSame r A B i) :
    Federation.held i (Sweep.fedTrace A.T) A.sw.fed = Federation.held i (Sweep.fedTrace B.T) B.sw.fed := by
  rw [held_eq, held_eq, ownSigs_same h.node, h.kept]

/-- **The layer's assembly decision on a resident is the same.** -/
theorem candOk_same (kc : RungAssembly.Cfg) (h : KSame r A B i) (c : Cand) : candOkAt kc A i c = candOkAt kc B i c := by
  rw [candOkAt_eq, candOkAt_eq, h.obs]
  cases B.obs i with
  | none => rfl
  | some b =>
    simp only
    split
    · rw [RungSilence.readAt_same h.same (rfl : key c = key c),
        ← rungCheck_reg kc.asm (RungRelease.readAt B.sw B.T i c) (A.sw.fed.worlds i).node b c _ 0
          (by rw [RungSilence.readAt_reg]; exact h.node.t.symm)
          (by rw [RungSilence.readAt_reg]; exact (RungSilence.selected_key (sameReg_of h.node)).symm),
        vheld_same h, h.node.t]
    · rw [authorizedAt_same h, clawTxsAt_same h, vheld_same h, checkAt_same kc.asm _ _ _ b c h.node]

/-- **The sweep's check on a resident is the same.** -/
theorem sweepCheck_same (kc : RungAssembly.Cfg) (h : KSame r A B i) (c : Cand) :
    sweepCheckAt kc A i c = sweepCheckAt kc B i c := by
  unfold sweepCheckAt Sweep.check
  have ho : A.sw.obs i = B.sw.obs i := h.obs
  rw [ho, heldF_same h, authorizedAt_same h]
  cases B.sw.obs i with
  | none => rfl
  | some b =>
    have hp : Sweep.passAt kc.lc.pre.sweep (Sweep.authorizedAt B.sw B.T i) (A.sw.fed.worlds i).node b =
        Sweep.passAt kc.lc.pre.sweep (Sweep.authorizedAt B.sw B.T i) (B.sw.fed.worlds i).node b :=
      PreRelease.passAt_congr kc.lc.pre.sweep (Sweep.authorizedAt B.sw B.T i) b
        (RungSilence.selected_txs (sameReg_of h.node))
    have ht : (A.sw.fed.worlds i).node.t = (B.sw.fed.worlds i).node.t := h.node.t
    simp only [Sweep.covered, Sweep.possessed, hp, ht]

end same

theorem candOkAt_pub {r : Rules} (kc : RungAssembly.Cfg) (R : RFed) (i : Nat) (sel : List Nat) (c : Cand) :
    candOkAt kc R i (pubCand r sel c) = candOkAt kc R i c := by
  rw [candOkAt_eq, candOkAt_eq]
  cases R.obs i with
  | none => rfl
  | some b =>
    have hrd : RungRelease.readAt R.sw R.T i (pubCand r sel c) = RungRelease.readAt R.sw R.T i c := by
      simp only [RungRelease.readAt, pubCand_id, pubCand_above]
    simp only [pubCand_isEscape, VariantSilence.pubCand_ladder, pubCand_track, Assembly.checkAt_cand, hrd,
      rungCheck_cand kc.asm _ b _ 0 (pubCand_tx sel c) (pubCand_id sel c)]

theorem sweepCheckAt_pub {r : Rules} (kc : RungAssembly.Cfg) (R : RFed) (i : Nat) (sel : List Nat) (c : Cand) :
    sweepCheckAt kc R i (pubCand r sel c) = sweepCheckAt kc R i c := by
  unfold sweepCheckAt Sweep.check
  cases R.sw.obs i with
  | none => rfl
  | some b => simp only [Sweep.covered, Sweep.ancestryOk, Sweep.possessed, pubCand_tx]

/-! ## What a kernel step shows -/

/-- The read a kernel step's observation takes. `computed` is the layer's admission as it stands. `armedPackage` and
`armedSend` are deliberately broken twins: the first refuses a package step at a node that is armed or holds a duress
Carrier, the second a kernel send there. Neither is a historical value or current behaviour; they exist so that a
control fails. -/
inductive KernelRead
  | computed | armedPackage | armedSend
  deriving DecidableEq, Repr

def currentKernelRead : KernelRead := .computed

theorem computed_beq_package : (KernelRead.computed == .armedPackage) = false := rfl
theorem computed_beq_send : (KernelRead.computed == .armedSend) = false := rfl

/-- A kernel package step. -/
def isPackage : Federation.Step → Bool
  | .process _ _ (.packageAccepted _) => true
  | _ => false

/-- A kernel send. -/
def isSend : Federation.Step → Bool
  | .process _ _ (.send _) => true
  | _ => false

/-- Whether a step's acting node is armed or holds a duress Carrier (`RungSilence.hiddenAt`): what the twins read, and
what `Silence.pubNode` erases. -/
def hiddenStep (R : RFed) (s : Federation.Step) : Bool :=
  match Federation.actor s with
  | some (i, _, _) => RungSilence.hiddenAt (R.vf.lf.fed.worlds i).node
  | none => false

/-- The layer's guard (`ReceiptLifecycle.guard`) under each read. -/
def guardBy (kr : KernelRead) (kc : RungAssembly.Cfg) (R : RFed) (s : Federation.Step) : Bool :=
  ReceiptLifecycle.guard kc (layerOf R) (histL R) (.fed s) && !(kr == .armedPackage && isPackage s && hiddenStep R s)

/-- The kernel-send guard (`Lifecycle.kernelSendOk`) under each read. -/
def sendBy (kr : KernelRead) (R : RFed) (s : Federation.Step) : Bool :=
  Lifecycle.kernelSendOk (layerOf R).ls.cs (.fed s) && !(kr == .armedSend && isSend s && hiddenStep R s)

/-- The layer's admission conjuncts beyond `Federation.admits` at a walk state, under a read: the sweep's assembly
guard, the release conjunct, the layer's guard, the chain-view read and the kernel-send guard. -/
def conjBy (kr : KernelRead) (kc : RungAssembly.Cfg) (R : RFed) (s : Federation.Step) : Bool :=
  Sweep.assemblyOk kc.lc.pre.sweep R.sw R.T s && LadderRelease.releaseOk kc.lc R.sw R.T (.fed s) &&
    guardBy kr kc R s && Settlement.readOk R.sw (.fed s) && sendBy kr R s

/-- Each resident under commitment `cid` at node `i`: its role, the layer's decision on it, and, for an Escape-role
resident, the sweep's check. -/
def residentChecks (kc : RungAssembly.Cfg) (R : RFed) (i cid : Nat) : List (Bool × Bool × Option Bool) :=
  (R.vf.lf.fed.worlds i).node.cands.filterMap fun c =>
    if c.id == cid then
      some (c.isEscape, candOkAt kc R i c, if c.isEscape then some (sweepCheckAt kc R i c) else none)
    else none

/-- What a kernel step shows: at a package step, the node, the id, each resident's decisions and the admission
conjuncts; at a send, the node, the id, the admission conjuncts and the submission entry the admitted send makes
(`Lifecycle.sentAt`), none where the conjuncts refuse the send. -/
inductive KObs
  | package (i cid : Nat) (checks : List (Bool × Bool × Option Bool)) (admitted : Bool)
  | send (i cid : Nat) (admitted : Bool) (sub : List (Nat × Bool × Tx))
  deriving DecidableEq, Repr

/-- A kernel step's observation under a read; none at any other step. -/
def kobsBy (kr : KernelRead) (kc : RungAssembly.Cfg) (r : Rules) (R : RFed) : Federation.Step → Option KObs
  | .process i env (.packageAccepted cid) =>
    some (.package i cid (residentChecks kc R i cid) (conjBy kr kc R (.process i env (.packageAccepted cid))))
  | .process i env (.send cid) =>
    some (.send i cid (conjBy kr kc R (.process i env (.send cid)))
      (if conjBy kr kc R (.process i env (.send cid)) then Lifecycle.sentAt r R.sw (.fed (.process i env (.send cid)))
       else []))
  | _ => none

/-- A kernel step's observation as it stands. -/
def kobs (kc : RungAssembly.Cfg) (r : Rules) (R : RFed) (s : Federation.Step) : Option KObs :=
  kobsBy .computed kc r R s

theorem kobsBy_none {kr : KernelRead} {kc : RungAssembly.Cfg} {r : Rules} {R : RFed} {s : Federation.Step}
    (hp : isPackage s = false) (hs : isSend s = false) : kobsBy kr kc r R s = none := by
  cases s with
  | process i env e => cases e <;> simp_all [isPackage, isSend, kobsBy]
  | _ => rfl

theorem sentAt_congr (r : Rules) {sa sb : Sweep.State} {i : Nat} {env : Env} {cid : Nat}
    (hf : ((sa.fed.worlds i).node.cands.find? (·.id == cid)).map (fun c => (c.isEscape, c.tx)) =
      ((sb.fed.worlds i).node.cands.find? (·.id == cid)).map (fun c => (c.isEscape, c.tx)))
    (hs : Sweep.submits r sa (.fed (.process i env (.send cid))) = Sweep.submits r sb (.fed (.process i env (.send cid)))) :
    Lifecycle.sentAt r sa (.fed (.process i env (.send cid))) = Lifecycle.sentAt r sb (.fed (.process i env (.send cid))) := by
  simp only [Lifecycle.sentAt, Recovery.sentBy]
  rw [hs]
  cases ha : (sa.fed.worlds i).node.cands.find? (·.id == cid) <;>
    cases hb : (sb.fed.worlds i).node.cands.find? (·.id == cid) <;>
    rw [ha, hb] at hf <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at hf
  all_goals first
    | rfl
    | cases Sweep.submits r sb (.fed (.process i env (.send cid))) with
      | nil => rfl
      | cons x l => simp only [hf.1, hf.2]

/-- **A kernel step's observation reads only what the coupling gives.** At node `i`, two walk states the step reads
alike (`KSame`) show the same kernel observation, given the same kernel effects at a send; under a twin, also with the
same hidden bits. -/
theorem kobs_same (kr : KernelRead) (kc : RungAssembly.Cfg) (r : Rules) {A B : RFed} {i : Nat} {env : Env}
    {e : Event} (h : KSame r A B i)
    (heff : ∀ cid, e = .send cid →
      (Kernel.step r env (A.vf.lf.fed.worlds i) e).2 = (Kernel.step r env (B.vf.lf.fed.worlds i) e).2)
    (hhid : kr ≠ .computed →
      RungSilence.hiddenAt (A.vf.lf.fed.worlds i).node = RungSilence.hiddenAt (B.vf.lf.fed.worlds i).node) :
    kobsBy kr kc r A (.process i env e) = kobsBy kr kc r B (.process i env e) := by
  have hview : Settlement.readOk A.sw (.fed (.process i env e)) = Settlement.readOk B.sw (.fed (.process i env e)) := by
    have ho : A.sw.obs i = B.sw.obs i := h.obs
    simp only [Settlement.readOk, Federation.actor, Settlement.viewOk, ho]
  have twin : ∀ (k : KernelRead) (b : Bool), k ≠ .computed →
      (!(kr == k && b && hiddenStep A (.process i env e))) = !(kr == k && b && hiddenStep B (.process i env e)) := by
    intro k b hk
    by_cases hkr : kr = .computed
    · subst hkr
      cases k with
      | computed => exact absurd rfl hk
      | _ => rfl
    · simp only [hiddenStep, Federation.actor, hhid hkr]
  cases e with
  | packageAccepted cid =>
    have hasm : Sweep.assemblyOk kc.lc.pre.sweep A.sw A.T (.process i env (.packageAccepted cid)) =
        Sweep.assemblyOk kc.lc.pre.sweep B.sw B.T (.process i env (.packageAccepted cid)) := by
      show (A.vf.lf.fed.worlds i).node.cands.all (fun c => !(c.id == cid && c.isEscape) || sweepCheckAt kc A i c) =
        (B.vf.lf.fed.worlds i).node.cands.all (fun c => !(c.id == cid && c.isEscape) || sweepCheckAt kc B i c)
      rw [show (fun c => !(c.id == cid && c.isEscape) || sweepCheckAt kc A i c) =
          (fun c => !(c.id == cid && c.isEscape) || sweepCheckAt kc B i c) from
          funext fun c => by rw [sweepCheck_same kc h c]]
      exact all_inv h.node _ fun sel c => by simp only [pubCand_id, pubCand_isEscape, sweepCheckAt_pub]
    have hguard : ReceiptLifecycle.guard kc (layerOf A) (histL A) (.fed (.process i env (.packageAccepted cid))) =
        ReceiptLifecycle.guard kc (layerOf B) (histL B) (.fed (.process i env (.packageAccepted cid))) := by
      show (A.vf.lf.fed.worlds i).node.cands.all (fun c => !(c.id == cid) || candOkAt kc A i c) =
        (B.vf.lf.fed.worlds i).node.cands.all (fun c => !(c.id == cid) || candOkAt kc B i c)
      rw [show (fun c => !(c.id == cid) || candOkAt kc A i c) = (fun c => !(c.id == cid) || candOkAt kc B i c) from
          funext fun c => by rw [candOk_same kc h c]]
      exact all_inv h.node _ fun sel c => by simp only [pubCand_id, candOkAt_pub]
    have hchk : residentChecks kc A i cid = residentChecks kc B i cid := by
      unfold residentChecks
      rw [show (fun c => if c.id == cid then
            some (c.isEscape, candOkAt kc A i c, if c.isEscape then some (sweepCheckAt kc A i c) else none) else none) =
          (fun c => if c.id == cid then
            some (c.isEscape, candOkAt kc B i c, if c.isEscape then some (sweepCheckAt kc B i c) else none) else none) from
          funext fun c => by rw [candOk_same kc h c, sweepCheck_same kc h c]]
      exact filterMap_inv h.node _ fun sel c => by
        simp only [pubCand_id, pubCand_isEscape, candOkAt_pub, sweepCheckAt_pub]
    have hg2 : guardBy kr kc A (.process i env (.packageAccepted cid)) =
        guardBy kr kc B (.process i env (.packageAccepted cid)) := by
      unfold guardBy
      rw [hguard, twin .armedPackage _ (by decide)]
    have hs2 : sendBy kr A (.process i env (.packageAccepted cid)) = sendBy kr B (.process i env (.packageAccepted cid)) := by
      unfold sendBy
      rw [twin .armedSend _ (by decide)]
      rfl
    simp only [kobsBy, conjBy, hasm, hg2, hview, hchk, hs2]
    rfl
  | send cid =>
    have hsend : Lifecycle.kernelSendOk (layerOf A).ls.cs (.fed (.process i env (.send cid))) =
        Lifecycle.kernelSendOk (layerOf B).ls.cs (.fed (.process i env (.send cid))) := by
      show (!((A.vf.lf.fed.worlds i).node.cands.any fun c => c.id == cid && c.isEscape)) =
        !((B.vf.lf.fed.worlds i).node.cands.any fun c => c.id == cid && c.isEscape)
      rw [any_inv h.node _ fun sel c => by simp only [pubCand_id, pubCand_isEscape]]
    have hsub : Lifecycle.sentAt r A.sw (.fed (.process i env (.send cid))) =
        Lifecycle.sentAt r B.sw (.fed (.process i env (.send cid))) := by
      refine sentAt_congr r (find_inv h.node _ _ (fun sel c => by simp only [pubCand_id])
        (fun sel c => by simp only [pubCand_isEscape, pubCand_tx])) ?_
      simp only [Sweep.submits, RFed.sw]
      rw [heff cid rfl]
    have hg2 : guardBy kr kc A (.process i env (.send cid)) = guardBy kr kc B (.process i env (.send cid)) := by
      unfold guardBy
      rw [twin .armedPackage _ (by decide)]
      rfl
    have hs2 : sendBy kr A (.process i env (.send cid)) = sendBy kr B (.process i env (.send cid)) := by
      unfold sendBy
      rw [hsend, twin .armedSend _ (by decide)]
    simp only [kobsBy, conjBy, hg2, hview, hsub, hs2]
    rfl
  | _ => rfl

/-! ## The coupling -/

/-- Section 37's coupling (`RungSilence.RCoupled`), the same history part of the registered claw-backs, and the same
records the legacy possession keeps, at every honest node. -/
structure KCoupled (r : Rules) (honest : List Nat) (A B : RFed) : Prop where
  rc : RCoupled r honest A B
  claw : ∀ i ∈ honest, clawHist i A.hist = clawHist i B.hist
  kept : ∀ i ∈ honest, keptAt i A = keptAt i B

theorem kcoupled_refl (r : Rules) (honest : List Nat) (A : RFed) : KCoupled r honest A A :=
  ⟨RungSilence.rcoupled_refl r honest A, fun _ _ => rfl, fun _ _ => rfl⟩

theorem KCoupled.ksame {r : Rules} {honest : List Nat} {A B : RFed} (hc : KCoupled r honest A B) {i : Nat}
    (hi : i ∈ honest) : KSame r A B i :=
  ⟨sameNode_pub (VariantSilence.node_pub hc.rc.vf.fed hi), hc.rc.obs i hi, hc.rc.hist i hi, hc.claw i hi,
    hc.kept i hi, hc.rc.vf.store i hi⟩

theorem robserve_kcoupled {r : Rules} {honest : List Nat} {A B : RFed} (hc : KCoupled r honest A B) (i : Nat)
    (b : Backend) : KCoupled r honest (robserve A i b) (robserve B i b) :=
  ⟨RungSilence.robserve_coupled hc.rc i b, hc.claw, hc.kept⟩

theorem keptAt_rapply (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (R : RFed) (s : Federation.Step)
    (h : Option Nat) (j : Nat) :
    keptAt j (rapply keys g lcfg r R s h) =
      match Federation.actor (kernelStep g lcfg R.vf.lf s) with
      | some (k, env, e) =>
        if k = j then
          (keptAt j R ++ Federation.arrival (R.vf.lf.fed.worlds j, env, e)).filter
            fun p => ((rapply keys g lcfg r R s h).vf.lf.fed.worlds j).node.cands.any (·.id == p.1)
        else keptAt j R
      | none => keptAt j R := by
  unfold keptAt
  cases hact : Federation.actor (kernelStep g lcfg R.vf.lf s) with
  | none =>
    simp only [rapply, Federation.project, hact, ReceiptLifecycle.xvapply]
    rw [ReceiptLifecycle.xapply_none g lcfg r R.vf.lf s hact j]
  | some x =>
    obtain ⟨k, env, e⟩ := x
    by_cases hk : k = j
    · subst hk
      simp only [rapply, Federation.project, hact, ↓reduceIte, Federation.kept]
    · simp only [rapply, Federation.project, hact, hk, if_false, ReceiptLifecycle.xvapply]
      rw [ReceiptLifecycle.xapply_other g lcfg r R.vf.lf s hact (Ne.symm hk)]

/-- The legacy store's arrival at a step's acting node, in both runs: it reads the step's kernel event, the same in both
runs wherever it is a delivered partial, and the node's records through the projection. -/
theorem arrival_kstep {r : Rules} {honest : List Nat} {g : Guards} {lcfg : Config} {A B : LFed}
    (hc : FCoupled r honest A B) (p : PStep) (tbls₀ tbls₁ : Nat → Enrolment) {k : Nat} (hk : k ∈ honest)
    {envA envB : Env} {eA eB : Event}
    (ha : Federation.actor (kernelStep g lcfg A (p.step tbls₀)) = some (k, envA, eA))
    (hb : Federation.actor (kernelStep g lcfg B (p.step tbls₁)) = some (k, envB, eB)) :
    Federation.arrival (A.fed.worlds k, envA, eA) = Federation.arrival (B.fed.worlds k, envB, eB) := by
  have hn : SameNode r (A.fed.worlds k).node (B.fed.worlds k).node := sameNode_pub (hc.node k hk).node
  have hled : A.leds k = B.leds k := (hc.node k hk).led
  have recv : ∀ e : Event,
      Federation.arrival (A.fed.worlds k, envA, e) = Federation.arrival (B.fed.worlds k, envB, e) := by
    intro e
    cases e with
    | receivePartial m q s cid => simp only [Federation.arrival, storable_same hn]
    | _ => rfl
  cases p with
  | input i env x =>
    simp only [PStep.step, kernelStep, Federation.actor, Option.some.injEq, Prod.mk.injEq] at ha hb
    obtain ⟨rfl, -, rfl⟩ := ha
    obtain ⟨-, -, rfl⟩ := hb
    cases x with
    | request cid pin E sp es =>
      simp only [Silence.Input.event, kernelEvent]
      split <;> split <;> rfl
    | refusal cid pin E pair code => rfl
    | pinless e =>
      simp only [Silence.Input.event]
      rw [hled]
      exact recv _
  | net s =>
    cases s with
    | process i env e =>
      simp only [PStep.step, kernelStep, Federation.actor, Option.some.injEq, Prod.mk.injEq] at ha hb
      obtain ⟨rfl, -, rfl⟩ := ha
      obtain ⟨-, -, rfl⟩ := hb
      rw [hled]
      exact recv _
    | deliver i env m =>
      simp only [PStep.step, kernelStep, Federation.actor, Option.some.injEq, Prod.mk.injEq] at ha hb
      obtain ⟨rfl, -, rfl⟩ := ha
      obtain ⟨-, -, rfl⟩ := hb
      rfl
    | deliverPartial i env x =>
      simp only [PStep.step, kernelStep, Federation.actor, Option.some.injEq, Prod.mk.injEq] at ha hb
      obtain ⟨rfl, -, rfl⟩ := ha
      obtain ⟨-, -, rfl⟩ := hb
      exact recv _
    | _ => simp [PStep.step, kernelStep, Federation.actor] at ha

/-- A kernel step at an honest node inside its horizon in both runs, observed alike. -/
theorem kobs_process {mk : Marker} (hg : mk = .committed) {g : Guards} {lcfg : Config} (kc : RungAssembly.Cfg)
    {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic) (hr : r.registration = .preserve)
    (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet) {honest : List Nat} {A B : RFed}
    (hc : KCoupled r honest A B) (hia : FInv r honest A.vf.lf) (hib : FInv r honest B.vf.lf) {i : Nat}
    (hi : i ∈ honest) (env : Env) (e : Event) (hpa : inside r A.vf.lf (.process i env e) = true)
    (hpb : inside r B.vf.lf (.process i env e) = true) :
    kobs kc r A (.process i env e) = kobs kc r B (.process i env e) := by
  refine kobs_same .computed kc r (hc.ksame hi) ?_ (fun h => absurd rfl h)
  intro cid he
  subst he
  simp only [inside, Federation.actor, Bool.and_eq_true] at hpa hpb
  obtain ⟨-, heff, -⟩ := advance_pub (mk := mk) (g := g) (cfg := lcfg) hg ht hd hr hcl hdr hc.rc.vf.fed hia hib hi env
    (.pinless (.send cid)) (fun _ => false) (fun _ => false) hpa.1 hpb.1 hpa.2
  have ka := (sysStep_kernel g lcfg r env (A.vf.lf.sys i) (.send cid)).2
  have kb := (sysStep_kernel g lcfg r env (B.vf.lf.sys i) (.send cid)).2
  simp only [Silence.Input.event] at heff
  rw [ka, kb] at heff
  exact heff

/-- **A kernel step's observation, in both runs.** At every step of the schedule admitted in the first run whose acting
node is inside its horizon in both, two coupled states show the same kernel observation: each resident's decisions,
the admission conjuncts and the submission entry are derived. -/
@[req "DUR-1"]
theorem kobs_pub {mk : Marker} (hg : mk = .committed) {g : Guards} {lcfg : Config} (kc : RungAssembly.Cfg)
    {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic) (hr : r.registration = .preserve)
    (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet) {honest : List Nat} {A B : RFed}
    (hc : KCoupled r honest A B) (hia : FInv r honest A.vf.lf) (hib : FInv r honest B.vf.lf) (p : PStep)
    (tbls₀ tbls₁ : Nat → Enrolment) (ha : Federation.admits honest A.vf.lf.fed (p.step tbls₀) = true)
    (hpa : inside r A.vf.lf (p.step tbls₀) = true) (hpb : inside r B.vf.lf (p.step tbls₁) = true) :
    kobs kc r A (p.step tbls₀) = kobs kc r B (p.step tbls₁) := by
  cases p with
  | input i env x =>
    cases x with
    | pinless e =>
      exact kobs_process (g := g) (lcfg := lcfg) hg kc ht hd hr hcl hdr hc hia hib (actor_honest ha rfl) env e hpa hpb
    | _ => rfl
  | net s =>
    cases s with
    | process i env e =>
      exact kobs_process (g := g) (lcfg := lcfg) hg kc ht hd hr hcl hdr hc hia hib (actor_honest ha rfl) env e hpa hpb
    | _ => rfl

/-- One input's observation: section 37's, and the kernel part. -/
structure KO where
  rung : RObs
  kernel : Option KObs
  deriving DecidableEq, Repr

/-- A step's observation under a read. -/
def koBy (kr : KernelRead) (mk : Marker) (g : Guards) (lcfg : Config) (r : Rules) (kc : RungAssembly.Cfg)
    (peers keys : List Nat) (R : RFed) (s : Federation.Step) (h : Option Nat) : KO :=
  ⟨robsBy .computed mk g lcfg r kc.lc peers keys R s h, kobsBy kr kc r R s⟩

/-- **One labelled step, in both runs.** From two coupled states, each carrying the invariant, a step admitted in the
first run with its acting node inside its horizon in both leaves two coupled states, keeps the invariant, and is
observed alike: section 37's observation and the kernel part. -/
@[req "DUR-1"]
theorem kpstep_pub {mk : Marker} (hg : mk = .committed) {g : Guards} {lcfg : Config} (kc : RungAssembly.Cfg)
    {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic) (hr : r.registration = .preserve)
    (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet) {honest peers keys : List Nat} {A B : RFed}
    (hc : KCoupled r honest A B) (hia : FInv r honest A.vf.lf) (hib : FInv r honest B.vf.lf) (p : PStep)
    (h : Option Nat) (tbls₀ tbls₁ : Nat → Enrolment)
    (ha : Federation.admits honest A.vf.lf.fed (p.step tbls₀) = true)
    (hpa : inside r A.vf.lf (p.step tbls₀) = true) (hpb : inside r B.vf.lf (p.step tbls₁) = true) :
    KCoupled r honest (rapply keys g lcfg r A (p.step tbls₀) h) (rapply keys g lcfg r B (p.step tbls₁) h) ∧
    FInv r honest (rapply keys g lcfg r A (p.step tbls₀) h).vf.lf ∧
    FInv r honest (rapply keys g lcfg r B (p.step tbls₁) h).vf.lf ∧
    koBy .computed mk g lcfg r kc peers keys A (p.step tbls₀) h =
      koBy .computed mk g lcfg r kc peers keys B (p.step tbls₁) h := by
  obtain ⟨hc', hia', hib', hobs⟩ := RungSilence.rpstep_pub (peers := peers) (keys := keys) (g := g) (cfg := lcfg) hg
    kc.lc ht hd hr hcl hdr hc.rc hia hib p h tbls₀ tbls₁ ha hpa hpb
  have hact : (Federation.actor (kernelStep g lcfg A.vf.lf (p.step tbls₀))).map (·.1) =
      (Federation.actor (kernelStep g lcfg B.vf.lf (p.step tbls₁))).map (·.1) := by
    rw [RungSilence.actor_kernelStep, RungSilence.actor_kernelStep, RungSilence.actor_pstep p tbls₀ tbls₁]
  refine ⟨⟨hc', fun j hj => ?_, fun j hj => ?_⟩, hia', hib', ?_⟩
  · simp only [rapply, clawHist_cons, RungSilence.actor_kernelStep, RungSilence.actor_pstep p tbls₀ tbls₁,
      hc.claw j hj]
    split
    · rw [clawReg_same (sameNode_pub (VariantSilence.node_pub hc.rc.vf.fed hj))]
    · rfl
  · rw [keptAt_rapply, keptAt_rapply]
    cases hA : Federation.actor (kernelStep g lcfg A.vf.lf (p.step tbls₀)) with
    | none =>
      cases hB : Federation.actor (kernelStep g lcfg B.vf.lf (p.step tbls₁)) with
      | none => exact hc.kept j hj
      | some y => rw [hA, hB] at hact; simp at hact
    | some x =>
      obtain ⟨k, envA, eA⟩ := x
      cases hB : Federation.actor (kernelStep g lcfg B.vf.lf (p.step tbls₁)) with
      | none => rw [hA, hB] at hact; simp at hact
      | some y =>
        obtain ⟨k', envB, eB⟩ := y
        have hkk : k = k' := by rw [hA, hB] at hact; simpa using hact
        subst hkk
        simp only
        by_cases hkj : k = j
        · subst hkj
          rw [if_pos rfl, if_pos rfl, hc.kept k hj, arrival_kstep hc.rc.vf.fed p tbls₀ tbls₁ hj hA hB]
          congr 1
          funext q
          exact resident_same (sameNode_pub (VariantSilence.node_pub hc'.vf.fed hj)) q.1
        · rw [if_neg hkj, if_neg hkj]
          exact hc.kept j hj
  · simp only [koBy, hobs]
    rw [show kobsBy .computed kc r A (p.step tbls₀) = kobsBy .computed kc r B (p.step tbls₁) from
      kobs_pub (g := g) (lcfg := lcfg) hg kc ht hd hr hcl hdr hc hia hib p tbls₀ tbls₁ ha hpa hpb]

/-! ## The walk -/

/-- The walk under a read: a reading is taken in both runs and shown, never ending the walk; a step is section 37's,
with its stop word for word, observed with the kernel part beside section 37's observation. -/
def kwalkBy (kr : KernelRead) (mk : Marker) (g : Guards) (lcfg : Config) (r : Rules) (kc : RungAssembly.Cfg)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) : RFed → RFed → List RIn → List (KO × KO)
  | _, _, [] => []
  | A, B, .observe i b :: rest =>
    (⟨.observed i b, none⟩, ⟨.observed i b, none⟩) ::
      kwalkBy kr mk g lcfg r kc honest peers keys tbls₀ tbls₁ (robserve A i b) (robserve B i b) rest
  | A, B, .step p h :: rest =>
    if Federation.admits honest A.vf.lf.fed (p.step tbls₀) && inside r A.vf.lf (p.step tbls₀) &&
        inside r B.vf.lf (p.step tbls₁) then
      (koBy kr mk g lcfg r kc peers keys A (p.step tbls₀) h, koBy kr mk g lcfg r kc peers keys B (p.step tbls₁) h) ::
        kwalkBy kr mk g lcfg r kc honest peers keys tbls₀ tbls₁ (rapply keys g lcfg r A (p.step tbls₀) h)
          (rapply keys g lcfg r B (p.step tbls₁) h) rest
    else []

/-- The walk as it stands, over the computed read. -/
def kwalk (mk : Marker) (g : Guards) (lcfg : Config) (r : Rules) (kc : RungAssembly.Cfg) (honest peers keys : List Nat)
    (tbls₀ tbls₁ : Nat → Enrolment) : RFed → RFed → List RIn → List (KO × KO) :=
  kwalkBy .computed mk g lcfg r kc honest peers keys tbls₀ tbls₁

/-! ## The relation -/

/-- **SILENCE over the receipt, rung-release and kernel package and send steps, under one fixed exogenous schedule.**
`DUR-1`: "Every observable a node emits MUST be identical between a normal-PIN and a duress-PIN request".

One schedule of labelled steps and backend readings, two enrolment families, two coupled walk states: the two runs emit
equal `KernelSilence.KO` at every step of `KernelSilence.kwalk`, whose stop is section 37's: section 37's observation,
and at a kernel package step or send the decisions, the admission conjuncts and the submission entry the layer computes
there. The premises are section 37's, with the entry coupling widened by the history part of the registered claw-backs
and the records the legacy possession keeps; nothing is assumed of a decision, a guard or the states after any step. -/
@[req "DUR-1"]
theorem kfed_silence {mk : Marker} (hg : mk = .committed) {g : Guards} {lcfg : Config} (kc : RungAssembly.Cfg)
    {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic) (hr : r.registration = .preserve)
    (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet) (honest peers keys : List Nat)
    (tbls₀ tbls₁ : Nat → Enrolment) :
    ∀ (sched : List RIn) (A B : RFed), KCoupled r honest A B → FInv r honest A.vf.lf → FInv r honest B.vf.lf →
      ∀ y ∈ kwalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ A B sched, y.1 = y.2 := by
  intro sched
  induction sched with
  | nil => intro A B _ _ _ y hy; cases hy
  | cons x rest ih =>
    intro A B hc hia hib y hy
    cases x with
    | observe i b =>
      simp only [kwalk, kwalkBy] at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · rfl
      · exact ih _ _ (robserve_kcoupled hc i b) hia hib y hy
    | step p h =>
      simp only [kwalk, kwalkBy] at hy
      split at hy
      · rename_i hguard
        simp only [Bool.and_eq_true] at hguard
        obtain ⟨⟨ha, hpa⟩, hpb⟩ := hguard
        obtain ⟨hc', hia', hib', hobs⟩ :=
          kpstep_pub (peers := peers) (keys := keys) (g := g) (lcfg := lcfg) hg kc ht hd hr hcl hdr hc hia hib p h
            tbls₀ tbls₁ ha hpa hpb
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hobs
        · exact ih _ _ hc' hia' hib' y hy
      · cases hy

/-- The inputs the package step's guard takes (the authorized set, the registered claw-backs, the layer's possession,
the legacy possession and the observation) and each resident's id with its package bit, at node `i`. -/
def guardInputs (R : RFed) (i : Nat) :
    List Nat × List Nat × List Authority.Sig × List Authority.Sig × Option Backend × List (Nat × Bool) :=
  (Sweep.authorizedAt R.sw R.T i, Assembly.clawTxsAt R.sw R.T i, VariantSilence.vheld R.vf i,
    Federation.held i (Sweep.fedTrace R.T) R.sw.fed, R.obs i,
    (R.vf.lf.fed.worlds i).node.cands.map fun c => (c.id, c.packageOk))

theorem guardInputs_same {r : Rules} {A B : RFed} {i : Nat} (h : KSame r A B i) : guardInputs A i = guardInputs B i := by
  simp only [guardInputs, authorizedAt_same h, clawTxsAt_same h, vheld_same h, heldF_same h, h.obs,
    map_inv h.node (fun c => (c.id, c.packageOk)) fun sel c => by simp only [pubCand_id, pubCand_packageOk]]

/-- **The coupling at every reached pair, and the package step's inputs derived.** At every state pair the walk reaches,
by induction over the reachable coupled states: the coupling, and at every honest node the inputs
`Assembly.guard_pub` takes beside the node (the authorized set, the registered claw-backs, the possession and the
observation), the legacy possession `Sweep.check` reads, and each resident's package bit, as the kernel's package step
left it. -/
@[req "SPN-39"]
theorem kfed_coupled (g : Guards) (lcfg : Config) (kc : RungAssembly.Cfg) {r : Rules} (ht : r.traversal = .always)
    (hd : r.dynamics = .dynamic) (hr : r.registration = .preserve) (hcl : r.closeTime = .ratchet)
    (hdr : r.driverTime = .ratchet) (honest keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) :
    ∀ (sched : List RIn) (A B : RFed), KCoupled r honest A B → FInv r honest A.vf.lf → FInv r honest B.vf.lf →
      ∀ y ∈ rreach g lcfg r honest keys tbls₀ tbls₁ A B sched,
        KCoupled r honest y.1 y.2 ∧ ∀ i ∈ honest, guardInputs y.1 i = guardInputs y.2 i := by
  intro sched
  induction sched with
  | nil => intro A B _ _ _ y hy; cases hy
  | cons x rest ih =>
    intro A B hc hia hib y hy
    cases x with
    | observe i b =>
      simp only [rreach] at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨robserve_kcoupled hc i b, fun j hj => guardInputs_same ((robserve_kcoupled hc i b).ksame hj)⟩
      · exact ih _ _ (robserve_kcoupled hc i b) hia hib y hy
    | step p h =>
      simp only [rreach] at hy
      split at hy
      · rename_i hguard
        simp only [Bool.and_eq_true] at hguard
        obtain ⟨⟨ha, hpa⟩, hpb⟩ := hguard
        obtain ⟨hc', hia', hib', -⟩ := kpstep_pub (mk := .committed) (peers := []) (keys := keys) (g := g)
          (lcfg := lcfg) rfl kc ht hd hr hcl hdr hc hia hib p h tbls₀ tbls₁ ha hpa hpb
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨hc', fun j hj => guardInputs_same (hc'.ksame hj)⟩
        · exact ih _ _ hc' hia' hib' y hy
      · cases hy

/-! ## The initial boundary -/

/-- Two walk states equal but for each node's `unarmedT`, with one history part of the registered claw-backs and one
set of legacy records at every node. -/
def KUEq (A A' : RFed) : Prop :=
  RUEq A A' ∧ (∀ i, clawHist i A.hist = clawHist i A'.hist) ∧ ∀ i, keptAt i A = keptAt i A'

theorem kernelStep_u {g : Guards} {lcfg : Config} {A A' : RFed} (h : RUEq A A') (s : Federation.Step) :
    kernelStep g lcfg A.vf.lf s = kernelStep g lcfg A'.vf.lf s := by
  cases s with
  | process i env e => simp only [kernelStep, VariantSilence.leds_u h.1.1 i]
  | _ => rfl

theorem rapply_ku {keys : List Nat} {g : Guards} {lcfg : Config} {r : Rules} {A A' : RFed} (h : KUEq A A')
    (s : Federation.Step) (lab : Option Nat) : KUEq (rapply keys g lcfg r A s lab) (rapply keys g lcfg r A' s lab) := by
  obtain ⟨hr, hcl, hk⟩ := h
  have hr' := RungSilence.rapply_u (keys := keys) (g := g) (cfg := lcfg) (r := r) hr s lab
  have hks := kernelStep_u (g := g) (lcfg := lcfg) hr s
  refine ⟨hr', fun j => ?_, fun j => ?_⟩
  · simp only [rapply, clawHist_cons, hks, hcl j]
    split
    · simp only [clawReg, VariantSilence.cands_u hr.1.1 j]
    · rfl
  · rw [keptAt_rapply, keptAt_rapply, hks]
    cases hact : Federation.actor (kernelStep g lcfg A'.vf.lf s) with
    | none => exact hk j
    | some x =>
      obtain ⟨k, env, e⟩ := x
      simp only
      split
      · rename_i hkj
        subst hkj
        have harr : Federation.arrival (A.vf.lf.fed.worlds k, env, e) =
            Federation.arrival (A'.vf.lf.fed.worlds k, env, e) := by
          cases e with
          | receivePartial m q s cid =>
            obtain ⟨u, hu⟩ := VariantSilence.node_u hr.1.1 k
            have hn : SameNode r (A.vf.lf.fed.worlds k).node (A'.vf.lf.fed.worlds k).node := by
              rw [hu]; exact sameNode_u r _ u
            simp only [Federation.arrival, storable_same hn]
          | _ => rfl
        rw [hk k, harr]
        congr 1
        funext q
        rw [VariantSilence.cands_u hr'.1.1 k]
      · exact hk j

theorem robserve_ku {A A' : RFed} (h : KUEq A A') (i : Nat) (b : Backend) : KUEq (robserve A i b) (robserve A' i b) :=
  ⟨RungSilence.robserve_u h.1 i b, h.2.1, h.2.2⟩

theorem kobsBy_u (kr : KernelRead) (g : Guards) (lcfg : Config) (kc : RungAssembly.Cfg) (r : Rules) {A A' : RFed}
    (h : KUEq A A') (s : Federation.Step) : kobsBy kr kc r A s = kobsBy kr kc r A' s := by
  cases s with
  | process i env e =>
    obtain ⟨u, hu⟩ := VariantSilence.node_u h.1.1.1 i
    have hs : KSame r A A' i :=
      ⟨by rw [hu]; exact sameNode_u r _ u, congrFun h.1.2.1 i, h.1.2.2 i, h.2.1 i, h.2.2 i, congrFun h.1.1.2.2 i⟩
    refine kobs_same kr kc r hs ?_ ?_
    · intro cid he
      subst he
      obtain ⟨v, hv⟩ := h.1.1.1.2.2.2 i
      have heff := (sysStep_u g lcfg r env hv (.send cid)).2
      rw [(sysStep_kernel g lcfg r env (A.vf.lf.sys i) (.send cid)).2,
        (sysStep_kernel g lcfg r env (A'.vf.lf.sys i) (.send cid)).2] at heff
      exact heff
    · intro _
      rw [hu]
      rfl
  | _ => rfl

theorem kwalkBy_u (kr : KernelRead) (mk : Marker) (g : Guards) (lcfg : Config) (r : Rules) (kc : RungAssembly.Cfg)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) :
    ∀ (sched : List RIn) (A B A' B' : RFed), KUEq A A' → KUEq B B' →
      kwalkBy kr mk g lcfg r kc honest peers keys tbls₀ tbls₁ A B sched =
        kwalkBy kr mk g lcfg r kc honest peers keys tbls₀ tbls₁ A' B' sched := by
  intro sched
  induction sched with
  | nil => intros; rfl
  | cons x rest ih =>
    intro A B A' B' ha hb
    cases x with
    | observe i b =>
      simp only [kwalkBy, ih _ _ _ _ (robserve_ku ha i b) (robserve_ku hb i b)]
    | step p h =>
      obtain ⟨_, adA, inA, _⟩ := lapply_u (mk := mk) (g := g) (cfg := lcfg) (r := r) (honest := honest)
        (peers := peers) ha.1.1.1 (p.step tbls₀)
      obtain ⟨_, _, inB, _⟩ := lapply_u (mk := mk) (g := g) (cfg := lcfg) (r := r) (honest := honest)
        (peers := peers) hb.1.1.1 (p.step tbls₁)
      simp only [kwalkBy, koBy, adA, inA, inB,
        RungSilence.robsBy_u .computed (mk := mk) (g := g) (cfg := lcfg) (lc := kc.lc) (peers := peers) ha.1,
        RungSilence.robsBy_u .computed (mk := mk) (g := g) (cfg := lcfg) (lc := kc.lc) (peers := peers) hb.1,
        kobsBy_u kr g lcfg kc r ha, kobsBy_u kr g lcfg kc r hb,
        ih _ _ _ _ (rapply_ku (g := g) (lcfg := lcfg) ha _ _) (rapply_ku (g := g) (lcfg := lcfg) hb _ _)]

theorem initU_ku (F : LFed) (ob : Nat → Option Backend) : KUEq (RFed.init F ob) (RungSilence.initU F ob) :=
  ⟨RungSilence.initU_u F ob, fun _ => rfl, fun _ => rfl⟩

/-- **`kfed_silence` from every initial state the federation admits with its sweep flags clear**, nothing sent, nothing
kept, no history, and any backend readings at the start, the same in both runs. -/
@[req "DUR-1"]
theorem kfed_silence_fresh {mk : Marker} (hg : mk = .committed) {g : Guards} {lcfg : Config} (kc : RungAssembly.Cfg)
    {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic) (hr : r.registration = .preserve)
    (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet) (honest peers keys : List Nat)
    (tbls₀ tbls₁ : Nat → Enrolment) (F : LFed) (hf : Federation.Fresh honest F.fed)
    (hs : ∀ i ∈ honest, (F.fed.worlds i).node.sweepActive = false) (ob : Nat → Option Backend) :
    ∀ (sched : List RIn),
      ∀ y ∈ kwalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ (RFed.init F ob) (RFed.init F ob) sched, y.1 = y.2 := by
  intro sched y hy
  rw [kwalk, kwalkBy_u .computed mk g lcfg r kc honest peers keys tbls₀ tbls₁ sched _ _ _ _ (initU_ku F ob)
    (initU_ku F ob)] at hy
  have hinv := VariantSilence.initU_inv (r := r) F hf hs
  exact kfed_silence hg kc ht hd hr hcl hdr honest peers keys tbls₀ tbls₁ sched _ _ (kcoupled_refl r honest _) hinv
    hinv y hy

/-! ## An adaptive observer -/

/-- An observer of this walk: its next input is a function of its own run's `KO` history alone. -/
structure KObserver where
  next : List KO → Option RIn

/-- The walk against an observer: each run's observer reads its own run's history. -/
def kawalk (mk : Marker) (g : Guards) (lcfg : Config) (r : Rules) (kc : RungAssembly.Cfg)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) (σ : KObserver) :
    Nat → RFed → RFed → List KO → List KO → List (KO × KO)
  | 0, _, _, _, _ => []
  | n + 1, A, B, hA, hB =>
    match σ.next hA, σ.next hB with
    | some (.observe i b), some (.observe i' b') =>
      (⟨.observed i b, none⟩, ⟨.observed i' b', none⟩) ::
        kawalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ σ n (robserve A i b) (robserve B i' b')
          (hA ++ [⟨.observed i b, none⟩]) (hB ++ [⟨.observed i' b', none⟩])
    | some (.step p h), some (.step q h') =>
      if Federation.admits honest A.vf.lf.fed (p.step tbls₀) && inside r A.vf.lf (p.step tbls₀) &&
          inside r B.vf.lf (q.step tbls₁) then
        (koBy .computed mk g lcfg r kc peers keys A (p.step tbls₀) h,
            koBy .computed mk g lcfg r kc peers keys B (q.step tbls₁) h') ::
          kawalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ σ n (rapply keys g lcfg r A (p.step tbls₀) h)
            (rapply keys g lcfg r B (q.step tbls₁) h')
            (hA ++ [koBy .computed mk g lcfg r kc peers keys A (p.step tbls₀) h])
            (hB ++ [koBy .computed mk g lcfg r kc peers keys B (q.step tbls₁) h'])
      else []
    | _, _ => []

/-- The schedule an observer selects in one run, at most `n` inputs. -/
def kplay (mk : Marker) (g : Guards) (lcfg : Config) (r : Rules) (kc : RungAssembly.Cfg) (peers keys : List Nat)
    (tbls : Nat → Enrolment) (σ : KObserver) : Nat → RFed → List KO → List RIn
  | 0, _, _ => []
  | n + 1, F, h =>
    match σ.next h with
    | none => []
    | some (.observe i b) => .observe i b :: kplay mk g lcfg r kc peers keys tbls σ n (robserve F i b)
        (h ++ [⟨.observed i b, none⟩])
    | some (.step p l) => .step p l :: kplay mk g lcfg r kc peers keys tbls σ n (rapply keys g lcfg r F (p.step tbls) l)
        (h ++ [koBy .computed mk g lcfg r kc peers keys F (p.step tbls) l])

/-- **Equal histories, the same input**, as `FedSilence.awalk_walk` states it. No rule premise is taken. -/
theorem kawalk_kwalk (mk : Marker) (g : Guards) (lcfg : Config) (r : Rules) (kc : RungAssembly.Cfg)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) (σ : KObserver) :
    ∀ (n : Nat) (A B : RFed) (h : List KO),
      (∀ y ∈ kwalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ A B
          (kplay mk g lcfg r kc peers keys tbls₀ σ n A h), y.1 = y.2) →
      kawalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ σ n A B h h =
        kwalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ A B (kplay mk g lcfg r kc peers keys tbls₀ σ n A h) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro A B h heq
    cases hσ : σ.next h with
    | none => simp only [kawalk, kplay, hσ, kwalk, kwalkBy]
    | some x =>
      cases x with
      | observe i b =>
        simp only [kplay, hσ, kwalk, kwalkBy, List.mem_cons, forall_eq_or_imp] at heq ⊢
        simp only [kawalk, hσ]
        rw [ih _ _ _ heq.2]
        rfl
      | step p l =>
        simp only [kplay, hσ] at heq ⊢
        simp only [kawalk, hσ]
        simp only [kwalk, kwalkBy] at heq ⊢
        split
        · rename_i hguard
          simp only [hguard, if_true, List.mem_cons, forall_eq_or_imp] at heq
          obtain ⟨hhead, htail⟩ := heq
          rw [← hhead, ih _ _ _ htail]
          rfl
        · rfl

/-- **SILENCE over the receipt, rung-release and kernel package and send steps against an adaptive observer**, as
`FedSilence.fed_silence_adaptive` states it: the observer reads its own run's `KO` history and nothing else. -/
@[req "DUR-1"]
theorem kfed_silence_adaptive {mk : Marker} (hg : mk = .committed) {g : Guards} {lcfg : Config}
    (kc : RungAssembly.Cfg) {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic)
    (hr : r.registration = .preserve) (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) (σ : KObserver) :
    ∀ (n : Nat) (A B : RFed) (h : List KO), KCoupled r honest A B → FInv r honest A.vf.lf → FInv r honest B.vf.lf →
      kawalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ σ n A B h h =
          kwalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ A B (kplay mk g lcfg r kc peers keys tbls₀ σ n A h) ∧
        ∀ y ∈ kawalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ σ n A B h h, y.1 = y.2 := by
  intro n A B h hc hia hib
  have hw := kfed_silence (g := g) (lcfg := lcfg) hg kc ht hd hr hcl hdr honest peers keys tbls₀ tbls₁
    (kplay mk g lcfg r kc peers keys tbls₀ σ n A h) A B hc hia hib
  have he := kawalk_kwalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ σ n A B h hw
  exact ⟨he, he ▸ hw⟩

/-- **`kfed_silence_adaptive` from every initial state the federation admits with its sweep flags clear**, with an
observer that has seen nothing, nothing sent, nothing kept, no history, and any backend readings at the start, the same
in both runs. -/
@[req "DUR-1"]
theorem kfed_silence_adaptive_fresh {mk : Marker} (hg : mk = .committed) {g : Guards} {lcfg : Config}
    (kc : RungAssembly.Cfg) {r : Rules} (ht : r.traversal = .always) (hd : r.dynamics = .dynamic)
    (hr : r.registration = .preserve) (hcl : r.closeTime = .ratchet) (hdr : r.driverTime = .ratchet)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) (F : LFed) (hf : Federation.Fresh honest F.fed)
    (hs : ∀ i ∈ honest, (F.fed.worlds i).node.sweepActive = false) (ob : Nat → Option Backend) (σ : KObserver) :
    ∀ n : Nat,
      kawalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ σ n (RFed.init F ob) (RFed.init F ob) [] [] =
          kwalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ (RFed.init F ob) (RFed.init F ob)
            (kplay mk g lcfg r kc peers keys tbls₀ σ n (RFed.init F ob) []) ∧
        ∀ y ∈ kawalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ σ n (RFed.init F ob) (RFed.init F ob) [] [],
          y.1 = y.2 := by
  intro n
  have hw := kfed_silence_fresh (g := g) (lcfg := lcfg) hg kc ht hd hr hcl hdr honest peers keys tbls₀ tbls₁ F hf hs
    ob (kplay mk g lcfg r kc peers keys tbls₀ σ n (RFed.init F ob) [])
  have he := kawalk_kwalk mk g lcfg r kc honest peers keys tbls₀ tbls₁ σ n (RFed.init F ob) (RFed.init F ob) [] hw
  exact ⟨he, he ▸ hw⟩

/-! ## The earlier domain -/

/-- **Section 37's walk is this walk's `RObs` part, on every schedule**: the same stop and the same `RungSilence.RObs`
at every input, under every read. No rule premise is taken. -/
@[req "DUR-1"]
theorem kwalk_rwalk (kr : KernelRead) (mk : Marker) (g : Guards) (lcfg : Config) (r : Rules) (kc : RungAssembly.Cfg)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) :
    ∀ (sched : List RIn) (A B : RFed),
      (kwalkBy kr mk g lcfg r kc honest peers keys tbls₀ tbls₁ A B sched).map (fun y => (y.1.rung, y.2.rung)) =
        rwalk mk g lcfg r kc.lc honest peers keys tbls₀ tbls₁ A B sched := by
  intro sched
  induction sched with
  | nil => intros; rfl
  | cons x rest ih =>
    intro A B
    cases x with
    | observe i b =>
      simp only [kwalkBy, rwalk, rwalkBy, List.map_cons] at ih ⊢
      rw [ih]
    | step p h =>
      simp only [kwalkBy, rwalk, rwalkBy] at ih ⊢
      split
      · simp only [List.map_cons, koBy, ih]
      · rfl

/-- A schedule input that is a kernel package step or a kernel send in a family. -/
def kernelIn (tbls : Nat → Enrolment) : RIn → Bool
  | .step p _ => isPackage (p.step tbls) || isSend (p.step tbls)
  | .observe _ _ => false

theorem isPackage_pstep (p : PStep) (tbls₀ tbls₁ : Nat → Enrolment) :
    isPackage (p.step tbls₀) = isPackage (p.step tbls₁) := by
  cases p with
  | input i env x => cases x <;> rfl
  | net s => rfl

theorem isSend_pstep (p : PStep) (tbls₀ tbls₁ : Nat → Enrolment) : isSend (p.step tbls₀) = isSend (p.step tbls₁) := by
  cases p with
  | input i env x => cases x <;> rfl
  | net s => rfl

/-- **With no kernel package step and no kernel send, this walk is section 37's walk**, with no kernel part. No rule
premise is taken. -/
theorem kwalk_nokernel (kr : KernelRead) (mk : Marker) (g : Guards) (lcfg : Config) (r : Rules) (kc : RungAssembly.Cfg)
    (honest peers keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) :
    ∀ (sched : List RIn) (A B : RFed), (∀ x ∈ sched, kernelIn tbls₀ x = false) →
      kwalkBy kr mk g lcfg r kc honest peers keys tbls₀ tbls₁ A B sched =
        (rwalk mk g lcfg r kc.lc honest peers keys tbls₀ tbls₁ A B sched).map
          fun y => ((⟨y.1, none⟩ : KO), (⟨y.2, none⟩ : KO)) := by
  intro sched
  induction sched with
  | nil => intros; rfl
  | cons x rest ih =>
    intro A B hn
    simp only [List.mem_cons, forall_eq_or_imp] at hn
    cases x with
    | observe i b =>
      simp only [kwalkBy, rwalk, rwalkBy, List.map_cons] at ih ⊢
      rw [ih _ _ hn.2]
    | step p h =>
      have hk : isPackage (p.step tbls₀) = false ∧ isSend (p.step tbls₀) = false := by
        simpa [kernelIn] using hn.1
      have hk₁ : isPackage (p.step tbls₁) = false ∧ isSend (p.step tbls₁) = false := by
        rw [← isPackage_pstep p tbls₀ tbls₁, ← isSend_pstep p tbls₀ tbls₁]
        exact hk
      simp only [kwalkBy, rwalk, rwalkBy] at ih ⊢
      split
      · simp only [List.map_cons, koBy, kobsBy_none hk.1 hk.2, kobsBy_none hk₁.1 hk₁.2, ih _ _ hn.2]
      · rfl

/-! ## The run -/

theorem check_congr (cfg : Sweep.Cfg) {sa sb : Sweep.State} {Ta Tb : Sweep.Trace} (hf : sa.fed = sb.fed)
    (ho : sa.obs = sb.obs) (ht : Sweep.fedTrace Ta = Sweep.fedTrace Tb) (i : Nat) (c : Cand) :
    Sweep.check cfg sa Ta i c = Sweep.check cfg sb Tb i c := by
  simp only [Sweep.check, Sweep.authorizedAt, hf, ho, ht]

theorem assemblyOk_congr (cfg : Sweep.Cfg) {sa sb : Sweep.State} {Ta Tb : Sweep.Trace} (hf : sa.fed = sb.fed)
    (ho : sa.obs = sb.obs) (ht : Sweep.fedTrace Ta = Sweep.fedTrace Tb) (s : Federation.Step) :
    Sweep.assemblyOk cfg sa Ta s = Sweep.assemblyOk cfg sb Tb s := by
  cases s with
  | process i env e =>
    cases e with
    | packageAccepted cid =>
      simp only [Sweep.assemblyOk, check_congr cfg hf ho ht, hf]
    | _ => rfl
  | _ => rfl

theorem candOk_congr (kc : RungAssembly.Cfg) {sa sb : ReceiptLifecycle.State} {La Lb : ClassAssembly.LTrace} {i : Nat}
    (hf : sa.ls.cs.sw.fed = sb.ls.cs.sw.fed) (ho : sa.ls.cs.sw.obs = sb.ls.cs.sw.obs)
    (hh : ReceiptLifecycle.heldAt sa i = ReceiptLifecycle.heldAt sb i)
    (ht : Sweep.fedTrace (ClassAssembly.sweepT La) = Sweep.fedTrace (ClassAssembly.sweepT Lb)) (c : Cand) :
    ReceiptLifecycle.candOk kc sa La i c = ReceiptLifecycle.candOk kc sb Lb i c := by
  simp only [ReceiptLifecycle.candOk, ReceiptLifecycle.finalAt, ClassAssembly.readAt, RungRelease.readAt, Ladder.readOf,
    Sweep.authorizedAt, Assembly.clawTxsAt, hf, ho, hh, ht]

theorem guard_congr (kc : RungAssembly.Cfg) {sa sb : ReceiptLifecycle.State} {La Lb : ClassAssembly.LTrace}
    (hf : sa.ls.cs.sw.fed = sb.ls.cs.sw.fed) (ho : sa.ls.cs.sw.obs = sb.ls.cs.sw.obs)
    (hh : ∀ i, ReceiptLifecycle.heldAt sa i = ReceiptLifecycle.heldAt sb i)
    (ht : Sweep.fedTrace (ClassAssembly.sweepT La) = Sweep.fedTrace (ClassAssembly.sweepT Lb)) (s : Sweep.Step) :
    ReceiptLifecycle.guard kc sa La s = ReceiptLifecycle.guard kc sb Lb s := by
  cases s with
  | fed s =>
    cases s with
    | process i env e =>
      cases e with
      | packageAccepted cid =>
        simp only [ReceiptLifecycle.guard, candOk_congr kc hf ho (hh i) ht, hf]
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem fedTrace_layer (g : Guards) (lcfg : Config) (st : ReceiptLifecycle.State) (T : ReceiptLifecycle.Trace) :
    Sweep.fedTrace (ClassAssembly.sweepT (histL (ofLayer g lcfg st T))) =
      Sweep.fedTrace (ClassAssembly.sweepT (ReceiptLifecycle.cls g lcfg T)) := by
  rw [fedTrace_histL]
  rfl

/-- **The conjuncts the walk shows are the layer's admission.** At a layer state with its history, at a kernel package
step or a kernel send, `ReceiptLifecycle.admits` is `Federation.admits` with the conjuncts the walk shows at the state
the history reads as (`RungSilence.ofLayer`): the sweep's assembly guard, the release conjunct, the layer's guard, the
chain-view read and the kernel-send guard, each read where the layer reads it. -/
@[req "SPN-39"]
theorem admits_kernel (kc : RungAssembly.Cfg) (g : Guards) (lcfg : Config) (r : Rules) (honest : List Nat)
    (st : ReceiptLifecycle.State) (T : ReceiptLifecycle.Trace) (s : Federation.Step)
    (hs : (isPackage s || isSend s) = true) :
    ReceiptLifecycle.admits kc g lcfg r honest st T (.base (.fed s)) =
      (Federation.admits honest st.ls.cs.sw.fed s && conjBy .computed kc (ofLayer g lcfg st T) s) := by
  have hasm := assemblyOk_congr kc.lc.pre.sweep (sa := st.ls.cs.sw) (sb := (ofLayer g lcfg st T).sw)
    (Ta := ClassAssembly.sweepT (ReceiptLifecycle.cls g lcfg T)) (Tb := (ofLayer g lcfg st T).T) rfl rfl
    (by simp only [ofLayer, RFed.T, Sweep.fedTrace_lift]) s
  have hgd := guard_congr kc (sa := st) (sb := layerOf (ofLayer g lcfg st T)) (La := ReceiptLifecycle.cls g lcfg T)
    (Lb := histL (ofLayer g lcfg st T)) rfl rfl (fun _ => rfl) (fedTrace_layer g lcfg st T).symm (.fed s)
  cases s with
  | process i env e =>
    cases e with
    | packageAccepted cid =>
      simp only [ReceiptLifecycle.admits, ReceiptLifecycle.mapStep, kernelStep, kernelEvent, LadderRelease.admits,
        Sweep.admits, conjBy, guardBy, sendBy, hasm, hgd, computed_beq_package, computed_beq_send, Bool.false_and,
        Bool.not_false, Bool.and_true, Bool.and_assoc]
      rfl
    | send cid =>
      simp only [ReceiptLifecycle.admits, ReceiptLifecycle.mapStep, kernelStep, kernelEvent, LadderRelease.admits,
        Sweep.admits, conjBy, guardBy, sendBy, hasm, hgd, computed_beq_package, computed_beq_send, Bool.false_and,
        Bool.not_false, Bool.and_true, Bool.and_assoc]
      rfl
    | _ => simp [isPackage, isSend] at hs
  | _ => simp [isPackage, isSend] at hs

/-- **The decisions the walk shows are the layer's.** At a layer state with its history, each resident's decisions at a
package step of node `i`, read at the state the history reads as, are the layer's `ReceiptLifecycle.candOk` and the
sweep's `Sweep.check` there. -/
theorem checks_layer (kc : RungAssembly.Cfg) (g : Guards) (lcfg : Config) (st : ReceiptLifecycle.State)
    (T : ReceiptLifecycle.Trace) (i cid : Nat) :
    residentChecks kc (ofLayer g lcfg st T) i cid =
      (st.ls.cs.sw.fed.worlds i).node.cands.filterMap fun c =>
        if c.id == cid then
          some (c.isEscape, ReceiptLifecycle.candOk kc st (ReceiptLifecycle.cls g lcfg T) i c,
            if c.isEscape then
              some (Sweep.check kc.lc.pre.sweep st.ls.cs.sw (ClassAssembly.sweepT (ReceiptLifecycle.cls g lcfg T)) i c)
            else none)
        else none := by
  unfold residentChecks candOkAt sweepCheckAt
  have hc : ∀ c, ReceiptLifecycle.candOk kc (layerOf (ofLayer g lcfg st T)) (histL (ofLayer g lcfg st T)) i c =
      ReceiptLifecycle.candOk kc st (ReceiptLifecycle.cls g lcfg T) i c :=
    candOk_congr kc rfl rfl rfl (fedTrace_layer g lcfg st T)
  have hk : ∀ c, Sweep.check kc.lc.pre.sweep (ofLayer g lcfg st T).sw (ofLayer g lcfg st T).T i c =
      Sweep.check kc.lc.pre.sweep st.ls.cs.sw (ClassAssembly.sweepT (ReceiptLifecycle.cls g lcfg T)) i c :=
    check_congr kc.lc.pre.sweep rfl rfl (by simp only [ofLayer, RFed.T, Sweep.fedTrace_lift]) i
  simp only [hc, hk]
  rfl

/-- One family's run of a schedule through the walk's step and reading, with no stop: the states the walk reaches in
that family, input by input, while it takes them. -/
def runIn (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (tbls : Nat → Enrolment) :
    RFed → List RIn → RFed
  | R, [] => R
  | R, .observe i b :: rest => runIn keys g lcfg r tbls (robserve R i b) rest
  | R, .step p h :: rest => runIn keys g lcfg r tbls (rapply keys g lcfg r R (p.step tbls) h) rest

/-- A schedule of one family as the layer's steps, each reading as an observe step, each with the schedule's label. -/
def layerIn (tbls : Nat → Enrolment) : List RIn → List (RungAssembly.Step × Option (Option Nat))
  | [] => []
  | .observe i b :: rest => (.base (.observe i b), some none) :: layerIn tbls rest
  | .step p h :: rest => (.base (.fed (p.step tbls)), some h) :: layerIn tbls rest

/-- **Along a schedule, the walk's states in a family are the layer's run of it.** From a layer state with its history,
running a schedule through the walk's step and reading leaves the layer's state and history after the same schedule
(`ReceiptLifecycle.record`), read as a walk state, with the walk's receivers' keys. From an execution of the layer,
with the configuration's keys, where the schedule is legal from there, that run is an execution
(`KernelSilence.runIn_execution`), so each kernel part the walk shows on it is the layer's admission conjuncts beyond
`Federation.admits`, its decisions and its submission entry at the layer's state (`KernelSilence.admits_kernel`,
`KernelSilence.checks_layer`, `KernelSilence.sentAt_layer`). Past a step the layer refuses, the walk's states are those
of a run that took the step, not of an execution. -/
theorem runIn_layer (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (tbls : Nat → Enrolment) :
    ∀ (sched : List RIn) (st : ReceiptLifecycle.State) (T : ReceiptLifecycle.Trace),
      runIn keys g lcfg r tbls (ofLayer g lcfg st T) sched =
        ofLayer g lcfg (ReceiptLifecycle.record keys g lcfg r T st (layerIn tbls sched)).2
          (ReceiptLifecycle.record keys g lcfg r T st (layerIn tbls sched)).1 := by
  intro sched
  induction sched with
  | nil => intros; rfl
  | cons x rest ih =>
    intro st T
    cases x with
    | observe i b =>
      simp only [runIn, layerIn, ReceiptLifecycle.record, ReceiptLifecycle.labelOf]
      rw [RungSilence.robserve_layer keys g lcfg r st T i b none]
      exact ih _ _
    | step p h =>
      simp only [runIn, layerIn, ReceiptLifecycle.record, ReceiptLifecycle.labelOf]
      rw [RungSilence.rapply_layer keys g lcfg r st T (p.step tbls) h]
      exact ih _ _

/-- **From an execution of the layer, along a schedule legal there, the walk's states are an execution's.** With the
configuration's keys as the walk's receivers' keys, running a schedule through the walk's step and reading from a
reachable layer state, its history and its state read as a walk state, leaves the state of a `ReceiptLifecycle.Execution`
read the same way, wherever the schedule is legal on the layer from there. -/
theorem runIn_execution {kc : RungAssembly.Cfg} {g : Guards} {lcfg : Config} {r : Rules} {honest : List Nat}
    {T : ReceiptLifecycle.Trace} {st : ReceiptLifecycle.State} (hx : ReceiptLifecycle.Execution kc g lcfg r honest T st)
    (tbls : Nat → Enrolment) (sched : List RIn)
    (hl : ReceiptLifecycle.legal kc g lcfg r honest T st (layerIn tbls sched) = true) :
    ∃ T' st', ReceiptLifecycle.Execution kc g lcfg r honest T' st' ∧
      runIn kc.lc.pre.sweep.keys g lcfg r tbls (ofLayer g lcfg st T) sched = ofLayer g lcfg st' T' :=
  ⟨_, _, ReceiptLifecycle.execution_of_legal hx hl, runIn_layer kc.lc.pre.sweep.keys g lcfg r tbls sched st T⟩

/-- **Every state pair the walk reaches is the two families' runs of one prefix of the schedule.** No rule premise is
taken. -/
theorem rreach_runIn (g : Guards) (lcfg : Config) (r : Rules) (honest keys : List Nat) (tbls₀ tbls₁ : Nat → Enrolment) :
    ∀ (sched : List RIn) (A B : RFed), ∀ y ∈ rreach g lcfg r honest keys tbls₀ tbls₁ A B sched,
      ∃ n, y = (runIn keys g lcfg r tbls₀ A (sched.take n), runIn keys g lcfg r tbls₁ B (sched.take n)) := by
  intro sched
  induction sched with
  | nil => intro A B y hy; cases hy
  | cons x rest ih =>
    intro A B y hy
    cases x with
    | observe i b =>
      simp only [rreach] at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨1, rfl⟩
      · obtain ⟨n, rfl⟩ := ih _ _ y hy
        exact ⟨n + 1, rfl⟩
    | step p h =>
      simp only [rreach] at hy
      split at hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨1, rfl⟩
        · obtain ⟨n, rfl⟩ := ih _ _ y hy
          exact ⟨n + 1, rfl⟩
      · cases hy

/-- The submission entry the walk shows is the layer's, by definition. -/
theorem sentAt_layer (r : Rules) (g : Guards) (lcfg : Config) (st : ReceiptLifecycle.State)
    (T : ReceiptLifecycle.Trace) (s : Sweep.Step) :
    Lifecycle.sentAt r (ofLayer g lcfg st T).sw s = Lifecycle.sentAt r st.ls.cs.sw s := rfl

end BtcPolicy.KernelSilence
