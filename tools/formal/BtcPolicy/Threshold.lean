import BtcPolicy.Lifecycle
import BtcPolicy.RungIngress
/-! The system law "threshold safety" on the lifecycle run (`BtcPolicy.Lifecycle`), composed from results that
already hold there. The law, in the wording accepted under the panel rule: while fewer than `t` nodes have ever had
their key copied or been compromised, no transaction with a destination output outside the vault and escape
descriptors has valid signatures from `t` distinct nodes on every input among the partials honest nodes have let
leave them and those made with copied keys, and no honest node submits it, unless some honest node opened that
transaction, under some commitment, by a normal-PIN holder decision on a request it accepted or replayed as
accepted. `docs/research/proof-boundaries.md` section 36 says what is carried and what is not.

**The target.** A member `m` read under the check context `ctx`, its transaction `Ingress.tx ctx m` and that
transaction's input-0 message. Its scope is `Threshold.InScope`: hot-class or unclassed. By `Classification.classify`
a member has a destination output outside the vault and escape descriptors exactly when its class is one of those
two: refresh-class is vault change alone and escape-class is escape outputs alone. That correspondence is
`classify`'s definition and is not restated as a theorem here.

**What is proved.** Over every federation execution whose acceptances and claw-backs are checked
(`RungIngress.CheckedTrace`), with one check context and a collision-free transaction identity:
`Threshold.binding` derives `Federation.HotBinding` for a target in scope, `RungIngress.hot_binding`'s binding widened
from the hot class to the unclassed one; `Threshold.unclassed_unopened` has no honest node open an unclassed target;
`Threshold.no_quorum` has no list of signatures drawn from the partial inventory reach `t` signers on every input of the
target, given fewer than `t` extracted keys and no honest normal opening. Over every run of the lifecycle layer:
`Threshold.submitted_opened` has every submission of a target in scope made by an honest node, the target hot, and a
normal opening of its message in that node's projected history; `Threshold.law` is the law as one theorem.

**What stays supplied.** The two rule values the composed theorems read (`Kernel.RefusedOpening.acceptedOnly`,
`Kernel.Reauth.beforeSend`), checked ingress with one context, the collision-free identity, the frame's well-formedness,
the scope, the threshold `n.t` and the bound on the extracted set, and, for a hot target, the absence of a normal
opening at every honest node, which is the law's exception. A node outside the honest list has an empty projection
(`Threshold.project_outside`), so that absence covers every signer outside the extracted set
(`Threshold.noNormal_of_noOpen`).

**Exhibit-facing parameters.** `Threshold.Counted` and `Threshold.Scope` hold the law's two readings that a control
can flip: the partial inventory as the set counted, and hot-or-unclassed as the scope. Each has one deliberately broken
twin, not a historical value and not current behaviour, that exists so that a control fails: counting one honest
node's possession, and widening the scope to escape-class transactions. The general theorems read neither; the
corollaries `Threshold.counted_no_quorum` and `Threshold.inScope_of` take the current value as a premise. -/

namespace BtcPolicy.Threshold
open BtcPolicy.Kernel
open BtcPolicy.Ingress (Ctx Member tx classOf Classed)
open BtcPolicy.Federation (Fed)

/-- The federation trace under a lifecycle run. -/
def fedOf (T : Lifecycle.Trace) : Federation.Trace := Sweep.fedTrace (ClassAssembly.sweepT (Lifecycle.toL T))

/-- The run's federation execution (`Lifecycle.to_ladder`, `LadderRelease.to_sweep`, `Sweep.fed_execution`). -/
theorem fed_exec {cfg : RungAssembly.Cfg} {r : Rules} {honest : List Nat} {T : Lifecycle.Trace}
    {st : Lifecycle.State} (hx : Lifecycle.Execution cfg r honest T st) :
    Federation.Execution r honest (fedOf T) st.cs.sw.fed :=
  Sweep.fed_execution (LadderRelease.to_sweep (Lifecycle.to_ladder hx))

/-- No honest node opened the message by a normal-PIN holder decision, under any commitment. -/
def NoOpen (r : Rules) (honest : List Nat) (t : Federation.Trace) (msg : Sighash) : Prop :=
  ∀ i ∈ honest, ∀ cid, ¬ NormalRelease r (Federation.project i t) i msg cid

/-- The law's scope for a checked member: hot-class or unclassed. -/
def InScope (ctx : Ctx) (m : Member) : Prop := classOf ctx m = some .hot ∨ classOf ctx m = none

/-! ## A decidable reading of a normal opening -/

/-- One frame's normal opening of the message, as a Boolean: `Kernel.NormalOpening` with the candidate searched. -/
def openingAt (r : Rules) (f : World × Env × Event) (self : Nat) (msg : Sighash) : Bool :=
  match f.2.2 with
  | .receipt cid sender =>
    match f.1.node.carriers.find? (·.cid == cid) with
    | some k =>
      f.2.1.mono.before k.D && f.2.1.eff.before k.E && commits f.2.1 f.1.node cid sender &&
        f.1.node.id == self && !f.1.node.armed && k.accepted && k.mayOpen && !k.duress &&
        !pairDuress r f.1.node { k with relaySenders := addSender f.1.node.id k.relaySenders sender } &&
        f.1.node.cands.any fun c => !c.quorum && opens k c.id && sighash c.tx 0 == msg
    | none => false
  | _ => false

/-- Some frame of the history opens the message normally. -/
def opened (r : Rules) (h : History) (self : Nat) (msg : Sighash) : Bool := h.any fun f => openingAt r f self msg

theorem openingAt_iff {r : Rules} {f : World × Env × Event} {self : Nat} {msg : Sighash} :
    openingAt r f self msg = true ↔ ∃ cid, NormalOpening r f self msg cid := by
  obtain ⟨w, env, e⟩ := f
  constructor
  · intro h
    cases e with
    | receipt cid sender =>
      simp only [openingAt] at h
      split at h
      · rename_i k hk
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.any_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, c, hc, ⟨hq, ho⟩, hm⟩ := h
        exact ⟨c.id, cid, sender, k, c, rfl, hk, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hq, ho, hm, rfl⟩
      · cases h
    | _ => simp [openingAt] at h
  · rintro ⟨cid, cid', snd, k, c, he, hk, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hq, ho, hm, -⟩
    simp only at he
    subst he
    simp only at hk
    simp only [openingAt, hk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.any_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, c, hc, ⟨hq, ho⟩, hm⟩

theorem opened_iff {r : Rules} {h : History} {self : Nat} {msg : Sighash} :
    opened r h self msg = true ↔ ∃ cid, NormalRelease r h self msg cid := by
  simp only [opened, List.any_eq_true, openingAt_iff, NormalRelease]
  constructor
  · rintro ⟨f, hf, cid, ho⟩
    exact ⟨cid, f, hf, ho⟩
  · rintro ⟨cid, f, hf, ho⟩
    exact ⟨f, hf, cid, ho⟩

/-- `NoOpen` from a finite check over the honest nodes' projections. -/
theorem noOpen_of_check {r : Rules} {honest : List Nat} {t : Federation.Trace} {msg : Sighash}
    (h : (honest.all fun i => !opened r (Federation.project i t) i msg) = true) : NoOpen r honest t msg := by
  intro i hi cid hn
  have hc := List.all_eq_true.1 h i hi
  rw [opened_iff.2 ⟨cid, hn⟩] at hc
  cases hc

/-! ## Helpers -/

/-- One identity is one transaction, so one class: under a collision-free transaction identity, two well-formed
members whose transactions share an id have the same class (`RungIngress.hot_binding`'s step, for any class). -/
theorem class_eq {ctx : Ctx} (hid : ∀ a b, ctx.txId a = ctx.txId b → a = b) {m m' : Member}
    (hw : m.frame.WF) (hw' : m'.frame.WF) (h : (tx ctx m).id = (tx ctx m').id) :
    classOf ctx m = classOf ctx m' := by
  simp only [Ingress.tx] at h
  have hf := Encode.encode_injective _ _ hw hw' (hid _ _ h)
  have ho : m.psbt.txOutputs = m'.psbt.txOutputs := by
    simp only [Ingress.Member.frame, Encode.Commitment.mk.injEq] at hf
    exact hf.2.2.2.2.1
  simp only [classOf, Ingress.outputs, Evaluate.outputs, ho]

theorem actor_honest {honest : List Nat} {f : Fed} {s : Federation.Step} (ha : Federation.admits honest f s = true)
    {j : Nat} {env : Env} {e : Event} (hs : Federation.actor s = some (j, env, e)) : j ∈ honest := by
  cases s with
  | process i env' e' =>
    simp only [Federation.actor, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -, -⟩ := hs
    simp only [Federation.admits, Bool.and_eq_true, List.contains_iff_mem] at ha
    first | exact ha.1 | exact ha
  | deliver i env' m =>
    simp only [Federation.actor, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -, -⟩ := hs
    simp only [Federation.admits, Bool.and_eq_true, List.contains_iff_mem] at ha
    first | exact ha.1 | exact ha
  | deliverPartial i env' x =>
    simp only [Federation.actor, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -, -⟩ := hs
    simp only [Federation.admits, Bool.and_eq_true, List.contains_iff_mem] at ha
    first | exact ha.1 | exact ha
  | _ => simp [Federation.actor] at hs

/-- A node outside the honest list takes no kernel step, so its projection is empty. -/
theorem project_outside {r : Rules} {honest : List Nat} {t : Federation.Trace} {f : Fed}
    (hx : Federation.Execution r honest t f) {i : Nat} (hi : i ∉ honest) : Federation.project i t = [] := by
  induction hx with
  | init f h => rfl
  | @next t f s ha hx ih =>
    cases hact : Federation.actor s with
    | none => simp [Federation.project, hact, ih]
    | some x =>
      obtain ⟨j, env, e⟩ := x
      have hj : j ≠ i := fun h => hi (h ▸ actor_honest ha hact)
      simp [Federation.project, hact, hj, ih]

theorem project_append (i : Nat) : ∀ (a b : Federation.Trace),
    Federation.project i (a ++ b) = Federation.project i a ++ Federation.project i b
  | [], _ => rfl
  | (g, s) :: a, b => by
    cases hact : Federation.actor s with
    | none => simp [Federation.project, hact, project_append i a b]
    | some x =>
      obtain ⟨j, env, e⟩ := x
      by_cases hj : j = i
      · simp [Federation.project, hact, hj, project_append i a b]
      · simp [Federation.project, hact, hj, project_append i a b]

theorem sweepTrace_append : ∀ (a b : RungAssembly.Trace),
    RungAssembly.sweepTrace (a ++ b) = RungAssembly.sweepTrace a ++ RungAssembly.sweepTrace b
  | [], _ => rfl
  | (st, s) :: a, b => by
    cases s <;> simp [RungAssembly.sweepTrace, sweepTrace_append a b]

theorem fedTrace_append : ∀ (a b : Sweep.Trace), Sweep.fedTrace (a ++ b) = Sweep.fedTrace a ++ Sweep.fedTrace b
  | [], _ => rfl
  | (st, s) :: a, b => by
    cases s <;> simp [Sweep.fedTrace, fedTrace_append a b]

theorem fedOf_append (A B : Lifecycle.Trace) :
    fedOf (A ++ B) = Sweep.fedTrace (ClassAssembly.sweepT (Lifecycle.toL A)) ++ fedOf B := by
  simp only [fedOf, ClassAssembly.sweepT, ClassAssembly.forget, Lifecycle.toL, List.map_append,
    sweepTrace_append, fedTrace_append]

/-- A step's prefix of a run has a federation trace that is a suffix of the run's. -/
theorem fedOf_suffix (T₂ T₁ : Lifecycle.Trace) (y : Lifecycle.State × RungAssembly.Step × Option Nat) :
    ∃ P, fedOf (T₂ ++ y :: T₁) = P ++ fedOf T₁ := by
  refine ⟨Sweep.fedTrace (ClassAssembly.sweepT (Lifecycle.toL (T₂ ++ [y]))), ?_⟩
  rw [← fedOf_append, List.append_assoc]
  rfl

theorem checked_suffix {ctx : Ctx} {P t : Federation.Trace} (h : RungIngress.CheckedTrace ctx (P ++ t)) :
    RungIngress.CheckedTrace ctx t :=
  ⟨fun y hy => h.1 y (List.mem_append_right P hy), fun y hy => h.2 y (List.mem_append_right P hy)⟩

theorem normalRelease_append {r : Rules} {P h : History} {self : Nat} {msg : Sighash} {cid : Nat}
    (hp : NormalRelease r h self msg cid) : NormalRelease r (P ++ h) self msg cid := by
  obtain ⟨g, hg, ho⟩ := hp
  exact ⟨g, List.mem_append_right P hg, ho⟩

/-- `NoOpen` covers every signer outside the extracted set: a node outside the honest list has no history. -/
theorem noNormal_of_noOpen {r : Rules} {honest : List Nat} {t : Federation.Trace} {f : Fed}
    (hx : Federation.Execution r honest t f) {msg : Sighash} (h : NoOpen r honest t msg) :
    NoHonestNormalDecision r (fun j => Federation.project j t) f.extracted msg := by
  intro self _ cid hn
  by_cases hs : self ∈ honest
  · exact h self hs cid hn
  · obtain ⟨g, hg, -⟩ := hn
    simp only [project_outside hx hs] at hg
    cases hg

theorem due_quorum {r : Rules} {env : Env} {n : Node} {c : Cand} (h : due r env n c = true) : c.quorum = true := by
  cases hq : c.quorum
  · simp [due, hq] at h
  · rfl

theorem due_unfrozen {r : Rules} {env : Env} {n : Node} {c : Cand} (h : due r env n c = true)
    (hh : c.hot = true) : c.frozen = false := by
  cases hf : c.frozen
  · rfl
  · simp [due, hh, hf] at h

/-! ## The binding, the unclassed target and the signature count, over a checked federation execution -/

/-- **The binding.** `Federation.HotBinding` for the input-0 message of a well-formed member in scope, over a
federation execution checked by `RungIngress.check`, with a collision-free transaction identity: no partial of a signer
outside the extracted set, queued under a non-hot candidate, carries that message. A row on a candidate's base is a
classed resident's, whose class is the target's (`Threshold.class_eq`), so escape-class only if the target is; a row
on a rung above the base is an escape-class member's. Neither is in scope. -/
@[req "DUR-8"]
theorem binding {r : Rules} {honest : List Nat} {t : Federation.Trace} {f : Fed}
    (hx : Federation.Execution r honest t f) {ctx : Ctx} (hc : RungIngress.CheckedTrace ctx t)
    (hid : ∀ a b, ctx.txId a = ctx.txId b → a = b) {m : Member} (hw : m.frame.WF) (hs : InScope ctx m) :
    Federation.HotBinding f (sighash (tx ctx m) 0) := by
  intro x hxm hext hmsg h0
  rcases Federation.part_origin hx hxm with he | ⟨hsg, g, env, e, hm, hq⟩
  · exact absurd he hext
  obtain ⟨c, hcm, hcase⟩ := Ingress.queued_cand hq h0
  obtain ⟨hcl, hrc⟩ := (RungIngress.resident_classed hx hc).2 _ hm x.signer hsg c hcm
  have same (m' : Member) (hw' : m'.frame.WF) (hcmsg : x.msg = sighash (tx ctx m') 0) :
      classOf ctx m = classOf ctx m' := by
    rw [hmsg] at hcmsg
    simp only [sighash, Prod.mk.injEq, and_true] at hcmsg
    exact class_eq hid hw hw' hcmsg
  have notEscape (h : classOf ctx m = some .escape) : False := by
    rcases hs with hs | hs <;> rw [hs] at h <;> cases h
  rcases hcase with ⟨hcmsg, hch⟩ | ⟨g', hg', hgmsg, -⟩
  · obtain ⟨m', hw', htx, hcl'⟩ := hcl
    have hsame := same m' hw' (by rw [← htx]; exact hcmsg)
    rw [hch]
    cases hh : c.hot
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hcl'
      exact (notEscape (hsame.trans hcl')).elim
    · rfl
  · obtain ⟨m', hw', htx, hcl'⟩ := hrc g' hg'
    exact (notEscape ((same m' hw' (by rw [← htx]; exact hgmsg)).trans hcl')).elim

/-- **An unclassed target is never opened.** Over a checked federation execution with a collision-free transaction
identity, no honest node's history holds a normal opening of an unclassed member's input-0 message: an opening reads a
resident with that message, every honest resident at every state is classed (`RungIngress.resident_classed`), and one
identity is one class. -/
@[req "DUR-8"]
theorem unclassed_unopened {r : Rules} {honest : List Nat} {t : Federation.Trace} {f : Fed}
    (hx : Federation.Execution r honest t f) {ctx : Ctx} (hc : RungIngress.CheckedTrace ctx t)
    (hid : ∀ a b, ctx.txId a = ctx.txId b → a = b) {m : Member} (hw : m.frame.WF)
    (hn : classOf ctx m = none) : NoOpen r honest t (sighash (tx ctx m) 0) := by
  intro i hi cid hrel
  obtain ⟨a, ha, -, -, -, c, -, -, -, -, -, -, -, -, -, -, -, hcm, -, -, hmsg, -⟩ := hrel
  obtain ⟨y, hy, hwa⟩ := RungIngress.project_world ha
  rw [hwa] at hcm
  obtain ⟨⟨m', hw', htx, hcl⟩, -⟩ := (RungIngress.resident_classed hx hc).2 y hy i hi c hcm
  simp only [sighash, Prod.mk.injEq, and_true] at hmsg
  rw [htx] at hmsg
  have := class_eq hid hw hw' hmsg.symm
  rw [hn, hcl] at this
  cases this

/-- **The signature-count half.** Over a checked federation execution, for a target in scope, with a
collision-free transaction identity, fewer than `n.t` distinct extracted keys and no honest node's normal opening of
the target's message: no list of signatures drawn from the partial inventory (the partials honest nodes queued for
transport and those made under extracted keys) has `n.t` distinct signers among any keys on every input of the
target. `Federation.no_exposed_authorization`, with its binding derived (`Threshold.binding`) and its normal-decision
premise derived from the honest nodes' (`Threshold.noNormal_of_noOpen`). -/
@[req "DUR-8"]
theorem no_quorum {r : Rules} (hr : r.refusedOpening = .acceptedOnly) {honest : List Nat}
    {t : Federation.Trace} {f : Fed} (hx : Federation.Execution r honest t f) {ctx : Ctx}
    (hc : RungIngress.CheckedTrace ctx t) (hid : ∀ a b, ctx.txId a = ctx.txId b → a = b) {m : Member}
    (hw : m.frame.WF) (hs : InScope ctx m) (n : Node) (bound : f.extracted.eraseDups.length < n.t)
    (hopen : NoOpen r honest t (sighash (tx ctx m) 0)) (keys : List Nat) {R : List Authority.Sig}
    (hR : ∀ x ∈ R, ∃ y ∈ f.parts, Authority.sig y = x) :
    Authority.quorum keys n.t (tx ctx m) R = false := by
  let c : Cand :=
    { id := 0, tx := tx ctx m, hot := true, quorum := false, frozen := false, terminal := false,
      settled := false, broadcast := false, released := false, heldSigners := [], packageOk := false,
      fireAt := none, windowClose := none, expiry := Clocks.Wall.sample 0 }
  let U : List Authority.UserSig :=
    (List.range (tx ctx m).inputs.length).map fun k => { msg := sighash (tx ctx m) k, input := k }
  have hn := Federation.no_exposed_authorization hr hx n c (binding hx hc hid hw hs)
    (noNormal_of_noOpen hx hopen) bound keys U hR
  have hu : Authority.userSigned (tx ctx m) U = true := by
    unfold Authority.userSigned
    rw [List.all_eq_true]
    intro k hk
    exact List.contains_iff_mem.2 (List.mem_map.2 ⟨k, hk, rfl⟩)
  have hn' : Authority.normal keys n.t (tx ctx m) U R = false := hn
  simp only [Authority.normal, hu, Bool.true_and] at hn'
  exact hn'

/-! ## The submission half and the law, over the lifecycle run -/

/-- A resident in scope that is due at an honest node of a checked run is hot, and its node opened it normally. -/
theorem opened_of_due {cfg : RungAssembly.Cfg} {r : Rules} (hr : r.refusedOpening = .acceptedOnly)
    {honest : List Nat} {T : Lifecycle.Trace} {st : Lifecycle.State} (hx : Lifecycle.Execution cfg r honest T st)
    {ctx : Ctx} (hc : RungIngress.CheckedTrace ctx (fedOf T)) (hid : ∀ a b, ctx.txId a = ctx.txId b → a = b)
    {m : Member} (hw : m.frame.WF) (hs : InScope ctx m) {i : Nat} (hi : i ∈ honest) {c : Cand}
    (hcm : c ∈ (st.cs.sw.fed.worlds i).node.cands) (htx : c.tx = tx ctx m) {env : Env}
    (hdue : due r env (st.cs.sw.fed.worlds i).node c = true) :
    classOf ctx m = some .hot ∧
      ∃ cid, NormalRelease r (Federation.project i (fedOf T)) i (sighash (tx ctx m) 0) cid := by
  have hfx := fed_exec hx
  obtain ⟨⟨m', hw', htx', hcl⟩, -⟩ := (RungIngress.resident_classed hfx hc).1 i hi c hcm
  have heq : classOf ctx m = classOf ctx m' := class_eq hid hw hw' (by rw [← htx, htx'])
  have hhot : c.hot = true := by
    cases hh : c.hot
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hcl
      rw [hcl] at heq
      rcases hs with h | h <;> rw [h] at heq <;> cases heq
    · rfl
  have hclass : classOf ctx m = some .hot := by
    rw [heq, hcl, hhot]
    rfl
  have hkx := Federation.project_execution hfx hi
  have harm : (st.cs.sw.fed.worlds i).node.armed = false := by
    cases ha : (st.cs.sw.fed.worlds i).node.armed
    · rfl
    · have := Kernel.inv_reachable r _ hkx.reachable ha c hcm hhot
      rw [due_unfrozen hdue hhot] at this
      cases this
  have hp := Kernel.openProvenance_execution r hr hkx harm c hcm (due_quorum hdue) hhot
  rw [Federation.node_id hfx hi, htx] at hp
  exact ⟨hclass, c.id, hp⟩

/-- **The submission half.** On every run of the lifecycle layer whose federation steps are checked by
`RungIngress.check`, with a collision-free transaction identity, every submission of a well-formed member's
transaction in scope, by either path, is an honest node's, the member is hot-class, and that node's projected history
holds a normal opening of the transaction's input-0 message, under some commitment. A kernel send is of a resident
due at the send (`Lifecycle.base_origin`); a rung send is of rung `k` of an Escape-role resident due at the send
(`Lifecycle.submitted_origin`), and a rung above the base is escape-class. A due resident in scope is hot, so not
frozen, so its node is unarmed (`Kernel.Inv`), and its opening is in the node's history
(`Kernel.openProvenance_execution`). -/
@[req "DUR-8"]
theorem submitted_opened {cfg : RungAssembly.Cfg} {r : Rules} (hr : r.refusedOpening = .acceptedOnly)
    (hre : r.reauth = .beforeSend) {honest : List Nat} {T : Lifecycle.Trace} {st : Lifecycle.State}
    (hx : Lifecycle.Execution cfg r honest T st) {ctx : Ctx} (hc : RungIngress.CheckedTrace ctx (fedOf T))
    (hid : ∀ a b, ctx.txId a = ctx.txId b → a = b) {m : Member} (hw : m.frame.WF) (hs : InScope ctx m)
    {i : Nat} {b : Bool} (hsub : (i, b, tx ctx m) ∈ st.subs) :
    i ∈ honest ∧ classOf ctx m = some .hot ∧
      ∃ cid, NormalRelease r (Federation.project i (fedOf T)) i (sighash (tx ctx m) 0) cid := by
  cases b with
  | false =>
    obtain ⟨hi, T₁, T₂, st₀, env, cid, lab, hT, c, hcm, -, htx, -, -, hdue, -⟩ := Lifecycle.base_origin hre hx hsub
    obtain ⟨hx₀, -⟩ := Lifecycle.prefix_exec hx hT
    obtain ⟨P, hP⟩ := fedOf_suffix T₂ T₁ (st₀, _, lab)
    rw [hT, hP] at hc
    obtain ⟨hcl, cid', hrel⟩ := opened_of_due hr hx₀ (checked_suffix hc) hid hw hs hi hcm htx hdue
    refine ⟨hi, hcl, cid', ?_⟩
    rw [hT, hP, project_append]
    exact normalRelease_append hrel
  | true =>
    obtain ⟨hi, T₁, T₂, st₀, env, cid, k, lab, hT, c, g, -, hesc, hg, hgtx, hdue, -⟩ := Lifecycle.submitted_origin hx hsub
    obtain ⟨hx₀, -⟩ := Lifecycle.prefix_exec hx hT
    obtain ⟨P, hP⟩ := fedOf_suffix T₂ T₁ (st₀, _, lab)
    rw [hT, hP] at hc
    have hc₀ := checked_suffix hc
    obtain ⟨hcm, -, -⟩ := RungAssembly.escapeAt_some hesc
    cases k with
    | zero =>
      simp only [Cand.ladder, List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg
      obtain ⟨hcl, cid', hrel⟩ := opened_of_due hr hx₀ hc₀ hid hw hs hi hcm hgtx hdue
      refine ⟨hi, hcl, cid', ?_⟩
      rw [hT, hP, project_append]
      exact normalRelease_append hrel
    | succ k =>
      simp only [Cand.ladder, List.getElem?_cons_succ] at hg
      have hga : g ∈ c.above := List.mem_of_getElem? hg
      obtain ⟨-, hrc⟩ := (RungIngress.resident_classed (fed_exec hx₀) hc₀).1 i hi c hcm
      obtain ⟨m', hw', htx', hcl'⟩ := hrc g hga
      have := class_eq hid hw hw' (by rw [← hgtx, htx'])
      rw [hcl'] at this
      rcases hs with h | h <;> rw [h] at this <;> cases this

/-- **The law.** On every run of the lifecycle layer whose federation steps are checked by `RungIngress.check`, under
the accepted-only opening rule and the send-time re-authorization, with a collision-free transaction identity, for a
well-formed member whose transaction has a destination output outside the vault and escape descriptors (hot-class or
unclassed), with fewer than `n.t` distinct extracted keys at the end of the run and, for a hot member, no honest node's
normal opening of its message: no list of signatures drawn from the partial inventory has `n.t` distinct signers among
any keys on every input of its transaction, and no honest node submits it (the run's submission history records the
honest nodes' submissions; no other node's is modelled). For an unclassed member the opening premise is
derived (`Threshold.unclassed_unopened`). -/
@[req "DUR-8"]
theorem law {cfg : RungAssembly.Cfg} {r : Rules} (hr : r.refusedOpening = .acceptedOnly)
    (hre : r.reauth = .beforeSend) {honest : List Nat} {T : Lifecycle.Trace} {st : Lifecycle.State}
    (hx : Lifecycle.Execution cfg r honest T st) {ctx : Ctx} (hc : RungIngress.CheckedTrace ctx (fedOf T))
    (hid : ∀ a b, ctx.txId a = ctx.txId b → a = b) {m : Member} (hw : m.frame.WF) (hs : InScope ctx m)
    (n : Node) (bound : st.cs.sw.fed.extracted.eraseDups.length < n.t)
    (hopen : classOf ctx m = some .hot → NoOpen r honest (fedOf T) (sighash (tx ctx m) 0)) :
    (∀ (keys : List Nat) (R : List Authority.Sig), (∀ x ∈ R, ∃ y ∈ st.cs.sw.fed.parts, Authority.sig y = x) →
      Authority.quorum keys n.t (tx ctx m) R = false) ∧
    ∀ i b, (i, b, tx ctx m) ∉ st.subs := by
  have hfx := fed_exec hx
  have hopen' : NoOpen r honest (fedOf T) (sighash (tx ctx m) 0) := by
    rcases hs with h | h
    · exact hopen h
    · exact unclassed_unopened hfx hc hid hw h
  refine ⟨fun keys R hR => no_quorum hr hfx hc hid hw hs n bound hopen' keys hR, fun i b hsub => ?_⟩
  obtain ⟨hi, -, cid, hrel⟩ := submitted_opened hr hre hx hc hid hw hs hsub
  exact hopen' i hi cid hrel

/-! ## Exhibit-facing parameters -/

/-- The set of signatures the law counts. `released` is the law's: the partial inventory, every partial an honest
node queued for transport and every one made under an extracted key. `possession` is a deliberately broken twin, the
reading the law's accepted wording rejects: one honest node's possession, its own ingress signatures included
(`Federation.held`). It is not a historical value and not current behaviour; it exists so that a control fails. -/
inductive Counted
  | released | possession
  deriving DecidableEq, Repr

def currentCounted : Counted := .released

/-- The signatures counted under each reading, at node `i` for `possession`. -/
def counted : Counted → Federation.Trace → Fed → Nat → List Authority.Sig
  | .released, _, f, _ => f.parts.map Authority.sig
  | .possession, t, f, i => Federation.held i t f

/-- The law's signature count under the reading as it stands: `Threshold.law`'s first half at the partial inventory. -/
theorem counted_no_quorum {cfg : RungAssembly.Cfg} {r : Rules} (hr : r.refusedOpening = .acceptedOnly)
    (hre : r.reauth = .beforeSend) {honest : List Nat} {T : Lifecycle.Trace} {st : Lifecycle.State}
    (hx : Lifecycle.Execution cfg r honest T st) {ctx : Ctx} (hc : RungIngress.CheckedTrace ctx (fedOf T))
    (hid : ∀ a b, ctx.txId a = ctx.txId b → a = b) {m : Member} (hw : m.frame.WF) (hs : InScope ctx m)
    (n : Node) (bound : st.cs.sw.fed.extracted.eraseDups.length < n.t)
    (hopen : classOf ctx m = some .hot → NoOpen r honest (fedOf T) (sighash (tx ctx m) 0))
    {cnt : Counted} (hcnt : cnt = .released) (keys : List Nat) (i : Nat) :
    Authority.quorum keys n.t (tx ctx m) (counted cnt (fedOf T) st.cs.sw.fed i) = false := by
  subst hcnt
  refine (law hr hre hx hc hid hw hs n bound hopen).1 keys _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ⟨y, hy, rfl⟩

/-- The law's scope. `outsideDescriptors` is the law's: hot-class or unclassed. `withEscape` is a deliberately broken
twin that also admits escape-class transactions, which honest nodes sign under duress; it exists so that a control
fails. -/
inductive Scope
  | outsideDescriptors | withEscape
  deriving DecidableEq, Repr

def currentScope : Scope := .outsideDescriptors

/-- Whether a member is in the scope, under each reading. -/
def inScopeB : Scope → Ctx → Member → Bool
  | .outsideDescriptors, ctx, m => classOf ctx m == some .hot || classOf ctx m == none
  | .withEscape, ctx, m => classOf ctx m == some .hot || classOf ctx m == none || classOf ctx m == some .escape

theorem inScope_of {sc : Scope} (hsc : sc = .outsideDescriptors) {ctx : Ctx} {m : Member}
    (h : inScopeB sc ctx m = true) : InScope ctx m := by
  subst hsc
  simp only [inScopeB, Bool.or_eq_true, beq_iff_eq] at h
  exact h

end BtcPolicy.Threshold
