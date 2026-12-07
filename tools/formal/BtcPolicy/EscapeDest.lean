import BtcPolicy.ReceiptQuota
import BtcPolicy.Threshold
/-! The system law "Escape destination" on the expiry-aware lifecycle run (`BtcPolicy.ReceiptLifecycle`), composed from
a stronger resident invariant and the submission-origin theorems. The law, in the wording accepted under the panel
rule: every automatic Escape an honest node submits spends only vault outputs, is an escape-class transaction that node
assembled itself from `t` distinct eligible signers on every input and re-authorized immediately before the send, and
pays nothing but the escape descriptor and the vault-derived change `CHN-30` permits; every claw-back an honest node
submits is escape-class and pays every output to the escape descriptor, with no vault-derived output.
`docs/research/proof-boundaries.md` section 38 says what is carried and what is not.

**The member facts.** A resident's transaction is `Ingress.tx ctx m` for a decoded member `m` (`Ingress.Classed`'s
form); what the law reads of it is read off `m`. `EscapeDest.Checked` is what gate 25 (`Ingress.escapeFault`) and
`SPN-50` (`Ingress.clawbackFault`) establish as far as the law reads them: the frame in the decoded domain, escape-class,
`POL-6`'s verdict accepted (`Evaluate.evaluate = none`) and `CHN-30`'s count of vault-derived outputs.
`EscapeDest.EscapePays` is the law's Escape clause in the model's terms: escape-class, every input carrying a
`witness_utxo` whose script is the vault's (`Evaluate.Consistent`, `Evaluate.Owned`: `POL-9`'s script equality, which
proves no ownership and no value), and the count. That an escape-class transaction pays nothing but the escape descriptor
and vault-derived change is `Classification.classify`'s definition (`CHN-30`: vault change excluded from the decision,
escape-class iff every other output derives from the escape descriptor); it is read by definition and not restated as a
theorem here, since such a theorem would read the mixed arm the `DEF-15` control faults. The claw-back's no-change
verdict is `EscapeDest.NoChange`: no output derives from the vault descriptor.

**The invariant.** `EscapeDest.Strong`: `Ingress.Classed` and `RungIngress.RungsClassed`, the pair
`RungIngress.resident_classed` keeps, and `EscapeDest.Sound`: a resident that is not hot is the transaction of a checked
member, and when it is also not Escape-role it is a claw-back record (no pair) whose member has the no-change verdict
under `CHN-35`'s rule as it stands; every rung it retains is the transaction of a checked member. It holds at every
honest node of every federation execution checked by `RungIngress.check` (`EscapeDest.resident_strong`) and of every run
of section 30's layer whose federation steps are checked (`EscapeDest.layer_strong`), evicting deliveries and
re-registrations included, with no premise beyond the run and the checked trace. Under `Kernel.Registration.preserve` an
Escape-role resident is not hot (`EscapeDest.layer_escape_role`), so every Escape-role resident and every rung it retains
is a checked member's transaction (`EscapeDest.layer_escape_checked`). Under `Kernel.Registration.rebirth` a pair whose
two ids are one is admitted and its hot spend is Escape-role; `Exhibits.EscapeDest.rebirth_sends_hot` decides a run on
which that spend is submitted as an Escape.

**The rule value inside the claw-back conclusions.** `RungIngress.CheckedTrace` checks a claw-back under
`Classification.current`, and the no-change verdict needs its value `.required`. A theorem that read the value would go
red when the workflow flips it, so the claw-back conclusions carry `Classification.current = .required` as a hypothesis
(the value as it stands, supplied).

**Composed with submission.** `EscapeDest.escape_submitted`: on section 30's run, every Escape submission is a rung's
send by an honest node of an Escape-role resident that is not hot, and its transaction is a checked member's, so
`EscapePays` (`ReceiptLifecycle.submitted_origin`); it takes `Kernel.Registration.preserve`.
`EscapeDest.clawback_submitted`: on the lifecycle run (`Lifecycle.Execution`), every base-path submission is a kernel
send by an honest node of a resident that is either a hot spend or a claw-back record (`Assembly.classOf`), and a
claw-back's transaction is a checked member's with the no-change verdict (`Lifecycle.base_origin`, under its own premise
`Kernel.Reauth.beforeSend`). `EscapeDest.clawback_submitted_quiet` carries it to section 30's run on the subdomain where
no step evicts or births under a resident id (`ReceiptLifecycle.to_lifecycle`); a claw-back sent after an evicting
delivery is not covered. -/

namespace BtcPolicy.EscapeDest
open BtcPolicy.Kernel BtcPolicy.Ledger BtcPolicy.FedSilence
open BtcPolicy.Ingress (Ctx Member tx classOf Classed)
open BtcPolicy.Federation (Fed)

/-! ## The member facts -/

/-- What gate 25 (`SPN-27`) and `SPN-50` establish of a member, as far as the law reads them: its frame in the decoded
domain, escape-class (`CHN-32`), `POL-6`'s verdict accepted and `CHN-30`'s count of vault-derived outputs. -/
@[req "CHN-14"]
def Checked (ctx : Ctx) (m : Member) : Prop :=
  m.frame.WF ∧ classOf ctx m = some .escape ∧ Evaluate.evaluate ctx.cfg m.psbt = none ∧
    Classification.vaultOutputsBounded m.psbt.txInputs.length (Ingress.outputs ctx m) = true

/-- `CHN-35`'s no-change verdict on a member: no output derives from the vault descriptor
(`Classification.required_pays_no_vault_coin`'s conclusion). -/
@[req "CHN-35"]
def NoChange (ctx : Ctx) (m : Member) : Prop :=
  ∀ o ∈ Ingress.outputs ctx m, Classification.inVault o = false

/-- The law's Escape clause on a member, in the model's terms: escape-class, which by `Classification.classify`'s
definition is every output the escape descriptor's or vault change; spends only vault outputs, as `POL-9` decides it
(every input carries a `witness_utxo`, `Evaluate.Consistent`, and each one's script is the vault's, `Evaluate.Owned`);
and `CHN-30`'s count of vault-derived outputs. -/
@[req "CHN-14"]
def EscapePays (ctx : Ctx) (m : Member) : Prop :=
  classOf ctx m = some .escape ∧ Evaluate.Consistent m.psbt ∧ Evaluate.Owned ctx.cfg m.psbt ∧
    Classification.vaultOutputsBounded m.psbt.txInputs.length (Ingress.outputs ctx m) = true

/-- A checked member pays as the law's Escape clause reads it: `Evaluate.acceptance_exact` gives the inputs. -/
@[req "CHN-14"]
theorem checked_pays {ctx : Ctx} {m : Member} (h : Checked ctx m) : EscapePays ctx m := by
  obtain ⟨-, hc, he, hb⟩ := h
  obtain ⟨hcons, hown, -⟩ := (Evaluate.acceptance_exact ctx.cfg m.psbt).1 he
  exact ⟨hc, hcons, hown, hb⟩

/-- A member that passed gate 25 is checked. -/
theorem checked_of_escapeFault {ctx : Ctx} {m : Member} (hw : m.frame.WF) (he : Ingress.escapeFault ctx m = none) :
    Checked ctx m := by
  unfold Ingress.escapeFault at he
  obtain ⟨-, he⟩ := Ingress.orElse_none he
  obtain ⟨hev, he⟩ := Ingress.orElse_none he
  obtain ⟨hc, -⟩ := Ingress.orElse_none he
  refine ⟨hw, ?_, hev, ?_⟩
  · generalize classOf ctx m = k at hc ⊢
    rcases k with _ | ⟨_ | _ | _⟩ <;> simp_all
  · cases hb : Classification.vaultOutputsBounded m.psbt.txInputs.length (Ingress.outputs ctx m)
    · simp [hb] at hc
    · rfl

/-- What a claw-back's shape check gives under either no-change rule: escape-class and the count over its inputs. -/
theorem clawbackOk_class {rule : Classification.NoChange} {seqs : List Nat} {lt : Nat}
    {outs : List Classification.Output}
    (h : Classification.validateRequestShape rule (.clawback seqs lt outs) = true) :
    Classification.classify outs = some .escape ∧ Classification.vaultOutputsBounded seqs.length outs = true := by
  simp only [Classification.validateRequestShape, Classification.clawbackOk, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.2, h.1.1.2⟩

/-- A checked claw-back is a checked member's transaction, with the no-change verdict under `CHN-35`'s rule as it
stands. -/
@[req "CHN-35"]
theorem checkClawback_checked {ctx : Ctx} {q : Ingress.ClawbackRequest} {c : Cand}
    (h : Ingress.checkClawback ctx Classification.current q = some c) :
    c.tx = tx ctx q.member ∧ Checked ctx q.member ∧
      (Classification.current = .required → NoChange ctx q.member) := by
  obtain ⟨hw, htx, -, -⟩ := Ingress.checkClawback_classed h
  unfold Ingress.checkClawback at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hf
      obtain ⟨-, hf⟩ := Ingress.orElse_none hf
      obtain ⟨hev, hf⟩ := Ingress.orElse_none hf
      have hs : Classification.validateRequestShape Classification.current
          (.clawback (q.member.psbt.txInputs.map (·.sequence)) q.member.lockTime (Ingress.outputs ctx q.member)) =
            true := by
        cases hv : Classification.validateRequestShape Classification.current
            (.clawback (q.member.psbt.txInputs.map (·.sequence)) q.member.lockTime (Ingress.outputs ctx q.member))
        · rw [hv] at hf; cases hf
        · rfl
      obtain ⟨hc, hb⟩ := clawbackOk_class hs
      rw [List.length_map] at hb
      refine ⟨htx, ⟨hw, hc, hev, hb⟩, fun hcur => ?_⟩
      rw [hcur] at hs
      exact Classification.required_pays_no_vault_coin _ _ _ hs

/-! ## The stronger resident invariant -/

/-- The new resident facts. A resident that is not hot is the transaction of a checked member, and when it is also not
Escape-role it is a claw-back record (no pair) whose member has the no-change verdict under `CHN-35`'s rule as it
stands; every rung a resident retains is the transaction of a checked member. -/
@[req "CHN-32"]
def Sound (ctx : Ctx) (c : Cand) : Prop :=
  (c.hot = false → ∃ m, c.tx = tx ctx m ∧ Checked ctx m ∧
      (c.isEscape = false → c.pair = none ∧ (Classification.current = .required → NoChange ctx m))) ∧
    ∀ g ∈ c.above, ∃ m, g.tx = tx ctx m ∧ Checked ctx m

/-- The new invariant beside the pair `RungIngress.resident_classed` keeps. -/
@[req "CHN-32"]
def Strong (ctx : Ctx) (c : Cand) : Prop :=
  Classed ctx c ∧ RungIngress.RungsClassed ctx c ∧ Sound ctx c

/-- The new invariant implies the old pair (by definition: a projection). -/
theorem strong_old {ctx : Ctx} {c : Cand} (h : Strong ctx c) : Classed ctx c ∧ RungIngress.RungsClassed ctx c :=
  ⟨h.1, h.2.1⟩

/-- An Escape-role resident is not hot. -/
def Cool (c : Cand) : Prop := c.isEscape = true → c.hot = false

/-! ## Where a resident comes from -/

/-- The registration-owned fields the invariant reads, with the class bit. -/
def ident (c : Cand) : Nat × Option (Nat × Nat) × Tx × Bool × List Rung := (c.id, c.pair, c.tx, c.hot, c.above)

theorem ident_eq {c d : Cand} (h : ident d = ident c) :
    d.id = c.id ∧ d.pair = c.pair ∧ d.tx = c.tx ∧ d.hot = c.hot ∧ d.above = c.above := by
  simp only [ident, Prod.mk.injEq] at h
  exact h

theorem isEscape_of_ident {c d : Cand} (h : ident d = ident c) : d.isEscape = c.isEscape := by
  obtain ⟨h1, h2, -⟩ := ident_eq h
  simp only [Cand.isEscape, h1, h2]

/-- A candidate after a kernel step has the identity of one before it, or is the spend or the Escape an admitted
acceptance births, with the pair `(sp.id, es.id)` and `Kernel.pairAdmits` passed, or is the claw-back the step births,
not hot and with no pair. -/
theorem ident_origin (r : Rules) (env : Env) (w : World) (e : Event) {c : Cand}
    (hc : c ∈ (step r env w e).1.node.cands) :
    (∃ d ∈ w.node.cands, ident d = ident c) ∨
    (∃ cid dd E sp es, e = .accept cid dd E sp es ∧ pairAdmits r w.node sp es = true ∧
      c.pair = some (sp.id, es.id) ∧
      ((c.id = sp.id ∧ c.tx = sp.tx ∧ c.hot = sp.hot ∧ c.above = sp.above) ∨
        (c.id = es.id ∧ c.tx = es.tx ∧ c.hot = es.hot ∧ c.above = es.above))) ∨
    ∃ x, e = .clawback x ∧ c.tx = x.tx ∧ c.hot = false ∧ c.above = x.above ∧ c.pair = none := by
  have keep (hc : c ∈ w.node.cands) : ∃ d ∈ w.node.cands, ident d = ident c := ⟨c, hc, rfl⟩
  have frame (f : Cand → Cand) (hf : ∀ d, ident (f d) = ident d) (hc : c ∈ w.node.cands.map f) :
      ∃ d ∈ w.node.cands, ident d = ident c := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact ⟨d, hd, (hf d).symm⟩
  have ww : ∀ r sel T slack (d : Cand), ident (withWindow r sel T slack d) = ident d := by
    intro r sel T slack d; unfold withWindow; split <;> rfl
  cases e with
  | accept cid dd E sp es =>
    simp only [step, accept] at hc
    split at hc
    · refine .inl (keep ?_)
      simp only [refuse] at hc
      split at hc
      · exact hc
      · split at hc
        · exact hc
        · exact hc
    · rename_i hguard
      have hpa : pairAdmits r w.node sp es = true := by
        cases hp : pairAdmits r w.node sp es
        · simp [hp] at hguard
        · rfl
      split at hc
      · exact .inl (keep hc)
      · have base (x : Cand) (hx : x ∈ register r w.node env sp es) :
            (∃ d ∈ w.node.cands, ident d = ident x) ∨
            (x.pair = some (sp.id, es.id) ∧
              ((x.id = sp.id ∧ x.tx = sp.tx ∧ x.hot = sp.hot ∧ x.above = sp.above) ∨
                (x.id = es.id ∧ x.tx = es.tx ∧ x.hot = es.hot ∧ x.above = es.above))) := by
          rcases List.mem_cons.1 (mem_register hx) with rfl | hx
          · exact .inr ⟨rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact .inr ⟨rfl, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
          · exact .inl ⟨x, hx, rfl⟩
        split at hc
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
          rcases base x hx with ⟨d, hd, hdx⟩ | ⟨hp, h⟩
          · exact .inl ⟨d, hd, hdx.trans (ww ..).symm⟩
          · obtain ⟨h1, h2, h3, h4, h5⟩ := ident_eq (ww _ _ _ _ x)
            refine .inr (.inl ⟨cid, dd, E, sp, es, rfl, hpa, h2.trans hp, ?_⟩)
            rw [h1, h3, h4, h5]
            exact h
        · rcases base c hc with h | ⟨hp, h⟩
          · exact .inl h
          · exact .inr (.inl ⟨cid, dd, E, sp, es, rfl, hpa, hp, h⟩)
  | receipt cid s =>
    refine .inl ?_
    simp only [step, receipt] at hc
    split at hc
    · exact keep hc
    · split at hc
      · exact keep hc
      · split at hc
        · simp only [holderDecision] at hc
          exact frame _ (fun d => by rw [ww]; rfl) hc
        · exact keep hc
  | refuse cid d E pair code =>
    refine .inl (keep ?_)
    simp only [step, refuse] at hc
    split at hc
    · exact hc
    · split at hc
      · exact hc
      · exact hc
  | firePass =>
    refine .inl ?_
    simp only [step, firePass] at hc
    split at hc
    · exact keep hc
    · exact frame _ (fun d => by split <;> (try split) <;> rfl) hc
  | ladderPass =>
    refine .inl ?_
    simp only [step, ladderPass] at hc
    split at hc
    · exact keep hc
    · exact frame _ (fun d => by rfl) hc
  | packageAccepted cid =>
    exact .inl (frame _ (fun d => by split <;> rfl) hc)
  | send cid =>
    refine .inl ?_
    simp only [step, send] at hc
    split at hc
    · exact keep hc
    · exact frame _ (fun d => by split <;> rfl) hc
  | settle tx =>
    refine .inl ?_
    simp only [step, settle] at hc
    split at hc
    · exact keep hc
    · exact frame _ (fun d => by split <;> (try split) <;> rfl) hc
  | prune => exact .inl (keep (List.mem_filter.1 hc).1)
  | tick | panic | adversaryExposes _ _ _ _ => exact .inl (keep hc)
  | receivePartial m i s cid' =>
    exact .inl (frame _ (fun d => by split <;> rfl) hc)
  | clawback x =>
    rcases mem_clawback (by simpa [step] using hc) with hc | ⟨rfl, -⟩
    · exact .inl (keep hc)
    · exact .inr (.inr ⟨x, rfl, rfl, rfl, rfl, rfl⟩)

/-! ## One step -/

/-- The step's acceptance is `RungIngress.check`'s and its claw-back `Ingress.checkClawback`'s. -/
def CheckedEvent (ctx : Ctx) (e : Event) : Prop :=
  (∀ cid d E sp es, e = .accept cid d E sp es → ∃ q, RungIngress.check ctx true q = .accepted sp es) ∧
    ∀ x, e = .clawback x → ∃ q, Ingress.checkClawback ctx Classification.current q = some x

theorem classed_congr {ctx : Ctx} {c d : Cand} (htx : c.tx = d.tx) (hh : c.hot = d.hot) (h : Classed ctx d) :
    Classed ctx c := by
  obtain ⟨m, hw, ht, hcl⟩ := h
  exact ⟨m, hw, htx.trans ht, hh ▸ hcl⟩

theorem rungs_congr {ctx : Ctx} {c d : Cand} (ha : c.above = d.above) (h : RungIngress.RungsClassed ctx d) :
    RungIngress.RungsClassed ctx c := fun g hg => h g (ha ▸ hg)

theorem strong_of_ident {ctx : Ctx} {c d : Cand} (hdc : ident d = ident c) (h : Strong ctx d) : Strong ctx c := by
  obtain ⟨-, hp, htx, hh, ha⟩ := ident_eq hdc
  have he := isEscape_of_ident hdc
  obtain ⟨hcl, hrc, hs1, hs2⟩ := h
  refine ⟨classed_congr htx.symm hh.symm hcl, rungs_congr ha.symm hrc, fun hc => ?_, fun g hg => hs2 g (ha ▸ hg)⟩
  obtain ⟨m, hm, hk, hr⟩ := hs1 (hh.trans hc)
  refine ⟨m, htx ▸ hm, hk, fun hne => ?_⟩
  obtain ⟨hpn, hn⟩ := hr (he.trans hne)
  exact ⟨hp ▸ hpn, hn⟩

theorem cool_of_ident {c d : Cand} (hdc : ident d = ident c) (h : Cool d) : Cool c := by
  obtain ⟨-, -, -, hh, -⟩ := ident_eq hdc
  intro he
  rw [← hh]
  exact h ((isEscape_of_ident hdc).trans he)

/-- What a checked acceptance hands the kernel, as the invariant reads it. -/
theorem accepted_strong {ctx : Ctx} {q : RungIngress.Request} {sp es : Cand}
    (hq : RungIngress.check ctx true q = .accepted sp es) :
    sp.hot = true ∧ sp.above = [] ∧ es.hot = false ∧ es.tx = tx ctx q.escape.member ∧
      Checked ctx q.escape.member ∧ ∀ g ∈ es.above, ∃ m, g.tx = tx ctx m ∧ Checked ctx m := by
  obtain ⟨hc0, hes, -, hr⟩ := RungIngress.accepted_validates hq
  obtain ⟨-, hae, -, -, -, hfe, -, -, hsp, -⟩ := Ingress.accepted_validates hc0
  obtain ⟨-, -, hspa, -, -⟩ := RungIngress.accepted_rungs hq
  subst hes hsp
  refine ⟨rfl, hspa, rfl, rfl, checked_of_escapeFault (Ingress.frame_wf hae) hfe, fun g hg => ?_⟩
  simp only [RungIngress.withLadder] at hg
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hg
  obtain ⟨ha, he⟩ := hr s hs
  exact ⟨s.member, rfl, checked_of_escapeFault (Ingress.frame_wf ha) he⟩

/-- **One kernel step keeps the invariant** at a node whose step's acceptance and claw-back are checked. -/
@[req "CHN-32"]
theorem step_strong (r : Rules) (env : Env) (w : World) (e : Event) {ctx : Ctx} (he : CheckedEvent ctx e)
    (hw : ∀ c ∈ w.node.cands, Strong ctx c) {c : Cand} (hc : c ∈ (step r env w e).1.node.cands) : Strong ctx c := by
  rcases ident_origin r env w e hc with ⟨d, hd, hdc⟩ | ⟨cid, dd, E, sp, es, rfl, -, hp, hsp⟩ |
      ⟨x, rfl, htx, hhot, habove, hpair⟩
  · exact strong_of_ident hdc (hw d hd)
  · obtain ⟨q, hq⟩ := he.1 cid dd E sp es rfl
    obtain ⟨⟨csp, rsp⟩, ces, res⟩ := RungIngress.accepted_classed hq
    obtain ⟨hsph, hspa, hesh, hestx, hesk, hesr⟩ := accepted_strong hq
    rcases hsp with ⟨-, htx, hh, ha⟩ | ⟨hid, htx, hh, ha⟩
    · refine ⟨classed_congr htx hh csp, rungs_congr ha rsp, fun hc => ?_, fun g hg => ?_⟩
      · rw [hh, hsph] at hc; cases hc
      · rw [ha, hspa] at hg; cases hg
    · refine ⟨classed_congr htx hh ces, rungs_congr ha res, fun _ => ⟨q.escape.member, htx.trans hestx, hesk, ?_⟩,
        fun g hg => hesr g (ha ▸ hg)⟩
      intro hne
      simp [Cand.isEscape, hp, hid] at hne
  · obtain ⟨q, hq⟩ := he.2 x rfl
    obtain ⟨hxt, hk, hn⟩ := checkClawback_checked hq
    obtain ⟨hw', -, -, hcl⟩ := Ingress.checkClawback_classed hq
    refine ⟨⟨q.member, hw', htx.trans hxt, by rw [hhot]; exact hcl⟩, fun g hg => ?_,
      fun _ => ⟨q.member, htx.trans hxt, hk, fun _ => ⟨hpair, hn⟩⟩, fun g hg => ?_⟩
    · rw [habove, Ingress.checkClawback_above hq] at hg; cases hg
    · rw [habove, Ingress.checkClawback_above hq] at hg; cases hg

/-- **Under the registration rule as it stands, one kernel step keeps every Escape-role resident not hot.**
`Kernel.pairAdmits` under `.preserve` refuses a pair whose two ids are one, so a spend's record is never Escape-role,
and a checked acceptance's Escape is not hot. -/
@[req "SPN-32"]
theorem step_cool (r : Rules) (hreg : r.registration = .preserve) (env : Env) (w : World) (e : Event) {ctx : Ctx}
    (he : CheckedEvent ctx e) (hw : ∀ c ∈ w.node.cands, Cool c) {c : Cand}
    (hc : c ∈ (step r env w e).1.node.cands) : Cool c := by
  rcases ident_origin r env w e hc with ⟨d, hd, hdc⟩ | ⟨cid, dd, E, sp, es, rfl, hpa, hp, hsp⟩ |
      ⟨x, rfl, -, hhot, -, -⟩
  · exact cool_of_ident hdc (hw d hd)
  · obtain ⟨q, hq⟩ := he.1 cid dd E sp es rfl
    obtain ⟨-, -, hesh, -⟩ := accepted_strong hq
    have hne : sp.id ≠ es.id := by
      simp only [pairAdmits, hreg, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at hpa
      rcases hpa with h | h
      · cases h
      · exact h.1.1
    rcases hsp with ⟨hid, -, -, -⟩ | ⟨-, -, hh, -⟩
    · intro hesc
      simp [Cand.isEscape, hp, hid, hne] at hesc
    · intro _
      rw [hh, hesh]
  · intro _
    exact hhot

/-! ## Over a federation execution -/

/-- A predicate one checked kernel step keeps holds at every honest node of every checked federation execution, now
and at every earlier state: `RungIngress.resident_classed`'s induction. -/
theorem fed_inv (P : Cand → Prop) {r : Rules} {honest : List Nat} {t : Federation.Trace} {f : Fed}
    (hx : Federation.Execution r honest t f) {ctx : Ctx} (hc : RungIngress.CheckedTrace ctx t)
    (hstep : ∀ env w e, CheckedEvent ctx e → (∀ d ∈ w.node.cands, P d) → ∀ c ∈ (step r env w e).1.node.cands, P c) :
    (∀ i ∈ honest, ∀ c ∈ (f.worlds i).node.cands, P c) ∧
    ∀ y ∈ t, ∀ i ∈ honest, ∀ c ∈ (y.1.worlds i).node.cands, P c := by
  induction hx with
  | init f h =>
    refine ⟨fun i hi c hc => ?_, fun y hy => by cases hy⟩
    rw [(h.2.2 i hi).2.2.2.1] at hc; cases hc
  | @next t f s ha hx ih =>
    have hct : RungIngress.CheckedTrace ctx t :=
      ⟨fun y hy => hc.1 y (List.mem_cons_of_mem _ hy), fun y hy => hc.2 y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨now, past⟩ := ih hct
    refine ⟨?_, fun y hy => ?_⟩
    · intro i hi c hcm
      cases hact : Federation.actor s with
      | none =>
        rw [Federation.apply_no_actor r f s hact i] at hcm
        exact now i hi c hcm
      | some a =>
        obtain ⟨j, env, e⟩ := a
        rw [Federation.apply_of_actor r f s hact i] at hcm
        split at hcm
        · subst i
          refine hstep env (f.worlds j) e ⟨fun cid d E sp es he => ?_, fun x he => ?_⟩ (now j hi) c hcm
          · subst he
            have hs : s = .process j env (.accept cid d E sp es) := by
              cases s <;> simp_all [Federation.actor]
            exact hc.1 (f, s) List.mem_cons_self j env cid d E sp es hs
          · subst he
            have hs : s = .process j env (.clawback x) := by
              cases s <;> simp_all [Federation.actor]
            exact hc.2 (f, s) List.mem_cons_self j env x hs
        · exact now i hi c hcm
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact now
      · exact past y hy

/-- **The invariant over every checked federation execution**, at every honest node, now and at every earlier state:
`RungIngress.resident_classed`'s premises and no other. -/
@[req "CHN-32"]
theorem resident_strong {r : Rules} {honest : List Nat} {t : Federation.Trace} {f : Fed}
    (hx : Federation.Execution r honest t f) {ctx : Ctx} (hc : RungIngress.CheckedTrace ctx t) :
    (∀ i ∈ honest, ∀ c ∈ (f.worlds i).node.cands, Strong ctx c) ∧
    ∀ y ∈ t, ∀ i ∈ honest, ∀ c ∈ (y.1.worlds i).node.cands, Strong ctx c :=
  fed_inv (Strong ctx) hx hc fun env w e he hw _ hc => step_strong r env w e he hw hc

/-! ## Over section 30's run -/

/-- A delivered partial, evicting or not, keeps every record's identity: an eviction removes records and a stored
partial writes only held signers. -/
theorem deliver_ident (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (st : ReceiptLifecycle.State)
    (j : Nat) (env : Env) (x : Exp) (h : Option Nat) (i : Nat) {c : Cand}
    (hc : c ∈ ((ReceiptLifecycle.apply keys g lcfg r st (.base (.fed (.deliverPartial j env x))) h).ls.cs.sw.fed.worlds
      i).node.cands) :
    ∃ d ∈ (st.ls.cs.sw.fed.worlds i).node.cands, ident d = ident c := by
  by_cases hij : i = j
  · subst hij
    rw [ReceiptQuota.deliver_node] at hc
    unfold ReceiptExpiry.receive at hc
    split at hc
    · exact ⟨c, (ReceiptExpiry.mem_evict.1 hc).1, rfl⟩
    · rw [ReceiptExpiry.receivePartial_stored] at hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      refine ⟨d, hd, ?_⟩
      unfold ReceiptExpiry.stored
      split <;> rfl
  · have hc' : c ∈ ((ReceiptExpiry.xapply g lcfg r st.lf (.deliverPartial j env x)).fed.worlds i).node.cands := hc
    rw [ReceiptLifecycle.xapply_other g lcfg r st.lf _ rfl hij] at hc'
    exact ⟨c, hc', rfl⟩

/-- **Where a record after a step of the layer comes from** (`ReceiptQuota.layer_origin` with the identity): a record
before it with the same identity, or the step is a kernel step of the record's node. -/
theorem layer_ident (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (st : ReceiptLifecycle.State)
    (s : RungAssembly.Step) (h : Option Nat) (i : Nat) {c : Cand}
    (hc : c ∈ ((ReceiptLifecycle.apply keys g lcfg r st s h).ls.cs.sw.fed.worlds i).node.cands) :
    (∃ d ∈ (st.ls.cs.sw.fed.worlds i).node.cands, ident d = ident c) ∨
      ∃ s₀ env e, s = .base (.fed s₀) ∧ Federation.actor (kernelStep g lcfg st.lf s₀) = some (i, env, e) ∧
        (ReceiptLifecycle.apply keys g lcfg r st s h).ls.cs.sw.fed.worlds i =
          (step r env (st.ls.cs.sw.fed.worlds i) e).1 := by
  have keep (hc : c ∈ (st.ls.cs.sw.fed.worlds i).node.cands) :
      ∃ d ∈ (st.ls.cs.sw.fed.worlds i).node.cands, ident d = ident c := ⟨c, hc, rfl⟩
  cases s with
  | assemble j cid m => rw [ReceiptLifecycle.fed_nonfed (by simp)] at hc; exact .inl (keep hc)
  | send j env cid m => rw [ReceiptLifecycle.fed_nonfed (by simp)] at hc; exact .inl (keep hc)
  | base b =>
    cases b with
    | chain b => rw [ReceiptLifecycle.fed_nonfed (by simp)] at hc; exact .inl (keep hc)
    | observe j b => rw [ReceiptLifecycle.fed_nonfed (by simp)] at hc; exact .inl (keep hc)
    | fed s₀ =>
      by_cases hd : ∃ j env x, s₀ = .deliverPartial j env x
      · obtain ⟨j, env, x, rfl⟩ := hd
        exact .inl (deliver_ident keys g lcfg r st j env x h i hc)
      · have hf := ReceiptQuota.fed_step keys g lcfg r st s₀ h fun j env x he => hd ⟨j, env, x, he⟩
        cases hact : Federation.actor (kernelStep g lcfg st.lf s₀) with
        | none =>
          rw [hf, Federation.apply_no_actor r _ _ hact i] at hc
          exact .inl (keep hc)
        | some a =>
          obtain ⟨j, env, e⟩ := a
          by_cases hij : i = j
          · subst hij
            refine .inr ⟨s₀, env, e, rfl, hact, ?_⟩
            rw [hf, Federation.apply_of_actor r _ _ hact i, if_pos rfl]
          · rw [hf, Federation.apply_of_actor r _ _ hact i, if_neg hij] at hc
            exact .inl (keep hc)

/-- Every federation step of a suffix of a history is a federation step of the history. -/
theorem fedT_sub (g : Guards) (lcfg : Config) :
    ∀ (T₂ T₁ : ReceiptLifecycle.Trace), ∀ z ∈ ReceiptQuota.fedT g lcfg T₁, z ∈ ReceiptQuota.fedT g lcfg (T₂ ++ T₁)
  | [], _, _, hz => hz
  | y :: T₂, T₁, z, hz => ReceiptQuota.fedT_mono g lcfg y _ z (fedT_sub g lcfg T₂ T₁ z hz)

theorem checked_sub {ctx : Ctx} {t t' : Federation.Trace} (h : ∀ z ∈ t, z ∈ t')
    (hc : RungIngress.CheckedTrace ctx t') : RungIngress.CheckedTrace ctx t :=
  ⟨fun y hy => hc.1 y (h y hy), fun y hy => hc.2 y (h y hy)⟩

/-- A predicate one checked kernel step keeps, and that a record with the same identity shares, holds at every honest
node of every run of section 30's layer whose federation steps are checked: `ReceiptQuota.inputs_inv`'s induction,
evicting deliveries included. -/
theorem layer_inv (P : Cand → Prop) (hkeep : ∀ c d, ident d = ident c → P d → P c)
    {cfg : RungAssembly.Cfg} {g : Guards} {lcfg : Config} {r : Rules} {honest : List Nat}
    {T : ReceiptLifecycle.Trace} {st : ReceiptLifecycle.State}
    (hx : ReceiptLifecycle.Execution cfg g lcfg r honest T st) {ctx : Ctx}
    (hC : RungIngress.CheckedTrace ctx (ReceiptQuota.fedT g lcfg T))
    (hstep : ∀ env w e, CheckedEvent ctx e → (∀ d ∈ w.node.cands, P d) → ∀ c ∈ (step r env w e).1.node.cands, P c)
    {i : Nat} (hi : i ∈ honest) : ∀ c ∈ (st.ls.cs.sw.fed.worlds i).node.cands, P c := by
  induction hx with
  | init st h =>
    intro c hc
    rw [(h.1.1.1.1.2.2 i hi).2.2.2.1] at hc
    cases hc
  | @next T st s lab ha hl hx ih =>
    have ih' := ih (checked_sub (fedT_sub g lcfg [(st, s, lab)] T) hC)
    intro c hc
    rcases layer_ident cfg.lc.pre.sweep.keys g lcfg r st s lab i hc with ⟨d, hd, hdc⟩ | ⟨s₀, env, e, rfl, hact, hw⟩
    · exact hkeep c d hdc (ih' d hd)
    · rw [hw] at hc
      have hC' : RungIngress.CheckedTrace ctx ((st.ls.cs.sw.fed, kernelStep g lcfg st.lf s₀) :: ReceiptQuota.fedT g lcfg T) :=
        hC
      refine hstep env _ e ⟨fun cid d E sp es he => ?_, fun x he => ?_⟩ ih' c hc
      · subst he
        exact hC'.1 _ List.mem_cons_self i env cid d E sp es
          (ReceiptQuota.actor_process hact (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h))
      · subst he
        exact hC'.2 _ List.mem_cons_self i env x
          (ReceiptQuota.actor_process hact (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h))

/-- **The invariant over section 30's run** (`CHN-14`, `CHN-30`, `CHN-32`, `CHN-35`). At every honest node of every
run of the expiry-aware lifecycle layer whose federation steps are checked by `RungIngress.check`, evicting deliveries
and re-registrations after one included, every resident is `Strong`. No premise beyond the run and the checked trace. -/
@[req "CHN-32"]
theorem layer_strong {cfg : RungAssembly.Cfg} {g : Guards} {lcfg : Config} {r : Rules} {honest : List Nat}
    {T : ReceiptLifecycle.Trace} {st : ReceiptLifecycle.State}
    (hx : ReceiptLifecycle.Execution cfg g lcfg r honest T st) {ctx : Ctx}
    (hC : RungIngress.CheckedTrace ctx (ReceiptQuota.fedT g lcfg T)) {i : Nat} (hi : i ∈ honest) :
    ∀ c ∈ (st.ls.cs.sw.fed.worlds i).node.cands, Strong ctx c :=
  layer_inv (Strong ctx) (fun _ _ h => strong_of_ident h) hx hC
    (fun env w e he hw _ hc => step_strong r env w e he hw hc) hi

/-- **Under `Kernel.Registration.preserve`, every Escape-role resident is not hot** on every checked run of section 30's
layer, at every honest node. -/
@[req "SPN-32"]
theorem layer_escape_role {cfg : RungAssembly.Cfg} {g : Guards} {lcfg : Config} {r : Rules}
    (hreg : r.registration = .preserve) {honest : List Nat} {T : ReceiptLifecycle.Trace} {st : ReceiptLifecycle.State}
    (hx : ReceiptLifecycle.Execution cfg g lcfg r honest T st) {ctx : Ctx}
    (hC : RungIngress.CheckedTrace ctx (ReceiptQuota.fedT g lcfg T)) {i : Nat} (hi : i ∈ honest) :
    ∀ c ∈ (st.ls.cs.sw.fed.worlds i).node.cands, c.isEscape = true → c.hot = false :=
  layer_inv Cool (fun _ _ h => cool_of_ident h) hx hC (fun env w e he hw _ hc => step_cool r hreg env w e he hw hc) hi

/-- A resident that is Escape-role and not hot, `Strong`: every rung of its ladder, the base first, is a checked
member's transaction. -/
theorem ladder_checked {ctx : Ctx} {c : Cand} (hs : Strong ctx c) (hh : c.hot = false) {k : Nat} {gr : Rung}
    (hg : c.ladder[k]? = some gr) : ∃ m, gr.tx = tx ctx m ∧ Checked ctx m := by
  cases k with
  | zero =>
    simp only [Cand.ladder, List.getElem?_cons_zero, Option.some.injEq] at hg
    subst hg
    obtain ⟨m, hm, hk, -⟩ := hs.2.2.1 hh
    exact ⟨m, hm, hk⟩
  | succ k =>
    simp only [Cand.ladder, List.getElem?_cons_succ] at hg
    exact hs.2.2.2 gr (List.mem_of_getElem? hg)

/-- **Every resident Escape and every rung of it** (`CHN-14`, `CHN-32`), under `Kernel.Registration.preserve`: on every
checked run of section 30's layer, every Escape-role resident of an honest node is not hot, and each rung of its
ladder, the base first, is the transaction of a checked member. -/
@[req "CHN-14"]
theorem layer_escape_checked {cfg : RungAssembly.Cfg} {g : Guards} {lcfg : Config} {r : Rules}
    (hreg : r.registration = .preserve) {honest : List Nat} {T : ReceiptLifecycle.Trace} {st : ReceiptLifecycle.State}
    (hx : ReceiptLifecycle.Execution cfg g lcfg r honest T st) {ctx : Ctx}
    (hC : RungIngress.CheckedTrace ctx (ReceiptQuota.fedT g lcfg T)) {i : Nat} (hi : i ∈ honest) {c : Cand}
    (hc : c ∈ (st.ls.cs.sw.fed.worlds i).node.cands) (he : c.isEscape = true) :
    c.hot = false ∧ ∀ (k : Nat) (gr : Rung), c.ladder[k]? = some gr → ∃ m, gr.tx = tx ctx m ∧ Checked ctx m := by
  have hh := layer_escape_role hreg hx hC hi c hc he
  exact ⟨hh, fun _ _ hg => ladder_checked (layer_strong hx hC hi c hc) hh hg⟩

/-! ## Composed with submission -/

/-- **Every Escape submission** on section 30's run (`CHN-14`, `CHN-30`, `DUR-29`), under `Kernel.Registration.preserve`
and checked ingress: it is a rung's send by an honest node, at an earlier state, of rung `k` of an Escape-role resident
that is not hot, and its transaction is a checked member's, which is escape-class, spends only inputs whose
`witness_utxo` is the vault's, and has no more vault-derived outputs than inputs (`EscapePays`).
`ReceiptLifecycle.submitted_origin` for the send, `EscapeDest.layer_escape_checked` at the send's state. -/
@[req "CHN-14"]
theorem escape_submitted {cfg : RungAssembly.Cfg} {g : Guards} {lcfg : Config} {r : Rules}
    (hreg : r.registration = .preserve) {honest : List Nat}
    {T : ReceiptLifecycle.Trace} {st : ReceiptLifecycle.State}
    (hx : ReceiptLifecycle.Execution cfg g lcfg r honest T st) {ctx : Ctx}
    (hC : RungIngress.CheckedTrace ctx (ReceiptQuota.fedT g lcfg T)) {i : Nat} {t : Tx}
    (hsub : (i, true, t) ∈ st.ls.subs) :
    i ∈ honest ∧
      (∃ T₁ T₂ st₀ env cid k lab, T = T₂ ++ (st₀, .send i env cid k, lab) :: T₁ ∧
        ∃ c gr, RungAssembly.escapeAt (st₀.ls.cs.sw.fed.worlds i).node cid = some c ∧ c.ladder[k]? = some gr ∧
          gr.tx = t ∧ c.hot = false) ∧
      ∃ m, t = tx ctx m ∧ Checked ctx m ∧ EscapePays ctx m := by
  obtain ⟨hi, T₁, T₂, st₀, env, cid, k, lab, hT, c, gr, -, hesc, hg, hgt, -⟩ :=
    ReceiptLifecycle.submitted_origin hx hsub
  have hx₀ := (ReceiptLifecycle.prefix_exec hx hT).1
  have hC₀ : RungIngress.CheckedTrace ctx (ReceiptQuota.fedT g lcfg T₁) := by
    refine checked_sub (fun z hz => ?_) hC
    have := fedT_sub g lcfg (T₂ ++ [(st₀, .send i env cid k, lab)]) T₁ z hz
    rw [hT]
    simpa using this
  obtain ⟨hcm, -, he⟩ := RungAssembly.escapeAt_some hesc
  obtain ⟨hh, hl⟩ := layer_escape_checked hreg hx₀ hC₀ hi hcm he
  obtain ⟨m, hm, hk⟩ := hl k gr hg
  exact ⟨hi, ⟨T₁, T₂, st₀, env, cid, k, lab, hT, c, gr, hesc, hg, hgt, hh⟩, m, hgt ▸ hm, hk, checked_pays hk⟩

/-- **Every base-path submission, a claw-back's included** (`CHN-35`, `DUR-29`), on the lifecycle run
(`Lifecycle.Execution`, the run `Lifecycle.base_origin` holds on, under its premise `Kernel.Reauth.beforeSend`) whose
federation steps are checked: a kernel send by an honest node, at an earlier state, of a resident that is not
Escape-role and is either a hot spend or a claw-back record (`Assembly.classOf`); a claw-back's transaction is a checked
member's, escape-class, and, under `CHN-35`'s rule as it stands, with no vault-derived output. -/
@[req "CHN-35"]
theorem clawback_submitted {cfg : RungAssembly.Cfg} {r : Rules} (hre : r.reauth = .beforeSend)
    {honest : List Nat} {T : Lifecycle.Trace} {st : Lifecycle.State} (hx : Lifecycle.Execution cfg r honest T st)
    {ctx : Ctx} (hC : RungIngress.CheckedTrace ctx (Threshold.fedOf T)) {i : Nat} {t : Tx}
    (hsub : (i, false, t) ∈ st.subs) :
    i ∈ honest ∧ ∃ T₁ T₂ st₀ env cid lab, T = T₂ ++ (st₀, .base (.fed (.process i env (.send cid))), lab) :: T₁ ∧
      ∃ c ∈ (st₀.cs.sw.fed.worlds i).node.cands, c.id = cid ∧ c.tx = t ∧ c.isEscape = false ∧
        ((Assembly.classOf c = .spend ∧ c.hot = true) ∨
          (Assembly.classOf c = .clawback ∧ ∃ m, t = tx ctx m ∧ Checked ctx m ∧
            (Classification.current = .required → NoChange ctx m))) := by
  obtain ⟨hi, T₁, T₂, st₀, env, cid, lab, hT, c, hcm, hid, htx, hesc, -⟩ := Lifecycle.base_origin hre hx hsub
  have hx₀ := (Lifecycle.prefix_exec hx hT).1
  obtain ⟨P, hP⟩ := Threshold.fedOf_suffix T₂ T₁ (st₀, _, lab)
  rw [hT, hP] at hC
  have hs := (resident_strong (Threshold.fed_exec hx₀) (Threshold.checked_suffix hC)).1 i hi c hcm
  refine ⟨hi, T₁, T₂, st₀, env, cid, lab, hT, c, hcm, hid, htx, hesc, ?_⟩
  cases hh : c.hot
  · obtain ⟨m, hm, hk, hr⟩ := hs.2.2.1 hh
    obtain ⟨hp, hn⟩ := hr hesc
    exact .inr ⟨by simp [Assembly.classOf, hesc, hp, hh], m, htx ▸ hm, hk, hn⟩
  · exact .inl ⟨by simp [Assembly.classOf, hesc, hh], rfl⟩

/-- **The same on section 30's run, on its quiet subdomain** (`ReceiptLifecycle.to_lifecycle`): every step neither an
evicting delivery nor a birth under an id resident at its acting node. Applied to a quiet prefix of a run it covers the
claw-backs sent within that prefix; a claw-back sent after an evicting delivery is not covered. -/
@[req "CHN-35"]
theorem clawback_submitted_quiet {cfg : RungAssembly.Cfg} {g : Guards} {lcfg : Config} {r : Rules}
    (hre : r.reauth = .beforeSend) {honest : List Nat}
    {T : ReceiptLifecycle.Trace} {st : ReceiptLifecycle.State}
    (hx : ReceiptLifecycle.Execution cfg g lcfg r honest T st)
    (hq : ∀ a ∈ T, ReceiptLifecycle.Quiet g lcfg r a.1 a.2.1 = true) {ctx : Ctx}
    (hC : RungIngress.CheckedTrace ctx (ReceiptQuota.fedT g lcfg T)) {i : Nat} {t : Tx}
    (hsub : (i, false, t) ∈ st.ls.subs) :
    i ∈ honest ∧ ∃ T₁ T₂ st₀ env cid lab,
      ReceiptLifecycle.forget g lcfg T = T₂ ++ (st₀, .base (.fed (.process i env (.send cid))), lab) :: T₁ ∧
      ∃ c ∈ (st₀.cs.sw.fed.worlds i).node.cands, c.id = cid ∧ c.tx = t ∧ c.isEscape = false ∧
        ((Assembly.classOf c = .spend ∧ c.hot = true) ∨
          (Assembly.classOf c = .clawback ∧ ∃ m, t = tx ctx m ∧ Checked ctx m ∧
            (Classification.current = .required → NoChange ctx m))) :=
  clawback_submitted hre (ReceiptLifecycle.to_lifecycle hx hq).1 hC hsub

/-! ## Exhibit-facing parameters

Each holds the reading the law's evidence rests on and one deliberately broken twin, which is not a historical value and
not current behaviour and exists so that a control fails. The general theorems above read neither. -/

/-- Gate 25's class test on the Escape. `escapeClass` is `RungIngress.check`'s. `withHot` is a twin that also lets an
Escape of hot class through, so that it can pay a descriptor other than the escape and the vault ones. -/
inductive Gate
  | escapeClass | withHot
  deriving DecidableEq, Repr

def currentGate : Gate := .escapeClass

/-- Gate 25 on an Escape with the class test widened to hot-class. -/
def escapeFaultWithHot (ctx : Ctx) (m : Member) : Option Policy.Code :=
  m.upstream <|> Evaluate.evaluate ctx.cfg m.psbt <|>
    (if (classOf ctx m == some .escape || classOf ctx m == some .hot) &&
        Classification.vaultOutputsBounded m.psbt.txInputs.length (Ingress.outputs ctx m)
      then none else some .PSBT_INCONSISTENT) <|>
    (if m.psbt.txInputs.all (·.sequence == Ingress.escapeSequence) then none else some .PSBT_INCONSISTENT)

/-- The check an exhibit's acceptance reads, under each gate. Under `withHot` a request whose spend passes its own gates
and whose Escape passes the widened gate 25 is handed to the kernel with the candidates `RungIngress.check` would write;
every other request is `RungIngress.check`'s. -/
def checkBy : Gate → Ctx → RungIngress.Request → Ingress.Verdict
  | .escapeClass, ctx, q => RungIngress.check ctx true q
  | .withHot, ctx, q =>
    if (Ingress.spendFault ctx q.spend).isNone && (escapeFaultWithHot ctx q.escape.member).isNone then
      .accepted (Ingress.cand ctx q.plain q.spend true q.fireAt)
        (RungIngress.withLadder ctx q (Ingress.cand ctx q.plain q.escape.member false none))
    else RungIngress.check ctx true q

/-- `CHN-35`'s no-change rule as an exhibit's claw-back check reads it, written out so that the workflow's flip of
`Classification.current` does not reach it. `required` is the rule as it stands; `keepChange` is a twin that checks the
claw-back under the withdrawn value, so that a claw-back can keep vault change. -/
inductive ClawRule
  | required | keepChange
  deriving DecidableEq, Repr

def currentClaw : ClawRule := .required

def clawCheckBy : ClawRule → Ctx → Ingress.ClawbackRequest → Option Cand
  | .required, ctx, q => Ingress.checkClawback ctx .required q
  | .keepChange, ctx, q => Ingress.checkClawback ctx .permitted q

end BtcPolicy.EscapeDest
