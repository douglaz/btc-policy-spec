import BtcPolicy.EscapeDest
/-! Where a base-path submission comes from on the expiry-aware lifecycle run (`BtcPolicy.ReceiptLifecycle`), evicting
deliveries and births after one included, and the claw-back half of the law "Escape destination" over that run.
`Lifecycle.base_origin` states the origin over `Lifecycle.Execution`, which that run gives only where no delivery
evicts and no step births under a resident id (`ReceiptLifecycle.to_lifecycle`), so
`EscapeDest.clawback_submitted_quiet` does not reach a claw-back sent after an eviction. New declarations beside the existing ones: no definition or theorem
statement changes and no kernel event is added. `docs/research/proof-boundaries.md` section 42 says what is carried and
what is not.

**The lift.** `EvictionOrigin.base_origin`: `Lifecycle.base_origin`'s conclusion on every run of the layer, under its
one premise `Kernel.Reauth.beforeSend`: a submission that is not an Escape is an honest node's kernel send, at an earlier
state of the run, of the resident the send selects, not Escape-role, its package test standing, due and
release-authorized at that state. The package test was earned at an earlier assembly the layer admitted
(`EvictionOrigin.Assembled`): `ClassAssembly.Assembled`'s facts with the class check read over the layer's possession
(`ReceiptLifecycle.candOk`), as `ReceiptLifecycle.admits` reads it, and with one fact that run had no need to state: at
every state since that assembly, the node held a record with the same id, transaction and pair whose package test stood
(`EvictionOrigin.Standing`).

**An eviction and a birth after it.** An eviction removes records and changes none of the others
(`EvictionOrigin.deliver_package`), and a birth starts with no package test (`Kernel.born`), so neither gives a record a
package test it did not earn. `EvictionOrigin.reassembled_after_eviction`: under `Kernel.Registration.preserve`, a
record under an evicted id whose package test stands was assembled after the eviction, and a birth under the id lies
between the two: an assembly before the eviction authorizes no send after it. The premise is this theorem's alone; the
lift does not take it.

**Composed.** `EvictionOrigin.clawback_submitted`: `EscapeDest.clawback_submitted`'s conclusion on every checked run of
the layer, by the lift and `EscapeDest.layer_strong`. -/

namespace BtcPolicy.EvictionOrigin
open BtcPolicy.Kernel BtcPolicy.Ledger BtcPolicy.FedSilence
open BtcPolicy.Ingress (Ctx tx)
open BtcPolicy.RungAssembly (Cfg)
open BtcPolicy.ReceiptLifecycle (State Trace Execution)

/-! ## One step -/

/-- The Hot budget's staged refusal maps acceptances alone: a kernel step it leaves as anything but an acceptance or a
refusal is the step it was given. -/
theorem kernelStep_eq {g : Guards} {lcfg : Config} {F : LFed} {s : Federation.Step} {i : Nat} {env : Env} {e : Event}
    (h : kernelStep g lcfg F s = .process i env e) (ha : ∀ cid d E sp es, e ≠ .accept cid d E sp es)
    (hr : ∀ cid d E p code, e ≠ .refuse cid d E p code) : s = .process i env e := by
  cases s with
  | process j env' e' =>
    simp only [kernelStep, Federation.Step.process.injEq] at h
    obtain ⟨rfl, rfl, he⟩ := h
    cases e' with
    | accept cid d E sp es =>
      simp only [kernelEvent] at he
      split at he
      · exact absurd he.symm (hr _ _ _ _ _)
      · exact absurd he.symm (ha _ _ _ _ _)
    | _ => simp only [kernelEvent] at he; rw [he]
  | _ => simp [kernelStep] at h

/-- Node `i` holds a record with candidate `c`'s id, transaction and pair whose package test stands. -/
def Standing (st : State) (i : Nat) (c : Cand) : Prop :=
  ∃ d ∈ (st.ls.cs.sw.fed.worlds i).node.cands, d.id = c.id ∧ d.tx = c.tx ∧ d.pair = c.pair ∧ d.packageOk = true

/-- A delivered partial, evicting or not, leaves each record it keeps with its id, transaction, pair and package test:
an eviction removes records and a stored partial writes only held signers. -/
theorem deliver_package (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (st : State) (j : Nat) (env : Env)
    (x : Exp) (h : Option Nat) (i : Nat) {c : Cand}
    (hc : c ∈ ((ReceiptLifecycle.apply keys g lcfg r st (.base (.fed (.deliverPartial j env x))) h).ls.cs.sw.fed.worlds
      i).node.cands) :
    ∃ d ∈ (st.ls.cs.sw.fed.worlds i).node.cands,
      d.id = c.id ∧ d.tx = c.tx ∧ d.pair = c.pair ∧ d.packageOk = c.packageOk := by
  by_cases hij : i = j
  · subst hij
    rw [ReceiptQuota.deliver_node] at hc
    unfold ReceiptExpiry.receive at hc
    split at hc
    · exact ⟨c, (ReceiptExpiry.mem_evict.1 hc).1, rfl, rfl, rfl, rfl⟩
    · rw [ReceiptExpiry.receivePartial_stored] at hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      refine ⟨d, hd, ?_⟩
      unfold ReceiptExpiry.stored
      split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · have hc' : c ∈ ((ReceiptExpiry.xapply g lcfg r st.lf (.deliverPartial j env x)).fed.worlds i).node.cands := hc
    rw [ReceiptLifecycle.xapply_other g lcfg r st.lf _ rfl hij] at hc'
    exact ⟨c, hc', rfl, rfl, rfl, rfl⟩

/-- **Where a standing package test comes from.** After any step of the layer, a record at node `i` whose package test
stands is one whose test stood before the step, or the step is node `i`'s assembly under its id and a record with its
id, transaction and pair passed the kernel's package test there. -/
@[req "SPN-39"]
theorem standing_step (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (st : State) (s : RungAssembly.Step)
    (h : Option Nat) (i : Nat) {c : Cand}
    (hc : c ∈ ((ReceiptLifecycle.apply keys g lcfg r st s h).ls.cs.sw.fed.worlds i).node.cands)
    (hp : c.packageOk = true) :
    Standing st i c ∨ ∃ env, s = .base (.fed (.process i env (.packageAccepted c.id))) ∧
      ∃ d ∈ (st.ls.cs.sw.fed.worlds i).node.cands, d.id = c.id ∧ d.tx = c.tx ∧ d.pair = c.pair ∧
        due r env (st.ls.cs.sw.fed.worlds i).node d = true ∧
        releaseAuthorized r (st.ls.cs.sw.fed.worlds i).node d = true ∧ d.released = true ∧
        heldQuorum (st.ls.cs.sw.fed.worlds i).node.t d = true := by
  have keep (hc : c ∈ (st.ls.cs.sw.fed.worlds i).node.cands) : Standing st i c := ⟨c, hc, rfl, rfl, rfl, hp⟩
  cases s with
  | assemble j cid m => rw [ReceiptLifecycle.fed_nonfed (by simp)] at hc; exact .inl (keep hc)
  | send j env cid m => rw [ReceiptLifecycle.fed_nonfed (by simp)] at hc; exact .inl (keep hc)
  | base b =>
    cases b with
    | chain b => rw [ReceiptLifecycle.fed_nonfed (by simp)] at hc; exact .inl (keep hc)
    | observe j b => rw [ReceiptLifecycle.fed_nonfed (by simp)] at hc; exact .inl (keep hc)
    | fed s₀ =>
      by_cases hdel : ∃ j env x, s₀ = .deliverPartial j env x
      · obtain ⟨j, env, x, rfl⟩ := hdel
        obtain ⟨d, hd, h1, h2, h3, h4⟩ := deliver_package keys g lcfg r st j env x h i hc
        exact .inl ⟨d, hd, h1, h2, h3, h4.trans hp⟩
      · have hf := ReceiptQuota.fed_step keys g lcfg r st s₀ h fun j env x he => hdel ⟨j, env, x, he⟩
        cases hact : Federation.actor (kernelStep g lcfg st.lf s₀) with
        | none =>
          rw [hf, Federation.apply_no_actor r _ _ hact i] at hc
          exact .inl (keep hc)
        | some a =>
          obtain ⟨j, env, e⟩ := a
          by_cases hij : i = j
          · subst hij
            rw [hf, Federation.apply_of_actor r _ _ hact i, if_pos rfl] at hc
            rcases Sweep.packageOk_origin r env _ e hc hp with hk | ⟨rfl, d, hd, rest⟩
            · exact .inl hk
            · have hs := kernelStep_eq (Sweep.actor_packageAccepted hact) (fun _ _ _ _ _ h => by cases h)
                (fun _ _ _ _ _ h => by cases h)
              subst hs
              exact .inr ⟨env, rfl, d, hd, rest⟩
          · rw [hf, Federation.apply_of_actor r _ _ hact i, if_neg hij] at hc
            exact .inl (keep hc)

/-! ## The origin of a standing package test -/

/-- Node `i` assembled candidate `c` earlier in `T` on the base path, and a record of it has stood since: an assembly
step for its id, taken in a state where a resident with the same id, transaction and pair passed `ReceiptLifecycle.candOk`
over the layer's possession and the kernel's own package test, `T₁` the history before that step; and at every state
after it, in `T₂`, node `i` held a record with that id, transaction and pair whose package test stood. -/
def Assembled (cfg : Cfg) (g : Guards) (lcfg : Config) (r : Rules) (T : Trace) (i : Nat) (c : Cand) : Prop :=
  ∃ T₁ T₂ st env h d, T = T₂ ++ (st, .base (.fed (.process i env (.packageAccepted c.id))), h) :: T₁ ∧
    d ∈ (st.ls.cs.sw.fed.worlds i).node.cands ∧ d.id = c.id ∧ d.tx = c.tx ∧ d.pair = c.pair ∧
    ReceiptLifecycle.candOk cfg st (ReceiptLifecycle.cls g lcfg T₁) i d = true ∧
    due r env (st.ls.cs.sw.fed.worlds i).node d = true ∧
    releaseAuthorized r (st.ls.cs.sw.fed.worlds i).node d = true ∧ d.released = true ∧
    heldQuorum (st.ls.cs.sw.fed.worlds i).node.t d = true ∧ ∀ q ∈ T₂, Standing q.1 i c

theorem Assembled.cons {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {T : Trace} {i : Nat} {c d : Cand}
    (y : State × RungAssembly.Step × Option Nat) (h : Assembled cfg g lcfg r T i d) (h1 : d.id = c.id)
    (h2 : d.tx = c.tx) (h3 : d.pair = c.pair) (hy : Standing y.1 i c) : Assembled cfg g lcfg r (y :: T) i c := by
  obtain ⟨T₁, T₂, st, env, h', e, rfl, he, e1, e2, e3, k1, k2, k3, k4, k5, hT₂⟩ := h
  refine ⟨T₁, y :: T₂, st, env, h', e, by rw [h1]; rfl, he, e1.trans h1, e2.trans h2, e3.trans h3, k1, k2, k3, k4, k5,
    fun q hq => ?_⟩
  rcases List.mem_cons.1 hq with rfl | hq
  · exact hy
  · obtain ⟨z, hz, z1, z2, z3, z4⟩ := hT₂ q hq
    exact ⟨z, hz, z1.trans h1, z2.trans h2, z3.trans h3, z4⟩

/-- **A standing package test was earned on the layer, and a record of the candidate has stood since.** On every run,
evicting deliveries and births included, a resident of an honest node whose package test stands was assembled earlier on that
run (`EvictionOrigin.Assembled`). `ClassAssembly.assembled_of_packageOk`'s induction over the layer's own steps. -/
@[req "SPN-39"]
theorem assembled_of_packageOk {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {honest : List Nat} {T : Trace}
    {st : State} (hx : Execution cfg g lcfg r honest T st) {i : Nat} (hi : i ∈ honest) :
    ∀ c ∈ (st.ls.cs.sw.fed.worlds i).node.cands, c.packageOk = true → Assembled cfg g lcfg r T i c := by
  induction hx with
  | init st h =>
    intro c hc
    rw [(h.1.1.1.1.2.2 i hi).2.2.2.1] at hc
    cases hc
  | @next T st s lab ha hl _ ih =>
    intro c hc hp
    rcases standing_step cfg.lc.pre.sweep.keys g lcfg r st s lab i hc hp with
      hs | ⟨env, rfl, d, hd, h1, h2, h3, hdue, hauth, hrel, hq⟩
    · obtain ⟨d, hd, h1, h2, h3, hpd⟩ := hs
      exact (ih d hd hpd).cons _ h1 h2 h3 ⟨d, hd, h1, h2, h3, hpd⟩
    · simp only [ReceiptLifecycle.admits, ReceiptLifecycle.mapStep, kernelStep, kernelEvent, ReceiptLifecycle.guard,
        Bool.and_eq_true, List.all_eq_true] at ha
      have hck := ha.1.1.2 d hd
      simp only [h1, beq_self_eq_true, Bool.not_true, Bool.false_or] at hck
      exact ⟨T, [], st, env, lab, d, rfl, hd, h1, h2, h3, hck, hdue, hauth, hrel, hq, fun q hq => by cases hq⟩

/-- **Every base-path submission is a kernel send's, on every run of the layer** (`DUR-29`): `Lifecycle.base_origin`
over `ReceiptLifecycle.Execution`, evicting deliveries and births after one included, under the same premise. Each entry
of the submission history that is not an Escape was added at a kernel send by honest node `i`, of the resident
`Kernel.send` selects under the id, which is not Escape-role, whose package test stands and which the send's own state
re-authorizes; the step submits its transaction, and its package test was earned at an earlier assembly the layer
admitted, with a record of that id, transaction and pair standing at every state between
(`EvictionOrigin.Assembled`). -/
@[req "DUR-29"]
theorem base_origin {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} (hr : r.reauth = .beforeSend)
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r honest T st) {i : Nat} {tx : Tx}
    (h : (i, false, tx) ∈ st.ls.subs) :
    i ∈ honest ∧ ∃ T₁ T₂ st₀ env cid lab, T = T₂ ++ (st₀, .base (.fed (.process i env (.send cid))), lab) :: T₁ ∧
      ∃ c ∈ (st₀.ls.cs.sw.fed.worlds i).node.cands, c.id = cid ∧ c.tx = tx ∧ c.isEscape = false ∧
        c.packageOk = true ∧ due r env (st₀.ls.cs.sw.fed.worlds i).node c = true ∧
        releaseAuthorized r (st₀.ls.cs.sw.fed.worlds i).node c = true ∧
        Sweep.submits r st₀.ls.cs.sw (.fed (.process i env (.send cid))) = [tx.id] ∧
        Assembled cfg g lcfg r T₁ i c := by
  induction hx with
  | init st h0 => rw [h0.1.2.2.2] at h; cases h
  | @next T st s lab ha hl hx ih =>
    have lift (h : (i, false, tx) ∈ st.ls.subs) : i ∈ honest ∧ ∃ T₁ T₂ st₀ env cid lab',
        (st, s, lab) :: T = T₂ ++ (st₀, .base (.fed (.process i env (.send cid))), lab') :: T₁ ∧
        ∃ c ∈ (st₀.ls.cs.sw.fed.worlds i).node.cands, c.id = cid ∧ c.tx = tx ∧ c.isEscape = false ∧
          c.packageOk = true ∧ due r env (st₀.ls.cs.sw.fed.worlds i).node c = true ∧
          releaseAuthorized r (st₀.ls.cs.sw.fed.worlds i).node c = true ∧
          Sweep.submits r st₀.ls.cs.sw (.fed (.process i env (.send cid))) = [tx.id] ∧
          Assembled cfg g lcfg r T₁ i c := by
      obtain ⟨hi, T₁, T₂, st₀, env, cid, lab', rfl, rest⟩ := ih h
      exact ⟨hi, T₁, (st, s, lab) :: T₂, st₀, env, cid, lab', rfl, rest⟩
    rw [ReceiptLifecycle.apply_subs] at h
    cases s with
    | assemble j cid m => exact lift h
    | send j env cid m =>
      simp only [ReceiptLifecycle.mapStep, Lifecycle.subsAfter] at h
      split at h
      · rcases List.mem_cons.1 h with he | h
        · simp at he
        · exact lift h
      · exact lift h
    | base b =>
      obtain ⟨b', hb'⟩ := ReceiptLifecycle.mapStep_base g lcfg st b
      rw [hb'] at h
      simp only [Lifecycle.subsAfter, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨j, env, cid, p, rfl, hp, hq⟩ := Lifecycle.mem_sentAt h
        simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        have hb : b = .fed (.process i env (.send cid)) := by
          cases b with
          | fed s₀ =>
            simp only [ReceiptLifecycle.mapStep, RungAssembly.Step.base.injEq, Sweep.Step.fed.injEq] at hb'
            rw [kernelStep_eq hb' (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)]
          | _ => simp [ReceiptLifecycle.mapStep] at hb'
        subst hb
        obtain ⟨c, hc, hpc, hpk, hgo, hsub⟩ := Lifecycle.sentBy_send hp
        simp only [Prod.mk.injEq] at hpc
        obtain ⟨he, rfl⟩ := hpc
        have hi : i ∈ honest := Threshold.actor_honest (ReceiptLifecycle.admits_fed ha) rfl
        have hcm := List.mem_of_find?_eq_some hc
        have hid : c.id = cid := by simpa using List.find?_some hc
        have hb : (Reauth.beforeSend == Reauth.beforeAssembly) = false := rfl
        simp only [hr, hb, Bool.false_or, Bool.and_eq_true] at hgo
        exact ⟨hi, T, [], st, env, cid, lab, rfl, c, hcm, hid, rfl, he.symm, hpk, hgo.1, hgo.2, hsub,
          assembled_of_packageOk hx hi c hcm hpk⟩
      · exact lift h

/-! ## After an eviction -/

/-- Under `Kernel.Registration.preserve`, a delivery an honest node's lookup evicts on leaves that node no record under
the id: `ReceiptLifecycle.evict_clears` at the one record per id `ReceiptLifecycle.ids_nodup` keeps. -/
theorem evict_empties {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} (hr : r.registration = .preserve)
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r honest T st) {i : Nat} (hi : i ∈ honest)
    {env : Env} {x : Exp} {h : Option Nat} (he : ReceiptExpiry.evictsAt st.lf (.deliverPartial i env x) = true) :
    ReceiptLifecycle.fcount (ReceiptLifecycle.apply cfg.lc.pre.sweep.keys g lcfg r st
      (.base (.fed (.deliverPartial i env x))) h).ls.cs.sw.fed i x.cid = 0 := by
  have hn := ReceiptLifecycle.ids_nodup hr hx hi
  have he' : ReceiptExpiry.evicts env (st.ls.cs.sw.fed.worlds i).node x.cid = true := he
  unfold ReceiptLifecycle.fcount
  rw [ReceiptQuota.deliver_node]
  unfold ReceiptExpiry.receive
  rw [if_pos he']
  exact ReceiptLifecycle.evict_clears hn he'

/-- **An assembly before an eviction authorizes no send after it** (`DUR-29`, `NCH-24`, `SPN-32`). Under
`Kernel.Registration.preserve`, let a delivery at honest node `i` evict on its id, and let node `i` hold, at the end of
the run, a record under that id whose package test stands, as every base-path send's does
(`EvictionOrigin.base_origin`). Then since the eviction some step birthed a record under the id at node `i`, and after
that birth node `i` assembled a record with the same id, transaction and pair: the class check over the layer's
possession and the kernel's package test, re-established after the re-registration. -/
@[req "DUR-29"]
theorem reassembled_after_eviction {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules}
    (hr : r.registration = .preserve) {honest : List Nat} {T : Trace} {st : State}
    (hx : Execution cfg g lcfg r honest T st) {i : Nat} (hi : i ∈ honest) {T₁ T₂ : Trace} {st₀ : State} {env : Env}
    {x : Exp} {h₀ : Option Nat} (hT : T = T₂ ++ (st₀, .base (.fed (.deliverPartial i env x)), h₀) :: T₁)
    (he : ReceiptExpiry.evictsAt st₀.lf (.deliverPartial i env x) = true) {c : Cand}
    (hc : c ∈ (st.ls.cs.sw.fed.worlds i).node.cands) (hid : c.id = x.cid) (hp : c.packageOk = true) :
    ∃ T₃ T₄ st' env' h' d, T₂ = T₄ ++ (st', .base (.fed (.process i env' (.packageAccepted c.id))), h') :: T₃ ∧
      (∃ q ∈ T₃, ReceiptLifecycle.born cfg.lc.pre.sweep.keys g lcfg r q.1 q.2.1 q.2.2 i c.id = true) ∧
      d ∈ (st'.ls.cs.sw.fed.worlds i).node.cands ∧ d.id = c.id ∧ d.tx = c.tx ∧ d.pair = c.pair ∧
      ReceiptLifecycle.candOk cfg st' (ReceiptLifecycle.cls g lcfg
        (T₃ ++ (st₀, .base (.fed (.deliverPartial i env x)), h₀) :: T₁)) i d = true ∧
      due r env' (st'.ls.cs.sw.fed.worlds i).node d = true ∧
      releaseAuthorized r (st'.ls.cs.sw.fed.worlds i).node d = true ∧ d.released = true ∧
      heldQuorum (st'.ls.cs.sw.fed.worlds i).node.t d = true := by
  have held {st' : State} {d : Cand} (hd : d ∈ (st'.ls.cs.sw.fed.worlds i).node.cands) (hd' : d.id = c.id)
      (h0 : ReceiptLifecycle.fcount st'.ls.cs.sw.fed i x.cid = 0) : False := by
    unfold ReceiptLifecycle.fcount at h0
    rw [List.countP_eq_zero] at h0
    exact h0 d hd (by simp [hd', hid])
  obtain ⟨B₁, B₂, st', env', h', d, hB, hd, h1, h2, h3, k1, k2, k3, k4, k5, hstand⟩ :=
    assembled_of_packageOk hx hi c hc hp
  have hB' := hB
  rw [hT] at hB'
  rcases List.append_eq_append_iff.1 hB' with ⟨A, hA, hE⟩ | ⟨A, hA, hE⟩
  · -- the eviction is after the assembly, so the record stood at every state after it
    exfalso
    refine held hc rfl (ReceiptLifecycle.along (fun st' => ReceiptLifecycle.fcount st'.ls.cs.sw.fed i x.cid = 0) hx hT
      (evict_empties hr (ReceiptLifecycle.prefix_exec hx hT).1 hi he) fun q hq h0 => ?_)
    obtain ⟨z, hz, z1, -⟩ := hstand q (by rw [hA]; exact List.mem_append_left _ hq)
    exact (held hz z1 h0).elim
  · cases A with
    | nil => simp at hE
    | cons y A =>
      simp only [List.cons_append, List.cons.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      refine ⟨A, B₂, st', env', h', d, hA, ?_, hd, h1, h2, h3, k1, k2, k3, k4, k5⟩
      refine Classical.byContradiction fun hno => ?_
      obtain ⟨hx', -⟩ := ReceiptLifecycle.prefix_exec hx hB
      refine held hd h1 (ReceiptLifecycle.no_send_until_birth hr hx' hi rfl he fun q hq => ?_).1
      cases hb : ReceiptLifecycle.born cfg.lc.pre.sweep.keys g lcfg r q.1 q.2.1 q.2.2 i x.cid
      · rfl
      · exact absurd ⟨q, hq, hid ▸ hb⟩ hno

/-! ## The claw-back half of "Escape destination" on the layer -/

/-- **Every base-path submission, a claw-back's included, on every run of the layer** (`CHN-35`, `DUR-29`):
`EscapeDest.clawback_submitted`'s conclusion over `ReceiptLifecycle.Execution` whose federation steps are checked, a
claw-back sent after an evicting delivery or after a birth under a resident id included. A base-path submission is a
kernel send by an honest node, at an earlier state, of a resident that is not Escape-role and is either a hot spend or a
claw-back record (`Assembly.classOf`); a claw-back's transaction is a checked member's, escape-class, and, under
`CHN-35`'s rule as it stands, with no vault-derived output. `EvictionOrigin.base_origin` for the send,
`EscapeDest.layer_strong` at the send's state; the premises are `EscapeDest.clawback_submitted`'s. -/
@[req "CHN-35"]
theorem clawback_submitted {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} (hre : r.reauth = .beforeSend)
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r honest T st) {ctx : Ctx}
    (hC : RungIngress.CheckedTrace ctx (ReceiptQuota.fedT g lcfg T)) {i : Nat} {t : Tx}
    (hsub : (i, false, t) ∈ st.ls.subs) :
    i ∈ honest ∧ ∃ T₁ T₂ st₀ env cid lab, T = T₂ ++ (st₀, .base (.fed (.process i env (.send cid))), lab) :: T₁ ∧
      ∃ c ∈ (st₀.ls.cs.sw.fed.worlds i).node.cands, c.id = cid ∧ c.tx = t ∧ c.isEscape = false ∧
        ((Assembly.classOf c = .spend ∧ c.hot = true) ∨
          (Assembly.classOf c = .clawback ∧ ∃ m, t = tx ctx m ∧ EscapeDest.Checked ctx m ∧
            (Classification.current = .required → EscapeDest.NoChange ctx m))) := by
  obtain ⟨hi, T₁, T₂, st₀, env, cid, lab, hT, c, hcm, hid, htx, hesc, -⟩ := base_origin hre hx hsub
  have hx₀ := (ReceiptLifecycle.prefix_exec hx hT).1
  have hC₀ : RungIngress.CheckedTrace ctx (ReceiptQuota.fedT g lcfg T₁) := by
    refine EscapeDest.checked_sub (fun z hz => ?_) hC
    have := EscapeDest.fedT_sub g lcfg (T₂ ++ [(st₀, .base (.fed (.process i env (.send cid))), lab)]) T₁ z hz
    rw [hT]
    simpa using this
  have hs := EscapeDest.layer_strong hx₀ hC₀ hi c hcm
  refine ⟨hi, T₁, T₂, st₀, env, cid, lab, hT, c, hcm, hid, htx, hesc, ?_⟩
  cases hh : c.hot
  · obtain ⟨m, hm, hk, hr⟩ := hs.2.2.1 hh
    obtain ⟨hp, hn⟩ := hr hesc
    exact .inr ⟨by simp [Assembly.classOf, hesc, hp, hh], m, htx ▸ hm, hk, hn⟩
  · exact .inl ⟨by simp [Assembly.classOf, hesc, hh], rfl⟩

/-! ## Exhibit-facing parameter

The reading the exhibits rest on and one deliberately broken twin, which is not a historical value and not current
behaviour and exists so that a control fails. The theorems above read neither. -/

/-- What an evicting delivery does to the registry. `removes` is the layer's: `ReceiptExpiry.receive` evicts. `keeps`
is a twin whose evicting delivery stores the partial and removes nothing, as a lifecycle run's delivery does. -/
inductive Evict
  | removes | keeps
  deriving DecidableEq, Repr

def currentEvict : Evict := .removes

/-- One step under each value. Under `keeps` an evicting delivery leaves the lifecycle state `Lifecycle.apply`'s; every
other step is the layer's. -/
def applyBy (ev : Evict) (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (st : State)
    (s : RungAssembly.Step) (h : Option Nat) : State :=
  match ev with
  | .removes => ReceiptLifecycle.apply keys g lcfg r st s h
  | .keeps =>
    if ReceiptLifecycle.evictsStep st s then
      { ReceiptLifecycle.apply keys g lcfg r st s h with
        ls := Lifecycle.apply r st.ls (ReceiptLifecycle.mapStep g lcfg st s) }
    else ReceiptLifecycle.apply keys g lcfg r st s h

/-- A schedule run from a state under each value, each step labelled as `ReceiptLifecycle.record` labels it. -/
def runBy (ev : Evict) (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) :
    State → List (RungAssembly.Step × Option (Option Nat)) → State
  | st, [] => st
  | st, a :: ss =>
    runBy ev keys g lcfg r (applyBy ev keys g lcfg r st a.1 (ReceiptLifecycle.labelOf st a)) ss

/-- Under the layer's value the run is `ReceiptLifecycle.record`'s. -/
theorem runBy_removes (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) :
    ∀ (ss : List (RungAssembly.Step × Option (Option Nat))) (T : Trace) (st : State),
      runBy .removes keys g lcfg r st ss = (ReceiptLifecycle.record keys g lcfg r T st ss).2
  | [], _, _ => rfl
  | _ :: ss, _, _ => runBy_removes keys g lcfg r ss _ _

end BtcPolicy.EvictionOrigin
