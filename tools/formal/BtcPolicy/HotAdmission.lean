import BtcPolicy.Admission
import BtcPolicy.RungIngress
import BtcPolicy.ReceiptQuota
/-! The system law "Hot admission bound" (row 5 of *The system laws* in `docs/research/proof-boundaries.md`), its
first formal target: `POL-20`'s bound, `Admission.fed_bridge`'s conclusion, restated over the ledgered federation run
checked by the rung-bearing ingress and over section 30's run with the receipt-time eviction and its refund. A module
of new declarations beside the existing ones: no definition or theorem statement changes, and no kernel event is
added. Section 39 of that record says what is carried and what is not.

**The rung-bearing ingress.** `HotAdmission.fed_bridge_rung` is `Admission.fed_bridge` with
`RungIngress.CheckedTrace` in place of `Ingress.CheckedTrace` and every other premise as `fed_bridge` takes it. The
rung-bearing check writes the Escape's ladder into the candidate and hands the kernel the spend `Ingress.check` accepts
(`RungIngress.check_strip`), so every row of an honest ledger is still a checked spend's reservation
(`HotAdmission.row_checked_rung`).

**The count on a run with eviction.** `Admission.Counted` is stated over `FedSilence.lrun`, where a delivered partial
is `Ledger.sysStep` on `Kernel.Event.receivePartial` and never refunds. Section 30's ledgers are `ReceiptExpiry.xrun`,
where a delivery the receiver's lookup evicts on refunds an unexposed reservation (`ReceiptExpiry.sysRecv`, `POL-18`:
refundable "whether `SPN-41`'s prune pass collected it or `NCH-24`'s lookup evicted it"). Read on such a run's start and
steps, `Admission.Counted` can hold of a reservation the run refunded, and the bound with it as the count is false on a
legal, checked run (`Exhibits.HotAdmission.old_count_breaks_bound`). `HotAdmission.Counted` is a new supplied
per-node count beside it, accepted under the panel rule, two of two: `Admission.Counted`'s terms read on
`ReceiptExpiry.xrun`, with the keep test also at every delivery the node's lookup evicts on (`HotAdmission.Keeps`). On
every schedule no delivery of which evicts the two counts are one (`HotAdmission.counted_iff`).

**The bound on that run.** `HotAdmission.xfed_bridge` is `fed_bridge`'s conclusion over `ReceiptExpiry.xrun`, its
acceptances checked by `RungIngress.CheckedTrace`, with `HotAdmission.Counted` as the supplied count; `hinv`
(`HotAdmission.x_le_cap`), `hamt` (`HotAdmission.x_row_checked`) and `hcohort` (`HotAdmission.x_cohort_count`) are
derived from the run. Every run of section 30's layer starts at `HotAdmission.start`, its ledgered federation is that
run over its federation steps, and its federation history is that run's trace (`HotAdmission.to_xtrace`), so
`HotAdmission.life_bridge` states the bound at the ledgers every such run ends with.

**What stays supplied.** As in `fed_bridge`: the settlement and release guard values, empty start ledgers, the checked
trace, a collision-free commitment id, distinct cohort ids, each cohort amount a checked spend's outflow, each node's
HotClock samples at or before its cut, and for each cohort spend `q` distinct nodes at which it is counted; which nodes
are honest, `q` as `t − c` and the cut list's length as `n − c` stay the caller's. The refund guard is not read by
the theorems: under `Ledger.Refund.onCollection`, the value as it stands, the rows a prune pass or an evicting delivery
drops are exactly `POL-18`'s refunds (`Ledger.prune_refunds_only_unexposed_and_expired`,
`ReceiptExpiry.refund_only_permitted`), which is what makes the count read "counting only reservations not refunded
while unexposed".

**What is not claimed.** The bound is on admitted outflow at acceptance; no premise asks for a release, a send or a
completion, and `POL-20` says it "MUST NOT be presented as a bound on funds completing or lost in an arbitrary rolling
window".

**Controls.** Three exhibit-facing parameters, each with one deliberately broken twin read only by an exhibit:
`HotAdmission.currentCount` (`pruneOnly`, a keep test that ignores eviction), `HotAdmission.currentEvict`
(`retain`, an eviction that refunds nothing) and `HotAdmission.currentSpend` (`rungTx`, a rung-bearing check that
hands the kernel another spend). None is a historical value or current behaviour. -/

namespace BtcPolicy.HotAdmission
open BtcPolicy.Clocks BtcPolicy.Kernel BtcPolicy.Ledger BtcPolicy.FedSilence
open BtcPolicy.ReceiptExpiry (xapply xrun evicts evictsAt sysRecv)
open BtcPolicy.Admission (nodeTrace Kin Reserves cuts)

/-! ## The bridge from checked rows -/

/-- `Ledger.bridge` with `hamt` read off rows that are checked spends' reservations: with a collision-free commitment
id, a row under a cohort spend's id has that spend's amount. -/
theorem bridge_rows {cfg : Config} {ctx : Ingress.Ctx} (hid : ∀ a b, ctx.commitId a = ctx.commitId b → a = b)
    (q : Nat) (cohort : List Ledgers.Spend) (hnd : (cohort.map (·.1)).Nodup)
    (hval : ∀ s ∈ cohort, ∃ fits qr sp es, Ingress.check ctx fits qr = .accepted sp es ∧
      sp.id = s.1 ∧ sp.tx.outflow = s.2)
    (cs : List NodeCut)
    (hrow : ∀ k ∈ cs, ∀ row ∈ k.led, ∃ qr sp es, Ingress.check ctx true qr = .accepted sp es ∧
      sp.id = row.cid ∧ sp.tx.outflow = row.amount)
    (hinv : ∀ k ∈ cs, liveSum k.led ≤ cfg.cap) (hcohort : ∀ s ∈ cohort, q ≤ cohortCount cfg.window cs s.1) :
    q * Ledgers.outflow cohort ≤ cs.length * cfg.cap := by
  refine bridge cfg q cohort cs hnd ?_ hinv hcohort
  intro k hk s hs row hr hcid
  obtain ⟨q', sp', es', hq', h1, h2⟩ := hrow k hk row hr
  obtain ⟨fits, qq, sp, es, hq, hid1, hout⟩ := hval s hs
  have htx := (Ingress.one_amount_per_commitment hid hq hq' (by rw [hid1, ← hcid, h1])).1
  rw [← h2, ← htx, hout]

/-! ## The ledgered run checked by the rung-bearing ingress -/

/-- `Admission.row_checked` with the rung-bearing check: from an empty ledger, every row of node `i`'s ledger is the
reservation of a spend `Ingress.check` accepted (`RungIngress.check_strip`), with the row's commitment id, outflow and
signed expiry. -/
@[req "POL-18"]
theorem row_checked_rung {g : Guards} {cfg : Config} {r : Rules} {F : LFed} {ss : List Federation.Step}
    {t : Federation.Trace} {ctx : Ingress.Ctx} (hc : RungIngress.CheckedTrace ctx (ltrace g cfg r t F ss))
    {i : Nat} (h0 : F.leds i = []) {row : Res} (hrow : row ∈ (lrun g cfg r F ss).leds i) :
    ∃ q sp es, Ingress.check ctx true q = .accepted sp es ∧ sp.id = row.cid ∧
      sp.tx.outflow = row.amount ∧ sp.expiry = row.expiry := by
  rcases Admission.row_origin g cfg r i ss F row hrow with
    ⟨x, hx, -⟩ | ⟨a, b, envR, cid, d, E, sp, es, hss, hres, h1, h2, -, h4⟩
  · rw [h0] at hx; cases hx
  · have hm := Admission.mem_ltrace g cfg r (.process i envR (.accept cid d E sp es)) b a t F
    rw [← hss, Admission.kernelStep_admitted hres] at hm
    obtain ⟨q, hq⟩ := hc.1 _ hm i envR cid d E sp es rfl
    exact ⟨q.plain, sp, _, RungIngress.check_strip hq, h1, h2, h4⟩

/-- **`POL-20`'s bound over the ledgered run checked by the rung-bearing ingress.** `Admission.fed_bridge`'s
conclusion with `RungIngress.CheckedTrace` in place of `Ingress.CheckedTrace`, every other premise as `fed_bridge`
takes it, the count `Admission.Counted` among them; `hinv` (`Admission.led_le_cap`), `hamt` (from
`HotAdmission.row_checked_rung`) and `hcohort` (`Admission.cohort_count`) derived. -/
@[req "POL-20"]
theorem fed_bridge_rung {g : Guards} (hs : g.settlement = .retainOnMempool)
    (hr : g.release = .acceptedAdmission) {cfg : Config} {r : Rules} {F : LFed}
    {ss : List Federation.Step} {t : Federation.Trace} {honest : List Nat}
    (h0 : ∀ i ∈ honest, F.leds i = []) {ctx : Ingress.Ctx}
    (hc : RungIngress.CheckedTrace ctx (ltrace g cfg r t F ss))
    (hid : ∀ a b, ctx.commitId a = ctx.commitId b → a = b) (q : Nat) (cohort : List Ledgers.Spend)
    (hnd : (cohort.map (·.1)).Nodup)
    (hval : ∀ s ∈ cohort, ∃ fits qr sp es, Ingress.check ctx fits qr = .accepted sp es ∧
      sp.id = s.1 ∧ sp.tx.outflow = s.2)
    (now : Nat → Mono) (hclock : ∀ i ∈ honest, ∀ x ∈ nodeTrace i ss, x.1.mono.notAfter (now i) = true)
    (hcount : ∀ s ∈ cohort, ∃ acc : List Nat, acc.Nodup ∧ q ≤ acc.length ∧
      ∀ i ∈ acc, i ∈ honest ∧ Admission.Counted g cfg r F ss i s.1 (now i)) :
    q * Ledgers.outflow cohort ≤ honest.length * cfg.cap := by
  have h := bridge_rows (cfg := cfg) hid q cohort hnd hval (cuts (lrun g cfg r F ss) honest now)
    (by
      intro k hk row hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
      obtain ⟨qr, sp, es, hq, h1, h2, -⟩ := row_checked_rung hc (h0 i hi) hr
      exact ⟨qr, sp, es, hq, h1, h2⟩)
    (by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
      exact Admission.led_le_cap g cfg r F ss i (by rw [h0 i hi]; exact Nat.zero_le _))
    (by
      intro s hs'
      obtain ⟨acc, hnd', hq, hacc⟩ := hcount s hs'
      exact Nat.le_trans hq (Admission.cohort_count hs hr hclock hnd' (fun i hi => (hacc i hi).1)
        (fun i hi => (hacc i hi).2)))
  simpa [cuts] using h

/-! ## One node's ledger on the run with eviction -/

/-- The composed trace `ReceiptExpiry.xrun` leaves, newest first: each step with the federation it was taken in, an
acceptance as the Hot budget leaves it (`FedSilence.kernelStep`). `FedSilence.ltrace` with `ReceiptExpiry.xapply`. -/
def xtrace (g : Guards) (cfg : Config) (r : Rules) :
    Federation.Trace → LFed → List Federation.Step → Federation.Trace
  | t, _, [] => t
  | t, F, s :: ss => xtrace g cfg r ((F.fed, kernelStep g cfg F s) :: t) (xapply g cfg r F s) ss

theorem xrun_append (g : Guards) (cfg : Config) (r : Rules) (a b : List Federation.Step) :
    ∀ F : LFed, xrun g cfg r F (a ++ b) = xrun g cfg r (xrun g cfg r F a) b := by
  induction a with
  | nil => intro F; rfl
  | cons s a ih => intro F; exact ih _

theorem mem_xtrace_of_mem (g : Guards) (cfg : Config) (r : Rules) :
    ∀ (ss : List Federation.Step) (t : Federation.Trace) (F : LFed) {y : Federation.Fed × Federation.Step},
      y ∈ t → y ∈ xtrace g cfg r t F ss := by
  intro ss
  induction ss with
  | nil => intro t F y h; exact h
  | cons s ss ih => intro t F y h; exact ih _ _ (List.mem_cons_of_mem _ h)

theorem mem_xtrace (g : Guards) (cfg : Config) (r : Rules) (s : Federation.Step) (b : List Federation.Step) :
    ∀ (a : List Federation.Step) (t : Federation.Trace) (F : LFed),
      ((xrun g cfg r F a).fed, kernelStep g cfg (xrun g cfg r F a) s) ∈ xtrace g cfg r t F (a ++ s :: b) := by
  intro a
  induction a with
  | nil => intro t F; exact mem_xtrace_of_mem g cfg r b _ _ List.mem_cons_self
  | cons s' a ih => intro t F; exact ih _ _

theorem xtrace_snoc (g : Guards) (cfg : Config) (r : Rules) :
    ∀ (l : List Federation.Step) (t : Federation.Trace) (F : LFed) (s : Federation.Step),
      xtrace g cfg r t F (l ++ [s]) =
        ((xrun g cfg r F l).fed, kernelStep g cfg (xrun g cfg r F l) s) :: xtrace g cfg r t F l
  | [], _, _, _ => rfl
  | _ :: l, _, _, s => xtrace_snoc g cfg r l _ _ s

/-- Node `i`'s ledger after one step of `ReceiptExpiry.xapply`: unchanged; `Ledger.sysStep`'s at a node step or a
relay delivered to it; or `ReceiptExpiry.sysRecv`'s at a partial delivered to it. -/
theorem xapply_cases (g : Guards) (cfg : Config) (r : Rules) (F : LFed) (s : Federation.Step) (i : Nat) :
    (xapply g cfg r F s).leds i = F.leds i ∨
    (∃ env e, s = .process i env e ∧ (xapply g cfg r F s).leds i = (sysStep g cfg r env (F.sys i) e).1.led) ∨
    (∃ env m, s = .deliver i env m ∧
      (xapply g cfg r F s).leds i = (sysStep g cfg r env (F.sys i) (.receipt m.cid m.sender)).1.led) ∨
    (∃ env x, s = .deliverPartial i env x ∧
      (xapply g cfg r F s).leds i = (sysRecv g cfg env (F.sys i) x.msg x.input x.signer x.cid).led) := by
  cases s with
  | process j env e =>
    by_cases h : j = i
    · subst h
      exact .inr (.inl ⟨env, e, rfl,
        congrArg Sys.led (Admission.lapply_sys_self g cfg r F (.process j env e) rfl)⟩)
    · exact .inl (congrArg Sys.led (Admission.lapply_sys_other g cfg r F (.process j env e) (i := i)
        (fun env' e' h' => by simp only [Federation.actor, Option.some.injEq, Prod.mk.injEq] at h'; exact h h'.1)))
  | deliver j env m =>
    by_cases h : j = i
    · subst h
      exact .inr (.inr (.inl ⟨env, m, rfl,
        congrArg Sys.led (Admission.lapply_sys_self g cfg r F (.deliver j env m) rfl)⟩))
    · exact .inl (congrArg Sys.led (Admission.lapply_sys_other g cfg r F (.deliver j env m) (i := i)
        (fun env' e' h' => by simp only [Federation.actor, Option.some.injEq, Prod.mk.injEq] at h'; exact h h'.1)))
  | deliverPartial j env x =>
    by_cases h : j = i
    · subst h
      exact .inr (.inr (.inr ⟨env, x, rfl, by simp [xapply]⟩))
    · exact .inl (by simp [xapply, Ne.symm h])
  | unstaged j cid => exact .inl rfl
  | emit j cid => exact .inl rfl
  | inject m => exact .inl rfl
  | extract j => exact .inl rfl
  | forge x => exact .inl rfl

theorem xapply_sys_process (g : Guards) (cfg : Config) (r : Rules) (F : LFed) (i : Nat) (env : Env) (e : Event) :
    (xapply g cfg r F (.process i env e)).sys i = (sysStep g cfg r env (F.sys i) e).1 :=
  Admission.lapply_sys_self g cfg r F (.process i env e) rfl

theorem liveSum_sysRecv_le (g : Guards) (cfg : Config) (env : Env) (sys : Sys) (m : Sighash) (k s cid : Nat) :
    liveSum (sysRecv g cfg env sys m k s cid).led ≤ liveSum sys.led := by
  have hb := kept_le g.release (checked g.release env cfg.window sys.led (.receivePartial m k s cid)) sys.led false
    (liveSum_checked_le _ _ _ _ _)
  simp only [sysRecv, liveSum_markExposed]
  split
  · exact Nat.le_trans (by unfold refundAtPrune; exact liveSum_filter_le _ _) hb
  · exact hb

/-- A row after `ReceiptExpiry.sysRecv` is a row before it, up to `Admission.Kin`: the receipt and its refund only
drop rows or set their exposure bit. -/
theorem sysRecv_row {g : Guards} {cfg : Config} {env : Env} {sys : Sys} {m : Sighash} {k s cid : Nat} {row : Res}
    (h : row ∈ (sysRecv g cfg env sys m k s cid).led) : ∃ x ∈ sys.led, Kin x row := by
  simp only [sysRecv] at h
  obtain ⟨x, hx, hk⟩ := Admission.kin_markExposed h
  refine ⟨x, ?_, hk⟩
  split at hx
  · simp only [refundAtPrune, List.mem_filter] at hx
    exact Admission.mem_kept hx.1
  · exact Admission.mem_kept hx

/-- `hinv` on the run with eviction: from a ledger within the cap, node `i`'s ledger stays within it, an eviction's
refund included. For every value of every guard parameter. -/
@[req "POL-20"]
theorem x_le_cap (g : Guards) (cfg : Config) (r : Rules) (i : Nat) :
    ∀ (ss : List Federation.Step) (F : LFed), liveSum (F.leds i) ≤ cfg.cap →
      liveSum ((xrun g cfg r F ss).leds i) ≤ cfg.cap := by
  intro ss
  induction ss with
  | nil => intro F h; exact h
  | cons s ss ih =>
    intro F h
    refine ih (xapply g cfg r F s) ?_
    rcases xapply_cases g cfg r F s i with h1 | ⟨env, e, rfl, h1⟩ | ⟨env, m, rfl, h1⟩ | ⟨env, x, rfl, h1⟩
    · rw [h1]; exact h
    · rw [h1]; exact liveSum_sysStep g cfg r env (F.sys i) e h
    · rw [h1]; exact liveSum_sysStep g cfg r env (F.sys i) _ h
    · rw [h1]; exact Nat.le_trans (liveSum_sysRecv_le _ _ _ _ _ _ _ _) h

/-- **Every row has an acceptance behind it, on the run with eviction.** For every value of every guard parameter, a
row of node `i`'s ledger at the end of a schedule through `ReceiptExpiry.xrun` is a row it started with, up to `Kin`,
or the reservation a step of the schedule placed: node `i`'s admitted, fresh acceptance at the state the run reached,
with the row's commitment id, outflow, reservation time and signed expiry. -/
@[req "POL-18"]
theorem x_row_origin (g : Guards) (cfg : Config) (r : Rules) (i : Nat) :
    ∀ (ss : List Federation.Step) (F : LFed) (row : Res), row ∈ (xrun g cfg r F ss).leds i →
      (∃ x ∈ F.leds i, Kin x row) ∨
        ∃ a b envR cid d E sp es, ss = a ++ .process i envR (.accept cid d E sp es) :: b ∧
          Reserves g cfg r (xrun g cfg r F a) [] i envR cid d E sp es ∧
          sp.id = row.cid ∧ sp.tx.outflow = row.amount ∧ envR.mono = row.reservedAt ∧ sp.expiry = row.expiry := by
  intro ss
  induction ss with
  | nil => intro F row h; exact .inl ⟨row, h, rfl, rfl, rfl, rfl⟩
  | cons s ss ih =>
    intro F row h
    rcases ih (xapply g cfg r F s) row h with ⟨x, hx, hk⟩ | ⟨a, b, envR, cid, d, E, sp, es, hss, hres⟩
    · rcases xapply_cases g cfg r F s i with h1 | ⟨env, e, rfl, h1⟩ | ⟨env, m, rfl, h1⟩ | ⟨env, y, rfl, h1⟩
      · rw [h1] at hx; exact .inl ⟨x, hx, hk⟩
      · rw [h1] at hx
        rcases Admission.sysStep_row_origin g cfg r env (F.sys i) e hx with
          ⟨x', hx', hk'⟩ | ⟨cid, d, E, sp, es, rfl, hadm, hfresh, k1, k2, k3, k4⟩
        · exact .inl ⟨x', hx', hk'.trans hk⟩
        · exact .inr ⟨[], ss, env, cid, d, E, sp, es, rfl, ⟨hadm, hfresh⟩, k1.trans hk.1, k2.trans hk.2.1,
            k3.trans hk.2.2.1, k4.trans hk.2.2.2⟩
      · rw [h1] at hx
        rcases Admission.sysStep_row_origin g cfg r env (F.sys i) _ hx with
          ⟨x', hx', hk'⟩ | ⟨cid, d, E, sp, es, he, -⟩
        · exact .inl ⟨x', hx', hk'.trans hk⟩
        · cases he
      · rw [h1] at hx
        obtain ⟨x', hx', hk'⟩ := sysRecv_row hx
        exact .inl ⟨x', hx', hk'.trans hk⟩
    · exact .inr ⟨s :: a, b, envR, cid, d, E, sp, es, by rw [hss]; rfl, hres⟩

theorem x_kernelStep_admitted {g : Guards} {cfg : Config} {r : Rules} {F : LFed} {a : List Federation.Step}
    {i : Nat} {envR : Env} {cid : Nat} {d : Bool} {E : Wall} {sp es : Cand}
    (h : Reserves g cfg r (xrun g cfg r F a) [] i envR cid d E sp es) :
    kernelStep g cfg (xrun g cfg r F a) (.process i envR (.accept cid d E sp es)) =
      .process i envR (.accept cid d E sp es) :=
  Admission.kernelStep_admitted (a := []) h

/-- From an empty ledger, every row of a ledger of the run with eviction is the reservation of a spend
`Ingress.check` accepted, when the run's acceptances are checked by the rung-bearing ingress. -/
@[req "POL-18"]
theorem x_row_checked {g : Guards} {cfg : Config} {r : Rules} {F : LFed} {ss : List Federation.Step}
    {t : Federation.Trace} {ctx : Ingress.Ctx} (hc : RungIngress.CheckedTrace ctx (xtrace g cfg r t F ss))
    {i : Nat} (h0 : F.leds i = []) {row : Res} (hrow : row ∈ (xrun g cfg r F ss).leds i) :
    ∃ q sp es, Ingress.check ctx true q = .accepted sp es ∧ sp.id = row.cid ∧
      sp.tx.outflow = row.amount ∧ sp.expiry = row.expiry := by
  rcases x_row_origin g cfg r i ss F row hrow with
    ⟨x, hx, -⟩ | ⟨a, b, envR, cid, d, E, sp, es, hss, hres, h1, h2, -, h4⟩
  · rw [h0] at hx; cases hx
  · have hm := mem_xtrace g cfg r (.process i envR (.accept cid d E sp es)) b a t F
    rw [← hss, x_kernelStep_admitted hres] at hm
    obtain ⟨q, hq⟩ := hc.1 _ hm i envR cid d E sp es rfl
    exact ⟨q.plain, sp, _, RungIngress.check_strip hq, h1, h2, h4⟩

/-! ## `POL-20`'s count on the run with eviction -/

/-- Which steps the count's keep test reads at node `i`. `refundAware`, the count's: a prune pass at the node and a
delivery the node's lookup evicts on, the two points at which `POL-18`'s refund runs on this run. `pruneOnly` is a
deliberately broken twin, the prune passes alone, which keeps counting a reservation an eviction refunded; it is not a
historical value and not current behaviour, and exists so that a control fails. -/
inductive CountRule
  | refundAware | pruneOnly
  deriving DecidableEq, Repr

def currentCount : CountRule := .refundAware

/-- Whether a step is one at which the refund runs at node `i`, under each rule. -/
@[req "POL-18"]
def refunds : CountRule → Nat → LFed → Federation.Step → Bool
  | _, i, _, .process j _ e => j == i && e == .prune
  | .refundAware, i, F, .deliverPartial j env x => j == i && evicts env (F.fed.worlds j).node x.cid
  | _, _, _, _ => false

/-- `Ledger.pruneKeeps` on the run with eviction: each step at which the refund runs at node `i` keeps the named
reservation if node `i`'s ledger held it before that step. Other steps impose no condition. -/
@[req "POL-18"]
def Keeps (rule : CountRule) (g : Guards) (cfg : Config) (r : Rules) (i id : Nat) (reservedAt : Mono) :
    LFed → List Federation.Step → Bool
  | _, [] => true
  | F, s :: rest =>
    (if refunds rule i F s then
       !hasReservation (F.leds i) id reservedAt || hasReservation ((xapply g cfg r F s).leds i) id reservedAt
     else true) && Keeps rule g cfg r i id reservedAt (xapply g cfg r F s) rest

/-- `Admission.Counted`'s terms read on `ReceiptExpiry.xrun` under a keep rule: an admitted, fresh acceptance of a
spend with this id at node `i` over the run's own ledger (`Admission.Reserves` at the state the run reaches), at a
HotClock sample inside the interval ending at `now`, kept by every later step the rule reads. -/
def CountedBy (rule : CountRule) (g : Guards) (cfg : Config) (r : Rules) (F : LFed) (ss : List Federation.Step)
    (i id : Nat) (now : Mono) : Prop :=
  ∃ a b envR cid d E sp es, ss = a ++ .process i envR (.accept cid d E sp es) :: b ∧ sp.id = id ∧
    Reserves g cfg r (xrun g cfg r F a) [] i envR cid d E sp es ∧
    Mono.withinWindow envR.mono now cfg.window = true ∧
    Keeps rule g cfg r i sp.id envR.mono
      (xapply g cfg r (xrun g cfg r F a) (.process i envR (.accept cid d E sp es))) b = true

/-- **`POL-20`'s count at node `i` on the run with eviction**, the supplied per-node count of the bounds below,
accepted under the panel rule, two of two. `CountedBy .refundAware`: node `i` "accepted at a reservation time inside
that node's own interval", over the run's own ledger, "counting only reservations not refunded while unexposed by the
cut": every later prune pass at node `i` and every later delivery node `i`'s lookup evicts on keeps the reservation.
It is a premise, beside `Admission.Counted`, which it equals where no delivery evicts (`HotAdmission.counted_iff`). -/
@[req "POL-20"]
def Counted (g : Guards) (cfg : Config) (r : Rules) (F : LFed) (ss : List Federation.Step) (i id : Nat)
    (now : Mono) : Prop :=
  CountedBy .refundAware g cfg r F ss i id now

theorem nodeTrace_cons_sub (i : Nat) (s : Federation.Step) (b : List Federation.Step) :
    ∀ x ∈ nodeTrace i b, x ∈ nodeTrace i (s :: b) := by
  intro x hx
  simp only [nodeTrace]
  split
  · split
    · exact List.mem_cons_of_mem _ hx
    · exact hx
  · exact hx

/-- One step keeps a reservation the count keeps: at a refund point by the keep test, at any other step of node `i`
by `Ledger.hasReservation_sysStep`, a delivery the lookup does not evict on being `Ledger.sysStep`
(`ReceiptExpiry.sysRecv_unexpired`). -/
theorem step_has {g : Guards} (hs : g.settlement = .retainOnMempool) (hr : g.release = .acceptedAdmission)
    {cfg : Config} {r : Rules} {i id : Nat} {reservedAt now : Mono}
    (hwin : Mono.withinWindow reservedAt now cfg.window = true) (F : LFed) (s : Federation.Step)
    (hsample : ∀ x ∈ nodeTrace i [s], x.1.mono.notAfter now = true)
    (hk : (if refunds .refundAware i F s then
       !hasReservation (F.leds i) id reservedAt || hasReservation ((xapply g cfg r F s).leds i) id reservedAt
     else true) = true)
    (h : hasReservation (F.leds i) id reservedAt = true) :
    hasReservation ((xapply g cfg r F s).leds i) id reservedAt = true := by
  rcases xapply_cases g cfg r F s i with h1 | ⟨env, e, rfl, h1⟩ | ⟨env, m, rfl, h1⟩ | ⟨env, x, rfl, h1⟩
  · rw [h1]; exact h
  · by_cases he : e = .prune
    · subst he
      simpa [refunds, h] using hk
    · rw [h1]
      exact hasReservation_sysStep g hs hr cfg r env (F.sys i) e he id reservedAt now
        (hsample (env, e) (by simp [nodeTrace, Federation.actor])) hwin h
  · rw [h1]
    exact hasReservation_sysStep g hs hr cfg r env (F.sys i) _ (by simp) id reservedAt now
      (hsample (env, .receipt m.cid m.sender) (by simp [nodeTrace, Federation.actor])) hwin h
  · by_cases hev : evicts env (F.fed.worlds i).node x.cid = true
    · simpa [refunds, hev, h] using hk
    · rw [h1, ReceiptExpiry.sysRecv_unexpired g cfg r env (F.sys i) x.msg x.input x.signer x.cid
        (by simpa [LFed.sys] using hev)]
      exact hasReservation_sysStep g hs hr cfg r env (F.sys i) _ (by simp) id reservedAt now
        (hsample (env, .receivePartial x.msg x.input x.signer x.cid) (by simp [nodeTrace, Federation.actor])) hwin h

/-- A reservation the keep test keeps along a stretch, with node `i`'s samples there at or before the cut, is still
held at the end of the stretch. -/
theorem keeps_has {g : Guards} (hs : g.settlement = .retainOnMempool) (hr : g.release = .acceptedAdmission)
    {cfg : Config} {r : Rules} {i id : Nat} {reservedAt now : Mono}
    (hwin : Mono.withinWindow reservedAt now cfg.window = true) :
    ∀ (b : List Federation.Step) (F : LFed), (∀ x ∈ nodeTrace i b, x.1.mono.notAfter now = true) →
      Keeps .refundAware g cfg r i id reservedAt F b = true → hasReservation (F.leds i) id reservedAt = true →
      hasReservation ((xrun g cfg r F b).leds i) id reservedAt = true := by
  intro b
  induction b with
  | nil => intro F _ _ h; exact h
  | cons s b ih =>
    intro F hclock hk h
    simp only [Keeps, Bool.and_eq_true] at hk
    have hstep := step_has hs hr hwin F s
      (fun x hx => hclock x (by
        rw [show s :: b = [s] ++ b from rfl, Admission.nodeTrace_append]
        exact List.mem_append_left _ hx)) hk.1 h
    exact ih (xapply g cfg r F s) (fun y hy => hclock y (nodeTrace_cons_sub i s b y hy)) hk.2 hstep

/-- **A counted spend is charged at the cut, on the run with eviction.** Under the current settlement and release
values, when every HotClock sample node `i` takes is at or before its cut sample, a spend `Counted` at node `i` is
counted there by `Ledger.countsAt`. -/
@[req "POL-20"]
theorem x_counts_at_cut {g : Guards} (hs : g.settlement = .retainOnMempool)
    (hr : g.release = .acceptedAdmission) {cfg : Config} {r : Rules} {F : LFed}
    {ss : List Federation.Step} {i id : Nat} {now : Mono}
    (hclock : ∀ x ∈ nodeTrace i ss, x.1.mono.notAfter now = true)
    (h : Counted g cfg r F ss i id now) :
    countsAt cfg.window id { led := (xrun g cfg r F ss).leds i, now := now } = true := by
  obtain ⟨a, b, envR, cid, d, E, sp, es, rfl, rfl, ⟨ha, hfresh⟩, hwin, hkeep⟩ := h
  have hreserved := admitted_reserves g cfg r envR ((xrun g cfg r F a).sys i) cid d E sp es ha hfresh
  have htrace : nodeTrace i (a ++ .process i envR (.accept cid d E sp es) :: b) =
      nodeTrace i a ++ (envR, .accept cid d E sp es) :: nodeTrace i b := by
    rw [Admission.nodeTrace_append]; simp [nodeTrace, Federation.actor]
  have hsamples : ∀ x ∈ nodeTrace i b, x.1.mono.notAfter now = true :=
    fun x hx => hclock x (by rw [htrace]; simp [hx])
  have h1 : hasReservation
      ((xapply g cfg r (xrun g cfg r F a) (.process i envR (.accept cid d E sp es))).leds i) sp.id envR.mono = true := by
    have := congrArg Sys.led (xapply_sys_process g cfg r (xrun g cfg r F a) i envR (.accept cid d E sp es))
    simp only [LFed.sys] at this
    rw [this]; exact hreserved
  have hfinal := keeps_has hs hr hwin b _ hsamples hkeep h1
  rw [xrun_append]
  obtain ⟨row, hrow, hp⟩ := List.any_eq_true.1 hfinal
  have hp' : row.cid = sp.id ∧ row.reservedAt = envR.mono := by simpa using hp
  exact List.any_eq_true.2 ⟨row, hrow, by simp [hp'.1, hp'.2, hwin]⟩

/-- **The cross-node count on the run with eviction.** `q` distinct nodes of the cut list at which a spend is
`Counted` give `q` cuts that count it. -/
@[req "POL-20"]
theorem x_cohort_count {g : Guards} (hs : g.settlement = .retainOnMempool)
    (hr : g.release = .acceptedAdmission) {cfg : Config} {r : Rules} {F : LFed}
    {ss : List Federation.Step} {honest : List Nat} {now : Nat → Mono}
    (hclock : ∀ i ∈ honest, ∀ x ∈ nodeTrace i ss, x.1.mono.notAfter (now i) = true)
    {id : Nat} {acc : List Nat} (hnd : acc.Nodup) (hsub : ∀ i ∈ acc, i ∈ honest)
    (hc : ∀ i ∈ acc, Counted g cfg r F ss i id (now i)) :
    acc.length ≤ cohortCount cfg.window (cuts (xrun g cfg r F ss) honest now) id := by
  unfold cohortCount cuts
  rw [List.countP_map]
  exact Admission.length_le_countP acc honest hnd hsub fun i hi =>
    x_counts_at_cut hs hr (hclock i (hsub i hi)) (hc i hi)

/-- **`POL-20`'s bound on the ledgered run with the receipt-time eviction.** `Admission.fed_bridge`'s conclusion at
the ledgers `ReceiptExpiry.xrun` ends with, from empty ledgers, for any schedule, legal or not: its acceptances checked
by `RungIngress.CheckedTrace`, every other premise as `fed_bridge` takes it except the supplied count, which is
`HotAdmission.Counted`, not `Admission.Counted`; `hinv`, `hamt` and `hcohort` derived. -/
@[req "POL-20"]
theorem xfed_bridge {g : Guards} (hs : g.settlement = .retainOnMempool)
    (hr : g.release = .acceptedAdmission) {cfg : Config} {r : Rules} {F : LFed}
    {ss : List Federation.Step} {t : Federation.Trace} {honest : List Nat}
    (h0 : ∀ i ∈ honest, F.leds i = []) {ctx : Ingress.Ctx}
    (hc : RungIngress.CheckedTrace ctx (xtrace g cfg r t F ss))
    (hid : ∀ a b, ctx.commitId a = ctx.commitId b → a = b) (q : Nat) (cohort : List Ledgers.Spend)
    (hnd : (cohort.map (·.1)).Nodup)
    (hval : ∀ s ∈ cohort, ∃ fits qr sp es, Ingress.check ctx fits qr = .accepted sp es ∧
      sp.id = s.1 ∧ sp.tx.outflow = s.2)
    (now : Nat → Mono) (hclock : ∀ i ∈ honest, ∀ x ∈ nodeTrace i ss, x.1.mono.notAfter (now i) = true)
    (hcount : ∀ s ∈ cohort, ∃ acc : List Nat, acc.Nodup ∧ q ≤ acc.length ∧
      ∀ i ∈ acc, i ∈ honest ∧ Counted g cfg r F ss i s.1 (now i)) :
    q * Ledgers.outflow cohort ≤ honest.length * cfg.cap := by
  have h := bridge_rows (cfg := cfg) hid q cohort hnd hval (cuts (xrun g cfg r F ss) honest now)
    (by
      intro k hk row hrow
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
      obtain ⟨qr, sp, es, hq, h1, h2, -⟩ := x_row_checked hc (h0 i hi) hrow
      exact ⟨qr, sp, es, hq, h1, h2⟩)
    (by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
      exact x_le_cap g cfg r i ss F (by rw [h0 i hi]; exact Nat.zero_le _))
    (by
      intro s hs'
      obtain ⟨acc, hnd', hq, hacc⟩ := hcount s hs'
      exact Nat.le_trans hq (x_cohort_count hs hr hclock hnd' (fun i hi => (hacc i hi).1)
        (fun i hi => (hacc i hi).2)))
  simpa [cuts] using h

/-! ## Off eviction, the count is `Admission.Counted` -/

theorem unevicted_append (g : Guards) (cfg : Config) (r : Rules) (a b : List Federation.Step) :
    ∀ F : LFed, ReceiptExpiry.unevicted g cfg r F (a ++ b) =
      (ReceiptExpiry.unevicted g cfg r F a && ReceiptExpiry.unevicted g cfg r (xrun g cfg r F a) b) := by
  induction a with
  | nil => intro F; simp [ReceiptExpiry.unevicted, xrun]
  | cons s a ih =>
    intro F
    simp only [List.cons_append, ReceiptExpiry.unevicted, ih, Bool.and_assoc]
    rfl

/-- On a stretch no delivery of which evicts, the keep test is `Ledger.pruneKeeps` over node `i`'s own events. -/
theorem keeps_prune (g : Guards) (cfg : Config) (r : Rules) (i id : Nat) (reservedAt : Mono) :
    ∀ (b : List Federation.Step) (F : LFed), ReceiptExpiry.unevicted g cfg r F b = true →
      Keeps .refundAware g cfg r i id reservedAt F b = pruneKeeps g cfg r id reservedAt (F.sys i) (nodeTrace i b) := by
  intro b
  induction b with
  | nil => intro F _; rfl
  | cons s b ih =>
    intro F hu
    simp only [ReceiptExpiry.unevicted, Bool.and_eq_true, Bool.not_eq_true'] at hu
    have hx := ReceiptExpiry.xapply_unevicted g cfg r F s hu.1
    have hrest := ih (xapply g cfg r F s) hu.2
    cases s with
    | process j env e =>
      by_cases hji : j = i
      · subst hji
        have hsys := xapply_sys_process g cfg r F j env e
        have hled := congrArg Sys.led hsys
        have htr : nodeTrace j (.process j env e :: b) = (env, e) :: nodeTrace j b := by
          simp [nodeTrace, Federation.actor]
        simp only [LFed.sys] at hled
        rw [htr]
        simp only [Keeps, pruneKeeps, hrest, hsys, hled, refunds, beq_self_eq_true, Bool.true_and]
        rfl
      · have hsys : (xapply g cfg r F (.process j env e)).sys i = F.sys i :=
          Admission.lapply_sys_other g cfg r F (.process j env e) (i := i)
            (fun env' e' h' => by simp only [Federation.actor, Option.some.injEq, Prod.mk.injEq] at h'; exact hji h'.1)
        have htr : nodeTrace i (.process j env e :: b) = nodeTrace i b := by
          simp [nodeTrace, Federation.actor, hji]
        have hb : (j == i) = false := by simpa using hji
        rw [htr]
        simp [Keeps, hrest, hsys, refunds, hb]
    | deliver j env m =>
      by_cases hji : j = i
      · subst hji
        have hsys : (xapply g cfg r F (.deliver j env m)).sys j =
            (sysStep g cfg r env (F.sys j) (.receipt m.cid m.sender)).1 :=
          Admission.lapply_sys_self g cfg r F (.deliver j env m) rfl
        have htr : nodeTrace j (.deliver j env m :: b) = (env, .receipt m.cid m.sender) :: nodeTrace j b := by
          simp [nodeTrace, Federation.actor]
        rw [htr]
        simp only [Keeps, pruneKeeps, hrest, hsys, refunds, Bool.false_eq_true, if_false, Bool.true_and]
        simp
      · have hsys : (xapply g cfg r F (.deliver j env m)).sys i = F.sys i :=
          Admission.lapply_sys_other g cfg r F (.deliver j env m) (i := i)
            (fun env' e' h' => by simp only [Federation.actor, Option.some.injEq, Prod.mk.injEq] at h'; exact hji h'.1)
        have htr : nodeTrace i (.deliver j env m :: b) = nodeTrace i b := by
          simp [nodeTrace, Federation.actor, hji]
        rw [htr]
        simp only [Keeps, hrest, hsys, refunds, Bool.false_eq_true, if_false, Bool.true_and]
    | deliverPartial j env x =>
      have hev : evicts env (F.fed.worlds j).node x.cid = false := by simpa [evictsAt] using hu.1
      by_cases hji : j = i
      · subst hji
        have hsys : (xapply g cfg r F (.deliverPartial j env x)).sys j =
            (sysStep g cfg r env (F.sys j) (.receivePartial x.msg x.input x.signer x.cid)).1 := by
          rw [hx]; exact Admission.lapply_sys_self g cfg r F (.deliverPartial j env x) rfl
        have htr : nodeTrace j (.deliverPartial j env x :: b) =
            (env, .receivePartial x.msg x.input x.signer x.cid) :: nodeTrace j b := by
          simp [nodeTrace, Federation.actor]
        rw [htr]
        simp only [Keeps, pruneKeeps, hrest, hsys, refunds, hev, Bool.and_false, Bool.false_eq_true, if_false,
          Bool.true_and]
        simp
      · have hsys : (xapply g cfg r F (.deliverPartial j env x)).sys i = F.sys i := by
          rw [hx]
          exact Admission.lapply_sys_other g cfg r F (.deliverPartial j env x) (i := i)
            (fun env' e' h' => by simp only [Federation.actor, Option.some.injEq, Prod.mk.injEq] at h'; exact hji h'.1)
        have htr : nodeTrace i (.deliverPartial j env x :: b) = nodeTrace i b := by
          simp [nodeTrace, Federation.actor, hji]
        have hb : (j == i) = false := by simpa using hji
        rw [htr]
        simp [Keeps, hrest, hsys, refunds, hb]
    | unstaged j cid => simp only [Keeps, hrest, refunds]; rfl
    | emit j cid => simp only [Keeps, hrest, refunds]; rfl
    | inject m => simp only [Keeps, hrest, refunds]; rfl
    | extract j => simp only [Keeps, hrest, refunds]; rfl
    | forge x => simp only [Keeps, hrest, refunds]; rfl

/-- **Off eviction the count is `Admission.Counted`.** On a schedule no delivery of which evicts where
`ReceiptExpiry.xrun` takes it (`ReceiptExpiry.unevicted`), `HotAdmission.Counted` and `Admission.Counted` hold of the
same nodes and spends: the run is `FedSilence.lrun` (`ReceiptExpiry.xrun_lrun`) and the keep test is
`Ledger.pruneKeeps`. -/
@[req "POL-20"]
theorem counted_iff {g : Guards} {cfg : Config} {r : Rules} {F : LFed} {ss : List Federation.Step}
    (hu : ReceiptExpiry.unevicted g cfg r F ss = true) (i id : Nat) (now : Mono) :
    Counted g cfg r F ss i id now ↔ Admission.Counted g cfg r F ss i id now := by
  constructor
  · rintro ⟨a, b, envR, cid, d, E, sp, es, rfl, hid, hres, hwin, hk⟩
    rw [unevicted_append] at hu
    simp only [Bool.and_eq_true] at hu
    have hxl := (ReceiptExpiry.xrun_lrun g cfg r [] a F hu.1).1
    have hu2 := hu.2
    simp only [ReceiptExpiry.unevicted, Bool.and_eq_true] at hu2
    rw [keeps_prune g cfg r i sp.id envR.mono b _ hu2.2, xapply_sys_process, hxl] at hk
    rw [hxl] at hres
    exact ⟨a, b, envR, cid, d, E, sp, es, rfl, hid, hres, hwin, hk⟩
  · rintro ⟨a, b, envR, cid, d, E, sp, es, rfl, hid, hres, hwin, hk⟩
    rw [unevicted_append] at hu
    simp only [Bool.and_eq_true] at hu
    have hxl := (ReceiptExpiry.xrun_lrun g cfg r [] a F hu.1).1
    have hu2 := hu.2
    simp only [ReceiptExpiry.unevicted, Bool.and_eq_true] at hu2
    refine ⟨a, b, envR, cid, d, E, sp, es, rfl, hid, ?_, hwin, ?_⟩
    · rw [hxl]; exact hres
    · rw [keeps_prune g cfg r i sp.id envR.mono b _ hu2.2, xapply_sys_process, hxl]; exact hk

/-! ## On section 30's run -/

/-- The state a history starts from: that of its oldest step, or the end state of an empty history. -/
def start : ReceiptLifecycle.Trace → ReceiptLifecycle.State → ReceiptLifecycle.State
  | [], st => st
  | y :: T, _ => start T y.1

theorem start_cons (y : ReceiptLifecycle.State × RungAssembly.Step × Option Nat) (T : ReceiptLifecycle.Trace)
    (st' : ReceiptLifecycle.State) : start (y :: T) st' = start T y.1 := rfl

/-- A recorded schedule starts where the history it extends started. -/
theorem start_record (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) :
    ∀ (ss : List (RungAssembly.Step × Option (Option Nat))) (T : ReceiptLifecycle.Trace)
      (st : ReceiptLifecycle.State),
      start (ReceiptLifecycle.record keys g lcfg r T st ss).1 (ReceiptLifecycle.record keys g lcfg r T st ss).2 =
        start T st := by
  intro ss
  induction ss with
  | nil => intro T st; rfl
  | cons a ss ih =>
    intro T st
    show start (ReceiptLifecycle.record keys g lcfg r _ _ ss).1 (ReceiptLifecycle.record keys g lcfg r _ _ ss).2 = _
    rw [ih, start_cons]

/-- **`ReceiptLifecycle.to_xrun` with the start named.** Every run of section 30's layer starts at `start T st`, a
fresh state; its ledgered federation is `ReceiptExpiry.xrun` over its federation steps from there, and that run's
trace (`HotAdmission.xtrace`) is the run's federation history (`ReceiptQuota.fedT`). -/
@[req "NCH-24"]
theorem to_xtrace {cfg : RungAssembly.Cfg} {g : Guards} {lcfg : Config} {r : Rules} {honest : List Nat}
    {T : ReceiptLifecycle.Trace} {st : ReceiptLifecycle.State}
    (hx : ReceiptLifecycle.Execution cfg g lcfg r honest T st) :
    ReceiptLifecycle.Fresh honest (start T st) ∧
      xrun g lcfg r (start T st).lf (ReceiptLifecycle.fedSteps T) = st.lf ∧
      xtrace g lcfg r [] (start T st).lf (ReceiptLifecycle.fedSteps T) = ReceiptQuota.fedT g lcfg T := by
  induction hx with
  | init st h => exact ⟨h, rfl, rfl⟩
  | @next T st s lab ha hl hx ih =>
    obtain ⟨h0, hrun, htr⟩ := ih
    rw [start_cons]
    refine ⟨h0, ?_⟩
    cases s with
    | base b =>
      cases b with
      | fed s =>
        show xrun g lcfg r (start T st).lf (ReceiptLifecycle.fedSteps T ++ [s]) = _ ∧
          xtrace g lcfg r [] (start T st).lf (ReceiptLifecycle.fedSteps T ++ [s]) = _
        rw [ReceiptLifecycle.xrun_snoc, xtrace_snoc, hrun, htr]
        exact ⟨rfl, rfl⟩
      | chain b =>
        refine ⟨?_, htr⟩
        show _ = (ReceiptLifecycle.apply _ g lcfg r st (.base (.chain b)) lab).vf.lf
        rw [ReceiptLifecycle.apply_vf_other _ _ _ _ _ _ _ (by simp)]; exact hrun
      | observe j b =>
        refine ⟨?_, htr⟩
        show _ = (ReceiptLifecycle.apply _ g lcfg r st (.base (.observe j b)) lab).vf.lf
        rw [ReceiptLifecycle.apply_vf_other _ _ _ _ _ _ _ (by simp)]; exact hrun
    | assemble i cid m =>
      refine ⟨?_, htr⟩
      show _ = (ReceiptLifecycle.apply _ g lcfg r st (.assemble i cid m) lab).vf.lf
      rw [ReceiptLifecycle.apply_vf_other _ _ _ _ _ _ _ (by simp)]; exact hrun
    | send i env cid m =>
      refine ⟨?_, htr⟩
      show _ = (ReceiptLifecycle.apply _ g lcfg r st (.send i env cid m) lab).vf.lf
      rw [ReceiptLifecycle.apply_vf_other _ _ _ _ _ _ _ (by simp)]; exact hrun

/-- **A counted spend is charged at the end of section 30's run.** On every run of the expiry-aware lifecycle layer,
under the current settlement and release values, a spend `HotAdmission.Counted` at node `i` over the run's federation
steps from its start, with node `i`'s samples there at or before `now`, is counted by `Ledger.countsAt` at node `i`'s
ledger at the end of the run. -/
@[req "POL-20"]
theorem life_counts_at_cut {cfg : RungAssembly.Cfg} {g : Guards} (hs : g.settlement = .retainOnMempool)
    (hr : g.release = .acceptedAdmission) {lcfg : Config} {r : Rules} {honest : List Nat}
    {T : ReceiptLifecycle.Trace} {st : ReceiptLifecycle.State}
    (hx : ReceiptLifecycle.Execution cfg g lcfg r honest T st) {i id : Nat} {now : Mono}
    (hclock : ∀ x ∈ nodeTrace i (ReceiptLifecycle.fedSteps T), x.1.mono.notAfter now = true)
    (h : Counted g lcfg r (start T st).lf (ReceiptLifecycle.fedSteps T) i id now) :
    countsAt lcfg.window id { led := st.leds i, now := now } = true := by
  have hc := x_counts_at_cut hs hr hclock h
  rw [(to_xtrace hx).2.1] at hc
  exact hc

/-- **`POL-20`'s bound on section 30's run.** On every run of the expiry-aware lifecycle layer
(`ReceiptLifecycle.Execution`) whose federation steps are checked by `RungIngress.CheckedTrace`, at the ledgers of the
nodes `nodes` at the end of the run, each at its own HotClock sample: `Admission.fed_bridge`'s conclusion. The supplied
per-node count is `HotAdmission.Counted` over the run's federation steps from its start, not `Admission.Counted`, so a
reservation refunded at an evicting delivery is not counted; every other premise as `fed_bridge` takes it, with the
run's start ledgers empty and `hclock` over the run's federation steps. -/
@[req "POL-20"]
theorem life_bridge {cfg : RungAssembly.Cfg} {g : Guards} (hs : g.settlement = .retainOnMempool)
    (hr : g.release = .acceptedAdmission) {lcfg : Config} {r : Rules} {honest : List Nat}
    {T : ReceiptLifecycle.Trace} {st : ReceiptLifecycle.State}
    (hx : ReceiptLifecycle.Execution cfg g lcfg r honest T st) {nodes : List Nat}
    (h0 : ∀ i ∈ nodes, (start T st).leds i = []) {ctx : Ingress.Ctx}
    (hc : RungIngress.CheckedTrace ctx (ReceiptQuota.fedT g lcfg T))
    (hid : ∀ a b, ctx.commitId a = ctx.commitId b → a = b) (q : Nat) (cohort : List Ledgers.Spend)
    (hnd : (cohort.map (·.1)).Nodup)
    (hval : ∀ s ∈ cohort, ∃ fits qr sp es, Ingress.check ctx fits qr = .accepted sp es ∧
      sp.id = s.1 ∧ sp.tx.outflow = s.2)
    (now : Nat → Mono)
    (hclock : ∀ i ∈ nodes, ∀ x ∈ nodeTrace i (ReceiptLifecycle.fedSteps T), x.1.mono.notAfter (now i) = true)
    (hcount : ∀ s ∈ cohort, ∃ acc : List Nat, acc.Nodup ∧ q ≤ acc.length ∧
      ∀ i ∈ acc, i ∈ nodes ∧ Counted g lcfg r (start T st).lf (ReceiptLifecycle.fedSteps T) i s.1 (now i)) :
    q * Ledgers.outflow cohort ≤ nodes.length * lcfg.cap := by
  have htr := (to_xtrace hx).2.2
  rw [← htr] at hc
  exact xfed_bridge hs hr h0 hc hid q cohort hnd hval now hclock hcount

/-! ## Exhibit-facing parameters -/

/-- What an eviction does to the ledger. `refund` is the receipt as it stands (`ReceiptExpiry.sysRecv`, `POL-18`).
`retain` is a deliberately broken twin: the lookup evicts but the ledger keeps the charge, a ledger that does not
refund at an eviction where `POL-18` makes it refundable. It is not a historical value and not current behaviour; it
exists so that a control fails. -/
inductive EvictRule
  | refund | retain
  deriving DecidableEq, Repr

def currentEvict : EvictRule := .refund

/-- `ReceiptExpiry.sysRecv` with no refund at the eviction. -/
def sysRecvRetain (g : Guards) (cfg : Config) (env : Env) (sys : Sys) (m : Sighash) (k s cid : Nat) : Sys :=
  let after := ReceiptExpiry.wstep env sys.world m k s cid
  { world := after,
    led := markExposed after.node
      (kept g.release (checked g.release env cfg.window sys.led (.receivePartial m k s cid)) sys.led false) }

/-- `ReceiptExpiry.xapply` under each rule. -/
def xapplyBy : EvictRule → Guards → Config → Rules → LFed → Federation.Step → LFed
  | .refund, g, cfg, r, F, s => xapply g cfg r F s
  | .retain, g, cfg, _, F, .deliverPartial i env x =>
    let st := sysRecvRetain g cfg env (F.sys i) x.msg x.input x.signer x.cid
    { fed := { F.fed with worlds := fun j => if j = i then st.world else F.fed.worlds j },
      leds := fun j => if j = i then st.led else F.leds j }
  | .retain, g, cfg, r, F, s => lapply g cfg r F s

/-- A schedule run through `HotAdmission.xapplyBy`. -/
def xrunBy (rule : EvictRule) (g : Guards) (cfg : Config) (r : Rules) : LFed → List Federation.Step → LFed
  | F, [] => F
  | F, s :: ss => xrunBy rule g cfg r (xapplyBy rule g cfg r F s) ss

/-- Under the rule as it stands the run is `ReceiptExpiry.xrun`. -/
theorem xrunBy_refund (g : Guards) (cfg : Config) (r : Rules) :
    ∀ (ss : List Federation.Step) (F : LFed), xrunBy .refund g cfg r F ss = xrun g cfg r F ss := by
  intro ss
  induction ss with
  | nil => intro F; rfl
  | cons s ss ih => intro F; exact ih _

/-- What the rung-bearing check hands the kernel as the spend. `stripped` is `RungIngress.check`'s, the spend
`Ingress.check` accepts (`RungIngress.check_strip`). `rungTx` is a deliberately broken twin that hands the kernel the
spend with its transaction replaced by the Escape's first rung's. It is not a historical value and not current
behaviour; it exists so that a control fails. -/
inductive RungSpend
  | stripped | rungTx
  deriving DecidableEq, Repr

def currentSpend : RungSpend := .stripped

/-- The rung-bearing check under each value. -/
def checkSpendBy : RungSpend → Ingress.Ctx → Bool → RungIngress.Request → Ingress.Verdict
  | .stripped, ctx, fits, q => RungIngress.check ctx fits q
  | .rungTx, ctx, fits, q =>
    match RungIngress.check ctx fits q with
    | .accepted sp es => .accepted { sp with tx := (es.above.head?.map (·.tx)).getD sp.tx } es
    | v => v

end BtcPolicy.HotAdmission
