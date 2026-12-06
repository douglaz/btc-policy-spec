import BtcPolicy.ReceiptLifecycle
import BtcPolicy.Progress
/-! Freeze and Lockdown on the expiry-aware lifecycle run (`DUR-7`, `DUR-8`, `DUR-9`, `DUR-11`, `DUR-15`). A layer
beside the existing definitions: no definition or theorem statement changes, `Federation.Step` is unchanged, and no
kernel event is added.

**The layer.** Its state is `ReceiptLifecycle.State`. A step (`Lockdown.Step`) is a step of the receipt-aware
lifecycle run with its label, which `ReceiptLifecycle.apply` takes, or node `i`'s deadline-driver attempt at its own
sample, which writes `Progress.driverStep` into that node's own `Kernel.Node.lockedDown` and changes nothing else
(`Lockdown.drive_frame`). A step of the run is admitted as `ReceiptLifecycle.admits` admits it, on the history of the
run's own steps (`Lockdown.lifeTrace`); a fire or ladder pass at a poisoned honest node under
`Kernel.PoisonGate.asserted` is admitted beside that, whatever the chain view, the observation or the pre-release
check (`DUR-9`: the latch is forced "through a path that takes no lock"); a driver attempt is admitted at any honest
node, at any time and with any sample. Nothing forces an attempt: that is `DUR-15`'s unbounded delay. Every honest
node starts with the latch clear (`Lockdown.Fresh`). Every run of the receipt-aware lifecycle run that starts so is a
run of this layer (`Lockdown.lift`).

**Why the latch is written into the node.** `DUR-7` says "every subsequent spend, refresh and claw-back answers
`FRAUD_SUSPECTED`". The kernel's request transitions read that latch from the node (`Kernel.accept`, `Kernel.refuse`,
`Kernel.clawback`; `Progress.step_latW_request`), and so do the model's answers to a request (`Silence.respond`,
`ClawbackIngress.register`). A latch kept beside the node, as `Recovery`'s run keeps it, can refuse a request only at
admission, where the request is not taken and so is not answered.

**What is proved, at every node of every run, or of every state where it says so.**
- Entry (`Lockdown.latch_entry`, `Lockdown.latch_origin`): the latch is set only by a driver attempt at the node
  whose comparison (`Progress.driverDue`) holds, or by a fire or ladder pass at the node under the asserted poison
  gate on a poisoned node (`Lockdown.Entry`). The attempt's decision reads the wall and high-water samples, the arm
  bit, the ratchet, `T` and the latch, and nothing else (`Lockdown.drive_reads`, by definition); with the driver's
  sample read at `Kernel.ReadTime.ratchet` it is `armed ∧ max(ratchet, effective) ≥ T` (`Lockdown.drive_decides`, by
  definition). The poisoned pass is admitted and latches at every sample and emits nothing (`Lockdown.poison_entry`).
- A latched node takes no request: an acceptance, a staged refusal or a claw-back at it leaves its world, the
  partial inventory and the submissions as they were (`Lockdown.latched_refuses`). No step of the receipt-aware
  lifecycle run reads the latch otherwise: the layer's admission of every step at a state, over the same history
  (`Lockdown.admits_ignores_latch`), and the next state of every step of the run that is a request at no node, every
  part equal and each world equal up to its latch bit (`Lockdown.step_ignores_latch`), are what they would be with
  any node's latch flipped. That covers the in-flight Escape: the fire and ladder passes, deliveries, the package
  test, the kernel send, a rung's assembly and a rung's send. A driver attempt reads the latch it keeps.
- The latch never clears (`Lockdown.latch_kept`, `Lockdown.latch_stays`).
- The armed freeze on this layer: the arm bit never clears (`Lockdown.armed_stays`), every honest node keeps
  `Kernel.Inv` (`Lockdown.armed_freezes_hot`), an armed honest node's kernel step queues no hot partial on any event
  (`Lockdown.no_hot_partial`) and publishes no hot row (`Lockdown.no_hot_release_layer`), and its kernel send and its
  rung send submit only candidates recorded not hot (`Lockdown.no_hot_broadcast`,
  `Lockdown.no_hot_kernel_submission`, `Lockdown.no_hot_rung_submission`).
- Occurrence, never unconditional: a driver attempt in the history whose comparison held latches the node for the
  rest of the run (`Lockdown.latch_of_service`); once the ratchet has read `T` on an armed node
  (`Progress.ReadPast`), with the driver's sample at `Kernel.ReadTime.ratchet`, the comparison holds at any sample
  (`Lockdown.latch_of_read`), and under `Kernel.ClampOn.priorArm` it stays read (`Lockdown.read_stays`). Without an
  attempt whose comparison held, and without a poisoned pass, an honest node of a run from `Lockdown.Fresh` is never
  latched (`Lockdown.latch_origin`).

**Premises.** `dr = .latch` is the driver rule as it stands (`Lockdown.currentDriver`), and `Lockdown.poison_entry`
takes the poisoned pass's admission as it stands (`Lockdown.currentPoisonAdmission`); the other values of
`Lockdown.DriverRule` and `Lockdown.PoisonAdmission` are deliberately broken twins, not historical values and not
current behaviour, each there so that a control fails when one claim is broken. The kernel send's results take `Kernel.Reauth.beforeSend`; the rung
send's takes `RungAssembly.sendOk`, which the layer's admission of that step requires; the read form of
occurrence takes `Kernel.ReadTime.ratchet` for the driver's sample and `Kernel.ClampOn.priorArm`. Every other rule value is arbitrary.

**Outside.** Any bound on when an attempt runs, or on how long after `T` the latch lands (`DUR-15`, `F13`); clock
faults bear on the comparison's samples (`F3`, `F4`), which are arbitrary here. Process death, reboot and rejoining:
this layer has no death or restart step (`Recovery.Step.die` is `Recovery`'s), and a node that takes no further step
is indistinguishable here from one whose driver is starved. Arming across the federation, and where an arm bit comes
from. The reply a latched node sends, which `Silence.respond` and `ClawbackIngress.register` own, and a Refresh, which
has no kernel event. Any SILENCE claim. The results of `ReceiptLifecycle` are not restated over this layer. -/

namespace BtcPolicy.Lockdown
open BtcPolicy.Clocks BtcPolicy.Kernel BtcPolicy.Ledger
open BtcPolicy.ReceiptLifecycle (State)
open BtcPolicy.RungAssembly (Cfg)

/-! ## The driver's write -/

/-- What a driver attempt writes. `latch` is `DUR-7`'s attempt as `Progress.driverStep` has it: the comparison, then
the latch, nothing else. Every other value is a deliberately broken twin, not a historical value and not current
behaviour, kept so that a control fails when one claim is broken: `omitted` writes no latch into the node (the
latch kept outside it, which no kernel transition reads); `always` latches without the comparison; `chainGated`
latches only while the chain view shows no transaction; `sweepGated` latches only while `sweep_active` is clear;
`mirror` writes the comparison's value, so it can clear the latch; `thaw` clears the freeze bits when it latches;
`halt` clears `sweep_active` when it latches. -/
inductive DriverRule
  | latch
  | omitted
  | always
  | chainGated
  | sweepGated
  | mirror
  | thaw
  | halt
  deriving DecidableEq, Repr

/-- The driver rule as it stands. -/
def currentDriver : DriverRule := .latch

/-- The node after an attempt, under each value of `Lockdown.DriverRule`. -/
def driveNode (dr : DriverRule) (r : Rules) (env : Env) (n : Node) : Node :=
  match dr with
  | .latch => Progress.driverStep r env n
  | .omitted => n
  | .always => { n with lockedDown := true }
  | .chainGated => if env.chain.seen.isEmpty then Progress.driverStep r env n else n
  | .sweepGated => if n.sweepActive then n else Progress.driverStep r env n
  | .mirror => { n with lockedDown := Progress.driverDue r env n }
  | .thaw =>
    if Progress.driverDue r env n then
      { n with lockedDown := true, cands := n.cands.map fun c => { c with frozen := false } }
    else n
  | .halt => if Progress.driverDue r env n then { n with lockedDown := true, sweepActive := false } else n

theorem driveNode_latch (r : Rules) (env : Env) (n : Node) :
    driveNode .latch r env n = { n with lockedDown := n.lockedDown || Progress.driverDue r env n } := by
  simp only [driveNode, Progress.driverStep]
  split
  · rename_i h; simp [h]
  · rename_i h; cases n; simp_all

theorem driveNode_keeps (dr : DriverRule) (r : Rules) (env : Env) (n : Node) :
    (driveNode dr r env n).armed = n.armed ∧ (driveNode dr r env n).ratchet = n.ratchet ∧
      (driveNode dr r env n).T = n.T ∧ (driveNode dr r env n).poisoned = n.poisoned := by
  cases dr <;> simp only [driveNode, Progress.driverStep] <;> (repeat' split) <;> simp

/-! ## The layer -/

/-- Node `i`'s world in a state. -/
def worldAt (st : State) (i : Nat) : World := st.ls.cs.sw.fed.worlds i

/-- The state with node `i`'s node replaced and everything else, its exposure included, as it was. -/
def setNode (st : State) (i : Nat) (n : Node) : State :=
  let f := st.ls.cs.sw.fed
  let w : World := { node := n, exposure := (f.worlds i).exposure }
  { st with ls := ReceiptLifecycle.withFed st.ls { f with worlds := fun j => if j = i then w else f.worlds j } }

/-- The state with node `i`'s latch set to `b` and nothing else changed. -/
def setLatch (st : State) (i : Nat) (b : Bool) : State := setNode st i { (worldAt st i).node with lockedDown := b }

/-- A step of the layer. -/
inductive Step
  /-- A step of the receipt-aware lifecycle run, with its label. -/
  | life (s : RungAssembly.Step) (h : Option Nat)
  /-- Node `i`'s deadline-driver attempt at its own sample. -/
  | drive (i : Nat) (env : Env)

/-- A history, newest first, each step with the state it was taken in. -/
abbrev Trace := List (State × Step)

/-- The receipt-aware lifecycle run's own history inside a layer history: the driver attempts left out. -/
def lifeTrace : Trace → ReceiptLifecycle.Trace
  | [] => []
  | (st, .life s h) :: T => (st, s, h) :: lifeTrace T
  | (_, .drive _ _) :: T => lifeTrace T

/-- A history of the receipt-aware lifecycle run as a history of this layer. -/
def liftTrace (T : ReceiptLifecycle.Trace) : Trace := T.map fun a => (a.1, .life a.2.1 a.2.2)

/-- One step: the receipt-aware lifecycle run's own, or the attempt, which writes node `i`'s node alone. `DUR-7`: "a
dedicated deadline driver attempts it on every 1-second tick with no backend I/O, one lock and one comparison". -/
@[req "DUR-7"]
def apply (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (dr : DriverRule) (st : State) :
    Step → State
  | .life s h => ReceiptLifecycle.apply keys g lcfg r st s h
  | .drive i env => setNode st i (driveNode dr r env (worldAt st i).node)

/-- Whether the layer admits `DUR-9`'s poisoned pass beside the run's own admission. `bypass` is the layer as it
stands; `ordinary` is a deliberately broken twin, kept so that a control fails when the poisoned pass is left to the
run's admission, which reads the chain view and the observation. -/
inductive PoisonAdmission
  | bypass
  | ordinary
  deriving DecidableEq, Repr

/-- The poisoned pass's admission as it stands. -/
def currentPoisonAdmission : PoisonAdmission := .bypass

/-- A fire or ladder pass at a poisoned honest node under the asserted poison gate, with no label. -/
def poisonPass (r : Rules) (honest : List Nat) (st : State) : RungAssembly.Step → Option Nat → Bool
  | .base (.fed (.process i _ .firePass)), none | .base (.fed (.process i _ .ladderPass)), none =>
    currentPoisonAdmission == .bypass && honest.contains i && r.poison == .asserted && (worldAt st i).node.poisoned
  | _, _ => false

/-- Which steps may be taken: a step of the run as `ReceiptLifecycle.admits` admits it with an admissible label, on
the run's own history; beside it, `DUR-9`'s poisoned pass, which "MUST force the Lockdown latch through a path that
takes no lock"; and a driver attempt at any honest node. -/
@[req "DUR-9"]
def admits (cfg : Cfg) (g : Guards) (lcfg : Config) (r : Rules) (honest : List Nat) (st : State) (T : Trace) :
    Step → Bool
  | .life s h => poisonPass r honest st s h ||
      (ReceiptLifecycle.admits cfg g lcfg r honest st (lifeTrace T) s && ReceiptLifecycle.labelOk st s h)
  | .drive i _ => honest.contains i

/-- `ReceiptLifecycle.Fresh`, with every honest node's latch clear. -/
def Fresh (honest : List Nat) (st : State) : Prop :=
  ReceiptLifecycle.Fresh honest st ∧ ∀ i ∈ honest, (worldAt st i).node.lockedDown = false

/-- A reachable execution of the layer, retaining its history. -/
inductive Execution (cfg : Cfg) (g : Guards) (lcfg : Config) (r : Rules) (dr : DriverRule) (honest : List Nat) :
    Trace → State → Prop
  | init (st : State) (h : Fresh honest st) : Execution cfg g lcfg r dr honest [] st
  | next {T st} (s : Step) (ha : admits cfg g lcfg r honest st T s = true) :
      Execution cfg g lcfg r dr honest T st →
      Execution cfg g lcfg r dr honest ((st, s) :: T) (apply cfg.lc.pre.sweep.keys g lcfg r dr st s)

/-! ## Each node's world after a step -/

/-- Node `j`'s world after a step of the run: the kernel's step on its event at the acting node, the receipt at a
delivered partial, and otherwise the world as it was (`Lockdown.world_life`). -/
def lifeWorld (g : Guards) (lcfg : Config) (r : Rules) (st : State) (s : RungAssembly.Step) (j : Nat) : World :=
  match s with
  | .base (.fed (.process i env e)) =>
    if j = i then (Kernel.step r env (worldAt st i) (FedSilence.kernelEvent g lcfg env (st.leds i) e)).1
    else worldAt st j
  | .base (.fed (.deliver i env m)) =>
    if j = i then (Kernel.step r env (worldAt st i) (.receipt m.cid m.sender)).1 else worldAt st j
  | .base (.fed (.deliverPartial i env x)) =>
    if j = i then ReceiptExpiry.wstep env (worldAt st i) x.msg x.input x.signer x.cid else worldAt st j
  | .base (.fed (.unstaged _ _)) | .base (.fed (.emit _ _)) | .base (.fed (.inject _))
  | .base (.fed (.extract _)) | .base (.fed (.forge _)) | .base (.chain _) | .base (.observe _ _)
  | .assemble _ _ _ | .send _ _ _ _ => worldAt st j

theorem world_life (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (dr : DriverRule) (st : State)
    (s : RungAssembly.Step) (h : Option Nat) (j : Nat) :
    worldAt (apply keys g lcfg r dr st (.life s h)) j = lifeWorld g lcfg r st s j := by
  cases s with
  | base b =>
    cases b with
    | fed s =>
      cases s with
      | process i env e =>
        show (ReceiptExpiry.xapply g lcfg r st.lf (.process i env e)).fed.worlds j = _
        by_cases hj : j = i
        · subst hj
          simp only [lifeWorld, ReceiptExpiry.xapply, FedSilence.lapply, FedSilence.LFed.advance, ↓reduceIte]
          exact (FedSilence.sysStep_kernel g lcfg r env _ e).1
        · simp only [lifeWorld, ReceiptExpiry.xapply, FedSilence.lapply, FedSilence.LFed.advance, hj, ↓reduceIte]
          rfl
      | deliver i env m =>
        show (ReceiptExpiry.xapply g lcfg r st.lf (.deliver i env m)).fed.worlds j = _
        by_cases hj : j = i
        · subst hj
          simp only [lifeWorld, ReceiptExpiry.xapply, FedSilence.lapply, FedSilence.LFed.advance, ↓reduceIte]
          exact (FedSilence.sysStep_kernel g lcfg r env _ _).1
        · simp only [lifeWorld, ReceiptExpiry.xapply, FedSilence.lapply, FedSilence.LFed.advance, hj, ↓reduceIte]
          rfl
      | deliverPartial i env x =>
        show (ReceiptExpiry.xapply g lcfg r st.lf (.deliverPartial i env x)).fed.worlds j = _
        by_cases hj : j = i
        · subst hj
          simp only [lifeWorld, ReceiptExpiry.xapply, ↓reduceIte]
          rfl
        · simp only [lifeWorld, ReceiptExpiry.xapply, hj, ↓reduceIte]
          rfl
      | unstaged i cid => rfl
      | emit i cid => rfl
      | inject m => rfl
      | extract k => rfl
      | forge x => rfl
    | chain b => rfl
    | observe k b => rfl
  | assemble k cid m =>
    exact congrArg (fun f : Federation.Fed => f.worlds j)
      (ReceiptLifecycle.fed_nonfed (by simp) keys g lcfg r st h)
  | send k env cid m =>
    exact congrArg (fun f : Federation.Fed => f.worlds j)
      (ReceiptLifecycle.fed_nonfed (by simp) keys g lcfg r st h)

theorem world_drive (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (dr : DriverRule) (st : State)
    (i : Nat) (env : Env) (j : Nat) :
    worldAt (apply keys g lcfg r dr st (.drive i env)) j =
      if j = i then { node := driveNode dr r env (worldAt st i).node, exposure := (worldAt st i).exposure }
      else worldAt st j := rfl

theorem world_next (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (dr : DriverRule) (st : State)
    (s : Step) (j : Nat) :
    worldAt (apply keys g lcfg r dr st s) j = worldAt st j ∨
      (∃ env e, worldAt (apply keys g lcfg r dr st s) j = (Kernel.step r env (worldAt st j) e).1) ∨
      (∃ env m k sg cid, worldAt (apply keys g lcfg r dr st s) j = ReceiptExpiry.wstep env (worldAt st j) m k sg cid) ∨
      (∃ env, worldAt (apply keys g lcfg r dr st s) j =
        { node := driveNode dr r env (worldAt st j).node, exposure := (worldAt st j).exposure }) := by
  cases s with
  | drive i env =>
    rw [world_drive]
    by_cases hj : j = i
    · subst hj; rw [if_pos rfl]; exact .inr (.inr (.inr ⟨env, rfl⟩))
    · rw [if_neg hj]; exact .inl rfl
  | life s h =>
    rw [world_life]
    cases s with
    | base b =>
      cases b with
      | fed s =>
        cases s with
        | process i env e =>
          simp only [lifeWorld]
          by_cases hj : j = i
          · subst hj; rw [if_pos rfl]; exact .inr (.inl ⟨env, _, rfl⟩)
          · rw [if_neg hj]; exact .inl rfl
        | deliver i env m =>
          simp only [lifeWorld]
          by_cases hj : j = i
          · subst hj; rw [if_pos rfl]; exact .inr (.inl ⟨env, _, rfl⟩)
          · rw [if_neg hj]; exact .inl rfl
        | deliverPartial i env x =>
          simp only [lifeWorld]
          by_cases hj : j = i
          · subst hj; rw [if_pos rfl]; exact .inr (.inr (.inl ⟨env, _, _, _, _, rfl⟩))
          · rw [if_neg hj]; exact .inl rfl
        | _ => exact .inl rfl
      | _ => exact .inl rfl
    | _ => exact .inl rfl

/-! ## The latch at one kernel event, one delivery and one attempt -/

theorem step_latch (r : Rules) (env : Env) (w : World) (e : Event) :
    (Kernel.step r env w e).1.node.lockedDown = w.node.lockedDown ∨
      ((e = .firePass ∨ e = .ladderPass) ∧ r.poison = .asserted ∧ w.node.poisoned = true ∧
        (Kernel.step r env w e).1.node.lockedDown = true) := by
  cases e with
  | accept cid d E sp es =>
    left
    show (accept r env w.node cid d E sp es).lockedDown = _
    unfold accept
    split
    · exact refuse_lockedDown ..
    · split <;> rfl
  | receipt cid s =>
    left
    show (receipt r env w.node cid s).lockedDown = _
    unfold receipt
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  | refuse cid d E pair code => left; exact refuse_lockedDown ..
  | firePass =>
    cases hf : firePass r env w.node with
    | mk n effs =>
      have hn : (Kernel.step r env w .firePass).1.node = n := by simp only [step, hf]
      rw [hn]
      revert hf
      unfold firePass
      split
      · rename_i hp
        intro hf
        rw [← (Prod.mk.inj hf).1]
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact .inr ⟨.inl rfl, hp.1, hp.2, rfl⟩
      · intro hf
        rw [← (Prod.mk.inj hf).1]
        exact .inl rfl
  | ladderPass =>
    cases hf : ladderPass r env w.node with
    | mk n effs =>
      have hn : (Kernel.step r env w .ladderPass).1.node = n := by simp only [step, hf]
      rw [hn]
      revert hf
      unfold ladderPass
      split
      · rename_i hp
        intro hf
        rw [← (Prod.mk.inj hf).1]
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact .inr ⟨.inr rfl, hp.1, hp.2, rfl⟩
      · intro hf
        rw [← (Prod.mk.inj hf).1]
        exact .inl rfl
  | packageAccepted c => exact .inl rfl
  | send c =>
    left
    cases hf : send r env w.node c with
    | mk n effs =>
      have hn : (Kernel.step r env w (.send c)).1.node = n := by simp only [step, hf]
      rw [hn]
      revert hf
      unfold send
      split
      · intro hf; rw [← (Prod.mk.inj hf).1]
      · intro hf; rw [← (Prod.mk.inj hf).1]
  | settle tx =>
    left
    show (settle env w.node tx).lockedDown = _
    unfold settle
    split <;> rfl
  | prune => exact .inl rfl
  | tick => exact .inl rfl
  | panic => exact .inl rfl
  | adversaryExposes m i s c => exact .inl rfl
  | receivePartial m i s c => exact .inl rfl
  | clawback c => left; exact clawback_lockedDown ..

theorem wstep_keeps (env : Env) (w : World) (m : Sighash) (k sg cid : Nat) :
    (ReceiptExpiry.wstep env w m k sg cid).node.lockedDown = w.node.lockedDown ∧
      (ReceiptExpiry.wstep env w m k sg cid).node.armed = w.node.armed ∧
      (ReceiptExpiry.wstep env w m k sg cid).node.ratchet = w.node.ratchet ∧
      (ReceiptExpiry.wstep env w m k sg cid).node.T = w.node.T ∧
      (ReceiptExpiry.wstep env w m k sg cid).node.poisoned = w.node.poisoned := by
  simp only [ReceiptExpiry.wstep, ReceiptExpiry.receive]
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem wstep_inv (env : Env) (w : World) (m : Sighash) (k sg cid : Nat) (h : Kernel.Inv w) :
    Kernel.Inv (ReceiptExpiry.wstep env w m k sg cid) := by
  unfold Kernel.Inv at *
  simp only [ReceiptExpiry.wstep, ReceiptExpiry.receive]
  split
  · intro ha c hc hh
    exact h ha c (List.mem_filter.1 hc).1 hh
  · exact inv_map_frame w.node _ (fun c => by split <;> simp) h

theorem kernelEvent_pass (g : Guards) (lcfg : Config) (env : Env) (l : Ledger) (e : Event)
    (h : FedSilence.kernelEvent g lcfg env l e = .firePass ∨ FedSilence.kernelEvent g lcfg env l e = .ladderPass) :
    e = .firePass ∨ e = .ladderPass := by
  cases e with
  | accept cid d E sp es =>
    simp only [FedSilence.kernelEvent] at h
    split at h <;> simp at h
  | firePass => exact .inl rfl
  | ladderPass => exact .inr rfl
  | _ => simp [FedSilence.kernelEvent] at h

/-! ## Where the latch comes from -/

/-- The three requests a latched node refuses: an acceptance, a staged refusal and a claw-back. -/
def isRequest : Event → Bool
  | .accept .. | .refuse .. | .clawback _ => true
  | _ => false

/-- The two ways into the latch at node `i`: its own driver attempt with the comparison true, or its own fire or
ladder pass under the asserted poison gate on a poisoned node. -/
def Entry (r : Rules) (st : State) (i : Nat) : Step → Prop
  | .drive j env => j = i ∧ Progress.driverDue r env (worldAt st i).node = true
  | .life (.base (.fed (.process j _ e))) _ =>
    j = i ∧ (e = .firePass ∨ e = .ladderPass) ∧ r.poison = .asserted ∧ (worldAt st i).node.poisoned = true
  | _ => False

/-- **Entry, at one step.** Under the driver rule as it stands, a step that sets node `i`'s latch from clear is that
node's own driver attempt with the comparison true, or that node's fire or ladder pass under the asserted poison gate
on a poisoned node (`DUR-9`: a poisoned node "MUST force the Lockdown latch"). Every other step of every kind, at
every state, leaves a clear latch clear. -/
@[req "DUR-7"]
theorem latch_entry (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) {dr : DriverRule}
    (hdr : dr = .latch) (st : State) (s : Step) (i : Nat)
    (h0 : (worldAt st i).node.lockedDown = false)
    (h1 : (worldAt (apply keys g lcfg r dr st s) i).node.lockedDown = true) : Entry r st i s := by
  subst hdr
  cases s with
  | drive j env =>
    rw [world_drive] at h1
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, driveNode_latch, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · rw [h0] at h1; cases h1
      · exact ⟨rfl, h1⟩
    · simp only [hij, ↓reduceIte] at h1; rw [h0] at h1; cases h1
  | life s h =>
    rw [world_life] at h1
    cases s with
    | base b =>
      cases b with
      | fed s =>
        cases s with
        | process j env e =>
          simp only [lifeWorld] at h1
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte] at h1
            rcases step_latch r env (worldAt st i) (FedSilence.kernelEvent g lcfg env (st.leds i) e) with
              hs | ⟨hp, hpo, hpz, -⟩
            · rw [hs, h0] at h1; cases h1
            · exact ⟨rfl, kernelEvent_pass g lcfg env _ e hp, hpo, hpz⟩
          · simp only [hij, ↓reduceIte] at h1; rw [h0] at h1; cases h1
        | deliver j env m =>
          simp only [lifeWorld] at h1
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte] at h1
            rcases step_latch r env (worldAt st i) (.receipt m.cid m.sender) with hs | ⟨hp, -⟩
            · rw [hs, h0] at h1; cases h1
            · simp at hp
          · simp only [hij, ↓reduceIte] at h1; rw [h0] at h1; cases h1
        | deliverPartial j env x =>
          simp only [lifeWorld] at h1
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte] at h1
            rw [(wstep_keeps _ _ _ _ _ _).1, h0] at h1; cases h1
          · simp only [hij, ↓reduceIte] at h1; rw [h0] at h1; cases h1
        | _ => simp only [lifeWorld] at h1; rw [h0] at h1; cases h1
      | _ => simp only [lifeWorld] at h1; rw [h0] at h1; cases h1
    | _ => simp only [lifeWorld] at h1; rw [h0] at h1; cases h1

/-! ## Facts that every step keeps at every node -/

theorem keeps {keys : List Nat} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule} (P : World → Prop)
    (hk : ∀ env e w, P w → P (Kernel.step r env w e).1)
    (hw : ∀ env w m k sg cid, P w → P (ReceiptExpiry.wstep env w m k sg cid))
    (hd : ∀ env w, P w → P { node := driveNode dr r env w.node, exposure := w.exposure })
    (st : State) (s : Step) (j : Nat) (h : P (worldAt st j)) :
    P (worldAt (apply keys g lcfg r dr st s) j) := by
  rcases world_next keys g lcfg r dr st s j with he | ⟨env, e, he⟩ | ⟨env, m, k, sg, cid, he⟩ | ⟨env, he⟩ <;>
    rw [he]
  · exact h
  · exact hk env e _ h
  · exact hw env _ m k sg cid h
  · exact hd env _ h

theorem stays {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule} {honest : List Nat}
    (P : World → Prop)
    (hk : ∀ env e w, P w → P (Kernel.step r env w e).1)
    (hw : ∀ env w m k sg cid, P w → P (ReceiptExpiry.wstep env w m k sg cid))
    (hd : ∀ env w, P w → P { node := driveNode dr r env w.node, exposure := w.exposure })
    {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st) {i : Nat} {p : State × Step}
    (hp : p ∈ T) (h : P (worldAt p.1 i)) : P (worldAt st i) := by
  induction hx with
  | init st _ => cases hp
  | @next T st s _ _ ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact keeps P hk hw hd _ s i h
    · exact keeps P hk hw hd _ s i (ih hp)

/-! ## The latch never clears -/

/-- **The latch never clears, at one step.** `DUR-7`: "Lockdown is a latch that survives for the process lifetime
with no reset". -/
@[req "DUR-7"]
theorem latch_kept (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) {dr : DriverRule}
    (hdr : dr = .latch) (st : State) (s : Step) (i : Nat) (hl : (worldAt st i).node.lockedDown = true) :
    (worldAt (apply keys g lcfg r dr st s) i).node.lockedDown = true := by
  subst hdr
  refine keeps (fun w : World => w.node.lockedDown = true)
    (fun env e w h => Progress.step_keeps_latch r env w e h)
    (fun env w m k sg cid h => (wstep_keeps env w m k sg cid).1.trans h)
    (fun env w h => by simp [driveNode_latch, h]) st s i hl

/-- The latch never clears, over a run: set at any state of the history, it is set at the end. -/
@[req "DUR-7"]
theorem latch_stays {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule}
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st)
    (hdr : dr = .latch) {i : Nat} {p : State × Step} (hp : p ∈ T)
    (hl : (worldAt p.1 i).node.lockedDown = true) : (worldAt st i).node.lockedDown = true := by
  subst hdr
  exact stays (fun w : World => w.node.lockedDown = true)
    (fun env e w h => Progress.step_keeps_latch r env w e h)
    (fun env w m k sg cid h => (wstep_keeps env w m k sg cid).1.trans h)
    (fun env w h => by simp [driveNode_latch, h]) hx hp hl

theorem fresh_unarmed {honest : List Nat} {st : State} (h : Fresh honest st) {i : Nat} (hi : i ∈ honest) :
    (worldAt st i).node.armed = false :=
  (h.1.1.1.1.1.2.2 i hi).2.2.1

/-- **Entry, over a run.** A latched honest node was entered at some step of the history, taken with its latch clear,
that set it and is one of `Lockdown.Entry`'s two: a driver attempt with the comparison true, or a poisoned pass. With
neither in the history, the node is not latched, however long the run (`DUR-15`, `F13`). -/
@[req "DUR-7"]
theorem latch_origin {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule}
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st)
    (hdr : dr = .latch) {i : Nat} (hi : i ∈ honest) (hl : (worldAt st i).node.lockedDown = true) :
    ∃ p ∈ T, (worldAt p.1 i).node.lockedDown = false ∧
      (worldAt (apply cfg.lc.pre.sweep.keys g lcfg r dr p.1 p.2) i).node.lockedDown = true ∧
      Entry r p.1 i p.2 := by
  induction hx with
  | init st h => rw [h.2 i hi] at hl; cases hl
  | @next T st s _ _ ih =>
    cases h0 : (worldAt st i).node.lockedDown with
    | true =>
      obtain ⟨p, hp, h1, h2, h3⟩ := ih h0
      exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2, h3⟩
    | false =>
      exact ⟨(st, s), List.mem_cons_self, h0, hl, latch_entry _ g lcfg r hdr st s i h0 hl⟩

/-! ## What reads the latch -/

def eraseW (w : World) : World := { w with node := { w.node with lockedDown := false } }

def withWorlds (st : State) (W : Nat → World) : State :=
  let f := st.ls.cs.sw.fed
  { st with ls := ReceiptLifecycle.withFed st.ls { f with worlds := W } }

def eraseAll (st : State) : State := withWorlds st fun j => eraseW (worldAt st j)

theorem withWorlds_setLatch (st : State) (i : Nat) (b : Bool) (W : Nat → World) :
    withWorlds (setLatch st i b) W = withWorlds st W := rfl

theorem eraseAll_setLatch (st : State) (i : Nat) (b : Bool) : eraseAll (setLatch st i b) = eraseAll st := by
  unfold eraseAll
  rw [withWorlds_setLatch]
  congr 1
  funext j
  show eraseW (if j = i then _ else _) = _
  split
  · rename_i hj; subst hj; rfl
  · rfl

theorem kept_erase (st : State) (h : History) (i : Nat) :
    Federation.kept h ((eraseAll st).ls.cs.sw.fed.worlds i).node = Federation.kept h (st.ls.cs.sw.fed.worlds i).node := by
  cases h <;> rfl

set_option maxHeartbeats 3000000 in
theorem ladder_erase (lc : Ladder.Cfg) (honest : List Nat) (st : State) (T : Sweep.Trace) (b : Sweep.Step) :
    LadderRelease.admits lc honest (eraseAll st).ls.cs.sw T b = LadderRelease.admits lc honest st.ls.cs.sw T b := by
  cases b with
  | fed s =>
    cases s with
    | process i env e =>
      cases e with
      | packageAccepted c =>
        simp only [LadderRelease.admits, Sweep.admits, Sweep.assemblyOk, Sweep.check, Federation.held,
          Federation.received, kept_erase]
        rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem mapStep_erase (g : Guards) (lcfg : Config) (st : State) (s : RungAssembly.Step) :
    ReceiptLifecycle.mapStep g lcfg (eraseAll st) s = ReceiptLifecycle.mapStep g lcfg st s := by
  cases s with
  | base b =>
    cases b with
    | fed s => cases s <;> rfl
    | _ => rfl
  | _ => rfl

theorem poisonPass_erase (r : Rules) (honest : List Nat) (st : State) (s : RungAssembly.Step) (h : Option Nat) :
    poisonPass r honest (eraseAll st) s h = poisonPass r honest st s h := by
  unfold poisonPass
  split <;> rfl

set_option maxHeartbeats 3000000 in
theorem guard_erase (cfg : Cfg) (st : State) (L : ClassAssembly.LTrace) (b : Sweep.Step) :
    ReceiptLifecycle.guard cfg (eraseAll st) L b = ReceiptLifecycle.guard cfg st L b := by
  cases b with
  | fed s =>
    cases s with
    | process i env e => cases e <;> rfl
    | _ => rfl
  | _ => rfl

set_option maxHeartbeats 3000000 in
theorem readOk_erase (st : State) (b : Sweep.Step) :
    Settlement.readOk (eraseAll st).ls.cs.sw b = Settlement.readOk st.ls.cs.sw b := by
  cases b with
  | fed s => cases s <;> rfl
  | _ => rfl

set_option maxHeartbeats 3000000 in
theorem kernelSendOk_erase (st : State) (b : Sweep.Step) :
    Lifecycle.kernelSendOk (eraseAll st).ls.cs b = Lifecycle.kernelSendOk st.ls.cs b := by
  cases b with
  | fed s =>
    cases s with
    | process i env e => cases e <;> rfl
    | _ => rfl
  | _ => rfl

set_option maxHeartbeats 3000000 in
theorem labelOk_erase (st : State) (s : RungAssembly.Step) (h : Option Nat) :
    ReceiptLifecycle.labelOk (eraseAll st) s h = ReceiptLifecycle.labelOk st s h := by
  cases s with
  | base b =>
    cases b with
    | fed s => cases s <;> rfl
    | _ => rfl
  | _ => rfl

set_option maxHeartbeats 3000000 in
theorem admits_erase (cfg : Cfg) (g : Guards) (lcfg : Config) (r : Rules) (honest : List Nat) (st : State)
    (T : Trace) (s : Step) : admits cfg g lcfg r honest (eraseAll st) T s = admits cfg g lcfg r honest st T s := by
  cases s with
  | drive i env => rfl
  | life s h =>
    simp only [admits, ReceiptLifecycle.admits, mapStep_erase, labelOk_erase, poisonPass_erase]
    cases ReceiptLifecycle.mapStep g lcfg st s with
    | base b => simp only [ladder_erase, guard_erase, readOk_erase, kernelSendOk_erase]
    | assemble i cid m => rfl
    | send i env cid m => rfl

/-! ### The step on a state whose latches are erased -/

/-- Two states equal in every part, each node's world up to its latch bit. -/
def Same (X Y : State) : Prop :=
  (∀ k, eraseW (worldAt X k) = eraseW (worldAt Y k)) ∧
    X.ls.cs.sw.fed.net = Y.ls.cs.sw.fed.net ∧ X.ls.cs.sw.fed.parts = Y.ls.cs.sw.fed.parts ∧
    X.ls.cs.sw.fed.extracted = Y.ls.cs.sw.fed.extracted ∧ X.ls.cs.sw.truth = Y.ls.cs.sw.truth ∧
    X.ls.cs.sw.past = Y.ls.cs.sw.past ∧ X.ls.cs.sw.obs = Y.ls.cs.sw.obs ∧
    X.ls.cs.assembled = Y.ls.cs.assembled ∧ X.ls.cs.sent = Y.ls.cs.sent ∧ X.ls.perm = Y.ls.perm ∧
    X.ls.used = Y.ls.used ∧ X.ls.subs = Y.ls.subs ∧ X.leds = Y.leds ∧ X.envs = Y.envs ∧ X.store = Y.store

theorem Same.symm {X Y : State} (h : Same X Y) : Same Y X := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨fun k => (h1 k).symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm,
    h10.symm, h11.symm, h12.symm, h13.symm, h14.symm, h15.symm⟩

theorem Same.trans {X Y Z : State} (h : Same X Y) (h' : Same Y Z) : Same X Z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ := h'
  exact ⟨fun k => (h1 k).trans (g1 k), h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6,
    h7.trans g7, h8.trans g8, h9.trans g9, h10.trans g10, h11.trans g11, h12.trans g12, h13.trans g13,
    h14.trans g14, h15.trans g15⟩

theorem same_of_eq {X Y : State} (h : X = Y) : Same X Y := by
  subst h
  exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_erase (X : State) : Same (eraseAll X) X :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cands_of_erase {a b : World} (h : eraseW a = eraseW b) : a.node.cands = b.node.cands := by
  have h' := congrArg (fun y : World => y.node.cands) h
  exact h'

theorem eraseW_of_clear {w : World} (h : w.node.lockedDown = false) : eraseW w = w := by
  obtain ⟨n, x⟩ := w
  cases n
  simp_all [eraseW]

theorem latW_eraseW {w : World} (h : w.node.lockedDown = true) : Progress.latW (eraseW w) = w := by
  obtain ⟨n, x⟩ := w
  cases n
  simp_all [eraseW, Progress.latW]

theorem kernelEvent_request (g : Guards) (lcfg : Config) (env : Env) (l : Ledger) (e : Event) :
    isRequest (FedSilence.kernelEvent g lcfg env l e) = isRequest e := by
  cases e with
  | accept cid d E sp es => simp only [FedSilence.kernelEvent]; split <;> rfl
  | _ => rfl

/-- **A kernel event that is not a request does the same on a world whatever its latch**, up to the latch, with
the same effects: `Progress.step_latW_other` read at the erased world. -/
theorem step_erase (r : Rules) (env : Env) (w : World) (e : Event) (he : isRequest e = false) :
    eraseW (Kernel.step r env (eraseW w) e).1 = eraseW (Kernel.step r env w e).1 ∧
      (Kernel.step r env (eraseW w) e).2 = (Kernel.step r env w e).2 := by
  cases hl : w.node.lockedDown
  · rw [eraseW_of_clear hl]; exact ⟨rfl, rfl⟩
  · have ha : ∀ cid d E sp es, e ≠ .accept cid d E sp es := fun _ _ _ _ _ h' => by subst h'; simp [isRequest] at he
    have hf : ∀ cid d E p code, e ≠ .refuse cid d E p code := fun _ _ _ _ _ h' => by subst h'; simp [isRequest] at he
    have hc : ∀ c, e ≠ .clawback c := fun _ h' => by subst h'; simp [isRequest] at he
    have h := Progress.step_latW_other r env (eraseW w) e ha hf hc
    rw [latW_eraseW hl] at h
    rw [h]
    exact ⟨rfl, rfl⟩

theorem wstep_erase (env : Env) (w : World) (m : Sighash) (k sg cid : Nat) :
    eraseW (ReceiptExpiry.wstep env (eraseW w) m k sg cid) = eraseW (ReceiptExpiry.wstep env w m k sg cid) := by
  have hv : ReceiptExpiry.evicts env (eraseW w).node cid = ReceiptExpiry.evicts env w.node cid := rfl
  simp only [ReceiptExpiry.wstep, ReceiptExpiry.receive, hv]
  split <;> rfl

theorem refused_false (cfg : Config) (l : Ledger) (e : Event) (he : isRequest e = false) :
    refusedByBudget cfg l e = false := by
  cases e <;> first | rfl | simp [isRequest] at he

theorem admitted_false (a b : World) (e : Event) (he : isRequest e = false) : admitted a b e = false := by
  cases e <;> first | rfl | simp [isRequest] at he

theorem afterEvent_congr (g : Guards) (env : Env) (w w' a b : World) (e : Event) (L : Ledger)
    (he : isRequest e = false) (hc : a.node.cands = b.node.cands) :
    markExposed a.node (afterEvent g env w a e L) = markExposed b.node (afterEvent g env w' b e L) := by
  cases e <;> first
    | (simp [isRequest] at he; done)
    | (simp only [afterEvent, markExposed, refundAtPrune, refundOnSettlement, hc]; done)
    | (simp only [afterEvent, markExposed, refundAtPrune, refundOnSettlement, hc]; split <;> simp [hc])

theorem sysStep_erase (g : Guards) (cfg : Config) (r : Rules) (env : Env) (w : World) (l : Ledger) (e : Event)
    (he : isRequest e = false) :
    eraseW (sysStep g cfg r env ⟨eraseW w, l⟩ e).1.world = eraseW (sysStep g cfg r env ⟨w, l⟩ e).1.world ∧
      (sysStep g cfg r env ⟨eraseW w, l⟩ e).1.led = (sysStep g cfg r env ⟨w, l⟩ e).1.led ∧
      (sysStep g cfg r env ⟨eraseW w, l⟩ e).2 = (sysStep g cfg r env ⟨w, l⟩ e).2 := by
  have hk : isRequest (FedSilence.kernelEvent g cfg env l e) = false := by rw [kernelEvent_request]; exact he
  have hs := step_erase r env w (FedSilence.kernelEvent g cfg env l e) hk
  have hs' := step_erase r env w e he
  have hr : ∀ l', refusedByBudget cfg l' e = false := fun l' => refused_false cfg l' e he
  refine ⟨?_, ?_, ?_⟩
  · rw [(FedSilence.sysStep_kernel g cfg r env _ e).1, (FedSilence.sysStep_kernel g cfg r env _ e).1]
    exact hs.1
  · simp only [sysStep, hr, Bool.false_eq_true, if_false]
    rw [admitted_false _ _ e he, admitted_false _ _ e he]
    exact afterEvent_congr g env _ _ _ _ e _ he (cands_of_erase hs'.1)
  · rw [(FedSilence.sysStep_kernel g cfg r env _ e).2, (FedSilence.sysStep_kernel g cfg r env _ e).2]
    exact hs.2

theorem sysRecv_erase (g : Guards) (cfg : Config) (env : Env) (w : World) (l : Ledger) (m : Sighash)
    (k sg cid : Nat) :
    eraseW (ReceiptExpiry.sysRecv g cfg env ⟨eraseW w, l⟩ m k sg cid).world =
        eraseW (ReceiptExpiry.sysRecv g cfg env ⟨w, l⟩ m k sg cid).world ∧
      (ReceiptExpiry.sysRecv g cfg env ⟨eraseW w, l⟩ m k sg cid).led =
        (ReceiptExpiry.sysRecv g cfg env ⟨w, l⟩ m k sg cid).led := by
  refine ⟨wstep_erase env w m k sg cid, ?_⟩
  have hc : (ReceiptExpiry.wstep env (eraseW w) m k sg cid).node.cands =
      (ReceiptExpiry.wstep env w m k sg cid).node.cands :=
    cands_of_erase (wstep_erase env w m k sg cid)
  have hv : ReceiptExpiry.evicts env (eraseW w).node cid = ReceiptExpiry.evicts env w.node cid := rfl
  simp only [ReceiptExpiry.sysRecv, hv, markExposed, refundAtPrune, hc]

theorem xapply_erase (g : Guards) (lcfg : Config) (r : Rules) (st : State) (s : Federation.Step)
    (hs : ∀ j env e, s = .process j env e → isRequest e = false) :
    (∀ k, eraseW ((ReceiptExpiry.xapply g lcfg r (eraseAll st).lf s).fed.worlds k) =
        eraseW ((ReceiptExpiry.xapply g lcfg r st.lf s).fed.worlds k)) ∧
      (ReceiptExpiry.xapply g lcfg r (eraseAll st).lf s).fed.parts = (ReceiptExpiry.xapply g lcfg r st.lf s).fed.parts ∧
      (ReceiptExpiry.xapply g lcfg r (eraseAll st).lf s).leds = (ReceiptExpiry.xapply g lcfg r st.lf s).leds ∧
      (ReceiptExpiry.xapply g lcfg r (eraseAll st).lf s).fed.extracted =
        (ReceiptExpiry.xapply g lcfg r st.lf s).fed.extracted ∧
      (ReceiptExpiry.xapply g lcfg r (eraseAll st).lf s).fed.net = (ReceiptExpiry.xapply g lcfg r st.lf s).fed.net := by
  cases s with
  | process i env e =>
    have hsys := sysStep_erase g lcfg r env (worldAt st i) (st.leds i) e (hs i env e rfl)
    refine ⟨fun k => ?_, ?_, ?_, rfl, rfl⟩
    · simp only [ReceiptExpiry.xapply, FedSilence.lapply, FedSilence.LFed.advance]
      by_cases hk : k = i
      · subst hk; rw [if_pos rfl, if_pos rfl]; exact hsys.1
      · rw [if_neg hk, if_neg hk]; rfl
    · simp only [ReceiptExpiry.xapply, FedSilence.lapply]
      exact congrArg (fun effs => st.ls.cs.sw.fed.parts ++ Federation.fanout (worldAt st i) effs) hsys.2.2
    · simp only [ReceiptExpiry.xapply, FedSilence.lapply, FedSilence.LFed.advance]
      funext k
      by_cases hk : k = i
      · subst hk; rw [if_pos rfl, if_pos rfl]; exact hsys.2.1
      · rw [if_neg hk, if_neg hk]; rfl
  | deliver i env m =>
    have hsys := sysStep_erase g lcfg r env (worldAt st i) (st.leds i) (.receipt m.cid m.sender) rfl
    refine ⟨fun k => ?_, rfl, ?_, rfl, rfl⟩
    · simp only [ReceiptExpiry.xapply, FedSilence.lapply, FedSilence.LFed.advance]
      by_cases hk : k = i
      · subst hk; rw [if_pos rfl, if_pos rfl]; exact hsys.1
      · rw [if_neg hk, if_neg hk]; rfl
    · simp only [ReceiptExpiry.xapply, FedSilence.lapply, FedSilence.LFed.advance]
      funext k
      by_cases hk : k = i
      · subst hk; rw [if_pos rfl, if_pos rfl]; exact hsys.2.1
      · rw [if_neg hk, if_neg hk]; rfl
  | deliverPartial i env x =>
    have hsys := sysRecv_erase g lcfg env (worldAt st i) (st.leds i) x.msg x.input x.signer x.cid
    refine ⟨fun k => ?_, rfl, ?_, rfl, rfl⟩
    · simp only [ReceiptExpiry.xapply]
      by_cases hk : k = i
      · subst hk; rw [if_pos rfl, if_pos rfl]; exact hsys.1
      · rw [if_neg hk, if_neg hk]; rfl
    · simp only [ReceiptExpiry.xapply]
      funext k
      by_cases hk : k = i
      · subst hk; rw [if_pos rfl, if_pos rfl]; exact hsys.2
      · rw [if_neg hk, if_neg hk]; rfl
  | unstaged i cid => exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩
  | emit i cid => exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩
  | inject m => exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩
  | extract j => exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩
  | forge x => exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩

theorem kernelStep_erase (g : Guards) (lcfg : Config) (st : State) (s : Federation.Step) :
    FedSilence.kernelStep g lcfg (eraseAll st).lf s = FedSilence.kernelStep g lcfg st.lf s := by
  cases s <;> rfl

theorem actor_nonrequest (g : Guards) (lcfg : Config) (F : FedSilence.LFed) (s : Federation.Step)
    (hs : ∀ j env e, s = .process j env e → isRequest e = false) :
    ∀ i env e, Federation.actor (FedSilence.kernelStep g lcfg F s) = some (i, env, e) → isRequest e = false := by
  intro i env e ha
  cases s with
  | process j env' e' =>
    simp only [FedSilence.kernelStep, Federation.actor, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨-, -, rfl⟩ := ha
    rw [kernelEvent_request]
    exact hs j env' e' rfl
  | deliver j env' m =>
    simp only [FedSilence.kernelStep, Federation.actor, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨-, -, rfl⟩ := ha
    rfl
  | deliverPartial j env' x =>
    simp only [FedSilence.kernelStep, Federation.actor, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨-, -, rfl⟩ := ha
    rfl
  | _ => simp [FedSilence.kernelStep, Federation.actor] at ha

theorem fapply_cands (r : Rules) (st : State) (s : Federation.Step)
    (hs : ∀ i env e, Federation.actor s = some (i, env, e) → isRequest e = false) (j : Nat) :
    ((Federation.apply r (eraseAll st).ls.cs.sw.fed s).worlds j).node.cands =
      ((Federation.apply r st.ls.cs.sw.fed s).worlds j).node.cands := by
  cases hact : Federation.actor s with
  | none =>
    rw [Federation.apply_no_actor r _ s hact, Federation.apply_no_actor r _ s hact]
    rfl
  | some x =>
    obtain ⟨i, env, e⟩ := x
    rw [Federation.apply_of_actor r _ s hact, Federation.apply_of_actor r _ s hact]
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, if_pos rfl]
      exact cands_of_erase (step_erase r env (worldAt st j) e (hs j env e hact)).1
    · rw [if_neg hj, if_neg hj]
      rfl

theorem perm_erase (r : Rules) (st : State) (s : Federation.Step)
    (hs : ∀ i env e, Federation.actor s = some (i, env, e) → isRequest e = false) :
    Lifecycle.permAfter r (eraseAll st).ls (.base (.fed s)) = Lifecycle.permAfter r st.ls (.base (.fed s)) := by
  have hb : ∀ j cid, Lifecycle.births r (eraseAll st).ls.cs.sw (.fed s) j cid = Lifecycle.births r st.ls.cs.sw (.fed s) j cid := by
    intro j cid
    simp only [Lifecycle.births, Lifecycle.countAt, Sweep.apply, fapply_cands r st s hs j]
    rfl
  simp only [Lifecycle.permAfter, Lifecycle.keeps, hb]
  rfl

theorem sentAt_erase (r : Rules) (st : State) (s : Federation.Step) :
    Lifecycle.sentAt r (eraseAll st).ls.cs.sw (.fed s) = Lifecycle.sentAt r st.ls.cs.sw (.fed s) := by
  cases s with
  | process i env e =>
    cases e with
    | send c =>
      have h : (Kernel.step r env ((eraseAll st).ls.cs.sw.fed.worlds i) (.send c)).2 =
          (Kernel.step r env (st.ls.cs.sw.fed.worlds i) (.send c)).2 := (step_erase r env (worldAt st i) _ rfl).2
      simp only [Lifecycle.sentAt, Recovery.sentBy, Sweep.submits, h]
      rfl
    | _ => rfl
  | _ => rfl

theorem newEnvs_erase (r : Rules) (g : Guards) (lcfg : Config) (st : State) (s : Federation.Step)
    (hs : ∀ j env e, s = .process j env e → isRequest e = false) :
    VariantSilence.newEnvs r g lcfg (eraseAll st).lf s = VariantSilence.newEnvs r g lcfg st.lf s := by
  cases s with
  | process i env e =>
    have hk : isRequest (FedSilence.kernelEvent g lcfg env (st.leds i) e) = false := by
      rw [kernelEvent_request]; exact hs i env e rfl
    have h : (Kernel.step r env ((eraseAll st).lf.fed.worlds i)
          (FedSilence.kernelEvent g lcfg env ((eraseAll st).lf.leds i) e)).2 =
        (Kernel.step r env (st.lf.fed.worlds i) (FedSilence.kernelEvent g lcfg env (st.lf.leds i) e)).2 :=
      (step_erase r env (worldAt st i) _ hk).2
    simp only [VariantSilence.newEnvs, FedSilence.kernelStep, VariantReceipt.emitted]
    rw [h]
    rfl
  | _ => rfl

theorem store_erase (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (st : State) (s : Federation.Step)
    (h : Option Nat) (hs : ∀ j env e, s = .process j env e → isRequest e = false) :
    ReceiptLifecycle.xstore keys g lcfg r (eraseAll st).vf s h = ReceiptLifecycle.xstore keys g lcfg r st.vf s h := by
  have hx : ∀ k, ((ReceiptExpiry.xapply g lcfg r (eraseAll st).lf s).fed.worlds k).node.cands =
      ((ReceiptExpiry.xapply g lcfg r st.lf s).fed.worlds k).node.cands :=
    fun k => cands_of_erase ((xapply_erase g lcfg r st s hs).1 k)
  have hb : ∀ k c, ReceiptLifecycle.bornAt g lcfg r (eraseAll st).lf s k c = ReceiptLifecycle.bornAt g lcfg r st.lf s k c := by
    intro k c
    simp only [ReceiptLifecycle.bornAt, ReceiptLifecycle.fcount, hx]
    rfl
  have hev : ReceiptExpiry.evictsAt (eraseAll st).lf s = ReceiptExpiry.evictsAt st.lf s := by cases s <;> rfl
  funext j
  have hk : FedSilence.kernelStep g lcfg (eraseAll st).vf.lf s = FedSilence.kernelStep g lcfg st.vf.lf s :=
    kernelStep_erase g lcfg st s
  have hev' : ReceiptExpiry.evictsAt (eraseAll st).vf.lf s = ReceiptExpiry.evictsAt st.vf.lf s := hev
  have hx' : ∀ k, ((ReceiptExpiry.xapply g lcfg r (eraseAll st).vf.lf s).fed.worlds k).node.cands =
      ((ReceiptExpiry.xapply g lcfg r st.vf.lf s).fed.worlds k).node.cands := hx
  have hb' : ∀ k c, ReceiptLifecycle.bornAt g lcfg r (eraseAll st).vf.lf s k c =
      ReceiptLifecycle.bornAt g lcfg r st.vf.lf s k c := hb
  simp only [ReceiptLifecycle.xstore, hk, hev', hx', hb']
  rfl

theorem same_apply (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (dr : DriverRule) (st : State)
    (s : RungAssembly.Step) (h : Option Nat)
    (hs : ∀ j env e, s = .base (.fed (.process j env e)) → isRequest e = false) :
    Same (apply keys g lcfg r dr (eraseAll st) (.life s h)) (apply keys g lcfg r dr st (.life s h)) := by
  cases s with
  | base b =>
    cases b with
    | fed s =>
      have hs' : ∀ j env e, s = .process j env e → isRequest e = false := fun j env e he => hs j env e (by rw [he])
      have hx := xapply_erase g lcfg r st s hs'
      have ha := actor_nonrequest g lcfg st.lf s hs'
      refine ⟨hx.1, hx.2.2.2.2, hx.2.1, hx.2.2.2.1, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, hx.2.2.1, ?_, ?_⟩
      · show Lifecycle.permAfter r (eraseAll st).ls (.base (.fed (FedSilence.kernelStep g lcfg (eraseAll st).lf s))) =
          Lifecycle.permAfter r st.ls (.base (.fed (FedSilence.kernelStep g lcfg st.lf s)))
        rw [kernelStep_erase]
        exact perm_erase r st _ ha
      · show Lifecycle.sentAt r (eraseAll st).ls.cs.sw (.fed (FedSilence.kernelStep g lcfg (eraseAll st).lf s)) ++ _ =
          Lifecycle.sentAt r st.ls.cs.sw (.fed (FedSilence.kernelStep g lcfg st.lf s)) ++ _
        rw [kernelStep_erase, sentAt_erase]
        rfl
      · show VariantSilence.newEnvs r g lcfg (eraseAll st).lf s ++ _ = VariantSilence.newEnvs r g lcfg st.lf s ++ _
        rw [newEnvs_erase r g lcfg st s hs']
        rfl
      · exact store_erase keys g lcfg r st s h hs'
    | chain b => exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | observe j b => exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | assemble j cid m =>
    have hra : RungAssembly.rungAt ((eraseAll st).ls.cs.sw.fed.worlds j).node cid m =
        RungAssembly.rungAt (st.ls.cs.sw.fed.worlds j).node cid m := rfl
    have hob : (eraseAll st).ls.cs.sw.obs j = st.ls.cs.sw.obs j := rfl
    refine ⟨fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [worldAt, apply, ReceiptLifecycle.apply, Lifecycle.apply, RungAssembly.apply,
        Lifecycle.permAfter, Lifecycle.subsAfter, Lifecycle.usedAfter, hra, hob]) <;> (try split) <;> rfl
  | send j env cid m =>
    have hra : RungAssembly.rungAt ((eraseAll st).ls.cs.sw.fed.worlds j).node cid m =
        RungAssembly.rungAt (st.ls.cs.sw.fed.worlds j).node cid m := rfl
    have hob : (eraseAll st).ls.cs.sw.obs j = st.ls.cs.sw.obs j := rfl
    refine ⟨fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [worldAt, apply, ReceiptLifecycle.apply, Lifecycle.apply, RungAssembly.apply,
        Lifecycle.permAfter, Lifecycle.subsAfter, Lifecycle.usedAfter, hra, hob]) <;> (try split) <;> rfl

theorem same_setLatch (st : State) (i : Nat) (b : Bool) : Same (setLatch st i b) st := by
  have h := (same_erase (setLatch st i b)).symm
  rw [eraseAll_setLatch] at h
  exact h.trans (same_erase st)

/-- **Nothing but the three requests reads the latch.** A step of the receipt-aware lifecycle run that is a request
at no node leaves the same state, each world up to its latch bit, whatever the latch of node `i` was before it. -/
@[req "DUR-7"]
theorem step_ignores_latch (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (dr : DriverRule)
    (st : State) (i : Nat) (b : Bool) (s : RungAssembly.Step) (h : Option Nat)
    (hs : ∀ j env e, s = .base (.fed (.process j env e)) → isRequest e = false) :
    Same (apply keys g lcfg r dr (setLatch st i b) (.life s h)) (apply keys g lcfg r dr st (.life s h)) := by
  have h1 := (same_apply keys g lcfg r dr (setLatch st i b) s h hs).symm
  rw [eraseAll_setLatch] at h1
  exact h1.trans (same_apply keys g lcfg r dr st s h hs)

/-- **The layer's admission reads no latch.** Every step is admitted, or refused, whatever node `i`'s latch is: the
pre-release, ladder, assembly, read and send checks included. -/
@[req "DUR-7"]
theorem admits_ignores_latch (cfg : Cfg) (g : Guards) (lcfg : Config) (r : Rules) (honest : List Nat)
    (st : State) (T : Trace) (s : Step) (i : Nat) (b : Bool) :
    admits cfg g lcfg r honest (setLatch st i b) T s = admits cfg g lcfg r honest st T s := by
  rw [← admits_erase, eraseAll_setLatch, admits_erase]

/-! ## A latched node takes no request -/

theorem request_effects (r : Rules) (env : Env) (w : World) (e : Event) (he : isRequest e = true) :
    (Kernel.step r env w e).2 = [] := by
  cases e <;> first | rfl | simp [isRequest] at he

theorem request_cases (e : Event) (he : isRequest e = true) :
    (∃ cid d E sp es, e = .accept cid d E sp es) ∨ (∃ cid d E p code, e = .refuse cid d E p code) ∨
      ∃ c, e = .clawback c := by
  cases e with
  | accept cid d E sp es => exact .inl ⟨cid, d, E, sp, es, rfl⟩
  | refuse cid d E p code => exact .inr (.inl ⟨cid, d, E, p, code, rfl⟩)
  | clawback c => exact .inr (.inr ⟨c, rfl⟩)
  | _ => simp [isRequest] at he

theorem sentAt_request (r : Rules) (sw : Sweep.State) (i : Nat) (env : Env) (e : Event) (he : isRequest e = true) :
    Lifecycle.sentAt r sw (.fed (.process i env e)) = [] := by
  cases e <;> first | rfl | simp [isRequest] at he

/-- **A latched node takes no request.** `DUR-7`: "every subsequent spend, refresh and claw-back answers
`FRAUD_SUSPECTED`". An acceptance, a staged refusal or a claw-back at a latched node leaves that node's world, the
partial inventory and the submission history as they were: no new Carrier, candidate or signature. -/
@[req "DUR-7"]
theorem latched_refuses (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) (dr : DriverRule)
    (st : State) (i : Nat) (env : Env) (e : Event) (h : Option Nat)
    (hl : (worldAt st i).node.lockedDown = true) (he : isRequest e = true) :
    worldAt (apply keys g lcfg r dr st (.life (.base (.fed (.process i env e))) h)) i = worldAt st i ∧
      (apply keys g lcfg r dr st (.life (.base (.fed (.process i env e))) h)).ls.cs.sw.fed.parts =
        st.ls.cs.sw.fed.parts ∧
      (apply keys g lcfg r dr st (.life (.base (.fed (.process i env e))) h)).ls.subs = st.ls.subs := by
  have hk : isRequest (FedSilence.kernelEvent g lcfg env (st.leds i) e) = true := by
    rw [kernelEvent_request]; exact he
  have hw := Progress.step_latW_request r env (worldAt st i) _ (request_cases _ hk)
  rw [Progress.latW_self hl] at hw
  refine ⟨?_, ?_, ?_⟩
  · rw [world_life]
    simp only [lifeWorld, ↓reduceIte]
    exact hw
  · have hk' : isRequest (FedSilence.kernelEvent g lcfg env (st.lf.sys i).led e) = true := hk
    show st.ls.cs.sw.fed.parts ++ Federation.fanout (worldAt st i) (sysStep g lcfg r env (st.lf.sys i) e).2 = _
    rw [(FedSilence.sysStep_kernel g lcfg r env _ e).2, request_effects _ _ _ _ hk']
    simp [Federation.fanout, Federation.outbox]
  · show Lifecycle.sentAt r st.ls.cs.sw (.fed (.process i env (FedSilence.kernelEvent g lcfg env (st.leds i) e))) ++
      st.ls.subs = st.ls.subs
    rw [sentAt_request _ _ _ _ _ hk]
    rfl

/-! ## The driver's attempt -/

/-- The attempt writes node `i`'s latch and nothing else: no other field of that node, no other node, no ledger,
record, permit, submission or observation. By definition. -/
@[req "DUR-7"]
theorem drive_frame (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) {dr : DriverRule}
    (hdr : dr = .latch) (st : State) (i : Nat) (env : Env) :
    apply keys g lcfg r dr st (.drive i env) =
      setLatch st i ((worldAt st i).node.lockedDown || Progress.driverDue r env (worldAt st i).node) := by
  subst hdr
  show setNode st i (driveNode .latch r env (worldAt st i).node) = _
  rw [driveNode_latch]
  rfl

/-- The decision, with the driver's sample read at the ratchet: after an attempt the latch is set exactly when it was
set or `armed ∧ max(ratchet, effective) ≥ T`, `T` reached at equality. By definition: the proof unfolds the driver. -/
@[req "DUR-7"]
theorem drive_decides (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) {dr : DriverRule}
    (hdr : dr = .latch) (hd : r.driverTime = .ratchet) (st : State) (i : Nat) (env : Env) :
    (worldAt (apply keys g lcfg r dr st (.drive i env)) i).node.lockedDown =
      ((worldAt st i).node.lockedDown || ((worldAt st i).node.armed &&
        ((worldAt st i).node.ratchet.latest env.eff).deadlineReached (worldAt st i).node.T)) := by
  subst hdr
  rw [world_drive, if_pos rfl]
  simp only [driveNode_latch, Progress.driverDue, Silence.preHorizon, hd]
  cases (worldAt st i).node.armed <;> simp

/-- What the attempt reads. Two attempts at two states and samples that agree on the wall and high-water samples and
on the node's arm bit, ratchet, `T` and latch leave the same latch, whatever else differs: the chain view, the
HotClock, the backend's truth and the node's observation, the records, permits and submissions, the ledgers and every
other node. `DUR-7`: "no branch, no chain view, no sweep failure and no further authorization can skip it". By
definition: the proof unfolds the driver. -/
@[req "DUR-7"]
theorem drive_reads (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) {dr : DriverRule}
    (hdr : dr = .latch) (st st' : State) (i : Nat) (env env' : Env)
    (hw : env.wall = env'.wall) (hh : env.hw = env'.hw)
    (ha : (worldAt st i).node.armed = (worldAt st' i).node.armed)
    (hr : (worldAt st i).node.ratchet = (worldAt st' i).node.ratchet)
    (hT : (worldAt st i).node.T = (worldAt st' i).node.T)
    (hl : (worldAt st i).node.lockedDown = (worldAt st' i).node.lockedDown) :
    (worldAt (apply keys g lcfg r dr st (.drive i env)) i).node.lockedDown =
      (worldAt (apply keys g lcfg r dr st' (.drive i env')) i).node.lockedDown := by
  subst hdr
  rw [world_drive, world_drive, if_pos rfl, if_pos rfl]
  simp only [driveNode_latch]
  rw [hl]
  congr 1
  simp only [Progress.driverDue, Silence.preHorizon, Env.eff, hw, hh, ha, hr, hT]

/-- **The poisoned pass.** At a poisoned honest node under the asserted poison gate, with the poisoned pass's admission
as it stands, a fire or ladder pass is admitted at every sample, whatever the chain view, observation or check,
latches the node and emits nothing. -/
@[req "DUR-9"]
theorem poison_entry (cfg : Cfg) (g : Guards) (lcfg : Config) (r : Rules) (dr : DriverRule) (honest : List Nat)
    (st : State) (T : Trace) {i : Nat} (env : Env) (e : Event) (he : e = .firePass ∨ e = .ladderPass)
    (hpa : currentPoisonAdmission = .bypass)
    (hi : i ∈ honest) (hp : r.poison = .asserted) (hz : (worldAt st i).node.poisoned = true) :
    admits cfg g lcfg r honest st T (.life (.base (.fed (.process i env e))) none) = true ∧
      (worldAt (apply cfg.lc.pre.sweep.keys g lcfg r dr st (.life (.base (.fed (.process i env e))) none)) i).node.lockedDown
        = true ∧
      (Kernel.step r env (worldAt st i) e).2 = [] := by
  have hc : honest.contains i = true := by simp [hi]
  have hpass : (Kernel.step r env (worldAt st i) e).1.node.lockedDown = true ∧ (Kernel.step r env (worldAt st i) e).2 = [] := by
    rcases he with rfl | rfl
    · exact ⟨(Kernel.poisoned_releases_nothing r hp env _ hz).2, (Kernel.poisoned_releases_nothing r hp env _ hz).1⟩
    · have hl : ladderPass r env (worldAt st i).node = ({ (worldAt st i).node with lockedDown := true }, []) := by
        simp [ladderPass, hp, hz]
      simp [Kernel.step, hl]
  refine ⟨?_, ?_, hpass.2⟩
  · rcases he with rfl | rfl <;> simp [admits, poisonPass, hpa, hi, hc, hp, hz]
  · rw [world_life]
    simp only [lifeWorld, ↓reduceIte]
    rcases he with rfl | rfl <;> exact hpass.1

/-! ## The armed freeze on the layer -/

theorem inv_drive (r : Rules) (env : Env) (w : World) (h : Kernel.Inv w) :
    Kernel.Inv { node := driveNode .latch r env w.node, exposure := w.exposure } := by
  rw [driveNode_latch]
  exact h

/-- `DUR-10`: `active` "once set it is never cleared", over every run of the layer and every driver rule. -/
@[req "DUR-10"]
theorem armed_stays {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule}
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st)
    {i : Nat} {p : State × Step} (hp : p ∈ T)
    (ha : (worldAt p.1 i).node.armed = true) : (worldAt st i).node.armed = true :=
  stays (fun w : World => w.node.armed = true) (fun env e w h => armed_sticky r env w e h)
    (fun env w m k sg cid h => (wstep_keeps env w m k sg cid).2.1.trans h)
    (fun env w h => (driveNode_keeps dr r env w.node).1.trans h) hx hp ha

/-- **The armed freeze on the layer.** Every honest node of every run keeps `Kernel.Inv`: armed, every hot candidate
is frozen. `Sweep.armed_freezes_hot` is the same invariant on the sweep run, through `Kernel.Reachable`, which an
evicting delivery and a driver attempt leave. -/
@[req "DUR-11"]
theorem armed_freezes_hot {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule}
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st)
    (hdr : dr = .latch) {i : Nat} (hi : i ∈ honest) : Kernel.Inv (worldAt st i) := by
  subst hdr
  induction hx with
  | init st h => intro ha; rw [fresh_unarmed h hi] at ha; cases ha
  | next s _ _ ih =>
    exact keeps Kernel.Inv (fun env e w h => inv_step r env w e h)
      (fun env w m k sg cid h => wstep_inv env w m k sg cid h) (fun env w h => inv_drive r env w h) _ s i ih

theorem send_effects (r : Rules) (env : Env) (n : Node) (cid : Nat) :
    ∀ x ∈ (send r env n cid).2, ∃ t, x = .broadcast t := by
  intro x hx
  unfold send at hx
  split at hx
  · simp at hx
  · simp only at hx
    split at hx
    · simp at hx; exact ⟨_, hx⟩
    · simp at hx

/-- `DUR-8`: "a hot partial is released only when the node is NOT armed". At an armed honest node of every run,
no kernel event queues a hot partial. -/
@[req "DUR-8"]
theorem no_hot_partial {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule}
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st)
    (hdr : dr = .latch) {i : Nat} (hi : i ∈ honest) (ha : (worldAt st i).node.armed = true)
    (env : Env) (e : Event) :
    ∀ eff ∈ (Kernel.step r env (worldAt st i) e).2, ∀ m k c, eff ≠ .queuePartial m k true c := by
  have hinv := armed_freezes_hot hx hdr hi ha
  intro eff heff m k c heq
  subst heq
  cases e with
  | firePass =>
    cases hf : firePass r env (worldAt st i).node with
    | mk n effs =>
      have hm : Effect.queuePartial m k true c ∈ (firePass r env (worldAt st i).node).2 := by
        rw [hf]; simpa [Kernel.step, hf] using heff
      obtain ⟨d, hd, hdue, -, -, -, hq⟩ := firePass_effect r env _ hm
      simp only [Effect.queuePartial.injEq] at hq
      have hh : d.hot = true := hq.2.2.1.symm
      have hfr := hinv d hd hh
      simp [due, hh, hfr] at hdue
  | ladderPass =>
    cases hf : ladderPass r env (worldAt st i).node with
    | mk n effs =>
      have hm : Effect.queuePartial m k true c ∈ (ladderPass r env (worldAt st i).node).2 := by
        rw [hf]; simpa [Kernel.step, hf] using heff
      exact ladderPass_not_hot r env _ m k c hm
  | send cid =>
    cases hf : send r env (worldAt st i).node cid with
    | mk n effs =>
      have hm : Effect.queuePartial m k true c ∈ (send r env (worldAt st i).node cid).2 := by
        rw [hf]; simpa [Kernel.step, hf] using heff
      obtain ⟨t, ht⟩ := send_effects r env _ cid _ hm
      cases ht
  | _ => simp [Kernel.step] at heff

/-- `DUR-11`: a frozen candidate "is refused at the broadcast authorization even after mempool acceptance passed".
Under the send-time recheck, every effect of an armed honest node's send is the broadcast of the addressed resident,
recorded not hot. -/
@[req "DUR-11"]
theorem no_hot_broadcast {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule}
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st)
    (hdr : dr = .latch) (hre : r.reauth = .beforeSend) {i : Nat} (hi : i ∈ honest)
    (ha : (worldAt st i).node.armed = true) (env : Env) (cid : Nat) :
    ∀ eff ∈ (Kernel.step r env (worldAt st i) (.send cid)).2,
      ∃ c ∈ (worldAt st i).node.cands, c.id = cid ∧ c.hot = false ∧ eff = .broadcast c.tx.id := by
  have hinv := armed_freezes_hot hx hdr hi ha
  intro eff heff
  simp only [Kernel.step, send] at heff
  split at heff
  · simp at heff
  · rename_i c hc
    have hmem := List.mem_of_find?_eq_some hc
    have hid : c.id = cid := by simpa using List.find?_some hc
    simp only [hre, Bool.and_eq_true] at heff
    split at heff
    · rename_i hgo
      have hhot : c.hot = false := by
        cases hh : c.hot with
        | false => rfl
        | true =>
          have hf := hinv c hmem hh
          simp [due, hh, hf] at hgo
      exact ⟨c, hmem, hid, hhot, by simpa using heff⟩
    · simp at heff

theorem fanout_hot {w : World} {effs : List Effect} {x : Exp} (hx : x ∈ Federation.fanout w effs) :
    ∃ m k c, Effect.queuePartial m k x.hot c ∈ effs := by
  simp only [Federation.fanout, List.mem_flatMap, List.mem_cons] at hx
  obtain ⟨y, hy, hx⟩ := hx
  simp only [Federation.outbox, List.mem_filterMap] at hy
  obtain ⟨eff, heff, hye⟩ := hy
  cases eff with
  | queuePartial m k b c =>
    simp only [Option.some.injEq] at hye
    subst hye
    rcases hx with rfl | hx
    · exact ⟨m, k, c, heff⟩
    · unfold Federation.others at hx
      split at hx
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
        exact ⟨m, k, c, heff⟩
      · cases hx
  | broadcast t => simp at hye

/-- **What an armed honest node's step publishes.** The rows an armed honest node's own step adds to the partial
inventory, one per input of each queued partial (`Federation.fanout`), are none of them hot. -/
@[req "DUR-8"]
theorem no_hot_release_layer {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule}
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st)
    (hdr : dr = .latch) {i : Nat} (hi : i ∈ honest) (ha : (worldAt st i).node.armed = true)
    (env : Env) (e : Event) (h : Option Nat) :
    ∃ L, (apply cfg.lc.pre.sweep.keys g lcfg r dr st (.life (.base (.fed (.process i env e))) h)).ls.cs.sw.fed.parts =
      st.ls.cs.sw.fed.parts ++ L ∧ ∀ x ∈ L, x.hot = false := by
  refine ⟨Federation.fanout (worldAt st i)
    (Kernel.step r env (worldAt st i) (FedSilence.kernelEvent g lcfg env (st.leds i) e)).2, ?_, ?_⟩
  · show st.ls.cs.sw.fed.parts ++ Federation.fanout (worldAt st i) (sysStep g lcfg r env (st.lf.sys i) e).2 = _
    rw [(FedSilence.sysStep_kernel g lcfg r env _ e).2]
    rfl
  · intro x hx'
    obtain ⟨m, k, c, hm⟩ := fanout_hot hx'
    cases hh : x.hot
    · rfl
    · rw [hh] at hm
      exact absurd rfl (no_hot_partial hx hdr hi ha env _ _ hm m k c)

theorem send_hot {r : Rules} (hre : r.reauth = .beforeSend) {env : Env} {w : World} (hinv : Kernel.Inv w)
    (ha : w.node.armed = true) {cid : Nat} {c : Cand} (hc : w.node.cands.find? (·.id == cid) = some c)
    (hne : (Kernel.step r env w (.send cid)).2 ≠ []) : c.hot = false := by
  simp only [Kernel.step, send, hc, hre] at hne
  split at hne
  · rename_i hgo
    cases hh : c.hot
    · rfl
    · have hf := hinv ha c (List.mem_of_find?_eq_some hc) hh
      simp [due, hh, hf] at hgo
  · exact absurd rfl hne

/-- **What an armed honest node submits.** The submissions an armed honest node's kernel send puts in front of the
submission history, a repeat of an earlier one included, are each of a resident candidate recorded not hot, under the
send-time recheck as it stands. -/
@[req "DUR-11"]
theorem no_hot_kernel_submission {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule}
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st)
    (hdr : dr = .latch) (hre : r.reauth = .beforeSend) {i : Nat} (hi : i ∈ honest)
    (ha : (worldAt st i).node.armed = true) (env : Env) (cid : Nat) (h : Option Nat) :
    ∃ L, (apply cfg.lc.pre.sweep.keys g lcfg r dr st (.life (.base (.fed (.process i env (.send cid)))) h)).ls.subs =
        L ++ st.ls.subs ∧
      ∀ p ∈ L, ∃ c ∈ (worldAt st i).node.cands, c.hot = false ∧ p = (i, c.isEscape, c.tx) := by
  have hinv := armed_freezes_hot hx hdr hi
  refine ⟨Lifecycle.sentAt r st.ls.cs.sw (.fed (.process i env (.send cid))), rfl, ?_⟩
  intro p hp
  simp only [Lifecycle.sentAt, Recovery.sentBy, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  split at hq
  · rename_i c x xs hc hsb
    simp only [List.mem_singleton] at hq
    subst hq
    have hne : (Kernel.step r env (worldAt st i) (.send cid)).2 ≠ [] := by
      intro h0
      simp only [Sweep.submits] at hsb
      have h0' : (Kernel.step r env (st.ls.cs.sw.fed.worlds i) (.send cid)).2 = [] := h0
      rw [h0'] at hsb
      simp at hsb
    exact ⟨c, List.mem_of_find?_eq_some hc, send_hot hre hinv ha hc hne, rfl⟩
  · simp at hq

/-- The submission an armed honest node's rung send puts in front of the submission history is of a rung of a resident
candidate recorded not hot. The
rung send's re-authorization, `RungAssembly.sendOk`, is part of what the layer's admission requires of that step. -/
@[req "DUR-11"]
theorem no_hot_rung_submission {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule}
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st)
    (hdr : dr = .latch) {i : Nat} (hi : i ∈ honest) (ha : (worldAt st i).node.armed = true)
    (env : Env) (cid m : Nat) (h : Option Nat) (hok : RungAssembly.sendOk r env st.ls.cs i cid m = true) :
    ∃ L, (apply cfg.lc.pre.sweep.keys g lcfg r dr st (.life (.send i env cid m) h)).ls.subs = L ++ st.ls.subs ∧
      ∀ p ∈ L, ∃ c ∈ (worldAt st i).node.cands, c.hot = false ∧ p.1 = i ∧ p.2.2 ∈ c.ladder.map (·.tx) := by
  have hinv := armed_freezes_hot hx hdr hi
  obtain ⟨c, gr, hc, hg, -, hdue, -⟩ := RungAssembly.sendOk_iff.1 hok
  have hmem := (RungAssembly.escapeAt_some hc).1
  have hhot : c.hot = false := by
    cases hh : c.hot
    · rfl
    · have hf := hinv ha c hmem hh
      simp [due, hh, hf] at hdue
  have hr : RungAssembly.rungAt (st.ls.cs.sw.fed.worlds i).node cid m = some gr := by
    simp only [RungAssembly.rungAt, hc, Option.bind_some]
    exact hg
  have hsub : (apply cfg.lc.pre.sweep.keys g lcfg r dr st (.life (.send i env cid m) h)).ls.subs =
      (i, true, gr.tx) :: st.ls.subs := by
    show Lifecycle.subsAfter r st.ls (.send i env cid m) = _
    simp only [Lifecycle.subsAfter, hr]
  refine ⟨[(i, true, gr.tx)], hsub, ?_⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact ⟨c, hmem, hhot, rfl, List.mem_map.2 ⟨gr, List.mem_iff_getElem?.2 ⟨m, hg⟩, rfl⟩⟩

/-! ## Occurrence, under named premises -/

theorem stays_after {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule} {honest : List Nat}
    (P : World → Prop)
    (hk : ∀ env e w, P w → P (Kernel.step r env w e).1)
    (hw : ∀ env w m k sg cid, P w → P (ReceiptExpiry.wstep env w m k sg cid))
    (hd : ∀ env w, P w → P { node := driveNode dr r env w.node, exposure := w.exposure })
    {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st) {i : Nat} {p : State × Step}
    (hp : p ∈ T) (h : P (worldAt (apply cfg.lc.pre.sweep.keys g lcfg r dr p.1 p.2) i)) : P (worldAt st i) := by
  induction hx with
  | init st _ => cases hp
  | @next T st s _ hx ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h
    · exact keeps P hk hw hd _ s i (ih hp)

/-- **Occurrence under service and enabling.** Service: a driver attempt at node `i` is in the history. Enabling: the
comparison holds at the state it was taken in. Then node `i` is latched at the end. Both are premises; neither is
claimed (`DUR-15`: "this set claims none"). -/
@[req "DUR-15"]
theorem latch_of_service {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule}
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st)
    (hdr : dr = .latch) {i : Nat} {st₀ : State} {env : Env} (hs : (st₀, Step.drive i env) ∈ T)
    (hd : Progress.driverDue r env (worldAt st₀ i).node = true) : (worldAt st i).node.lockedDown = true := by
  subst hdr
  refine stays_after (fun w : World => w.node.lockedDown = true)
    (fun env e w h => Progress.step_keeps_latch r env w e h)
    (fun env w m k sg cid h => (wstep_keeps env w m k sg cid).1.trans h)
    (fun env w h => by simp [driveNode_latch, h]) hx hs ?_
  show (worldAt (apply cfg.lc.pre.sweep.keys g lcfg r .latch st₀ (.drive i env)) i).node.lockedDown = true
  rw [world_drive, if_pos rfl]
  simp [driveNode_latch, hd]

/-- Once the ratchet has read `T` on an armed node, it stays read for the rest of the run, under the clamp on the arm
bit as it stands, whatever the wall does. -/
@[req "DUR-15"]
theorem read_stays {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} {dr : DriverRule}
    {honest : List Nat} {T : Trace} {st : State} (hx : Execution cfg g lcfg r dr honest T st)
    (hc : r.clampOn = .priorArm) {i : Nat} {p : State × Step} (hp : p ∈ T)
    (h : Progress.ReadPast (worldAt p.1 i).node) : Progress.ReadPast (worldAt st i).node :=
  stays (fun w : World => Progress.ReadPast w.node) (fun env e w h => Progress.step_keeps_read hc env w e h)
    (fun env w m k sg cid h => ⟨(wstep_keeps env w m k sg cid).2.1.trans h.1, by
      rw [(wstep_keeps env w m k sg cid).2.2.1, (wstep_keeps env w m k sg cid).2.2.2.1]; exact h.2⟩)
    (fun env w h => ⟨(driveNode_keeps dr r env w.node).1.trans h.1, by
      show (driveNode dr r env w.node).ratchet.deadlineReached (driveNode dr r env w.node).T = true
      rw [(driveNode_keeps dr r env w.node).2.1, (driveNode_keeps dr r env w.node).2.2.1]; exact h.2⟩) hx hp h

/-- The enabling discharged: with the ratchet read past `T` and the driver's sample at the ratchet, an attempt at any
sample latches. Service stays a premise. -/
@[req "DUR-15"]
theorem latch_of_read (keys : List Nat) (g : Guards) (lcfg : Config) (r : Rules) {dr : DriverRule}
    (hdr : dr = .latch) (hd : r.driverTime = .ratchet) (st : State) (i : Nat) (env : Env)
    (h : Progress.ReadPast (worldAt st i).node) :
    (worldAt (apply keys g lcfg r dr st (.drive i env)) i).node.lockedDown = true := by
  subst hdr
  rw [world_drive, if_pos rfl]
  simp [driveNode_latch, Progress.driverDue_of_read hd env h]

/-! ## The receipt-aware lifecycle run inside the layer -/

def startOf : ReceiptLifecycle.Trace → State → State
  | [], st => st
  | p :: T, _ => startOf T p.1

theorem lifeTrace_lift : ∀ T : ReceiptLifecycle.Trace, lifeTrace (liftTrace T) = T
  | [] => rfl
  | (st, s, h) :: T => by
    show (st, s, h) :: lifeTrace (liftTrace T) = _
    rw [lifeTrace_lift T]

/-- Every run of the receipt-aware lifecycle run whose honest nodes start unlatched is a run of this layer, under
every driver rule. -/
theorem lift {cfg : Cfg} {g : Guards} {lcfg : Config} {r : Rules} (dr : DriverRule) {honest : List Nat}
    {T : ReceiptLifecycle.Trace} {st : State} (hx : ReceiptLifecycle.Execution cfg g lcfg r honest T st)
    (hl : ∀ i ∈ honest, (worldAt (startOf T st) i).node.lockedDown = false) :
    Execution cfg g lcfg r dr honest (liftTrace T) st := by
  induction hx with
  | init st h => exact .init st ⟨h, hl⟩
  | @next T st s h ha hlab _ ih =>
    refine Execution.next (.life s h) ?_ (ih hl)
    show (poisonPass r honest st s h || (ReceiptLifecycle.admits cfg g lcfg r honest st (lifeTrace (liftTrace T)) s &&
      ReceiptLifecycle.labelOk st s h)) = true
    rw [lifeTrace_lift, ha, hlab]
    simp

end BtcPolicy.Lockdown
