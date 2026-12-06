import BtcPolicy.Threshold
import BtcPolicy.Exhibits.Fixtures
/-! The exhibits of the law "threshold safety" (`BtcPolicy.Threshold`), on runs of the lifecycle layer
(`Lifecycle.Execution`) from `Lifecycle.Fresh`: honest nodes 1, 2 and 3 of `Exhibits.EndToEnd`, each at threshold 2
with `hold_secs` 100, keys 1, 2 and 3, the request `Exhibits.Ingress.req0` (its hot spend `sp0`, its Escape `es0`),
checked by `RungIngress.check` (`RungIngress.check_ofPlain`), and the vault over `Exhibits.CommonRun.book`.

**Rule and configuration values.** The runs take `Exhibits.Threshold.rT`, the kernel's rule values as they stand
written out field by field, and a configuration whose choices are written out, not `Kernel.current` and not the
`current` values of the coverage, ancestry and cursor parameters. The workflow's controls flip those values and require
an exact list of failures; an exhibit here that a flip reached would change that list. The two rule values the law's
theorems read (`Kernel.RefusedOpening.acceptedOnly`, `Kernel.Reauth.beforeSend`) are premises of those theorems, and
their controls fail at the layers that own them. The configuration reads `Classification.current` only through
`RungIngress.CheckedTrace`'s claw-back side, which on the checked runs here is the empty list.

**Controls.** `tools/check_retained_controls.py` flips `Threshold.currentCounted` to its twin `possession` and
`Threshold.currentScope` to its twin `withEscape`, and requires exactly `copied_short_of_quorum` and
`escape_outside_scope` to be decided false. The other runs are decided counterexamples, each with one premise of the law
dropped. -/

namespace BtcPolicy.Exhibits.Threshold
open BtcPolicy.Clocks BtcPolicy.Kernel
open BtcPolicy.Sweep (Backend)
open BtcPolicy.Kernel.RegistrationCases (env0 envFire)
open BtcPolicy.Exhibits.Ingress (ctx0 req0 sp0 es0 spendPsbt checked_pair)
open BtcPolicy.Exhibits.EndToEnd (honest v st0 st0_fresh acc fire assemble send part envHeld)

/-! ## The runs -/

/-- The kernel's rule values as they stand, written out. -/
def rT : Rules :=
  { retire := .byMono, reauth := .beforeSend, poison := .asserted, defeat := .terminalFlag,
    traversal := .always, dynamics := .dynamic, registration := .preserve, refusedOpening := .acceptedOnly,
    inheritance := .inherit, intentRetention := .tombstones, ingressTime := .duressOnly, startSeed := .ratchet,
    hotDomain := .notClosed, acceptRead := .registered, entryTarget := .escapeRole, expiryRead := .registered,
    closeTime := .ratchet, driverTime := .ratchet, clampOn := .priorArm, holdCheck := .hotClock,
    pendingSource := .record }

/-- The configuration: `Exhibits.CommonRun`'s book and check with every choice written out. -/
def tScfg : Sweep.Cfg :=
  { pct := Coverage.floorPct, keys := [1, 2, 3], book := Exhibits.CommonRun.book, creator := fun _ => 7,
    denominator := .restoreAll, external := .countedWhenSpent, ancestry := .overResident }
def tPre : PreRelease.Cfg := { sweep := tScfg, legacyLen := fun _ => 100, floor := 1 }
def tLc : Ladder.Cfg := { pre := tPre, quota := 600, anchor := .onF }
def tCfg : RungAssembly.Cfg := { lc := tLc, witnesses := Exhibits.Assembly.wit, test := Exhibits.Assembly.core [] }

/-- The vault: the coin confirmed at the book's value. -/
def b0 : Backend := Exhibits.CommonRun.inst v
def stT : Lifecycle.State := { cs := { sw := (st0 b0).sw } }

/-- A schedule of sweep steps, each fire pass carrying the verdict computed at its own state, as lifecycle steps. -/
def steps (raw : List Sweep.Step) : List RungAssembly.Step := (LadderRelease.fill tLc rT [] stT.cs.sw raw).map .base
def runOf (raw : List Sweep.Step) : Lifecycle.Trace × Lifecycle.State := Lifecycle.record rT [] stT (steps raw)
def legalOf (raw : List Sweep.Step) : Bool := Lifecycle.legal tCfg rT honest [] stT (steps raw)
def fedT (raw : List Sweep.Step) : Federation.Trace := Threshold.fedOf (runOf raw).1
def fin (raw : List Sweep.Step) : Federation.Fed := (runOf raw).2.cs.sw.fed

/-- Whether every acceptance of the run is `RungIngress.check`'s acceptance of `req0`. -/
def acceptsChecked (raw : List Sweep.Step) : Bool :=
  (Ingress.acceptPairs (fedT raw)).all fun p =>
    [RungIngress.Request.ofPlain req0].any fun q => RungIngress.check ctx0 true q == .accepted p.1 p.2

/-- Whether no honest node's projected history opens the message normally. -/
def unopened (raw : List Sweep.Step) (msg : Sighash) : Bool :=
  honest.all fun i => !Threshold.opened rT (Federation.project i (fedT raw)) i msg

/-- Whether `t = 2` of the keys sign every input of `X` among the parts. -/
def quorumAmongParts (raw : List Sweep.Step) (X : Tx) : Bool :=
  Authority.quorum [1, 2, 3] 2 X ((fin raw).parts.map Authority.sig)

/-- Nodes 1 and 2 take the checked request under the duress PIN, relay it, and arm at their holder decisions. -/
def armP : List Sweep.Step :=
  [acc 1 10 true, acc 2 10 true, .fed (.emit 1 10), .fed (.emit 2 10),
   .fed (.deliver 1 env0 ⟨2, 10⟩), .fed (.deliver 2 env0 ⟨1, 10⟩)]

/-- Run P: then signer 3's key is copied, a partial on the spend is made with it, and it reaches node 1. -/
def rawP : List Sweep.Step :=
  armP ++ [.fed (.extract 3), .fed (.forge (part sp0 3)), .fed (.deliverPartial 1 env0 (part sp0 3))]

/-- Run P2: run P, then signer 2's key is copied too and a second partial on the spend made with it. -/
def rawP2 : List Sweep.Step := rawP ++ [.fed (.extract 2), .fed (.forge (part sp0 2))]

/-- Run S: run P, then each armed node reads the vault and takes its fire pass, which releases the Escape. -/
def rawS : List Sweep.Step := rawP ++ [.observe 1 b0, fire 1 envFire, .observe 2 b0, fire 2 envFire]

/-- Run E: nodes 1 and 2 take the request under the normal PIN and relay it, which opens it at both; past the Hold each
reads the vault and fires; node 2's partial reaches node 1, which assembles and sends the spend. -/
def rawE : List Sweep.Step :=
  [acc 1 10 false, acc 2 10 false, .fed (.emit 1 10), .fed (.emit 2 10),
   .fed (.deliver 1 env0 ⟨2, 10⟩), .fed (.deliver 2 env0 ⟨1, 10⟩), .observe 1 b0, .observe 2 b0,
   fire 1 envHeld, fire 2 envHeld, .fed (.deliverPartial 1 envHeld (part sp0 2)),
   assemble 1 sp0.id envHeld, send 1 sp0.id envHeld]

/-- A claw-back candidate over the spend's transaction, which no checked claw-back can carry. -/
def xK : Cand := { sp0 with id := 77 }

/-- Run K: nodes 1 and 2 take that claw-back, born open with no holder decision, read the vault and fire. -/
def rawK : List Sweep.Step :=
  [.fed (.process 1 envFire (.clawback xK)), .fed (.process 2 envFire (.clawback xK)),
   .observe 1 b0, .observe 2 b0, fire 1 envFire, fire 2 envFire]

/-- A member with one hot output and one output on no descriptor: unclassed. -/
def mU : Ingress.Member := ⟨{ spendPsbt with txOutputs := [⟨[11, 1], 55⟩, ⟨[99, 0], 40⟩] }, 2, 0, none⟩

/-- A node at the vault's threshold, 2. -/
def n2 : Node := { Kernel.RegistrationCases.A with id := 1 }

theorem execution_of {raw : List Sweep.Step} (h : legalOf raw = true) :
    Lifecycle.Execution tCfg rT honest (runOf raw).1 (runOf raw).2 :=
  Lifecycle.execution_of_legal (.init stT ⟨⟨(st0_fresh b0).1, rfl, rfl⟩, rfl, rfl, rfl⟩) h

theorem checked_of {raw : List Sweep.Step} (h : acceptsChecked raw = true)
    (hcl : Ingress.clawCands (fedT raw) = []) : RungIngress.CheckedTrace ctx0 (fedT raw) :=
  RungIngress.checkedTrace_of ctx0 _ [RungIngress.Request.ofPlain req0] [] h (by rw [hcl]; rfl)

theorem spend_wf : req0.spend.frame.WF := Ingress.frame_wf (Ingress.accepted_validates checked_pair.1).1

theorem spend_hot : Ingress.classOf ctx0 req0.spend = some .hot := (Ingress.accepted_spend checked_pair.1).1

/-! ## The law holds, every premise jointly satisfied -/

/-- **Run P.** Nodes 1 and 2 take the spend under the duress PIN and arm; signer 3's key is copied and its partial on
the spend reaches node 1. Every premise of `Threshold.law` for the spend holds: a legal run, every acceptance checked
and no claw-back, the spend's frame well formed and hot-class, one extracted key against a threshold of 2, and no
honest node's normal opening of its message. The inventory holds the copied key's partial alone, and nothing is
submitted. -/
@[req "DUR-8"]
theorem premises_hold :
    legalOf rawP = true ∧ acceptsChecked rawP = true ∧ Ingress.clawCands (fedT rawP) = [] ∧
      (fin rawP).extracted = [3] ∧ (fin rawP).extracted.eraseDups.length < n2.t ∧
      unopened rawP (sighash sp0.tx 0) = true ∧ (fin rawP).parts = [part sp0 3] ∧ (runOf rawP).2.subs = [] ∧
      Threshold.inScopeB Threshold.Scope.outsideDescriptors ctx0 req0.spend = true := by
  decide +kernel

/-- **The law on run P**, by `Threshold.law` with every premise discharged on the run: no two of the keys sign the
spend's input among the parts, and no node submits it. -/
@[req "DUR-8"]
theorem law_on_run :
    (∀ (keys : List Nat) (R : List Authority.Sig), (∀ x ∈ R, ∃ y ∈ (fin rawP).parts, Authority.sig y = x) →
      Authority.quorum keys 2 sp0.tx R = false) ∧ ∀ i b, (i, b, sp0.tx) ∉ (runOf rawP).2.subs :=
  have h := premises_hold
  Threshold.law (r := rT) rfl rfl (execution_of h.1) (checked_of h.2.1 h.2.2.1) Ingress.code_injective spend_wf
    (Or.inl spend_hot) n2 h.2.2.2.2.1 (fun _ => Threshold.noOpen_of_check h.2.2.2.2.2.1)

set_option maxRecDepth 20000 in
/-- **What the law does not count** (the control `threshold-counted`). On run P node 1 holds its own ingress
signature on the spend and the copied key's partial: two signers with no opening, in its possession. The law counts
the partials that left honest nodes and those made with copied keys (`Threshold.currentCounted`), and there the spend
has one signer. Red under `possession`; the recursion depth lets the failure print its proposition. -/
@[req "DUR-8"]
theorem copied_short_of_quorum :
    Authority.quorum [1, 2, 3] 2 sp0.tx (Threshold.counted Threshold.currentCounted (fedT rawP) (fin rawP) 1) =
        false ∧
      Authority.quorum [1, 2, 3] 2 sp0.tx (Federation.held 1 (fedT rawP) (fin rawP)) = true := by
  decide +kernel

/-! ## The exception is real, and the submission half on a submission -/

/-- **Run E, the law's exception.** Under the normal PIN nodes 1 and 2 open the spend; every other premise holds, node
1's history holds a normal opening of the spend's message, both nodes' partials on it are among the parts, two signers,
and node 1 submits it. -/
@[req "DUR-8"]
theorem exception_real :
    legalOf rawE = true ∧ acceptsChecked rawE = true ∧ Ingress.clawCands (fedT rawE) = [] ∧
      (fin rawE).extracted = [] ∧ Threshold.opened rT (Federation.project 1 (fedT rawE)) 1 (sighash sp0.tx 0) = true ∧
      quorumAmongParts rawE sp0.tx = true ∧ (runOf rawE).2.subs = [(1, false, sp0.tx)] := by
  decide +kernel

/-- **The submission half on run E**, by `Threshold.submitted_opened` at node 1's submission: the sender is honest,
the spend hot-class, and a normal opening of its message, under some commitment, is in node 1's history. -/
@[req "DUR-8"]
theorem submission_opened_on_run :
    1 ∈ honest ∧ Ingress.classOf ctx0 req0.spend = some .hot ∧
      ∃ cid, NormalRelease rT (Federation.project 1 (fedT rawE)) 1 (sighash sp0.tx 0) cid :=
  have h := exception_real
  Threshold.submitted_opened (r := rT) rfl rfl (execution_of h.1) (checked_of h.2.1 h.2.2.1) Ingress.code_injective
    spend_wf (Or.inl spend_hot) (i := 1) (b := false) (by rw [h.2.2.2.2.2.2]; exact List.mem_singleton_self _)

/-- **An unclassed target on run E** (`Threshold.unclassed_unopened`, `Threshold.law`). A member with a hot output and
an output on no descriptor is unclassed; on the run where the spend is opened and submitted, no honest node opened its
message, no two keys sign its transaction among the parts, and no node submits it, with no opening premise supplied. -/
@[req "DUR-8"]
theorem unclassed_on_run :
    Ingress.classOf ctx0 mU = none ∧
      Threshold.NoOpen rT honest (fedT rawE) (sighash (Ingress.tx ctx0 mU) 0) ∧
      (∀ (keys : List Nat) (R : List Authority.Sig), (∀ x ∈ R, ∃ y ∈ (fin rawE).parts, Authority.sig y = x) →
        Authority.quorum keys 2 (Ingress.tx ctx0 mU) R = false) ∧
      ∀ i b, (i, b, Ingress.tx ctx0 mU) ∉ (runOf rawE).2.subs := by
  have h := exception_real
  have hn : Ingress.classOf ctx0 mU = none := by decide +kernel
  have hw : mU.frame.WF := by decide +kernel
  have hx := execution_of h.1
  have hc := checked_of h.2.1 h.2.2.1
  refine ⟨hn, Threshold.unclassed_unopened (Threshold.fed_exec hx) hc Ingress.code_injective hw hn, ?_⟩
  exact Threshold.law (r := rT) rfl rfl hx hc Ingress.code_injective hw (Or.inr hn) n2 (by decide +kernel)
    (fun h' => absurd (h'.symm.trans hn) (by simp))

/-! ## Controls: one premise dropped each -/

/-- **The bound dropped** (run P2). With signer 2's key copied too, the extracted set reaches the threshold, no honest
node opened the spend, and two keys sign its input among the parts. -/
@[req "DUR-8"]
theorem bound_dropped :
    legalOf rawP2 = true ∧ acceptsChecked rawP2 = true ∧ (fin rawP2).extracted.eraseDups.length = n2.t ∧
      unopened rawP2 (sighash sp0.tx 0) = true ∧ quorumAmongParts rawP2 sp0.tx = true := by
  decide +kernel

set_option maxRecDepth 20000 in
/-- **The scope dropped** (run S, the control `threshold-scope`). The Escape is escape-class, outside the law's scope
(`Threshold.currentScope`); on the run where nodes 1 and 2 arm and fire, no honest node opened its message, one key is
extracted, and two keys sign its input among the parts: honest nodes sign an Escape under the duress PIN by design. Red
under `withEscape`; the recursion depth lets the failure print its proposition. -/
@[req "DUR-8"]
theorem escape_outside_scope :
    legalOf rawS = true ∧ Threshold.inScopeB Threshold.currentScope ctx0 req0.escape = false ∧
      unopened rawS (sighash es0.tx 0) = true ∧ (fin rawS).extracted = [3] ∧ quorumAmongParts rawS es0.tx = true := by
  decide +kernel

/-- **Checked ingress dropped** (run K). A claw-back carrying the spend's transaction is born open; no node takes a
holder decision, yet nodes 1 and 2 release partials on the spend's message that are not hot, so the binding fails and
two keys sign its input among the parts. -/
@[req "DUR-8"]
theorem unchecked_clawback :
    legalOf rawK = true ∧ xK.tx = sp0.tx ∧ Ingress.clawCands (fedT rawK) ≠ [] ∧
      unopened rawK (sighash sp0.tx 0) = true ∧ (fin rawK).extracted = [] ∧
      ¬ Federation.HotBinding (fin rawK) (sighash sp0.tx 0) ∧ quorumAmongParts rawK sp0.tx = true := by
  decide +kernel

/-- Run K is not a checked run: a checked claw-back's transaction is an escape-class member's
(`Ingress.checkClawback_classed`), and one identity is one class (`Threshold.class_eq`), while the spend is hot. -/
@[req "DUR-8"]
theorem clawback_not_checked : ¬ RungIngress.CheckedTrace ctx0 (fedT rawK) := by
  intro hc
  have hany : (fedT rawK).any (fun y => y.2 == .process 1 envFire (.clawback xK)) = true := by decide +kernel
  obtain ⟨y, hy, hs⟩ := List.any_eq_true.1 hany
  obtain ⟨q, hq⟩ := hc.2 y hy 1 envFire xK (by simpa using hs)
  obtain ⟨hw, htx, -, hcl⟩ := Ingress.checkClawback_classed hq
  have := Threshold.class_eq Ingress.code_injective spend_wf hw (by rw [← htx]; rfl)
  rw [spend_hot, hcl] at this
  cases this

end BtcPolicy.Exhibits.Threshold
