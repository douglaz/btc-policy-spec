prelude
import S25Core.Req
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Range
import Init.Data.Range
import Init.Omega

/-! The figures the documents publish. `S25Core` uses these names where its rules need them, so a
figure and the rule that reads it move together; `S25Gate.Render` emits them for the copies gate. -/

namespace S25.Figures

/-! ## Federation shape -/

@[req "CHN-2"] abbrev minT : Nat := 2
@[req "CHN-2"] abbrev maxT : Nat := 8
@[req "CHN-2"] abbrev coefficient : Nat := 2
@[req "CHN-2"] abbrev offset : Nat := 1
@[req "CHN-2"] abbrev nodeLimit : Nat := 15

@[req "CHN-2"] def nOf (t : Nat) : Nat := coefficient * t - offset
@[req "CHN-2"] def maxN : Nat := nOf maxT
@[req "CHN-2"] def shapes : List (Nat × Nat) :=
  (List.range' minT (maxT - minT + 1)).map fun t => (t, nOf t)

@[req "CHN-2"]
theorem shapesPublished :
    shapes = [(2, 3), (3, 5), (4, 7), (5, 9), (6, 11), (7, 13), (8, 15)] ∧ maxN = nodeLimit := by decide

/-- Quorums intersect and `t` honest nodes survive `t − 1` withholding ones, for one `n` only. -/
@[req "CHN-2"]
theorem shapePinned (t n : Nat) (positive : 1 ≤ t) : (2 * t > n ∧ n - (t - 1) ≥ t) ↔ n = nOf t := by
  simp only [nOf, coefficient, offset]
  omega

/-! ## Recovery timelock -/

@[req "CHN-4"] abbrev typeFlagBit : Nat := 22
@[req "CHN-4"] abbrev secondsPerUnit : Nat := 512
@[req "CHN-4"] abbrev minUnits : Nat := 1
@[req "CHN-4"] abbrev maxUnits : Nat := 65535
@[req "CHN-4"] abbrev defaultUnits : Nat := 30375
@[req "CHN-4"] abbrev defaultNSequence : Nat := 4224679
@[req "CHN-4"] abbrev defaultDays : Nat := 180

/-- The live parser's rule on the raw `older` argument. -/
@[req "CHN-4"]
def canonicalLock (raw : Nat) : Bool :=
  2 ^ typeFlagBit + minUnits ≤ raw && raw ≤ 2 ^ typeFlagBit + maxUnits

@[req "CHN-4"]
theorem canonicalLockIff (raw : Nat) :
    canonicalLock raw = true ↔
      ∃ units, minUnits ≤ units ∧ units ≤ maxUnits ∧ raw = 2 ^ typeFlagBit ||| units := by
  have flagged (units : Nat) (fits : units ≤ maxUnits) : 2 ^ typeFlagBit ||| units = 2 ^ typeFlagBit + units :=
    (Nat.two_pow_add_eq_or_of_lt (Nat.lt_of_le_of_lt fits (by decide : 65535 < 2 ^ 22)) 1).symm
  simp only [canonicalLock, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro bounds
    refine ⟨raw - 2 ^ typeFlagBit, by omega, by omega, ?_⟩
    rw [flagged _ (by omega)]
    omega
  · rintro ⟨units, low, high, rfl⟩
    rw [flagged _ high]
    omega

/-- The default is canonical and is 180 whole days. The zero-delay lock, the bare height lock and a
lock with another bit set are refused. -/
@[req "CHN-4"]
theorem lockCases :
    defaultNSequence = 2 ^ typeFlagBit ||| defaultUnits ∧ canonicalLock defaultNSequence = true ∧
    defaultUnits * secondsPerUnit = defaultDays * 86400 ∧
    canonicalLock 4194304 = false ∧ canonicalLock defaultUnits = false ∧
    canonicalLock (defaultNSequence + 2 ^ 16) = false := by decide

/-! ## Hot admission coefficient -/

@[req "POL-20"] abbrev upperMultiple : Nat := 2
@[req "POL-20"] abbrev c0Numerator : Nat := 1

/-! ## Channel and padding -/

@[req "NCH-12"] abbrev past : Nat := 300
@[req "NCH-12"] abbrev future : Nat := 60
@[req "NCH-13"] abbrev pruneOffset : Nat := past

@[req "NCH-21"] abbrev spendPad : Nat := 912
@[req "NCH-21"] abbrev refreshPad : Nat := 528

/-- Six escaped bytes for each of the PIN and nonce characters, and the hex signature's length. -/
@[req "NCH-21"]
theorem padsDerived : spendPad = 6 * (64 + 64) + 144 ∧ refreshPad = 6 * 64 + 144 := by decide

@[req "NCH-43"] abbrev envelopeBytes : Nat := 511
@[req "NCH-43"] abbrev partialPayload : Nat := 562
@[req "NCH-43"] abbrev defaultMaxMessage : Nat := 1048576

/-- The emitted envelope length for a padded payload of `payload` bytes. -/
@[req "NCH-43"] def wireBytes (payload : Nat) : Nat := envelopeBytes + 4 * ((payload + 2) / 3)

/-- The largest padded payload an envelope bound of `bound` bytes admits. -/
@[req "NCH-43"] def maxPayload (bound : Nat) : Nat := 3 * ((bound - envelopeBytes) / 4)

@[req "NCH-43"] abbrev partialWire : Nat := 1263

@[req "NCH-43"]
theorem payloadFits (payload bound : Nat) (room : envelopeBytes ≤ bound) :
    payload ≤ maxPayload bound ↔ wireBytes payload ≤ bound := by
  unfold maxPayload wireBytes
  omega

@[req "NCH-43"]
theorem wireFigures :
    wireBytes partialPayload = partialWire ∧ maxPayload defaultMaxMessage = 786048 := by decide

/-! ## Bounds -/

@[req "MAN-9"] abbrev coverageFloor : Nat := 51
@[req "MAN-9"] abbrev coverageCeiling : Nat := 100

/-- Two Escapes over disjoint inputs cannot both deliver the coverage floor of one denominator. -/
@[req "MAN-9"]
theorem disjointCoverage (value first second pct : Nat) (positive : 0 < value) (floor : coverageFloor ≤ pct)
    (shared : first + second ≤ value) : ¬(value * pct ≤ first * 100 ∧ value * pct ≤ second * 100) := by
  intro ⟨_, _⟩
  have scaled : value * 51 ≤ value * pct := Nat.mul_le_mul_left _ floor
  omega

/-! ## Node-local timing defaults -/

@[req "MAN-7"] abbrev defaultCombineSlack : Nat := 180
@[req "MAN-7"] abbrev defaultDeliveryHorizon : Nat := 60

/-- The whole seconds of `(T + horizon, T + slack]`, the interval an export may fall in. -/
@[req "MAN-7"] def exportWindow (horizon slack : Nat) : Nat := slack - horizon

@[req "MAN-7"] def defaultExportWindow : Nat := exportWindow defaultDeliveryHorizon defaultCombineSlack

/-- At the defaults the horizon ends before the slack does. -/
@[req "MAN-7"]
theorem defaultWindowOpen : defaultDeliveryHorizon < defaultCombineSlack := by decide

/-- What the ceremony takes for the Hold and for the duress delay when its input leaves one out. -/
@[req "MAN-27"] abbrev standardWait : Nat := 21600
@[req "MAN-7"] abbrev defaultEpsilon : Nat := 60

/-- `SEC-37`'s floor with both waits and the margin at their defaults. -/
@[req "SEC-37"] def standardFloor : Nat := min standardWait (standardWait - defaultEpsilon)

/-- The least `max_commitment_age_secs` that `MAN-9` admits at the defaults. -/
@[req "MAN-9"] def standardAge : Nat := standardWait + defaultCombineSlack

@[req "STO-7"] abbrev maxAncestors : Nat := 256
@[req "STO-7"] abbrev maxEdges : Nat := 16384
@[req "STO-7"] abbrev maxComparisons : Nat := 1000000
@[req "STO-7"] abbrev retirementDepth : Nat := 10

/-! ## The guardian's keys and PIN digests -/

@[req "MAN-16"] abbrev keyBytes : Nat := 32
@[req "MAN-16"] abbrev keyBits : Nat := 8 * keyBytes
@[req "MAN-20"] abbrev pinMaxBytes : Nat := 63
@[req "MAN-21"] abbrev slotSaltBytes : Nat := 16
@[req "MAN-21"] abbrev slotPasses : Nat := 3
@[req "MAN-21"] abbrev slotMemKib : Nat := 65536
@[req "MAN-21"] abbrev slotLanes : Nat := 4
@[req "MAN-21"] abbrev slotOutputBytes : Nat := 32

/-! ## Chain reads the node model takes as input -/

@[req "WTC-6"] abbrev deltaWindow : Nat := 32
@[req "WTC-7"] abbrev settledDepth : Nat := 10
@[req "OPR-33"] abbrev coinbaseMaturity : Nat := 100
@[req "OPR-33"] abbrev clearOffset : Nat := coinbaseMaturity - 1

@[req "OPR-33"]
theorem matureFrom (tip height : Nat) : coinbaseMaturity ≤ tip + 1 - height ↔ height + clearOffset ≤ tip := by
  simp only [coinbaseMaturity, clearOffset]
  omega

/-- The composer's check beside an immature inventory `I`. -/
@[req "OPR-38"]
def extraCoverage (sweep totalIn immature pct : Nat) : Bool := sweep * 100 ≥ (totalIn + immature) * pct
@[req "OPR-38"] def extraFormula : String := "sweep × 100 ≥ (total_in + I) × escape_coverage_pct"

/-- The check covers every denominator the immature coins can still grow to. -/
@[req "OPR-38"]
theorem extraCovers (sweep totalIn immature matured pct : Nat) (part : matured ≤ immature)
    (covered : extraCoverage sweep totalIn immature pct = true) :
    sweep * 100 ≥ (totalIn + matured) * pct := by
  simp only [extraCoverage, decide_eq_true_eq] at covered
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) covered

end S25.Figures
