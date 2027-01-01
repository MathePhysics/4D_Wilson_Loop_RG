module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Simps.Basic

/-!
# Constants of the large-field weights

## Main definitions

* `LargeFieldConstants` collects the history constant `C_P`, the attached weight constant `C_w`
  and the history coefficient `B_h` shared by the stopping step and the comparison of two runs.

## Main statements

* `LargeFieldConstants.historyConstant_add_weightConstant_le_historyCoefficient` gives
  `B_h - C_w ≥ C_P` for [WL] `lem:old-component`.

## Implementation notes

`LargeFieldConstants.ofWeightConstant` takes `C_P = 2` and the least admissible `B_h` for this
choice and the given `C_w ≥ 1`.

## References

[WL] `eq:history-constant`, `eq:attached-weight`, `prop:large-field-weight`, `lem:old-component`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- **The constants of the large-field weights** ([WL] `sec:large-field-weight`,
`eq:attached-weight`, Appendix `app:constants`): the constant `C_P ≥ 2` of the history volumes, the
constant `C_w = C_fam + 1 ≥ 1` of the attached weights `ω_A(X) = e^{C_w P(X)}`, and the coefficient
`B_h ≥ C_P + C_w + C_fam + 3` of the history volumes in `prop:large-field-weight`.  Both the
estimates at the stopping step (`ZeroCouplingSetting.WLConstruction.StoppingTermEstimates`) and the
bounds on two runs
(`TwoRunTermBounds`) carry them. -/
structure LargeFieldConstants where
  /-- The constant `C_P` of the history volumes ([WL] `prop:large-field-weight`,
  Appendix `app:constants`). -/
  historyConstant : ℝ
  /-- `C_P ≥ 2` ([WL] `sec:large-field-weight`). -/
  two_le_historyConstant : 2 ≤ historyConstant
  /-- The constant `C_w = C_fam + 1` of the attached weights `ω_A(X) = e^{C_w P(X)}` ([WL]
  `eq:attached-weight`). -/
  weightConstant : ℝ
  /-- `C_w ≥ 1`: `C_fam ≥ 0` ([WL] `eq:attached-weight`, `eq:carry-product`). -/
  one_le_weightConstant : 1 ≤ weightConstant
  /-- The coefficient `B_h` of the history volumes in [WL] `prop:large-field-weight`. -/
  historyCoefficient : ℝ
  /-- `B_h ≥ C_P + C_w + C_fam + 3` with `C_fam = C_w - 1` ([WL] `eq:attached-weight`: "We use
  `B_h ≥ C_P + C_w + C_fam + 3` in Proposition `prop:large-field-weight`"). -/
  add_le_historyCoefficient : historyConstant + 2 * weightConstant + 2 ≤ historyCoefficient

namespace LargeFieldConstants

variable (C : LargeFieldConstants)

/-- `C_P ≥ 1`, the form in which `lem:term-bound` and `lem:old-component` use it. -/
theorem one_le_historyConstant : 1 ≤ C.historyConstant :=
  one_le_two.trans C.two_le_historyConstant

/-- `C_w ≥ 0`. -/
theorem weightConstant_nonneg : 0 ≤ C.weightConstant :=
  zero_le_one.trans C.one_le_weightConstant

/-- `B_h - C_w ≥ C_P`, the inequality of [WL] `lem:old-component`. -/
theorem historyConstant_add_weightConstant_le_historyCoefficient :
    C.historyConstant + C.weightConstant ≤ C.historyCoefficient := by
  linarith [C.one_le_weightConstant, C.add_le_historyCoefficient]

/-- `C_w ≤ B_h`: the attached weights are admissible in [WL] `prop:large-field-weight`. -/
theorem weightConstant_le_historyCoefficient : C.weightConstant ≤ C.historyCoefficient := by
  linarith [C.historyConstant_add_weightConstant_le_historyCoefficient, C.two_le_historyConstant]

/-- `C_P ≤ B_h`, for the first bound of [WL] `lem:old-component`. -/
theorem historyConstant_le_historyCoefficient : C.historyConstant ≤ C.historyCoefficient := by
  linarith [C.historyConstant_add_weightConstant_le_historyCoefficient, C.weightConstant_nonneg]

/-- `C_P + C_w ≤ B_h + 1`, for the second bound of [WL] `lem:old-component`. -/
theorem historyConstant_add_weightConstant_le :
    C.historyConstant + C.weightConstant ≤ C.historyCoefficient + 1 := by
  linarith [C.historyConstant_add_weightConstant_le_historyCoefficient]

/-- `B_h ≥ 0`. -/
theorem historyCoefficient_nonneg : 0 ≤ C.historyCoefficient :=
  C.weightConstant_nonneg.trans C.weightConstant_le_historyCoefficient

/-- **The constants of the large-field weights of [WL] from the constant `C_w ≥ 1` of the attached
weights**: `C_P = 2` ([WL] `app:constants`) and `B_h = C_P + C_w + C_fam + 3 = 2 C_w + 4` with
`C_fam = C_w - 1` (`eq:attached-weight`: "We use `B_h ≥ C_P + C_w + C_fam + 3` in Proposition
`prop:large-field-weight`", here with equality). -/
@[simps]
def ofWeightConstant (Cw : ℝ) (hCw : 1 ≤ Cw) : LargeFieldConstants where
  historyConstant := 2
  two_le_historyConstant := le_rfl
  weightConstant := Cw
  one_le_weightConstant := hCw
  historyCoefficient := 2 * Cw + 4
  add_le_historyCoefficient := by linarith

end LargeFieldConstants

end WilsonLoop

end CoreLean
