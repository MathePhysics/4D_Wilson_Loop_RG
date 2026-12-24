module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Sub.AbsDiff
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

@[expose] public section

/-!
# The absolute difference of two extended nonnegative reals

For `a, b ∈ [0, ∞]` the absolute difference `absDiff a b = (a - b) + (b - a)`, with the
truncated subtraction of `ℝ≥0∞`, is the number `|a - b| ∈ [0, ∞]`.  On finite arguments it is
the absolute value of the difference of the real numbers (and `nndist` on `ℝ≥0`); it is `0` if
both arguments are infinite, since `∞ - ∞ = 0`, and `∞` if exactly one is.  This is the
convention of [WL] `lem:soft-decomposition`(iii) for the differences `|f_□ - f'_□|` of two
families of tests with values in `[0, ∞]`.

## Main results

* `ENNReal.absDiff_of_ne_top`: on finite arguments, `absDiff a b = ENNReal.ofReal |a - b|`.
* `NNReal.absDiff_eq_nndist`, `ENNReal.coe_absDiff`, `ENNReal.absDiff_coe`: on `ℝ≥0`, and on
  the finite elements of `ℝ≥0∞`, the absolute difference is `nndist`.
* `ENNReal.absDiff_top_left`, `ENNReal.absDiff_top_right`, `ENNReal.absDiff_top_top`: the
  values at `∞`.
* `ENNReal.absDiff_div`: `absDiff (a / t) (b / t) = absDiff a b / t`.

## Implementation notes

The definition and the general API of `absDiff` are in
`CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Sub.AbsDiff`.  A Mathlib candidate, for
`Mathlib/Topology/Instances/NNReal` (`NNReal.absDiff_eq_nndist`) and
`Mathlib/Topology/Instances/ENNReal` (the rest).
-/

open scoped ENNReal NNReal

/-- On `ℝ≥0` the absolute difference is `nndist`. -/
theorem NNReal.absDiff_eq_nndist (x y : ℝ≥0) : absDiff x y = nndist x y := by
  rw [absDiff_eq_max, NNReal.nndist_eq]

namespace ENNReal

variable {a b t : ℝ≥0∞}

@[simp, norm_cast]
theorem coe_absDiff (x y : ℝ≥0) : ((absDiff x y : ℝ≥0) : ℝ≥0∞) = absDiff (x : ℝ≥0∞) y := by
  rw [absDiff, absDiff, coe_add, coe_sub, coe_sub]

/-- On the finite elements of `ℝ≥0∞` the absolute difference is `nndist`. -/
theorem absDiff_coe (x y : ℝ≥0) : absDiff (x : ℝ≥0∞) y = nndist x y := by
  rw [← coe_absDiff, NNReal.absDiff_eq_nndist]

/-- `|∞ - ∞| = 0`, the convention of [WL] `lem:soft-decomposition`(iii). -/
theorem absDiff_top_top : absDiff ∞ ∞ = 0 := absDiff_self ∞

/-- `|∞ - b| = ∞` for `b < ∞`, the convention of [WL] `lem:soft-decomposition`(iii). -/
theorem absDiff_top_left (hb : b ≠ ∞) : absDiff ∞ b = ∞ := by simp [absDiff, hb]

/-- `|a - ∞| = ∞` for `a < ∞`, the convention of [WL] `lem:soft-decomposition`(iii). -/
theorem absDiff_top_right (ha : a ≠ ∞) : absDiff a ∞ = ∞ := by simp [absDiff, ha]

/-- On finite arguments `|a - b|` is the absolute value of the difference of the real
numbers. -/
theorem absDiff_of_ne_top (ha : a ≠ ∞) (hb : b ≠ ∞) :
    absDiff a b = ENNReal.ofReal |a.toReal - b.toReal| := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  rw [absDiff_coe, ← edist_nndist, edist_dist, NNReal.dist_eq, coe_toReal, coe_toReal]

/-- `|a / t - b / t| = |a - b| / t` for `t > 0`. -/
theorem absDiff_div (ht0 : t ≠ 0) (a b : ℝ≥0∞) :
    absDiff (a / t) (b / t) = absDiff a b / t := by
  rw [absDiff, absDiff, ENNReal.add_div, ENNReal.sub_div fun _ _ ↦ ht0,
    ENNReal.sub_div fun _ _ ↦ ht0]

end ENNReal
