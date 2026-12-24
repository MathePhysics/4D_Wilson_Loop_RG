module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# Smooth steps

For real numbers `a < b`, `Real.smoothStep a b` is a `C^∞` function with values in `[0, 1]` which
vanishes on `(-∞, a]` and equals one on `[b, ∞)`: Mathlib's `Real.smoothTransition`, which steps
from `0` at `0` to `1` at `1`, in the variable `(t - a) / (b - a)`.

## Main definitions

* `Real.smoothStep a b`: the smooth step from `0` at `a` to `1` at `b`.

## Main statements

* `Real.smoothStep_mem_Icc`: the values lie in `[0, 1]`.
* `Real.smoothStep_eq_zero_iff`, `Real.smoothStep_eq_one_iff`: it vanishes exactly on `(-∞, a]`
  and equals one exactly on `[b, ∞)`.
* `Real.contDiff_smoothStep`, `Real.continuous_smoothStep`: it is `C^∞`.
-/

namespace Real

variable {a b t : ℝ}

/-- **The smooth step from `0` at `a` to `1` at `b`**: for `a < b`, a `C^∞` function with values
in `[0, 1]` which vanishes on `(-∞, a]` and equals one on `[b, ∞)`. -/
noncomputable def smoothStep (a b t : ℝ) : ℝ := smoothTransition ((t - a) / (b - a))

theorem smoothStep_nonneg (a b t : ℝ) : 0 ≤ smoothStep a b t := smoothTransition.nonneg _

theorem smoothStep_le_one (a b t : ℝ) : smoothStep a b t ≤ 1 := smoothTransition.le_one _

/-- The values of a smooth step lie in `[0, 1]`. -/
theorem smoothStep_mem_Icc (a b t : ℝ) : smoothStep a b t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg a b t, smoothStep_le_one a b t⟩

/-- The smooth step from `a` to `b` vanishes exactly on `(-∞, a]`. -/
theorem smoothStep_eq_zero_iff (hab : a < b) : smoothStep a b t = 0 ↔ t ≤ a := by
  rw [smoothStep, smoothTransition.zero_iff_nonpos, div_le_iff₀ (sub_pos.2 hab), zero_mul,
    sub_nonpos]

theorem smoothStep_eq_zero_of_le (hab : a < b) (ht : t ≤ a) : smoothStep a b t = 0 :=
  (smoothStep_eq_zero_iff hab).2 ht

/-- The smooth step from `a` to `b` equals one on `[b, ∞)`. -/
theorem smoothStep_eq_one_of_le (hab : a < b) (ht : b ≤ t) : smoothStep a b t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right ht a))

/-- The smooth step from `a` to `b` equals one exactly on `[b, ∞)`. -/
theorem smoothStep_eq_one_iff (hab : a < b) : smoothStep a b t = 1 ↔ b ≤ t := by
  refine ⟨fun h ↦ not_lt.1 fun ht ↦ ?_, smoothStep_eq_one_of_le hab⟩
  exact (smoothTransition.lt_one_of_lt_one
    ((div_lt_one (sub_pos.2 hab)).2 (sub_lt_sub_right ht a))).ne h

/-- A smooth step is `C^∞`. -/
theorem contDiff_smoothStep {n : ℕ∞} (a b : ℝ) : ContDiff ℝ n (smoothStep a b) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

@[fun_prop]
theorem continuous_smoothStep (a b : ℝ) : Continuous (smoothStep a b) :=
  (contDiff_smoothStep (n := 0) a b).continuous

end Real
