module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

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
* `Real.continuous_deriv_smoothStep`, `Real.hasCompactSupport_deriv_smoothStep`,
  `Real.exists_abs_deriv_smoothStep_le`: its derivative is continuous, vanishes outside `[a, b]`
  and is bounded.
-/

@[expose] public section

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

/-- The derivative of a smooth step is continuous. -/
theorem continuous_deriv_smoothStep (a b : ℝ) : Continuous (deriv (smoothStep a b)) :=
  (contDiff_smoothStep (n := 1) a b).continuous_deriv le_rfl

/-- **The derivative of a smooth step vanishes outside `[a, b]`**, where the step is locally
constant, for `a < b`. -/
theorem hasCompactSupport_deriv_smoothStep (hab : a < b) :
    HasCompactSupport (deriv (smoothStep a b)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun t ht ↦ ?_
  rcases not_and_or.1 ht with h | h
  · have : smoothStep a b =ᶠ[nhds t] fun _ ↦ 0 :=
      (eventually_lt_nhds (not_le.1 h)).mono fun s hs ↦ smoothStep_eq_zero_of_le hab hs.le
    simp [this.deriv_eq]
  · have : smoothStep a b =ᶠ[nhds t] fun _ ↦ 1 :=
      (eventually_gt_nhds (not_le.1 h)).mono fun s hs ↦ smoothStep_eq_one_of_le hab hs.le
    simp [this.deriv_eq]

/-- **The derivative of a smooth step is bounded**, for `a < b`: it is continuous with compact
support. -/
theorem exists_abs_deriv_smoothStep_le (hab : a < b) :
    ∃ M, 0 ≤ M ∧ ∀ t, |deriv (smoothStep a b) t| ≤ M := by
  obtain ⟨M, hM⟩ := (continuous_deriv_smoothStep a b).bounded_above_of_compact_support
    (hasCompactSupport_deriv_smoothStep hab)
  exact ⟨M, (norm_nonneg _).trans (hM a), fun t ↦ by simpa using hM t⟩

end Real
