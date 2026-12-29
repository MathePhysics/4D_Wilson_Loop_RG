module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Exponential

/-!
# The size of a logarithm of a unitary close to `1` — [WL] `eq:log-bound`

If `W = e^{iX}` is unitary, `X` self-adjoint with `‖X‖ ≤ π` (for instance the principal
logarithm of `W`), and `‖W - 1‖ ≤ e^s - 1` with `0 ≤ s ≤ 1/10`, then `‖X‖ ≤ 1.06 s`
([WL] `eq:log-bound`, among the facts collected after `eq:average` in `sec:coarse-loop`).

## Main results

* `CoreLean.WilsonLoop.exp_sub_one_le_of_le_one_div_ten`: `e^s - 1 ≤ 1.053 s` for
  `0 ≤ s ≤ 1/10`.
* `CoreLean.WilsonLoop.le_mul_of_two_mul_sin_half_le_exp_sub_one`: for `0 ≤ x ≤ π` and
  `0 ≤ s ≤ 1/10`, `2 sin (x/2) ≤ e^s - 1` implies `x ≤ 1.06 s`.
* `CoreLean.WilsonLoop.norm_le_of_norm_exp_I_smul_sub_one_le`: [WL] `eq:log-bound`, in any
  C⋆-algebra.

## Implementation notes

[WL] states `eq:log-bound` for the principal logarithm of a unitary matrix, whose eigenvalues
lie in `(-π, π]`; the statement here asks only `‖X‖ ≤ π`.  Since
`‖e^{iX} - 1‖ = 2 sin (‖X‖/2)` (`IsSelfAdjoint.norm_exp_I_smul_sub_one`), the bound is the
numerical argument of [WL]: `e^s - 1 ≤ 1.053 s` for `s ≤ 1/10`, and the inverse of
`x ↦ 2 sin (x/2)` is at most `1.002` times its argument there.
-/

@[expose] public section

open Real

namespace CoreLean

namespace WilsonLoop

/-- `e^s - 1 ≤ 1.053 s` for `0 ≤ s ≤ 1/10` ([WL] `eq:log-bound`, proof). -/
theorem exp_sub_one_le_of_le_one_div_ten {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) :
    exp s - 1 ≤ 1.053 * s := by
  have h := Real.exp_bound (x := s) (by rw [abs_of_nonneg hs0]; linarith) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_of_nonneg hs0]
    at h
  norm_num at h
  nlinarith [(abs_le.1 h).2, mul_nonneg hs0 hs0, mul_nonneg (mul_nonneg hs0 hs0) hs0]

/-- The inverse of `x ↦ 2 sin (x/2)` at a value `e^s - 1` with `0 ≤ s ≤ 1/10`: if `0 ≤ x ≤ π`
and `2 sin (x/2) ≤ e^s - 1`, then `x ≤ 1.06 s` ([WL] `eq:log-bound`, proof). -/
theorem le_mul_of_two_mul_sin_half_le_exp_sub_one {x s : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) (h : 2 * sin (x / 2) ≤ exp s - 1) : x ≤ 1.06 * s := by
  have he := exp_sub_one_le_of_le_one_div_ten hs0 hs
  -- a first bound `x ≤ 0.17` from `sin y ≥ 2y/π` on `[0, π/2]`
  have hJ := mul_le_sin (x := x / 2) (by positivity) (by linarith)
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  have hx1 : x ≤ 0.17 := by
    have : x / π ≤ 1.053 * s / 2 := by
      rw [show 2 / π * (x / 2) = x / π by field_simp] at hJ
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  -- then `sin y ≥ y - y³/6`
  rcases hx0.eq_or_lt with rfl | hxpos
  · positivity
  have hc := sin_gt_sub_cube (x := x / 2) (by positivity)
  nlinarith [mul_nonneg hx0 hx0, mul_nonneg (mul_nonneg hx0 hx0) hx0]

/-- [WL] `eq:log-bound`: if `a` is self-adjoint with `‖a‖ ≤ π` (for instance the principal
logarithm `X` of a unitary `W = e^{iX}`) and `‖e^{ia} - 1‖ ≤ e^s - 1` with `0 ≤ s ≤ 1/10`, then
`‖a‖ ≤ 1.06 s`. -/
theorem norm_le_of_norm_exp_I_smul_sub_one_le {A : Type*} [CStarAlgebra A] {a : A}
    (ha : IsSelfAdjoint a) (hπ : ‖a‖ ≤ π) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10)
    (h : ‖NormedSpace.exp (Complex.I • a) - 1‖ ≤ exp s - 1) : ‖a‖ ≤ 1.06 * s :=
  le_mul_of_two_mul_sin_half_le_exp_sub_one (norm_nonneg a) hπ hs0 hs
    ((ha.norm_exp_I_smul_sub_one hπ).symm.trans_le h)

end WilsonLoop

end CoreLean
