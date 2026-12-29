module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.Basic

/-!
# A bound of a directional derivative by the difference quotients

The value of a complex derivative at a vector `v` is bounded by the limit of bounds of the
difference quotients along `t ↦ x + t v` for real `t`.

## Main statements

* `norm_fderiv_apply_le_of_eventually_norm_sub_le_mul`.
-/

@[expose] public section

open Filter Topology

/-- **A bound of `Df(x) v` by the difference quotients**: if `‖f(x + t v) - f(x)‖ ≤ g(t) |t|` for
real `t` near `0`, with `g` continuous at `0`, then `‖Df(x) v‖ ≤ g(0)`, for the complex derivative
of `f`; also where `f` is not differentiable, as its derivative is `0` there. -/
theorem norm_fderiv_apply_le_of_eventually_norm_sub_le_mul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x v : E} {g : ℝ → ℝ}
    (h₀ : 0 ≤ g 0) (hg : ContinuousAt g 0)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ‖f (x + (t : ℂ) • v) - f x‖ ≤ g t * |t|) :
    ‖fderiv ℂ f x v‖ ≤ g 0 := by
  by_cases hd : DifferentiableAt ℂ f x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simpa using h₀
  have h₁ : HasFDerivAt f ((fderiv ℂ f x).restrictScalars ℝ) x :=
    hd.hasFDerivAt.restrictScalars ℝ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine h₁.norm_apply_le_of_eventually_norm_sub_le (v := v) (by positivity) ?_
  filter_upwards [h, hg.eventually (gt_mem_nhds (lt_add_of_pos_right (g 0) hε))] with t ht ht'
  exact ht.trans (mul_le_mul_of_nonneg_right ht'.le (abs_nonneg t))
