module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The derivative in a direction from an expansion along the positive reals

## Main statements

* `fderiv_apply_eq_of_norm_sub_le`: a differentiable function with
  `f(x + tv) = f(x) + tD + O(t²)` for small `t > 0` has `f'(x)v = D`.
-/

public section

open scoped Topology

/-- **A directional derivative from an expansion along the positive reals**: a function `f` which is
differentiable at `x`, and `f(x + tv) = f(x) + tD + O(t²)` for small `t > 0`, has `f'(x)v = D`. -/
theorem fderiv_apply_eq_of_norm_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E} (hf : DifferentiableAt ℂ f x)
    {v : E} {D : F} {A t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ, 0 < t → t < t₀ → ‖f (x + (t : ℂ) • v) - f x - (t : ℂ) • D‖ ≤ A * t ^ 2) :
    fderiv ℂ f x v = D := by
  have hg : HasDerivAt (fun t : ℝ ↦ f (x + (t : ℂ) • v)) (fderiv ℂ f x v) 0 := by
    have h : HasDerivAt (fun z : ℂ ↦ f (x + z • v)) (fderiv ℂ f x v) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact hf.hasFDerivAt.hasLineDerivAt v
    simpa [Function.comp_def] using h.scomp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h₂ : HasDerivWithinAt (fun t : ℝ ↦ f (x + (t : ℂ) • v)) D (Set.Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_isLittleO]
    refine (Asymptotics.IsBigO.of_bound A ?_).trans_isLittleO
      (Asymptotics.isLittleO_pow_id one_lt_two |>.mono nhdsWithin_le_nhds) |>.congr_right (by simp)
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    simpa [abs_of_pos ht.1] using h t ht.1 ht.2
  exact (uniqueDiffWithinAt_Ioi 0).eq_deriv _ hg.hasDerivWithinAt h₂
