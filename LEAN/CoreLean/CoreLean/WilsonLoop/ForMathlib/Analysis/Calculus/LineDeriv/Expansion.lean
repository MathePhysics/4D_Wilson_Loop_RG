module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The derivative in a direction from an expansion along the positive reals

## Main statements

* `CoreLean.WilsonLoop.fderiv_apply_eq_of_norm_sub_le`: a differentiable function with
  `f(tv) = f(0) + tD + O(t²)` for small `t > 0` has `f'(0)v = D`.
-/

public section

open scoped Topology

namespace CoreLean.WilsonLoop

/-- **A directional derivative from an expansion along the positive reals**: a function `f` which is
differentiable at `0`, and `f(tv) = f(0) + tD + O(t²)` for small `t > 0`, has `f'(0)v = D`. -/
theorem fderiv_apply_eq_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} (hf : DifferentiableAt ℂ f 0) {v : E} {D : ℂ} {A t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ, 0 < t → t < t₀ → ‖f ((t : ℂ) • v) - f 0 - t * D‖ ≤ A * t ^ 2) :
    fderiv ℂ f 0 v = D := by
  have hg : HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) • v)) (fderiv ℂ f 0 v) 0 := by
    have h₁ : HasDerivAt (fun z : ℂ ↦ z • v) v ((0 : ℝ) : ℂ) := by
      simpa using (hasDerivAt_id ((0 : ℝ) : ℂ)).smul_const v
    exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq _ h₁ (by simp)).comp_ofReal
  have h₂ : HasDerivWithinAt (fun t : ℝ ↦ f ((t : ℂ) • v)) D (Set.Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_isLittleO]
    refine (Asymptotics.IsBigO.of_bound A ?_).trans_isLittleO
      (Asymptotics.isLittleO_pow_id one_lt_two |>.mono nhdsWithin_le_nhds) |>.congr_right (by simp)
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    simpa [abs_of_pos ht.1] using h t ht.1 ht.2
  exact (uniqueDiffWithinAt_Ioi 0).eq_deriv _ hg.hasDerivWithinAt h₂

end CoreLean.WilsonLoop
