module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The second differences of a `C^2` function of compact support

A `C^2` function `f` of compact support on a normed space has a constant `C` with
`‖f (x + a + b) - f (x + a) - f (x + b) + f x‖ ≤ C ‖a‖ ‖b‖`: its derivative is Lipschitz, and the
second difference is a difference of the function `x ↦ f (x + b) - f x`.

## Main statements

* `ContDiff.exists_norm_secondDiff_le_of_hasCompactSupport` applies the mean value bound
  to the first difference. It belongs alongside `Mathlib/Analysis/Calculus/MeanValue.lean`.
-/

@[expose] public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

/-- **The second differences of a `C^2` function of compact support** are bounded by the product of
the two steps. -/
theorem ContDiff.exists_norm_secondDiff_le_of_hasCompactSupport (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x a b, ‖f (x + a + b) - f (x + a) - f (x + b) + f x‖ ≤ C * ‖a‖ * ‖b‖ := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨C, hC⟩ := hd.lipschitzWith_of_hasCompactSupport (hs.fderiv (𝕜 := ℝ)) one_ne_zero
  refine ⟨C, C.2, fun x a b ↦ ?_⟩
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun y ↦ f (y + b) - f y) (f' := fun y ↦ fderiv ℝ f (y + b) - fderiv ℝ f y)
    (C := C * ‖b‖) (x := x) (y := x + a)
    (fun y _ ↦ (HasFDerivAt.sub (((hdiff (y + b)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const b))) (hdiff y).hasFDerivAt).hasFDerivWithinAt)
    (fun y _ ↦ by simpa using hC.norm_sub_le (y + b) y) (Set.mem_univ _) (Set.mem_univ _)
  rw [add_sub_cancel_left] at h
  calc _ = ‖f (x + a + b) - f (x + a) - (f (x + b) - f x)‖ := by congr 1; abel
    _ ≤ C * ‖b‖ * ‖a‖ := h
    _ = _ := by ring
