module

public import Mathlib.Algebra.Group.EvenFunction
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

/-!
# The second derivative of an odd function at `0`

If `f` is of class `C²` at `0` and odd along a continuous linear map `ℓ`, that is
`f (-ℓ y) = -f (ℓ y)` for all `y`, then its second derivative at `0` vanishes on the range of `ℓ`:
`D²f(0)[ℓ u, ℓ v] = 0` (`fderiv_fderiv_apply_eq_zero_of_odd_comp`).  Indeed `f ∘ (-ℓ) = -(f ∘ ℓ)`,
and the second derivative of `f ∘ (-ℓ)` at `0` is `D²f(0)[-ℓ u, -ℓ v] = D²f(0)[ℓ u, ℓ v]`, while
that of `-(f ∘ ℓ)` is `-D²f(0)[ℓ u, ℓ v]`.  No symmetry of the second derivative is needed.  For
`ℓ = id`, an odd function has the second derivative `0` at `0`
(`Function.Odd.fderiv_fderiv_zero_eq_zero`).

## Main statements

* `fderiv_fderiv_apply_eq_zero_of_odd_comp`: `D²f(0)[ℓ u, ℓ v] = 0` for `f` odd along `ℓ`.
* `Function.Odd.fderiv_fderiv_zero_eq_zero`: `D²f(0) = 0` for `f` odd.
-/

@[expose] public section

open ContinuousLinearMap

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {f : E → F}

/-- **A function odd along a continuous linear map has the second derivative `0` on its range at
`0`**: if `f (-ℓ y) = -f (ℓ y)` for all `y`, then `D²f(0)[ℓ u, ℓ v] = 0`.  The second derivatives
at `0` of `y ↦ f (ℓ y)` and of `y ↦ f (-ℓ y)` are `D²f(0)[ℓ u, ℓ v]` and
`D²f(0)[-ℓ u, -ℓ v] = D²f(0)[ℓ u, ℓ v]` (`ContinuousLinearMap.fderiv_fderiv_comp_right_apply`),
and the two functions are opposite. -/
theorem fderiv_fderiv_apply_eq_zero_of_odd_comp (ℓ : E' →L[𝕜] E) (hf : ContDiffAt 𝕜 2 f 0)
    (ho : ∀ y, f (-ℓ y) = -f (ℓ y)) (u v : E') : fderiv 𝕜 (fderiv 𝕜 f) 0 (ℓ u) (ℓ v) = 0 := by
  have h₁ := ℓ.fderiv_fderiv_comp_right_apply (by rwa [map_zero]) u v
  have h₂ := (-ℓ).fderiv_fderiv_comp_right_apply (by rwa [map_zero]) u v
  rw [map_zero] at h₁
  simp only [neg_apply, map_zero, map_neg, neg_neg, ho] at h₂
  have hneg : fderiv 𝕜 (fun y ↦ -f (ℓ y)) = fun y ↦ -fderiv 𝕜 (fun y ↦ f (ℓ y)) y :=
    funext fun _ ↦ fderiv_fun_neg
  rw [hneg, fderiv_fun_neg, neg_apply, neg_apply, h₁, neg_eq_iff_add_eq_zero, ← two_smul 𝕜] at h₂
  exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero

/-- **An odd function has the second derivative `0` at `0`**
(`fderiv_fderiv_apply_eq_zero_of_odd_comp` with `ℓ = id`). -/
theorem Function.Odd.fderiv_fderiv_zero_eq_zero (ho : Function.Odd f) (hf : ContDiffAt 𝕜 2 f 0) :
    fderiv 𝕜 (fderiv 𝕜 f) 0 = 0 := by
  ext u v
  exact fderiv_fderiv_apply_eq_zero_of_odd_comp (ContinuousLinearMap.id 𝕜 E) hf (fun y ↦ ho y) u v
