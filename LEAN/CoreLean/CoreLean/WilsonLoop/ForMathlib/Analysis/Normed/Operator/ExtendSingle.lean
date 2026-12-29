module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.ExtendSingle
public import Mathlib.Analysis.Complex.Basic

/-!
# Norm estimates for the complex extension of a real field map

The test fields are the real and imaginary parts of the scalar coefficients times a
fixed real vector, as in `LinearMap.extendSingle`.

## Main statements

* `LinearMap.norm_extendSingle_le` bounds a linear extension by two real tests.
* `LinearMap.norm_extendSingle₂_le` uses four real tests for a bilinear extension.
* `LinearMap.norm_extendSingle_le_mul`, `LinearMap.norm_extendSingle₂_le_mul`: a bound of the real
  map bounds its extension at the complex fields `w ⊗ X`, `‖w‖_∞ ≤ 1`.

## References

The real decomposition of a complex number and the triangle inequality.
-/

@[expose] public section

namespace LinearMap

variable {β E M : Type*} [Fintype β] [DecidableEq β] [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedSpace ℝ M] [IsScalarTower ℝ ℂ M]
  {X : E} {w u : β → ℂ} {C : ℝ}

/-- Bound the extension using just the two real fields defining the complex direction. -/
theorem norm_extendSingle_le {L : (β → E) →ₗ[ℝ] M}
    (h : ∀ r ∈ ({Complex.re, Complex.im} : Set (ℂ → ℝ)),
      ‖L (fun b ↦ r (w b) • X)‖ ≤ C) :
    ‖L.extendSingle X w‖ ≤ 2 * C := by
  have hw : w = (fun b ↦ ((w b).re : ℂ)) + Complex.I • (fun b ↦ ((w b).im : ℂ)) := by
    funext b
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I] using
      (Complex.re_add_im (w b)).symm
  conv_lhs => rw [hw, map_add, map_smul, extendSingle_ofReal, extendSingle_ofReal]
  rw [two_mul]
  exact norm_add_le_of_le (h _ (Set.mem_insert _ _)) (by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact h Complex.im (by simp))

/-- The bilinear extension is bounded by testing the real and imaginary parts in each slot. -/
theorem norm_extendSingle₂_le {L : (β → E) →ₗ[ℝ] (β → E) →ₗ[ℝ] M}
    (h : ∀ r ∈ ({Complex.re, Complex.im} : Set (ℂ → ℝ)),
      ∀ s ∈ ({Complex.re, Complex.im} : Set (ℂ → ℝ)),
        ‖L (fun b ↦ r (w b) • X) (fun b ↦ s (u b) • X)‖ ≤ C) :
    ‖L.extendSingle₂ X w u‖ ≤ 4 * C := by
  let T : (β → E) →ₗ[ℝ] M :=
    ∑ b, u b • (L.flip (Pi.single b X))
  have e (v) : T v = (L v).extendSingle X u := by
    unfold T
    rw [LinearMap.sum_apply]
    rfl
  rw [extendSingle₂_eq_extendSingle, ← show T.extendSingle X w =
      ∑ b, w b • (L (Pi.single b X)).extendSingle X u by simp only [extendSingle_apply, e]]
  rw [show 4 * C = 2 * (2 * C) by ring]
  apply norm_extendSingle_le
  intro r hr
  rw [e]
  exact norm_extendSingle_le (h r hr)

section Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [DecidableEq β] in
private theorem norm_apply_smul_le {r : ℂ → ℝ} (hr : r ∈ ({Complex.re, Complex.im} : Set (ℂ → ℝ)))
    {w : β → ℂ} (hw : ∀ b, ‖w b‖ ≤ 1) (X : E) : ‖fun b ↦ r (w b) • X‖ ≤ ‖X‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg X)).2 fun b ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_left (norm_nonneg X) (le_trans ?_ (hw b))
  rcases hr with rfl | rfl
  exacts [Complex.abs_re_le_norm _, Complex.abs_im_le_norm _]

/-- **The extension of a bounded real linear map** at the complex field `w ⊗ X`, `‖w‖_∞ ≤ 1`. -/
theorem norm_extendSingle_le_mul {L : (β → E) →ₗ[ℝ] M} (hC : 0 ≤ C) (hL : ∀ B, ‖L B‖ ≤ C * ‖B‖)
    (X : E) (hw : ∀ b, ‖w b‖ ≤ 1) : ‖L.extendSingle X w‖ ≤ 2 * C * ‖X‖ := by
  rw [mul_assoc]
  exact norm_extendSingle_le fun r hr ↦
    (hL _).trans (mul_le_mul_of_nonneg_left (norm_apply_smul_le hr hw X) hC)

/-- **The extension of a bounded real bilinear map** at the complex fields `w ⊗ X`, `u ⊗ X`,
`‖w‖_∞, ‖u‖_∞ ≤ 1`. -/
theorem norm_extendSingle₂_le_mul {L : (β → E) →ₗ[ℝ] (β → E) →ₗ[ℝ] M} (hC : 0 ≤ C)
    (hL : ∀ B B', ‖L B B'‖ ≤ C * ‖B‖ * ‖B'‖) (X : E) (hw : ∀ b, ‖w b‖ ≤ 1)
    (hu : ∀ b, ‖u b‖ ≤ 1) : ‖L.extendSingle₂ X w u‖ ≤ 4 * C * ‖X‖ ^ 2 := by
  rw [show 4 * C * ‖X‖ ^ 2 = 4 * (C * ‖X‖ * ‖X‖) by ring]
  exact norm_extendSingle₂_le fun r hr s hs ↦ (hL _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (norm_apply_smul_le hr hw X) hC)
      (norm_apply_smul_le hs hu X) (norm_nonneg _) (by positivity))

end Bound

end LinearMap
