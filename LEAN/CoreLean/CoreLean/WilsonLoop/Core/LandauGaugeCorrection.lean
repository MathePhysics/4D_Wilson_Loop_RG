module

public import CoreLean.WilsonLoop.Core.HessianDifferenceOperator
public import CoreLean.WilsonLoop.Core.LevelFormLandauOperator

/-!
# The correction `Δ'_π` of the Landau gauge vanishes on the minimiser

Core `def:landau-operators` corrects the Hessian `𝐇` by the operator `Δ'_π` of the gauge parameter
`λ_A = G' R Dᵀ A` of the Landau gauge.  At the Ward identity `M = 𝐇 D` it is the operator of
`S-eq:hessian-difference` at this parameter (`hessianDifferenceOperator`).  Two facts are used in
the expansion `S-eq:top-expansion`:

* `𝐇 - Δ'_π` vanishes on the residual gauge directions `D y`, `P y = 0`, since there `λ_{Dy} = y`
  (`landauGaugeParameter_apply_of_apply_eq_zero`);
* hence the minimiser `H` of the Landau operator of `𝐇 - Δ'_π` is in the Landau gauge, `λ_H = 0`,
  and `Hᵀ Δ'_π H = 0`: in the first order of the expansion `K` may replace `K' = K - Δ'_π`.

## Main statements

* `CoreLean.WilsonLoop.sub_hessianDifferenceOperator_landauGaugeParameter_apply_eq_zero`:
  `(𝐇 - Δ'_π) D y = 0` for `P y = 0`.
* `CoreLean.WilsonLoop.landauGaugeParameter_comp_constrainedMinimiser_eq_zero`: `λ_H = 0`.
* `CoreLean.WilsonLoop.adjoint_comp_hessianDifferenceOperator_comp_eq_zero`: the operator of
  `S-eq:hessian-difference` has no form on fields with the gauge parameter `0`.

## References

* Core `def:landau-operators`(i), (ii) and the remark after it, `thm:landau-operators`(iv);
  Supplement `S-prop:top-level` (b), `S-eq:top-expansion`, `S-eq:hessian-difference`.
-/

@[expose] public section

open Function LinearMap
open scoped InnerProductSpace Ring

noncomputable section

namespace CoreLean.WilsonLoop

variable {X Y Ybar Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {h Hess : Module.End ℝ X} {D : Y →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {P : Y →ₗ[ℝ] Ybar} {Dbar : Ybar →ₗ[ℝ] Z}
  {a b : ℝ}

/-- **`λ_H = 0`** for the minimiser `H` of a Landau operator (`LinearMap.constrainedMinimiser`;
Core `thm:landau-operators`(iv)), for a form `h` which vanishes on the residual gauge
directions. -/
theorem landauGaugeParameter_comp_constrainedMinimiser_eq_zero (hh : h.IsSymmetric)
    (hD : ∀ y, P y = 0 → h (D y) = 0) (hQD : Q ∘ₗ D = Dbar ∘ₗ P) (hP : Surjective P)
    (hΔ : IsUnit (constraintLaplacian D P a)) (hT : IsUnit (landauOperator h D Q P a b)) :
    landauGaugeParameter D P a ∘ₗ (landauOperator h D Q P a b).constrainedMinimiser Q = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  rw [LinearMap.comp_apply, landauGaugeParameter, LinearMap.comp_apply, LinearMap.comp_apply,
    landauProjection_adjoint_constrainedMinimiser hh hD hQD hP hΔ hT, map_zero,
    LinearMap.zero_apply]

/-- **`𝐇 - Δ'_π` vanishes on the residual gauge directions** `D y`, `P y = 0`, at the Ward identity
`M = 𝐇 D` (Core `def:landau-operators`): it is `(1 - D λ)ᵀ 𝐇 (1 - D λ)`
(`hessianDifferenceOperator_comp_eq_sub`) and `λ_{Dy} = y`. -/
theorem sub_hessianDifferenceOperator_landauGaugeParameter_apply_eq_zero
    (hH : Hess.IsSymmetric)
    (hΔ : IsUnit (constraintLaplacian D P a)) {y : Y} (hy : P y = 0) :
    (Hess - hessianDifferenceOperator D (landauGaugeParameter D P a) (Hess ∘ₗ D)) (D y) = 0 := by
  rw [hessianDifferenceOperator_comp_eq_sub hH, sub_sub_cancel]
  simp [landauGaugeParameter_apply_of_apply_eq_zero hΔ hy]

/-- **The operator of `S-eq:hessian-difference` has no form on the fields with the gauge parameter
`0`**: `Tᵀ (M φ + φᵀ Mᵀ - ½ φᵀ (DᵀM + MᵀD) φ) T = 0` for `φ T = 0`.  For the minimiser and the gauge
parameter of the Landau gauge this is `Hᵀ Δ'_π H = 0` (Supplement, the proof of
`S-eq:top-expansion`). -/
theorem adjoint_comp_hessianDifferenceOperator_comp_eq_zero (M : Y →ₗ[ℝ] X) {φ : X →ₗ[ℝ] Y}
    {T : Z →ₗ[ℝ] X} (hφ : φ ∘ₗ T = 0) :
    T.adjoint ∘ₗ hessianDifferenceOperator D φ M ∘ₗ T = 0 := by
  have hφ' (z : Z) : φ (T z) = 0 := LinearMap.congr_fun hφ z
  refine LinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
  simp [hessianDifferenceOperator_apply, LinearMap.adjoint_inner_right, hφ']

end CoreLean.WilsonLoop
