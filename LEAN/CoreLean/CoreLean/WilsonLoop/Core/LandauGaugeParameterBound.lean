module

public import CoreLean.WilsonLoop.Core.LandauGaugeCorrection
public import CoreLean.WilsonLoop.Core.LandauOperatorFamilies
public import CoreLean.WilsonLoop.Core.LandauOperatorIntertwining

/-!
# The gauge parameter of the Landau gauge is bounded by the energy

The gauge parameter `λ_A = G' R Dᵀ A` of Core `def:landau-operators`(i) contains the divergence of
`A`, which is not bounded by the norm of `A` uniformly in the spacing.  It is bounded by the energy:
`‖R Dᵀ A‖² ≤ ⟨A, Δ_𝖺 A⟩`, since this is one of the three nonnegative terms of the form of `Δ_𝖺`.

## Main statements

* `sq_norm_landauGaugeParameter_le`: `‖λ_A‖² ≤ M² ⟨A, Δ_𝖺 A⟩` if
  `‖y‖² ≤ M ⟨y, Δ'_𝖺 y⟩`.
* `Representation.IsIntertwiningMap.landauGaugeParameter`: it commutes with the symmetries.

## References

* Supplement `S-prop:top-level` (c), the term `H^*K'C_GK'H`; Core `def:landau-operators`(i),
  `def:operators`.
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace Ring

noncomputable section

namespace CoreLean.WilsonLoop

variable {X Y Ybar Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **The gauge parameter of the Landau gauge is bounded by the energy** (Supplement
`S-prop:top-level` (c)): `‖λ_A‖ ≤ ‖G'‖ ‖R Dᵀ A‖` and `‖R Dᵀ A‖² ≤ ⟨A, Δ_𝖺 A⟩`, with the bound `M` of
`G' = Δ'_𝖺⁻¹` as a lower bound of `Δ'_𝖺`. -/
theorem sq_norm_landauGaugeParameter_le {h : Module.End ℝ X} {D : Y →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z}
    {P : Y →ₗ[ℝ] Ybar} {a b M : ℝ} (hh : h.IsPositive) (hb : 0 ≤ b)
    (hΔ : IsUnit (constraintLaplacian D P a))
    (hR : (landauProjection D P a).IsSymmetricProjection)
    (hM : ∀ y, ‖y‖ ^ 2 ≤ M * ⟪y, constraintLaplacian D P a y⟫) (A : X) :
    ‖landauGaugeParameter D P a A‖ ^ 2 ≤ M ^ 2 * ⟪A, landauOperator h D Q P a b A⟫ := by
  set y := landauGaugeParameter D P a A
  set w := landauProjection D P a (D.adjoint A)
  have hw : constraintLaplacian D P a y = w := constraintLaplacian_landauGaugeParameter hΔ A
  have h₁ : ‖w‖ ^ 2 ≤ ⟪A, landauOperator h D Q P a b A⟫ := by
    have h' := inner_landauOperator_self (h := h) (Q := Q) (b := b) hR A
    have h₀ := hh.re_inner_nonneg_right A
    simp only [RCLike.re_to_real, RCLike.ofReal_real_eq_id, id_eq] at h' h₀
    rw [h']
    have : 0 ≤ b * ‖Q A‖ ^ 2 := by positivity
    linarith
  have h₂ := hM y
  rw [hw] at h₂
  have h₃ : ‖y‖ ^ 2 ≤ |M| * (‖y‖ * ‖w‖) := h₂.trans <| (le_abs_self _).trans <| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y w) (abs_nonneg M)
  have h₄ : ‖y‖ ≤ |M| * ‖w‖ := by
    rcases (norm_nonneg y).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · exact le_of_mul_le_mul_left (by linarith) h0
  calc ‖y‖ ^ 2 ≤ (|M| * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₄ 2
    _ = M ^ 2 * ‖w‖ ^ 2 := by rw [mul_pow, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg M)

/-- **The gauge parameter of the Landau gauge commutes with the symmetries** of its data. -/
theorem _root_.Representation.IsIntertwiningMap.landauGaugeParameter {K : Type*} [Group K]
    {ρX : Representation ℝ K X} {ρY : Representation ℝ K Y} {ρYb : Representation ℝ K Ybar}
    {D : Y →ₗ[ℝ] X} {P : Y →ₗ[ℝ] Ybar} (hD : ρY.IsIntertwiningMap ρX D)
    (hP : ρY.IsIntertwiningMap ρYb P) (hX : ρX.IsUnitary) (hY : ρY.IsUnitary)
    (hYb : ρYb.IsUnitary) (a : ℝ) :
    ρX.IsIntertwiningMap ρY (CoreLean.WilsonLoop.landauGaugeParameter D P a) :=
  (hD.constraintLaplacian hP hX hY hYb a).ringInverse.comp
    ((hD.landauProjection hP hX hY hYb a).comp (hD.adjoint hY hX))

end CoreLean.WilsonLoop
