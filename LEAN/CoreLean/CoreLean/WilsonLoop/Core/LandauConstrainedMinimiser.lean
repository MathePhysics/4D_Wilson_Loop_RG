module

public import CoreLean.WilsonLoop.Core.LandauOperatorPositive
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum

/-!
# The constrained minimiser of the Landau operator

The minimiser `A = H z` of the form of `Δ_𝖺 = h + D R Dᵀ + b QᵀQ` under the constraint `Q A = z`, in
the setting of the Landau operators, is a minimiser of the form of `h` alone, in the Landau gauge
`R Dᵀ A = 0`.  We prove the two as first-order conditions: test vectors in the kernel of `Q` do not
see the constraint term, and the gauge directions among them do not see `h`.

## Main statements

* `IsLandauGaugeSetting.inner_adjoint_constrainedMinimiser_eq_zero`: the Landau condition,
  `⟪DᵀD ω, Dᵀ A⟫ = 0` where `Q D ω = 0`.
* `IsLandauGaugeSetting.inner_apply_constrainedMinimiser_eq_zero`: `⟪δ, h A⟫ = 0` where `Q δ = 0`.

## References

* Core `def:operators`(iv), `def:landau-gauge`, `thm:landau-operators`(iv); Supplement
  `S-lem:gauge-parameter`.
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop.IsLandauGaugeSetting

variable {X Y Ybar Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {h : Module.End ℝ X} {D : Y →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {P : Y →ₗ[ℝ] Ybar}
  {Dbar : Ybar →ₗ[ℝ] Z} {a b : ℝ}

/-- `Δ_𝖺 A` is orthogonal to the kernel of `Q`, for the constrained minimiser `A`. -/
private theorem inner_landauOperator_constrainedMinimiser (hS : IsLandauGaugeSetting D h Q P Dbar)
    (ha : 0 < a) (hb : 0 < b) (z : Z) {δ : X} (hδ : Q δ = 0) :
    ⟪δ, h (constrainedMinimiser (landauOperator h D Q P a b) Q z)⟫ +
      ⟪landauProjection D P a (D.adjoint δ),
        D.adjoint (constrainedMinimiser (landauOperator h D Q P a b) Q z)⟫ = 0 := by
  have h1 := congrArg (⟪δ, ·⟫)
    (LinearMap.congr_fun (self_comp_constrainedMinimiser (Q := Q)
      (hS.isUnit_landauOperator ha hb)) z)
  simp only [LinearMap.comp_apply] at h1
  rw [adjoint_inner_right, hδ, inner_zero_left, landauOperator, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, inner_add_right, inner_add_right, inner_smul_right, adjoint_inner_right,
    hδ, inner_zero_left, mul_zero, add_zero, ← adjoint_inner_left D,
    ← (hS.isSymmetricProjection_landauProjection ha).isSymmetric] at h1
  exact h1

/-- **The constrained minimiser of the Landau operator satisfies the Landau condition** (Core
`def:landau-gauge`): `Dᵀ A` is orthogonal to `DᵀD ω` for every `ω` with `Q D ω = 0`. -/
theorem inner_adjoint_constrainedMinimiser_eq_zero (hS : IsLandauGaugeSetting D h Q P Dbar)
    (ha : 0 < a) (hb : 0 < b) (z : Z) {ω : Y} (hω : Q (D ω) = 0) :
    ⟪D.adjoint (D ω), D.adjoint (constrainedMinimiser (landauOperator h D Q P a b) Q z)⟫ = 0 := by
  -- `ω` may be taken in the kernel of `P`
  obtain ⟨ω₀, hω₀, hPω₀⟩ := hS.ker_Dbar_le (show P ω ∈ ker Dbar by
    rw [mem_ker, ← hS.Q_apply_D, hω])
  rw [SetLike.mem_coe, mem_ker] at hω₀
  have hD : D ω = D (ω - ω₀) := by rw [map_sub, hω₀, sub_zero]
  have hP0 : P (ω - ω₀) = 0 := by rw [map_sub, hPω₀, sub_self]
  have h1 := hS.inner_landauOperator_constrainedMinimiser ha hb z hω
  rw [← hS.isPositive_h.isSymmetric, hS.h_apply_D, inner_zero_left, zero_add, hD,
    ← constraintLaplacian_apply_of_apply_eq_zero (a := a) hP0,
    landauProjection_constraintLaplacian (hS.isUnit_constraintLaplacian ha) hP0] at h1
  rwa [hD, ← constraintLaplacian_apply_of_apply_eq_zero (a := a) hP0]

/-- **The constrained minimiser of the Landau operator is critical for `h` alone** (Core
`thm:landau-operators`(iv)): `h A` is orthogonal to the kernel of `Q`. -/
theorem inner_apply_constrainedMinimiser_eq_zero (hS : IsLandauGaugeSetting D h Q P Dbar)
    (ha : 0 < a) (hb : 0 < b) (z : Z) {δ : X} (hδ : Q δ = 0) :
    ⟪δ, h (constrainedMinimiser (landauOperator h D Q P a b) Q z)⟫ = 0 := by
  have h1 := hS.inner_landauOperator_constrainedMinimiser ha hb z hδ
  obtain ⟨ω, hω, hR⟩ : landauProjection D P a (D.adjoint δ) ∈
      (ker P).map (constraintLaplacian D P a) := by
    rw [landauProjection_eq_starProjection (hS.isUnit_constraintLaplacian ha) hS.surjective_P]
    exact Submodule.starProjection_apply_mem _ _
  have hω' : P ω = 0 := hω
  rwa [← hR, constraintLaplacian_apply_of_apply_eq_zero hω',
    hS.inner_adjoint_constrainedMinimiser_eq_zero ha hb z (by rw [hS.Q_apply_D, hω', map_zero]),
    add_zero] at h1

end CoreLean.WilsonLoop.IsLandauGaugeSetting
