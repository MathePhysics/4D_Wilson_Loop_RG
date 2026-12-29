module

public import CoreLean.WilsonLoop.Core.HessianDifferenceForm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The operator of the form of the Hessian difference for a general gauge parameter

The form of Supplement `S-eq:hessian-difference`,
`β(A', A) = T(φ A', A) + T(φ A, A') - T(φ A, D φ A')`, occurs for two gauge parameters: for
`φ = (DᵀD)⁻¹ Dᵀ` it is the form of `K = 𝐇 - h`, and for the gauge parameter `λ = G'RDᵀ` of the
Landau gauge it is, up to its antisymmetric part, the form of `Δ'_π` (Core
`def:landau-operators`(i)).  This file defines the symmetric operator of the form on real inner
product spaces for every `φ`, linear in the operator `M` of the defect form `T(λ, A) = ⟨A, M λ⟩`,
and proves that it is analytic along analytic families of `D`, `φ` and `M`.  Under the Ward identity
`M = 𝐇 D` it is `𝐇 - (1 - D φ)ᵀ 𝐇 (1 - D φ)`, whatever the gauge parameter.

## Main definitions

* `CoreLean.WilsonLoop.hessianDifferenceOperator D φ M`: the operator
  `M φ + φᵀ Mᵀ - ½ φᵀ (Dᵀ M + Mᵀ D) φ`, linear in `M`.

## Main statements

* `CoreLean.WilsonLoop.inner_hessianDifferenceOperator`: its form is the symmetric part of
  `hessianDifferenceForm D φ` at `T(λ, A) = ⟨A, M λ⟩`.
* `CoreLean.WilsonLoop.isSymmetric_hessianDifferenceOperator`: it is symmetric.
* `CoreLean.WilsonLoop.hessianDifferenceOperator_comp_eq_sub`: at `M = 𝐇 D`, `𝐇` symmetric, it is
  `𝐇 - (1 - D φ)ᵀ 𝐇 (1 - D φ)`.
* `AnalyticAt.hessianDifferenceOperator_apply`: the analyticity.

## References

* Supplement `S-eq:hessian-defect`, `S-eq:hessian-difference`; Core `def:landau-operators`(i),
  `eq:gauge-defect`.
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

section Operator

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The symmetric operator of the form of the Hessian difference** (Supplement
`S-eq:hessian-difference`): `M φ + φᵀ Mᵀ - ½ φᵀ (Dᵀ M + Mᵀ D) φ` for a gauge derivative `D`, a gauge
parameter `φ` and the operator `M` of the defect form `T(λ, A) = ⟨A, M λ⟩`
(`inner_hessianDifferenceOperator`), linear in `M`.  At `φ = D⁺` it is `K(U, j)`
(`hessianDifference`).  At the gauge parameter `λ = G'RDᵀ` of the Landau gauge it is `Δ'_π` of Core
`def:landau-operators`(i): the term `-i[λ(b_-), (Dλ)(b)]` of Core `eq:gauge-defect` is `-½` times
the defect `X_λ(Dλ)` (`inner_hessianDifferenceOperator_hessianDefect_self`). -/
def hessianDifferenceOperator (D : F →ₗ[ℝ] E) (φ : E →ₗ[ℝ] F) :
    (F →ₗ[ℝ] E) →ₗ[ℝ] Module.End ℝ E where
  toFun M := M ∘ₗ φ + φ.adjoint ∘ₗ M.adjoint -
    (2 : ℝ)⁻¹ • φ.adjoint ∘ₗ (D.adjoint ∘ₗ M + M.adjoint ∘ₗ D) ∘ₗ φ
  map_add' M M' := by
    simp only [map_add, add_comp, comp_add, smul_add]
    abel
  map_smul' c M := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.adjoint.map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, star_trivial,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add,
      map_smul]
    module

theorem hessianDifferenceOperator_apply (D : F →ₗ[ℝ] E) (φ : E →ₗ[ℝ] F) (M : F →ₗ[ℝ] E) :
    hessianDifferenceOperator D φ M = M ∘ₗ φ + φ.adjoint ∘ₗ M.adjoint -
      (2 : ℝ)⁻¹ • φ.adjoint ∘ₗ (D.adjoint ∘ₗ M + M.adjoint ∘ₗ D) ∘ₗ φ :=
  rfl

/-- **The form of the operator** is the symmetric part of the form of `S-eq:hessian-difference`:
`⟨A', K A⟩ = ½ (β(A', A) + β(A, A'))`, `β = hessianDifferenceForm D φ T`, `T(λ, A) = ⟨A, M λ⟩`. -/
theorem inner_hessianDifferenceOperator (D : F →ₗ[ℝ] E) (φ : E →ₗ[ℝ] F) (M : F →ₗ[ℝ] E)
    (A' A : E) :
    ⟪A', hessianDifferenceOperator D φ M A⟫ =
      2⁻¹ * (hessianDifferenceForm D φ ((innerₗ E).flip ∘ₗ M) A' A +
        hessianDifferenceForm D φ ((innerₗ E).flip ∘ₗ M) A A') := by
  simp only [hessianDifferenceOperator_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, inner_sub_right, inner_add_right,
    real_inner_smul_right, LinearMap.adjoint_inner_right, hessianDifferenceForm_apply,
    LinearMap.flip_apply, innerₗ_apply_apply]
  rw [real_inner_comm (M _) A, real_inner_comm (M _) A', real_inner_comm (M (φ A')) (D _)]
  ring

/-- **The operator is symmetric**, for every defect `M`. -/
theorem isSymmetric_hessianDifferenceOperator (D : F →ₗ[ℝ] E) (φ : E →ₗ[ℝ] F) (M : F →ₗ[ℝ] E) :
    (hessianDifferenceOperator D φ M).IsSymmetric := fun x y ↦ by
  rw [real_inner_comm, inner_hessianDifferenceOperator, inner_hessianDifferenceOperator, add_comm]

/-- **The operator at the Ward identity** `M = 𝐇 D` (Supplement `S-eq:hessian-difference`,
`K = 𝐇 - h`), for `𝐇` symmetric and *every* gauge parameter `φ`: it is
`𝐇 - (1 - D φ)ᵀ 𝐇 (1 - D φ)`.  For `D φ = Π_D` the second term is the gauge invariant part `h`
(`hessianDifference_current`); for the gauge parameter `λ` of the Landau gauge it is `𝐇 - Δ'_π`. -/
theorem hessianDifferenceOperator_comp_eq_sub {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric)
    (D : F →ₗ[ℝ] E) (φ : E →ₗ[ℝ] F) :
    hessianDifferenceOperator D φ (H ∘ₗ D) =
      H - (1 - D ∘ₗ φ).adjoint ∘ₗ H ∘ₗ (1 - D ∘ₗ φ) := by
  refine LinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
  have h (u v : E) : ⟪u, H v⟫ = ⟪H u, v⟫ := (hH u v).symm
  simp only [hessianDifferenceOperator_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, inner_sub_right, inner_add_right,
    real_inner_smul_right, LinearMap.adjoint_inner_right, one_apply_eq_self, map_sub, h]
  ring

/-- **The operator is analytic along analytic families** of the gauge derivative, the gauge
parameter and the defect. -/
theorem _root_.AnalyticAt.hessianDifferenceOperator_apply {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] {t₀ : T} {D : T → F →ₗ[ℝ] E} {φ : T → E →ₗ[ℝ] F} {M : T → F →ₗ[ℝ] E}
    (hD : ∀ y, AnalyticAt ℝ (fun t ↦ D t y) t₀) (hφ : ∀ x, AnalyticAt ℝ (fun t ↦ φ t x) t₀)
    (hM : ∀ y, AnalyticAt ℝ (fun t ↦ M t y) t₀) (x : E) :
    AnalyticAt ℝ (fun t ↦ hessianDifferenceOperator (D t) (φ t) (M t) x) t₀ := by
  have hφ' := AnalyticAt.linearMap_adjoint hφ
  have hM' := AnalyticAt.linearMap_adjoint hM
  have h₁ := AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hD) hM
  have h₂ := AnalyticAt.linearMap_comp hM' hD
  have h₃ := AnalyticAt.linearMap_comp hφ' (AnalyticAt.linearMap_comp
    (f := fun t ↦ (D t).adjoint ∘ₗ M t + (M t).adjoint ∘ₗ D t) (fun y ↦ (h₁ y).add (h₂ y)) hφ)
  exact ((AnalyticAt.linearMap_comp hM hφ x).add (AnalyticAt.linearMap_comp hφ' hM' x)).sub
    ((h₃ x).fun_const_smul (c := (2 : ℝ)⁻¹))

end Operator

end CoreLean.WilsonLoop
