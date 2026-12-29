module

public import CoreLean.WilsonLoop.Core.OneLoopJetLandau
public import CoreLean.WilsonLoop.Core.PeriodicSymbol
public import CoreLean.WilsonLoop.Core.UniformLandauProducts

/-!
# The data of the Landau gauge to the first order, from their symbols at the trivial background

`IsOneLoopGaugeData` and `IsOneLoopLandauData` ask at the background `0` for one-loop bounds of the
propagators `G'`, `Δ_𝖺⁻¹` and of their products with the first differences.  These follow from the
bounds `IsUniformLandau` of the symbols of `C`, `D`, `Q`, `P` on the periodic parts of the fields
(Supplement `S-prop:current-terms`(d)).  So only the changes of `C`, `D`, `Q`, `P` with the
background and the lower bounds on the tori remain to be given.

## Main statements

* `isOneLoopGaugeData_of_isUniformLandau`, `isOneLoopLandauData_of_isUniformLandau`.

## References

* Supplement `S-prop:current-terms`(d), `S-lem:coercive-step`, `S-sec:symbols`; Core
  `def:landau-operators`.
-/

@[expose] public section

open Filter Representation AddAction ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology InnerProductSpace Topology

attribute [local instance] AddAction.prodSnd

/-- The constant of the operators of the Landau gauge at the background `0`: the bounds of the
symbols of `G'`, `D G'`, `D G' Dᵀ`, `Δ_𝖺⁻¹`, `C Δ_𝖺⁻¹`, `R Dᵀ Δ_𝖺⁻¹` and of their derivatives. -/
def landauFactorConst (c K : ℝ) : ℝ :=
  5 * (c⁻¹ * c⁻¹ + 4 * c⁻¹ ^ 3 * (K + K) + c⁻¹ + 2 * c⁻¹ ^ 2 * (K + K) + 1 + 2 * c⁻¹ * (K + K) +
    4 * c⁻¹ ^ 3 * uniformLandauConst c K + 2 * c⁻¹ ^ 2 * uniformLandauConst c K)

variable {D₀ D₁ D₂ D₃ D₄ E E₀ V₀ : Type*} [Fintype D₀] [Fintype D₁] [Fintype D₂] [Fintype D₃]
  [Fintype D₄] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V₀] [Module ℂ V₀] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y₀ Y₁ Y₂ Y₃ Y₄ : α → Type*} [∀ a, Fintype (Y₀ a)] [∀ a, Fintype (Y₁ a)] [∀ a, Fintype (Y₂ a)]
  [∀ a, Fintype (Y₃ a)] [∀ a, Fintype (Y₄ a)]
  [∀ a, AddAction (Site (K a)) (Y₀ a)] [∀ a, AddAction (Site (K a)) (Y₁ a)]
  [∀ a, AddAction (Site (K a)) (Y₂ a)] [∀ a, AddAction (Site (K a)) (Y₃ a)]
  [∀ a, AddAction (Site (K a)) (Y₄ a)] {l : Filter α}
  {c₀ : ∀ a, FundamentalChart (Site (K a)) D₀ (Y₀ a)}
  {c₁ : ∀ a, FundamentalChart (Site (K a)) D₁ (Y₁ a)}
  {c₂ : ∀ a, FundamentalChart (Site (K a)) D₂ (Y₂ a)}
  {c₃ : ∀ a, FundamentalChart (Site (K a)) D₃ (Y₃ a)}
  {c₄ : ∀ a, FundamentalChart (Site (K a)) D₄ (Y₄ a)} {e₀ : RealForm E₀ V₀}
  {φ₀ : D₀ → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
  {φ₁ : D₁ → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
  {φ₂ : D₂ → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
  {φ₃ : D₃ → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
  {φ₄ : D₄ → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
  {ρ₀ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₀ a ↦ E₀)}
  {ρ₁ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₁ a ↦ E₀)}
  {ρ₂ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₂ a ↦ E₀)}
  {ρ₃ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₃ a ↦ E₀)}
  {ρ₄ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₄ a ↦ E₀)}
  {UC : EuclideanSpace ℝ (Fin 4) →
    PiLp 2 (fun _ : D₁ ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D₃ ↦ e₀.WithInner}
  {UD : EuclideanSpace ℝ (Fin 4) →
    PiLp 2 (fun _ : D₀ ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D₁ ↦ e₀.WithInner}
  {UQ : EuclideanSpace ℝ (Fin 4) →
    PiLp 2 (fun _ : D₁ ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D₄ ↦ e₀.WithInner}
  {UP : EuclideanSpace ℝ (Fin 4) →
    PiLp 2 (fun _ : D₀ ↦ e₀.WithInner) →L[ℂ] PiLp 2 fun _ : D₂ ↦ e₀.WithInner}
  {C : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₃ a ↦ E₀}
  {N : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀}
  {D : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀}
  {Q : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₄ a ↦ E₀}
  {P : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₂ a ↦ E₀}
  {C' : ∀ a, PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₃ a ↦ E₀}
  {D' : ∀ a, PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀}
  {Q' : ∀ a, PiLp 2 (fun _ : Y₁ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₄ a ↦ E₀}
  {P' : ∀ a, PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₂ a ↦ E₀} {c κ γ M : ℝ}

namespace IsUniformLandau

variable (hU : ∀ p, IsUniformLandau c κ UC UD UQ UP p)
include hU

/-- The terms of `landauFactorConst` are nonnegative. -/
private theorem const_nonneg :
    0 ≤ c⁻¹ ∧ 0 ≤ κ ∧ 0 ≤ uniformLandauConst c κ :=
  ⟨inv_nonneg.2 (hU 0).pos.le, (hU 0).gradient.nonneg, (hU 0).hasFDerivBound_landauMap.nonneg⟩

theorem isUnit_constraintLaplacianL (p) :
    IsUnit (WilsonLoop.constraintLaplacianL (UD p) (UP p) 1) :=
  isUnit_of_forall_mul_sq_le_re_inner (pow_pos (hU p).pos 2) (hU p).constraintLaplacian_ge

theorem isUnit_averageInverseSqL (p) : IsUnit (WilsonLoop.averageInverseSqL
    (WilsonLoop.constraintLaplacianL (UD p) (UP p) 1) (UP p)) :=
  isUnit_of_forall_mul_sq_le_re_inner (pow_pos (hU p).pos 2) (hU p).averageInverseSq_ge

theorem isUnit_landauOperatorL (p) : IsUnit (WilsonLoop.landauOperatorL
    (adjoint (UC p) ∘L UC p) (UD p) (UQ p) (UP p) 1 1) :=
  isUnit_of_forall_mul_sq_le_re_inner (pow_pos (hU p).pos 2) (hU p).landauOperator_ge

end IsUniformLandau

/-- **The data of the gauge parameters from their symbols at the background `0`** (Supplement
`S-prop:current-terms`(d)): the symbols of `D`, `P` have the bounds of `IsUniformLandau`, the
operators on the tori the lower bounds with `γ`, and the changes with the background are at most
`M`. -/
theorem isOneLoopGaugeData_of_isUniformLandau
    (hρ₀ : ∀ a, (RealForm.piLp (fun _ : Y₀ a ↦ e₀) 2).IsComplexification (ρ₀ a)
      (translation ℂ V₀ (Site (K a)) (Y₀ a)))
    (hρ₁ : ∀ a, (RealForm.piLp (fun _ : Y₁ a ↦ e₀) 2).IsComplexification (ρ₁ a)
      (translation ℂ V₀ (Site (K a)) (Y₁ a)))
    (hφ₀ : ∀ d, ‖φ₀ d‖ ≤ 2) (hφ₁ : ∀ d, ‖φ₁ d‖ ≤ 2)
    (hU : ∀ p, IsUniformLandau c κ UC UD UQ UP p)
    (hD : HasPeriodicSymbol l c₀ c₁ e₀ φ₀ φ₁ D' UD) (hP : HasPeriodicSymbol l c₀ c₂ e₀ φ₀ φ₂ P' UP)
    (hD0 : ∀ a q, D a q 0 = D' a) (hP0 : ∀ a q, P a q 0 = P' a) (hγ : 0 < γ)
    (hu : ∀ a, IsUnit (constraintLaplacianL (D' a) (P' a) 1))
    (hge : ∀ a f, γ * ‖f‖ ^ 2 ≤
      ⟪f, averageInverseSqL (constraintLaplacianL (D' a) (P' a) 1) (P' a) f⟫_ℝ)
    (hDj : IsOneLoopJet l c₀ c₁ e₀ e₀ ρ₀ ρ₁ (fun a q B ↦ D a q B - D a q 0) 0 0 M)
    (hPj : IsOneLoopJet l c₀ c₂ e₀ e₀ ρ₀ ρ₂ P 0 0 M) :
    IsOneLoopGaugeData l c₀ c₁ c₂ e₀ ρ₀ ρ₁ ρ₂ D P γ (max M (landauFactorConst c κ)) := by
  obtain ⟨h₁, h₂, h₃⟩ := IsUniformLandau.const_nonneg hU
  have hG := (hD.constraintLaplacianL hP).ringInverse hu
    (IsUniformLandau.isUnit_constraintLaplacianL hU)
  have hDG := hD.comp hG
  have hle {b : ℝ} (hb : 5 * b ≤ landauFactorConst c κ) :
      5 * b ≤ max M (landauFactorConst c κ) := hb.trans (le_max_right _ _)
  refine ⟨hγ, .of_forall fun a q ↦ ?_, .of_forall fun a q f ↦ ?_,
    hDj.mono (le_max_left _ _), hPj.mono (le_max_left _ _), ?_, ?_, ?_⟩
  · rw [hD0, hP0]
    exact hu a
  · rw [hD0, hP0]
    exact hge a f
  · refine ((hG.isOneLoopVertexFamily hφ₀ hφ₀ hρ₀ hρ₀
      (M := c⁻¹ * c⁻¹ + 4 * c⁻¹ ^ 3 * (κ + κ))
      (fun p ↦ (hU p).norm_ringInverse_constraintLaplacianL_le.trans ?_)
      (fun p ↦ (hU p).hasFDerivBound_ringInverse_constraintLaplacianL.mono ?_) 0).mono
        (hle ?_)).congr fun a q _ ↦ by rw [hD0, hP0]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
    · unfold landauFactorConst
      have : 0 ≤ c⁻¹ + 2 * c⁻¹ ^ 2 * (κ + κ) + 1 + 2 * c⁻¹ * (κ + κ) +
        4 * c⁻¹ ^ 3 * uniformLandauConst c κ + 2 * c⁻¹ ^ 2 * uniformLandauConst c κ := by positivity
      linarith
  · refine ((hDG.isOneLoopVertexFamily hφ₀ hφ₁ hρ₀ hρ₁
      (M := c⁻¹ + 2 * c⁻¹ ^ 2 * (κ + κ))
      (fun p ↦ (hU p).norm_gradient_comp_propagator_le.trans ?_)
      (fun p ↦ (hU p).gradient_comp_propagator.mono ?_) 0).mono (hle ?_)).congr
        fun a q _ ↦ by rw [hD0, hP0]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
    · unfold landauFactorConst
      have : 0 ≤ c⁻¹ * c⁻¹ + 4 * c⁻¹ ^ 3 * (κ + κ) + 1 + 2 * c⁻¹ * (κ + κ) +
        4 * c⁻¹ ^ 3 * uniformLandauConst c κ + 2 * c⁻¹ ^ 2 * uniformLandauConst c κ := by positivity
      linarith
  · refine (((hD.comp (hG.comp hD.adjoint)).isOneLoopVertexFamily hφ₁ hφ₁ hρ₁ hρ₁
      (M := 1 + 2 * c⁻¹ * (κ + κ))
      (fun p ↦ (hU p).norm_gradient_comp_propagator_comp_adjoint_le.trans ?_)
      (fun p ↦ (hU p).gradient_comp_propagator_comp_adjoint.mono ?_) 0).mono (hle ?_)).congr
        fun a q _ ↦ by rw [hD0, hP0]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
    · unfold landauFactorConst
      have : 0 ≤ c⁻¹ * c⁻¹ + 4 * c⁻¹ ^ 3 * (κ + κ) + c⁻¹ + 2 * c⁻¹ ^ 2 * (κ + κ) +
        4 * c⁻¹ ^ 3 * uniformLandauConst c κ + 2 * c⁻¹ ^ 2 * uniformLandauConst c κ := by positivity
      linarith

/-- **The data of the Landau gauge from their symbols at the background `0`** (Supplement
`S-prop:current-terms`(d)): as `isOneLoopGaugeData_of_isUniformLandau`, with a defect `N` which
vanishes at the background `0`. -/
theorem isOneLoopLandauData_of_isUniformLandau
    (hρ₀ : ∀ a, (RealForm.piLp (fun _ : Y₀ a ↦ e₀) 2).IsComplexification (ρ₀ a)
      (translation ℂ V₀ (Site (K a)) (Y₀ a)))
    (hρ₁ : ∀ a, (RealForm.piLp (fun _ : Y₁ a ↦ e₀) 2).IsComplexification (ρ₁ a)
      (translation ℂ V₀ (Site (K a)) (Y₁ a)))
    (hρ₃ : ∀ a, (RealForm.piLp (fun _ : Y₃ a ↦ e₀) 2).IsComplexification (ρ₃ a)
      (translation ℂ V₀ (Site (K a)) (Y₃ a)))
    (hφ₀ : ∀ d, ‖φ₀ d‖ ≤ 2) (hφ₁ : ∀ d, ‖φ₁ d‖ ≤ 2) (hφ₃ : ∀ d, ‖φ₃ d‖ ≤ 2)
    (hU : ∀ p, IsUniformLandau c κ UC UD UQ UP p)
    (hC : HasPeriodicSymbol l c₁ c₃ e₀ φ₁ φ₃ C' UC) (hD : HasPeriodicSymbol l c₀ c₁ e₀ φ₀ φ₁ D' UD)
    (hQ : HasPeriodicSymbol l c₁ c₄ e₀ φ₁ φ₄ Q' UQ) (hP : HasPeriodicSymbol l c₀ c₂ e₀ φ₀ φ₂ P' UP)
    (hC0 : ∀ a q, C a q 0 = C' a) (hN0 : ∀ a q, N a q 0 = 0) (hD0 : ∀ a q, D a q 0 = D' a)
    (hQ0 : ∀ a q, Q a q 0 = Q' a) (hP0 : ∀ a q, P a q 0 = P' a) (hγ : 0 < γ)
    (hu : ∀ a, IsUnit (constraintLaplacianL (D' a) (P' a) 1))
    (hge : ∀ a f, γ * ‖f‖ ^ 2 ≤
      ⟪f, averageInverseSqL (constraintLaplacianL (D' a) (P' a) 1) (P' a) f⟫_ℝ)
    (hu' : ∀ a, IsUnit (landauOperatorL (adjoint (C' a) ∘L C' a) (D' a) (Q' a) (P' a) 1 1))
    (hge' : ∀ a f, γ * ‖f‖ ^ 2 ≤ ⟪f, averageCovarianceL
      (landauOperatorL (adjoint (C' a) ∘L C' a) (D' a) (Q' a) (P' a) 1 1) (Q' a) f⟫_ℝ)
    (hCj : IsOneLoopJet l c₁ c₃ e₀ e₀ ρ₁ ρ₃ (fun a q B ↦ C a q B - C a q 0) 0 0 M)
    (hNj : IsOneLoopJet l c₁ c₁ e₀ e₀ ρ₁ ρ₁ N 0 0 M)
    (hDj : IsOneLoopJet l c₀ c₁ e₀ e₀ ρ₀ ρ₁ (fun a q B ↦ D a q B - D a q 0) 0 0 M)
    (hQj : IsOneLoopJet l c₁ c₄ e₀ e₀ ρ₁ ρ₄ Q 0 0 M)
    (hPj : IsOneLoopJet l c₀ c₂ e₀ e₀ ρ₀ ρ₂ P 0 0 M) :
    IsOneLoopLandauData l c₀ c₁ c₂ c₃ c₄ e₀ ρ₀ ρ₁ ρ₂ ρ₃ ρ₄ C N D Q P γ
      (max M (landauFactorConst c κ)) := by
  obtain ⟨h₁, h₂, h₃⟩ := IsUniformLandau.const_nonneg hU
  have hv (a) : IsUnit (averageInverseSqL (constraintLaplacianL (D' a) (P' a) 1) (P' a)) :=
    isUnit_of_forall_mul_sq_le_re_inner (𝕜 := ℝ) hγ (hge a)
  have hR := hD.landauProjectionL hP hu (IsUniformLandau.isUnit_constraintLaplacianL hU) hv
    (IsUniformLandau.isUnit_averageInverseSqL hU)
  have hG := ((hC.adjoint.comp hC).landauOperatorL hD hR hQ (t := 1)).ringInverse hu'
    (by simpa using IsUniformLandau.isUnit_landauOperatorL hU)
  have h0 (a q) : landauOperatorL (adjoint (C a q 0) ∘L C a q 0 + N a q 0) (D a q 0) (Q a q 0)
      (P a q 0) 1 1 = landauOperatorL (adjoint (C' a) ∘L C' a) (D' a) (Q' a) (P' a) 1 1 := by
    rw [hC0, hN0, hD0, hQ0, hP0, add_zero]
  have hle {b : ℝ} (hb : 5 * b ≤ landauFactorConst c κ) :
      5 * b ≤ max M (landauFactorConst c κ) := hb.trans (le_max_right _ _)
  have h₄ : 0 ≤ c⁻¹ * c⁻¹ + 4 * c⁻¹ ^ 3 * (κ + κ) + c⁻¹ + 2 * c⁻¹ ^ 2 * (κ + κ) + 1 +
    2 * c⁻¹ * (κ + κ) := by positivity
  have h₅ : 5 * (c⁻¹ + 2 * c⁻¹ ^ 2 * uniformLandauConst c κ) ≤ landauFactorConst c κ := by
    have : 0 ≤ c⁻¹ * c⁻¹ + 4 * c⁻¹ ^ 3 * (κ + κ) + 2 * c⁻¹ ^ 2 * (κ + κ) + 1 +
      2 * c⁻¹ * (κ + κ) + 4 * c⁻¹ ^ 3 * uniformLandauConst c κ := by positivity
    unfold landauFactorConst
    linarith
  refine
    { gauge := isOneLoopGaugeData_of_isUniformLandau hρ₀ hρ₁ hφ₀ hφ₁ hU hD hP hD0 hP0 hγ hu hge
        hDj hPj
      defect_zero := .of_forall hN0
      isUnit := .of_forall fun a q ↦ (h0 a q).symm ▸ hu' a
      averageCovariance_ge := .of_forall fun a q f ↦ ?_
      curvature_sub := hCj.mono (le_max_left _ _)
      defect := hNj.mono (le_max_left _ _)
      average := hQj.mono (le_max_left _ _)
      propagator := ?_
      curvature_comp_propagator := ?_
      divergence_comp_propagator := ?_ }
  · rw [h0, hQ0]
    exact hge' a f
  · refine ((hG.isOneLoopVertexFamily hφ₁ hφ₁ hρ₁ hρ₁
      (M := c⁻¹ * c⁻¹ + 4 * c⁻¹ ^ 3 * uniformLandauConst c κ)
      (fun p ↦ (hU p).norm_ringInverse_landauOperatorL_le.trans ?_)
      (fun p ↦ (hU p).hasFDerivBound_ringInverse_landauOperatorL.mono ?_) 0).mono (hle ?_)).congr
        fun a q _ ↦ by rw [h0]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
    · have : 0 ≤ 4 * c⁻¹ ^ 3 * (κ + κ) + c⁻¹ + 2 * c⁻¹ ^ 2 * (κ + κ) + 1 +
        2 * c⁻¹ * (κ + κ) + 2 * c⁻¹ ^ 2 * uniformLandauConst c κ := by positivity
      unfold landauFactorConst
      linarith
  · refine (((hC.comp hG).isOneLoopVertexFamily hφ₁ hφ₃ hρ₁ hρ₃
      (fun p ↦ (hU p).norm_curvature_comp_propagator_le.trans ?_)
      (fun p ↦ (hU p).curvature_comp_propagator.mono ?_) 0).mono (hle h₅)).congr
        fun a q _ ↦ by rw [h0, hC0]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  · refine ((((hR.comp hD.adjoint).comp hG).isOneLoopVertexFamily hφ₁ hφ₀ hρ₁ hρ₀
      (fun p ↦ (hU p).norm_divergence_comp_propagator_le.trans ?_)
      (fun p ↦ (hU p).divergence_comp_propagator.mono ?_) 0).mono (hle h₅)).congr
        fun a q _ ↦ by rw [h0, hD0, hP0]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)

end CoreLean.WilsonLoop
