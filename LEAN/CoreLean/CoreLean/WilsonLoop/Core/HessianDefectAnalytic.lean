module

public import CoreLean.WilsonLoop.Core.HessianDifference
public import CoreLean.WilsonLoop.Core.LandauOperatorsAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap

/-!
# The defect of the Hessian along analytic families

The defect `M_j` of the Hessian, `⟨A, M_j λ⟩ = T(j, λ, A)` (Supplement `S-eq:hessian-defect`;
`hessianDefect`), is analytic in the configuration and the current together.  With
`AnalyticAt.hessianDifferenceOperator_apply` the Hessian differences `K(U, j)` and `Δ'_π(U, j)` are
analytic where their gauge parameters are.

## Main statements

* `CoreLean.WilsonLoop.analyticAt_hessianDefect_apply`: the analyticity of `M_j λ`.

## References

* Supplement `S-eq:hessian-defect`; Core `eq:gauge-defect`.
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

/-- **The defect `M_j λ` of the Hessian is analytic** along analytic families of configurations
and currents (Supplement `S-eq:hessian-defect`): the gauge defect is
(`PairConcrete.analyticAt_defect1_apply`). -/
theorem analyticAt_hessianDefect_apply {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {t₀ : T} {U : T → Config N n} {j : T → LieSpace.L2 hG (Fin 4 × Site n)}
    (hU : Config.AnalyticFamilyAt U t₀) (hj : AnalyticAt ℝ j t₀) (l : LieSpace.L2 hG (Site n)) :
    AnalyticAt ℝ (fun t ↦ hessianDefect hG (U t) (j t) l) t₀ := by
  have hX : ∀ A, AnalyticAt ℝ (fun t ↦ gaugeDefectL2 hG (U t) l A) t₀ := fun A ↦
    ((LieSpace.projForm1L2 hG n).toContinuousLinearMap.analyticAt _).comp
      (PairConcrete.analyticAt_defect1_apply hU _ _)
  exact ((analyticAt_toContinuousLinearMap_iff.2 (AnalyticAt.linearMap_adjoint hX)).clm_apply
    hj).fun_const_smul (c := (2 : ℝ)⁻¹)

end CoreLean.WilsonLoop
