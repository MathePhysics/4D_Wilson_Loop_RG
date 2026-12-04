import CoreLean.RetainedVariationalConstraintChart
import CoreLean.CriticalAnalytic
import CoreLean.BlockFormTorusWalkPositivity

/-! The analytic tangent curves of the physical constraint fibre. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex BlockFormDirichlet RetainedGauge Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

private def realConstraintData (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) :
    Submodule ℝ (LBond S → Mat) where
  carrier := {ν | ∀ c, ν c ∈ G.lie}
  zero_mem' := fun _ => G.zero_mem_lie
  add_mem' hν hη c := hG.add_mem _ (hν c) _ (hη c)
  smul_mem' r _ hν c := G.smul_mem_lie (hν c) r

/-- The analytic implicit step for the actual principal relative average and
its derivative `Qseq`, on the real Lie form and layer spaces. -/
theorem principalRelativeAverage_kernel_curve (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Cfg[S])
    (hX : AnalyticAt ℂ (principalRelativeAverage S U) 0)
    (hX₀ : principalRelativeAverage S U 0 = 0)
    (hXQ : HasFDerivAt (principalRelativeAverage S U)
      (Qseq S (fun _ => True) logUnit U).toContinuousLinearMap 0)
    (hReal : ∀ᶠ A : realTorusForms S hG in 𝓝 (0 : realTorusForms S hG),
      ∀ c, principalRelativeAverage S U A.val c ∈ G.lie)
    (hQSurj : ∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lie) →
      ∃ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) ∧ Qseq S (fun _ => True) logUnit U A = ν)
    (δ : realTorusForms S hG) (hδ : Qseq S (fun _ => True) logUnit U δ.val = 0) :
    ∃ γ : ℝ → realTorusForms S hG, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧ HasDerivAt γ δ 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, principalRelativeAverage S U (γ t).val = 0 := by
  let E := realTorusForms S hG
  let F := realConstraintData S hG
  obtain ⟨K, hK⟩ := F.exists_isCompl
  let P : (LBond S → Mat) →L[ℝ] F := (F.projectionOnto K hK).toContinuousLinearMap
  let X := principalRelativeAverage S U
  let Q := (Qseq S (fun _ => True) logUnit U).toContinuousLinearMap.restrictScalars ℝ
  let Y (A : E) := P (X A.val)
  let Qp : E →L[ℝ] F := P.comp (Q.comp E.subtypeL)
  have hP (ν : F) : P ν.val = ν := Submodule.projectionOnto_apply_left hK ν
  have hY₀ : Y 0 = 0 := by
    change P (principalRelativeAverage S U 0) = 0
    rw [hX₀, map_zero]
  have hXReal : AnalyticAt ℝ X 0 := hX.restrictScalars
  have hAnalytic : AnalyticAt ℝ (X ∘ E.subtypeL) 0 :=
    hXReal.comp_of_eq (E.subtypeL.analyticAt 0) E.subtypeL.map_zero
  have hYA : AnalyticAt ℝ Y 0 := (P.analyticAt _).comp hAnalytic
  have hXDeriv : HasFDerivAt X Q 0 := hXQ.restrictScalars ℝ
  have hRestricted : HasFDerivAt (X ∘ E.subtypeL) (Q.comp E.subtypeL) 0 :=
    hXDeriv.comp 0 E.subtypeL.hasFDerivAt
  have hYD : HasFDerivAt Y Qp 0 := P.hasFDerivAt.comp 0 hRestricted
  have hQp : Function.Surjective Qp := by
    intro ν
    obtain ⟨A, hA, hq⟩ := hQSurj ν.val ν.property
    refine ⟨⟨A, hA⟩, ?_⟩
    change P (Qseq S (fun _ => True) logUnit U A) = ν
    rw [hq, hP]
  have hδp : Qp δ = 0 := by
    change P (Qseq S (fun _ => True) logUnit U δ.val) = 0
    rw [hδ, map_zero]
  haveI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨γ, hγ₀, hγA, hγD, hγX⟩ := Critical.critical_analytic_curve hYA hY₀ hYD hQp δ hδp
  refine ⟨γ, hγ₀, hγA, hγD, ?_⟩
  have hγ : Tendsto γ (𝓝 0) (𝓝 0) := by rw [← hγ₀]; exact hγA.continuousAt
  filter_upwards [hγ.eventually hReal, hγX] with t ht hzero
  change P (X (γ t).val) = 0 at hzero
  rw [hP (⟨X (γ t).val, ht⟩ : F)] at hzero
  exact congrArg Subtype.val hzero

end

end CoreLean.RetainedVariational
