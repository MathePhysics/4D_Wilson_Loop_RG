module

public import CoreLean.RetainedSupportedInnerReal

@[expose] public section

/-! Equality of the two physical background reconstructions on a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  RetainedGauge WalkLocal PairConcrete BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows" => LBond S → Mat
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The actual first and second supported fixed-point reconstructions
agree on the complex Lie chart because they agree on its real data. -/
theorem retained_supported_background_eq_first_solution (hG : G.LieInput) (hGc : IsClosed G.mats)
    (Ω : Set Torus) (U : Cfg) (V₀ : LBond S → Matˣ)
    (D : Forms → retainedLayerBonds S Ω → Mat)
    (F₀ F₁ : lieForms (n := SequenceAverages.N0 S) hG → Forms)
    {r Ccf Bd θ c₄ κ κ' a₄ a₅ α B₅ : ℝ}
    (hr : 0 < r) (hCcf : 0 ≤ Ccf) (hBd : 0 ≤ Bd)
    (hFour : Bd * (Ccf * r) ≤ a₄) (hFive : Ccf * r ≤ a₅)
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (hReal : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie)
    (hFixed : RetainedSupportedBackgroundFixedChart hG Ω U Bd θ c₄ κ κ' a₄ D F₀)
    (hCrit : RetainedPlaquetteCriticalSupportedConclusion hG Ω U D F₀ F₁ α a₅ B₅) :
    let J := current (aC S) hG U
    let A₁ := retainedDivergenceFixedSolution hG Ω U J D F₁
      (dirichletH1 hG Ω U J ∘ₗ retainedLayerExtendL Ω)
    (∀ b : retainedLayerBonds S Ω → Mat, (∀ c, b c ∈ G.lieC) →
      Bd * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄ → AnalyticAt ℂ A₁ b) →
    ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      retainedSupportedComparisonSolution hG Ω U V₀ D F₀ B =
        A₁ (retainedLayerRestrictL Ω (retainedBackgroundConstraint V₀ B)) := by
  intro J A₁ hFirst
  let b (B : Rows) := retainedLayerRestrictL Ω (retainedBackgroundConstraint V₀ B)
  have hbNorm (B : Rows) (hB : ‖B‖ < r) :
      retainedLinearisingLayerNorm Ω (fun _ => 1) (b B) ≤ Ccf * r :=
    (retained_supported_principal_row_norm Ω V₀ hCcf hChart B hB.le).trans
      (mul_le_mul_of_nonneg_left hB.le hCcf)
  have hbLie := retained_background_constraint_lieC hG hGc V₀ hr hChart hReal
  have hbAna (B : Rows) (hB : ‖B‖ < r) : AnalyticAt ℂ b B := by
    let P : Rows →L[ℂ] (retainedLayerBonds S Ω → Mat) :=
      LinearMap.toContinuousLinearMap (retainedLayerRestrictL Ω)
    exact (P.analyticAt _).comp_of_eq (hChart.2.1 B hB.le).2.1 rfl
  apply retained_background_extend_real_lie_identity hG hGc hr
  · intro B hB hLie
    have hSmall := (mul_le_mul_of_nonneg_left (hbNorm B hB) hBd).trans hFour
    exact (hFixed.analytic (b B) (fun c => hbLie B hB hLie c.val) hSmall).comp_of_eq (hbAna B hB) rfl
  · intro B hB hLie
    have hSmall := (mul_le_mul_of_nonneg_left (hbNorm B hB) hBd).trans hFour
    exact (hFirst (b B) (fun c => hbLie B hB hLie c.val) hSmall).comp_of_eq (hbAna B hB) rfl
  · intro B hB hLie
    exact (hCrit.1 (b B) (fun c => hReal B hB hLie c.val) ((hbNorm B hB).trans hFive)).1

end

end CoreLean.RetainedVariational
