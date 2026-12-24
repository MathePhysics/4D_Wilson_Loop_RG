module

public import CoreLean.RetainedSupportedInnerAssembly
public import CoreLean.RetainedCriticalSupportedConfigurations

@[expose] public section

/-! Attach the supported real critical reconstruction to the principal data. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete RetainedGauge WalkLocal SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows" => (LBond S → Mat)
local notation "Dir[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- Restricting the principal data to the physical Dirichlet rows keeps
the bound of the original constraint chart. -/
theorem retained_supported_principal_row_norm (ΩD : Set Torus) (V₀ : LBond S → Matˣ)
    {r Ccf : ℝ} (hCcf : 0 ≤ Ccf) (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (B : Rows) (hB : ‖B‖ ≤ r) :
    retainedLinearisingLayerNorm ΩD (fun _ => 1) (retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B)) ≤
      Ccf*‖B‖ := by
  let C := retainedBackgroundConstraint V₀ B
  let R := retainedSupportedSelectedRead (N := N) ΩD
  have hSel := retainedSupportedSelectedRead_norm ΩD (fun _ => 1) C (mul_nonneg hCcf (norm_nonneg B))
    (retained_background_constraint_layer_norm V₀ hCcf hChart B hB)
  have hDir := retainedSupportedSelectedRestrict_norm ΩD (fun _ => 1) (fun _ => zero_le_one) (R C)
  rw [retainedSupportedSelectedRestrict_read] at hDir
  exact hDir.trans hSel

/-- The exact real branch of the supported critical theorem supplies the
phase of the principal-data reconstruction, including criticality. -/
theorem retained_supported_inner_real_phase_of_critical_reconstruction (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (V₀ : LBond S → Matˣ) (D : Forms → Dir[ΩD]) (F₀ : Lie[hG] → Forms)
    (hW : SupportCollar S (S.ef ⁻¹' ΩD)) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    {r r₀ a₅ Ccf : ℝ} (hr : r ≤ r₀) (hCcf : 0 ≤ Ccf) (hSmall : Ccf*r ≤ a₅)
    (hChart : RetainedBackgroundConstraintAt V₀ r₀ Ccf)
    (hData : ∀ B : Rows, ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) →
      ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie) :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let A₀ := retainedDivergenceFixedSolution hG ΩD U J D F₀ (dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD)
    (∀ b : Dir[ΩD], (∀ c, b c ∈ G.lie) → retainedLinearisingLayerNorm ΩD (fun _ => 1) b ≤ a₅ →
      let A := A₀ b
      piF1 hG W A = A ∧ (∀ i x, A i x ∈ G.lie) ∧
      (RsD S hG (fun _ => True) (fun U : Matˣ => LogM (U : Mat)) U 1 W ∘ₗ retainedFluctuationDs hG ΩD U) A = 0 ∧
      SupportedCriticalField S hG W (restrictSupport S W (AverageHolo.moveC U (aC S•A)))) →
    RetainedSupportedInnerRealPhase hG ΩD U V₀ D F₀ r := by
  intro W J A₀ hRe B hB hLie
  let C := retainedBackgroundConstraint V₀ B
  let b := retainedLayerRestrictL ΩD C
  have hBr : ‖B‖ < r₀ := hB.trans_le hr
  have hb : ∀ c, b c ∈ G.lie := fun c => hData B hBr hLie c.val
  have hbn : retainedLinearisingLayerNorm ΩD (fun _ => 1) b ≤ a₅ :=
    (retained_supported_principal_row_norm ΩD V₀ hCcf hChart B hBr.le).trans
      ((mul_le_mul_of_nonneg_left hB.le hCcf).trans hSmall)
  obtain ⟨hP,hA,hGauge,hCrit⟩ := hRe b hb hbn
  have hLG : InLandauGauge S hG ΩD U (A₀ b) := by
    have he := (retained_critical_supported_gauge_eq hG ΩD U (A₀ b) hP).symm.trans hGauge
    simpa only [retainedFunctionalGauge,InLandauGauge,LinearMap.comp_apply,Ds1L_apply] using he
  have hCritical := (retained_support_critical_iff S hG W hW hRM _).2 hCrit
  exact ⟨hP,hLG,hA,hCritical⟩

end

end CoreLean.RetainedVariational
