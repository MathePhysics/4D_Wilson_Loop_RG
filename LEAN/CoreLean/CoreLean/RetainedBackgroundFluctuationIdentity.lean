module

public import CoreLean.RetainedBackgroundCurrentIdentity
public import CoreLean.RetainedBackgroundResponse
public import CoreLean.RetainedCriticalTorusData
public import CoreLean.RetainedFunctionalStatement

@[expose] public section

/-! The complex Lie constraint and the analytic background reconstructions. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex
  RetainedGauge WalkLocal PairConcrete RelativeAverage BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows" => (LBond S → Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Layer" => retainedLayerBonds S Ω

/-- The holomorphic principal constraint takes values in the Lie
complexification, as follows from its real values. -/
theorem retained_background_constraint_lieC (hG : G.LieInput) (hGc : IsClosed G.mats)
    (V₀ : LBond S → Matˣ) {r Ccf : ℝ} (hr : 0 < r)
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (hReal : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) → ∀ c,
      retainedBackgroundConstraint V₀ B c ∈ G.lie) :
    ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lieC := by
  let F := retainedBackgroundConstraint V₀
  let P : Rows →L[ℂ] Rows := LinearMap.toContinuousLinearMap (piFun hG (LBond S))
  have hFan (B : Rows) (hB : ‖B‖ < r) : AnalyticAt ℂ F B := (hChart.2.1 B hB.le).2.1
  have hPan (B : Rows) (hB : ‖B‖ < r) : AnalyticAt ℂ (fun X => P (F X)) B :=
    (P.analyticAt _).comp_of_eq (hFan B hB) rfl
  have hEq := retained_background_extend_real_identity hGc hr (fun B => P (F B)) F hPan hFan
    (fun B hB hBreal => funext fun c => piProj_self hG (G.lie_subset_lieC (hReal B hB hBreal c)))
  intro B hB hB' c
  have hh : piProj hG (F B c) = F B c := congrFun (hEq B hB hB') c
  change F B c ∈ G.lieC
  exact hh ▸ proj_mem hG (F B c)

/-- The constraint estimate yields the retained layer norm, including
the physical spacing on every constrained row. -/
theorem retained_background_constraint_layer_norm (V₀ : LBond S → Matˣ) {r Ccf : ℝ}
    (hCcf : 0 ≤ Ccf) (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (B : Rows) (hB : ‖B‖ ≤ r) :
    retainedLinearisingLayerNorm Ω (fun _ => 1)
      (retainedBackgroundRestrict (retainedBackgroundConstraint V₀ B)) ≤ Ccf * ‖B‖ := by
  apply (retainedLinearisingLayerNorm_le Ω _ _ (mul_nonneg hCcf (norm_nonneg B))).2
  intro c
  simpa only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul, retainedBackgroundRestrict,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply] using (hChart.2.1 B hB).2.2 c.val

/-- The selected critical reconstructions agree and obey the Landau
condition throughout the complex background chart. -/
theorem retained_background_fluctuation_identities (hG : G.LieInput) (hGc : IsClosed G.mats)
    {U : Cfg} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (V₀ : LBond S → Matˣ) {r r' Ccf : ℝ} (hr : 0 < r') (hr' : r' ≤ r)
    (hR : Real.sqrt N * r' ≤ r) (hCcf : 0 ≤ Ccf) (hdB : 0 ≤ d.B)
    (hFour : d.B * (Ccf * r) ≤ a₄) (hFive : Ccf * r ≤ a₅)
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (hReal : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) → ∀ c,
      retainedBackgroundConstraint V₀ B c ∈ G.lie)
    (hAnalytic : RetainedCriticalSolutionsAnalytic d)
    (hCrit : RetainedCriticalConfigurationsConclusion d a₅ B₅) :
    ∀ B : Rows, ‖B‖ < r' → (∀ c, B c ∈ G.lieC) →
      let φ := retainedBackgroundSolution d V₀
      AnalyticAt ℂ φ B ∧
      φ B = retainedCriticalSolutionOne d (retainedBackgroundRestrict (retainedBackgroundConstraint V₀ B)) ∧
      InLandauGauge S hG Ω U (φ B) ∧ (∀ i x, φ B i x ∈ G.lieC) := by
  let P : Rows →L[ℂ] Rows := LinearMap.toContinuousLinearMap (piFun hG (LBond S))
  let b (B : Rows) := retainedBackgroundRestrict (retainedBackgroundConstraint V₀ B)
  let φ (B : Rows) := retainedCriticalSolution d (b B)
  let φ₁ (B : Rows) := retainedCriticalSolutionOne d (b B)
  have hbLie := retained_background_constraint_lieC hG hGc V₀ (hr.trans_le hr') hChart hReal
  have hbSmall (B : Rows) (hB : ‖B‖ < r) :
      retainedLinearisingLayerNorm Ω (fun _ => 1) (b B) ≤ Ccf * r :=
    (retained_background_constraint_layer_norm V₀ hCcf hChart B hB.le).trans
      (mul_le_mul_of_nonneg_left hB.le hCcf)
  have hAn (B : Rows) (hB : ‖B‖ < r) (hLie : ∀ c, B c ∈ G.lieC) :
      AnalyticAt ℂ φ B ∧ AnalyticAt ℂ φ₁ B := by
    have hz : AnalyticAt ℂ b B := (retainedBackgroundRestrict.analyticAt _).comp_of_eq
      (hChart.2.1 B hB.le).2.1 rfl
    obtain ⟨h₀, h₁⟩ := hAnalytic (b B) (fun c => hbLie B hB hLie c.val)
      ((mul_le_mul_of_nonneg_left (hbSmall B hB) hdB).trans hFour)
    exact ⟨h₀.comp_of_eq hz rfl, h₁.comp_of_eq hz rfl⟩
  have hRealEq (B : Rows) (hB : ‖B‖ < r') (hLie : ∀ c, B c ∈ G.lie) :
      φ B = φ₁ B ∧ (∀ i x, φ B i x ∈ G.lie) ∧ retainedFunctionalGauge hG Ω U (φ B) = 0 := by
    have hb := hB.trans_le hr'
    have h := hCrit.1 (b B) (fun c => hReal B hb hLie c.val) ((hbSmall B hb).trans hFive)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hPfix (B : Rows) (hLie : ∀ c, B c ∈ G.lieC) : P B = B :=
    funext fun c => piProj_self hG (hLie c)
  have hPsmall (B : Rows) (hn : ‖B‖ < r') : ‖P B‖ < r := by
    have h₀ : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
    have h₁ : ‖P B‖ ≤ Real.sqrt N * ‖B‖ := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg h₀.le (norm_nonneg B))).2
      intro c
      change ‖piProj hG (B c)‖ ≤ _
      exact (opNorm_proj_le hG (B c)).trans (mul_le_mul_of_nonneg_left
        ((pi_norm_le_iff_of_nonneg (norm_nonneg B)).1 le_rfl c) h₀.le)
    exact (h₁.trans_lt (mul_lt_mul_of_pos_left hn h₀)).trans_le hR
  let f (B : Rows) := φ (P B)
  let g (B : Rows) := φ₁ (P B)
  have hf (B : Rows) (hn : ‖B‖ < r') : AnalyticAt ℂ f B :=
    (hAn (P B) (hPsmall B hn) (fun c => proj_mem hG (B c))).1.comp_of_eq (P.analyticAt B) rfl
  have hg (B : Rows) (hn : ‖B‖ < r') : AnalyticAt ℂ g B :=
    (hAn (P B) (hPsmall B hn) (fun c => proj_mem hG (B c))).2.comp_of_eq (P.analyticAt B) rfl
  let R := LinearMap.toContinuousLinearMap (retainedFunctionalGauge hG Ω U)
  let Q := LinearMap.toContinuousLinearMap (piF1 hG (Set.univ : Set (Site (SequenceAverages.N0 S))))
  have hEq := retained_background_extend_real_identity hGc hr f g hf hg (fun B hn hLie => by
    simpa only [f, g, hPfix B (fun c => G.lie_subset_lieC (hLie c))] using (hRealEq B hn hLie).1)
  have hGauge := retained_background_extend_real_identity hGc hr (fun B => R (f B)) (fun _ => 0)
    (fun B hn => (R.analyticAt _).comp_of_eq (hf B hn) rfl) (fun _ _ => analyticAt_const)
    (fun B hn hLie => by
      simpa only [R, LinearMap.coe_toContinuousLinearMap', f, hPfix B (fun c => G.lie_subset_lieC (hLie c))] using (hRealEq B hn hLie).2.2)
  have hLieC := retained_background_extend_real_identity hGc hr f (fun B => Q (f B)) hf
    (fun B hn => (Q.analyticAt _).comp_of_eq (hf B hn) rfl) (fun B hn hLie => by
      have hFix := hPfix B (fun c => G.lie_subset_lieC (hLie c))
      have hA := (hRealEq B hn hLie).2.1
      simp only [f, hFix]
      funext i x
      change φ B i x = piF1 hG Set.univ (φ B) i x
      rw [SFBounds.piF1_univ_apply S, piProj_self hG (G.lie_subset_lieC (hA i x))])
  intro B hm hLie
  have hFix := hPfix B hLie
  change AnalyticAt ℂ φ B ∧ φ B = φ₁ B ∧ InLandauGauge S hG Ω U (φ B) ∧
    (∀ i x, φ B i x ∈ G.lieC)
  refine ⟨(hAn B (hm.trans_le hr') hLie).1, ?_, ?_, ?_⟩
  · simpa only [f, g, hFix] using hEq B hm hLie
  · simpa only [R, LinearMap.coe_toContinuousLinearMap', f, hFix, InLandauGauge, LinearMap.comp_apply, Ds1L_apply] using hGauge B hm hLie
  · have he : φ B = piF1 hG Set.univ (φ B) := by simpa only [f, Q, LinearMap.coe_toContinuousLinearMap', hFix] using hLieC B hm hLie
    exact he.symm ▸ QLieC.piF1_mem hG Set.univ (φ B)

/-- Differentiate the physical Lie and Landau equations on a complex
line of data. -/
theorem retained_background_derivative_in_landau (hG : G.LieInput) (U : Cfg)
    (φ : ℂ → Forms) (K : Forms) (hφ : HasDerivAt φ K 0)
    (hNear : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), InLandauGauge S hG Ω U (φ t) ∧ ∀ i x, φ t i x ∈ G.lieC) :
    InLandauGauge S hG Ω U K ∧ ∀ i x, K i x ∈ G.lieC := by
  let R := LinearMap.toContinuousLinearMap (retainedFunctionalGauge hG Ω U)
  let P := LinearMap.toContinuousLinearMap (piF1 hG (Set.univ : Set (Site (SequenceAverages.N0 S))))
  have hR : (fun t => R (φ t)) =ᶠ[𝓝 0] (fun _ => 0) := hNear.mono fun t ht => by
    simpa only [R, LinearMap.coe_toContinuousLinearMap', InLandauGauge, LinearMap.comp_apply, Ds1L_apply] using ht.1
  have hP : (fun t => P (φ t)) =ᶠ[𝓝 0] φ := hNear.mono fun t ht => by
    funext i x
    change piF1 hG Set.univ (φ t) i x = φ t i x
    rw [SFBounds.piF1_univ_apply S, piProj_self hG (ht.2 i x)]
  have hRD := (R.hasFDerivAt.comp_hasDerivAt 0 hφ).congr_of_eventuallyEq hR.symm
  have hPD := (P.hasFDerivAt.comp_hasDerivAt 0 hφ).congr_of_eventuallyEq hP.symm
  have hRK : R K = 0 := hRD.deriv.symm.trans (deriv_const _ _)
  have hPK : P K = K := hPD.deriv.symm.trans hφ.deriv
  exact ⟨by simpa only [R, LinearMap.coe_toContinuousLinearMap', InLandauGauge, LinearMap.comp_apply, Ds1L_apply] using hRK,
    hPK ▸ QLieC.piF1_mem hG Set.univ K⟩

end

end CoreLean.RetainedVariational
