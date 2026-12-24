module

public import CoreLean.RetainedVariationalSupportedAction

@[expose] public section

/-! The axial representative and the data fibre of the supported chart. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  BlockFormDirichlet LayerBump RetainedGauge RetainedAdmissiblePair LatticePaths LatticeKappa
  AverageHolo PairConcrete Filter Topology WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom) {G : GaugeGroup N}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

theorem support_determining_plaquettes {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : SupportedConfig S W N) {α : ℝ} (hα : 0 ≤ α)
    (hP : SupportedChartPlaquettes S W U α) (p : BPt S) (hp : 1 ≤ p.val.1) :
    DeterminingBlockPlaquetteChart S p (supportedConfigValue S W U) α := by
  have hRMreal : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  apply determiningBlock_chart_plaquettes_local S p hp hRMreal _ hα W
    (fun _ hx hd => support_pair_chart_cover S hW p hp hx hd)
  exact hP _ ((Nat.sub_le _ _).trans p.property.1)

/-- The determining-block plaquettes of the continued representative
read only the original support. -/
theorem retained_support_continued_determining_plaquettes (hG : G.LieInput)
    {W : Set Fine} (hW : SupportCollar S W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg) {α : ℝ} (hα : 0 ≤ α) (hBase : RetainedBaseFieldBounds hG W U α)
    (p : BPt S) (hp : 1 ≤ p.val.1) : DeterminingBlockPlaquetteChart S p U α := by
  have hr : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  apply determiningBlock_chart_plaquettes_local S p hp hr U hα W
    (fun _ hx hd => support_pair_chart_cover S hW p hp hx hd)
  intro i j x _ hx
  have hm (y : Fine) (hy : y ∈ W ∩ S.ef ⁻¹' S.Ω (p.val.1 - 1)) :
      y ∈ W ∩ S.toDomSeq.Ω (p.val.1 - 1) :=
    ⟨hy.1,S.mem_toDomSeq_Ω.mpr hy.2⟩
  exact (hBase _ ((Nat.sub_le _ _).trans p.property.1)).1 i j x
    ⟨hm _ hx.1,hm _ hx.2.1,hm _ hx.2.2.1,hm _ hx.2.2.2⟩

theorem support_supported_data_eq {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U V : SupportedConfig S W N) :
    (∀ c ∈ retainedLayerBonds S (S.ef '' W),
      layerData S (supportedConfigValue S W U) c = layerData S (supportedConfigValue S W V) c) ↔
    layerData S (supportedConfigValue S W U) = layerData S (supportedConfigValue S W V) := by
  refine ⟨fun h => funext fun c => ?_, fun h c _ => congrFun h c⟩
  by_cases hc : c ∈ retainedLayerBonds S (S.ef '' W)
  · exact h c hc
  · have hscale : c.scale = 0 := by
      by_contra he
      exact hc (support_positive_row S hW hRM c (Nat.pos_of_ne_zero he))
    have hb : (c.val.2.2, initialFine S c) ∉ supportBondSet S W :=
      fun h' => hc ((support_zero_row_retained S c hscale).2 h')
    rw [support_layerData_zero S _ c hscale, support_layerData_zero S _ c hscale]
    simp only [supportedConfigValue, dite_eq_right hb]

theorem support_relativeAverage_eq {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg) {A B : Form}
    (hA : IsSupportedRealForm S G W A) (hB : IsSupportedRealForm S G W B) :
    (∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U A c = relativeAverage S U B c) ↔
      relativeAverage S U A = relativeAverage S U B := by
  refine ⟨fun h => funext fun c => ?_, fun h c _ => congrFun h c⟩
  by_cases hc : c ∈ retainedLayerBonds S (S.ef '' W)
  · exact h c hc
  · have hscale : c.scale = 0 := by
      by_contra he
      exact hc (support_positive_row S hW hRM c (Nat.pos_of_ne_zero he))
    have hb : initialFine S c ∉ bondsOf W c.val.2.2 :=
      fun h' => hc ((support_zero_row_retained S c hscale).2 h')
    rw [relativeAverage_scale_zero U A c hscale, relativeAverage_scale_zero U B c hscale]
    exact (hA.2 _ _ hb).trans (hB.2 _ _ hb).symm

theorem support_chart_data_iff {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : SupportedConfig S W N) {A B : Form}
    (hA : IsSupportedRealForm S G W A) (hB : IsSupportedRealForm S G W B)
    (hData : let U₀ := supportedConfigValue S W U
      layerData S (constraintChartMove S U₀ A) = layerData S (constraintChartMove S U₀ B) ↔
      relativeAverage S U₀ A = relativeAverage S U₀ B) :
    let U₀ := supportedConfigValue S W U
    (∀ c ∈ retainedLayerBonds S (S.ef '' W),
      layerData S (supportedConfigValue S W (restrictSupport S W (constraintChartMove S U₀ A))) c =
      layerData S (supportedConfigValue S W (restrictSupport S W (constraintChartMove S U₀ B))) c) ↔
    (∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U₀ A c = relativeAverage S U₀ B c) := by
  intro U₀
  rw [support_supported_data_eq S hW hRM, support_chartMove_extension S hW hRM U hA,
    support_chartMove_extension S hW hRM U hB, support_relativeAverage_eq S hW hRM U₀ hA hB]
  exact hData

theorem support_chart_fibre_iff {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : SupportedConfig S W N) {A : Form}
    (hA : IsSupportedRealForm S G W A)
    (hData : let U₀ := supportedConfigValue S W U
      constraintChartMove S U₀ A ∈ DataFibre S G (layerData S U₀) ↔ relativeAverage S U₀ A = 0)
    (hReal : IsGField G (constraintChartMove S (supportedConfigValue S W U) A)) :
    let U₀ := supportedConfigValue S W U
    restrictSupport S W (constraintChartMove S U₀ A) ∈ SupportedDataFibre S W (layerData S U₀) ↔
      ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U₀ A c = 0 := by
  intro U₀
  have hZero : IsSupportedRealForm S G W (0 : Form) := ⟨fun _ _ => G.zero_mem_lie, fun _ _ _ => rfl⟩
  have hDataA : layerData S (constraintChartMove S U₀ A) = layerData S U₀ ↔
      relativeAverage S U₀ A = 0 :=
    ⟨fun h => hData.mp ⟨hReal, h⟩, fun h => (hData.mpr h).2⟩
  have hEq : layerData S (constraintChartMove S U₀ A) = layerData S (constraintChartMove S U₀ 0) ↔
      relativeAverage S U₀ A = relativeAverage S U₀ 0 := by
    rw [constraintChartMove_zero, relativeAverage_zero]
    exact hDataA
  have h := support_chart_data_iff S hW hRM U hA hZero hEq
  simpa only [constraintChartMove_zero, support_config_restrict, relativeAverage_zero, Pi.zero_apply,
    SupportedDataFibre, Set.mem_setOf_eq] using h

theorem support_chart_gauge_zero (U : Cfg) (A : Form) (x : Fine)
    (hx : (determiningBlockOfFine S x).val.1 = 0) :
    principalAdmissibleTransformation S .mean U (moveC U (aC S • A)) x = 1 :=
  principalAdmissibleTransformation_scale_zero S U _ _ hx x (mem_determiningBlockOfFine S x)

theorem support_chart_representative {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : SupportedConfig S W N)
    (hU : ∀ b, U b ∈ G.carrier) (A : Form) (hA : IsSupportedRealForm S G W A)
    {c₄ C₁ C₂ : ℝ}
    (hPair : ∀ᶠ B : Form in 𝓝 A, AdmissiblePairAt G S (supportedConfigValue S W U) 0 B c₄ C₁ C₂) :
    let U₀ := supportedConfigValue S W U
    let V := moveC U₀ (aC S • A)
    let u := principalAdmissibleTransformation S .mean U₀ V
    let Ψ := constraintChartMove S U₀ A
    IsGField G Ψ ∧ InAxialGauge S .mean U₀ Ψ ∧
    (∀ x, u x ∈ G.carrier) ∧ (∀ x ∉ W, u x = 1) ∧
    (∀ x, (determiningBlockOfFine S x).val.1 = 0 → u x = 1) ∧
    (∀ b : supportBondSet S W, AnalyticAt ℂ
      (fun B => (constraintChartMove S U₀ B b.val.1 b.val.2 : Mat)) A) ∧
    supportAction S W (restrictSupport S W Ψ) = supportAction S W (restrictSupport S W V) := by
  intro U₀ V u Ψ
  have hAt := hPair.self_of_nhds
  obtain ⟨hReal, hAxial⟩ := constraintChartMove_real_axial S G U₀ A hAt
    (supportedConfigValue_isGField S G W U hU) hA.1
  have hu (x : Fine) : u x ∈ G.carrier := by
    have he : u x = pairTransformation S U₀ 0 A x := by
      simpa only [u, V, smul_zero, RelativeAverage.moveC_zero] using hAt.principal x
    rw [he]
    exact hAt.real (fun _ _ => G.zero_mem_lie) hA.1 x
  have hzero := support_chart_gauge_zero S U₀ A
  exact ⟨hReal, hAxial, hu,
    fun x hx => hzero x (support_off_site_determining_zero S hW hRM x hx), hzero,
    fun b => constraintChartMove_analyticAt S G U₀ A hPair b.val.1 b.val.2,
    supportAction_gauge S W V u⟩

end

end CoreLean.RetainedVariational
