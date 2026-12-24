module

public import CoreLean.RetainedVariationalSupportedChartProof
public import CoreLean.RetainedCriticalCurrentProof
public import CoreLean.RetainedComplexCurrentTransport

@[expose] public section

/-! The supported right inverse and analytic constraint curves. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  BlockFormDirichlet LayerBump RetainedGauge RetainedAdmissiblePair LatticePaths LatticeKappa
  AverageHolo PairConcrete WalkLocal SFBounds BlockHolonomies Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom) {G : GaugeGroup N}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Q[" U "]" => Qseq S (fun _ => True) (fun V : GLN => LogM (V : Mat)) U

theorem support_chart_test_support {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg) : CriticalCurrentSupport S W U := by
  intro c hc
  have hBox {x : Fine} (hx : S.ef x ∈ S.Δy (c.scale, c.val.2.1) ∨
      S.ef x ∈ S.Δy (c.scale, S.bend c.scale c.val.2.1 c.val.2.2)) : x ∈ W := by
    apply support_row_inside S hW hRM c hc
    apply (mem_Xc_iff S c.property.1 (initialFine_inLat S c) c.val.2.2 x).mpr
    rwa [ef_initialFine]
  refine ⟨fun _ hx => hBox (Or.inl hx), fun _ hx => hBox (Or.inr hx), ?_⟩
  intro Z μ x hx
  have hcoeff : coefficient S c μ x = 0 := by
    by_contra hn
    have he := (Finset.mem_filter.mp (complexCurrent_bump_mem_average S c hn)).2
    exact hx ⟨support_row_inside S hW hRM c hc he.1, support_row_inside S hW hRM c hc he.2⟩
  simp only [singleBump, hcoeff, Complex.ofReal_zero, zero_smul]

private def supportedLieData (hG : G.LieInput) (D : Set (LBond S)) : Submodule ℝ (LBond S → Mat) where
  carrier := {ν | (∀ c, ν c ∈ G.lie) ∧ ∀ c ∉ D, ν c = 0}
  zero_mem' := ⟨fun _ => G.zero_mem_lie, fun _ _ => rfl⟩
  add_mem' hν hη := ⟨fun c => hG.add_mem _ (hν.1 c) _ (hη.1 c),
    fun c hc => by simp only [Pi.add_apply, hν.2 c hc, hη.2 c hc, add_zero]⟩
  smul_mem' r _ hν := ⟨fun c => G.smul_mem_lie (hν.1 c) r,
    fun c hc => by simp only [Pi.smul_apply, hν.2 c hc, smul_zero]⟩

private theorem support_omitted_row {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (c : LBond S)
    (hc : c ∉ retainedLayerBonds S (S.ef '' W)) : c.scale = 0 ∧ initialFine S c ∉ bondsOf W c.val.2.2 := by
  have hj : c.scale = 0 := by
    by_contra he
    exact hc (support_positive_row S hW hRM c (Nat.pos_of_ne_zero he))
  exact ⟨hj, fun hb => hc ((support_zero_row_retained S c hj).2 hb)⟩

private theorem support_kernel_curve_of_range (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : SupportedConfig S W N) (hU : ∀ b, U b ∈ G.carrier)
    {ε : ℝ} (hε : 0 < ε) (hChart : SupportedConstraintChart hG S W U ε)
    (hRange : let U₀ := supportedConfigValue S W U
      let D := retainedLayerBonds S (S.ef '' W)
      ∀ ξ : LBond S → Mat, (∀ c, ξ c ∈ G.lie) → (∀ c ∉ D, ξ c = 0) →
        ∃ A : Form, IsSupportedRealForm S G W A ∧ ∀ c ∈ D, Q[U₀] A c = ξ c)
    (hAnalytic : AnalyticAt ℂ (relativeAverage S (supportedConfigValue S W U)) 0)
    (hDerivative : let U₀ := supportedConfigValue S W U
      HasFDerivAt (relativeAverage S U₀) (Q[U₀]).toContinuousLinearMap 0)
    (hReal : let U₀ := supportedConfigValue S W U
      ∀ᶠ A : supportedRealForms S hG W in 𝓝 0, ∀ c, relativeAverage S U₀ A.val c ∈ G.lie)
    (A : Form) (hA : IsSupportedRealForm S G W A)
    (hAker : ∀ c ∈ retainedLayerBonds S (S.ef '' W), Q[supportedConfigValue S W U] A c = 0) :
    ∃ γ : ℝ → Form, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧ HasDerivAt γ A 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, IsSupportedRealForm S G W (γ t) ∧
        ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S (supportedConfigValue S W U) (γ t) c = 0) ∧
      (∀ᶠ t : ℝ in 𝓝 0,
        let U₀ := supportedConfigValue S W U
        let Γt := restrictSupport S W (constraintChartMove S U₀ (γ t))
        (∀ b, Γt b ∈ G.carrier) ∧ Γt ∈ SupportedDataFibre S W (layerData S U₀)) ∧
      HasDerivAt (fun t : ℝ => supportAction S W
        (restrictSupport S W (constraintChartMove S (supportedConfigValue S W U) (γ t))))
        (ConcretePairing.pairForm1 (aC S) A (supportCurrent S hG W (supportedConfigValue S W U))).re 0 := by
  let U₀ := supportedConfigValue S W U
  let D := retainedLayerBonds S (S.ef '' W)
  let F := supportedRealForms S hG W
  let E := supportedLieData S hG D
  have hQoff (B : F) (c : LBond S) (hc : c ∉ D) : Q[U₀] B.val c = 0 := by
    obtain ⟨hj, hb⟩ := support_omitted_row S hW hRM c hc
    rw [Qseq_scale_zero _ _ _ _ _ _ hj]
    exact B.property.2 _ _ hb
  have hA' : Q[U₀] A = 0 := by
    funext c
    by_cases hc : c ∈ D
    · exact hAker c hc
    · exact hQoff ⟨A, hA⟩ c hc
  have hNear : ∀ᶠ B : F in 𝓝 0, relativeAverage S U₀ B.val ∈ E := by
    filter_upwards [hReal] with B hB
    refine ⟨hB, fun c hc => ?_⟩
    obtain ⟨hj, hb⟩ := support_omitted_row S hW hRM c hc
    rw [relativeAverage_scale_zero U₀ B.val c hj]
    exact B.property.2 _ _ hb
  have hOnto (ξ : E) : ∃ B : F, Q[U₀] B.val = ξ.val := by
    obtain ⟨B, hB, he⟩ := hRange ξ.val ξ.property.1 ξ.property.2
    refine ⟨⟨B, hB⟩, funext fun c => ?_⟩
    by_cases hc : c ∈ D
    · exact he c hc
    · exact (hQoff ⟨B, hB⟩ c hc).trans (ξ.property.2 c hc).symm
  obtain ⟨γ, hγ₀, hγA, hγD, hγX⟩ := Critical.critical_analytic_curve_of_submodules F E
    hAnalytic.restrictScalars (relativeAverage_zero S U₀) (hDerivative.restrictScalars ℝ)
    hNear hOnto ⟨A, hA⟩ hA'
  let γv (t : ℝ) := (γ t).val
  have hv0 : γv 0 = 0 := congrArg Subtype.val hγ₀
  have hvA : AnalyticAt ℝ γv 0 := (F.subtypeL.analyticAt (γ 0)).comp hγA
  have hvD : HasDerivAt γv A 0 := F.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hγD
  have hvNear : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ x, vectorBlockSpacing S x * ‖γv t μ x‖ < ε := by
    refine eventually_all.2 fun μ => eventually_all.2 fun x => ?_
    have hc : ContinuousAt (fun t => γv t μ x) 0 := (continuousAt_pi.1 (continuousAt_pi.1 hvA.continuousAt μ) x)
    exact (hc.norm.const_mul (vectorBlockSpacing S x)).eventually_lt continuousAt_const (by
      simpa only [hv0, Pi.zero_apply, norm_zero, mul_zero] using hε)
  have hScale0 : VanishesOnScaleZero S A := by
    intro c hc
    have he := congrFun hA' c
    rw [Qseq_scale_zero _ _ _ _ _ _ hc] at he
    exact he
  have hγScale : ∀ᶠ t in 𝓝 (0 : ℝ), VanishesOnScaleZero S (γv t) := by
    filter_upwards [hγX] with t ht
    exact support_relativeAverage_zero_scale S U₀ (γ t).property (fun c _ => congrFun ht c)
  have hComplex (μ : Fin 4) (x : Fine) : U₀ μ x ∈ G.complexified :=
    carrier_le_complexified G hGc hconn (supportedConfigValue_isGField S G W U hU μ x)
  refine ⟨γv, hv0, hvA, hvD, ?_, ?_, supportAction_chart_curve S hG hW U hComplex A
    (fun μ x => G.lie_subset_lieC (hA.1 μ x)) hScale0 γv hv0 hvD hγScale⟩
  · exact hγX.mono fun t ht => ⟨(γ t).property, fun c _ => congrFun ht c⟩
  · filter_upwards [hγX, hvNear] with t ht hs
    have hRep := hChart.representative (γv t) (γ t).property hs
    exact ⟨fun b => hRep.1 b.val.1 b.val.2,
      (hChart.fibre_iff (γv t) (γ t).property hs).mpr (fun c _ => congrFun ht c)⟩

/-- The local row and weighted test-field estimates give the exact supported tangent. -/
theorem retained_supported_constraint_tangents (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ εb : ℝ, 0 < εb ∧ εb ≤ blockFormPlaquetteThresholdFor hG hGc L hL ∧
      ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (W : Set (Site (SequenceAverages.N0 S))), SupportCollar S W → ∀ (U : SupportedConfig S W N),
      (∀ b, U b ∈ G.carrier) → ∀ {α ε : ℝ}, 0 ≤ α → α ≤ εb → 0 < ε →
      SupportedChartPlaquettes S W U α → SupportedConstraintChart hG S W U ε →
      SupportedConstraintTangents hG S W U := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨eTest, _, heTest, hbTest, _, hTest⟩ := retained_supported_test_operator hG hGc L hL
  obtain ⟨eRows, heRows, hRows⟩ := retained_relativeAverage_rows_at_zero_of_row_plaquettes G hGc h hh
  obtain ⟨eChart, heChart, hCharts⟩ := retained_layerConstraintChart_of_row_plaquettes G hGc h hh
  obtain ⟨eReal, heReal, hReal⟩ := relativeAverage_real_on_row_chart G hGc h hh
  let r := min eRows (min eChart eReal)
  have hr : 0 < r := lt_min heRows (lt_min heChart heReal)
  let εb := min eTest (r / (L : ℝ)^2)
  refine ⟨εb, lt_min heTest (div_pos hr (pow_pos hLpos 2)), (min_le_left _ _).trans hbTest, ?_⟩
  intro T hTL hRM W hW U hU α ε hα hαb hε hP hChart
  let U₀ := supportedConfigValue T W U
  let D := retainedLayerBonds T (T.ef '' W)
  have hRM₂ : 2 * T.L ≤ T.R * T.L ^ T.mM := (Nat.mul_le_mul_right T.L (by decide : 2 ≤ 4)).trans hRM
  have hGField : IsGField G U₀ := supportedConfigValue_isGField T G W U hU
  have hSupp : CriticalCurrentSupport T W U₀ := support_chart_test_support T hW hRM₂ U₀
  have hTP (j : ℕ) (hj : j ≤ T.k) : PlaqBoundHS U₀ (W ∩ T.toDomSeq.Ω j)
      (α * (a0 T / sp T.L T.k j)^2) := by
    intro μ ν x hx
    by_cases he : μ = ν
    · subst ν
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      exact mul_nonneg hα (sq_nonneg _)
    exact hP j hj μ ν x he (by
      simpa only [PlaqIn, Set.mem_inter_iff, Set.mem_preimage, T.mem_toDomSeq_Ω] using hx)
  obtain ⟨hQLie, hOnto, _⟩ := hTest T hTL hRM W U₀ hSupp hGField hα (hαb.trans (min_le_left _ _)) hTP
  have hRange (ξ : LBond T → Mat) (hξ : ∀ c, ξ c ∈ G.lie) (hξD : ∀ c ∉ D, ξ c = 0) :
      ∃ A : Form1 N (SequenceAverages.N0 T), IsSupportedRealForm T G W A ∧
        ∀ c ∈ D, Qseq T (fun _ => True) (fun V : GLN => LogM (V : Mat)) U₀ A c = ξ c := by
    obtain ⟨A, hA, hAW, hQ⟩ := hOnto ξ hξ hξD
    exact ⟨A, ⟨hA, hAW⟩, hQ⟩
  refine ⟨fun A hA => hQLie A hA.1, ?_, ?_⟩
  · intro ν hν
    let ξ (c : LBond T) : Mat := if hc : c ∈ D then ν ⟨c, hc⟩ else 0
    have hξ (c : LBond T) : ξ c ∈ G.lie := by
      by_cases hc : c ∈ D
      · simpa only [ξ, dite_eq_left hc] using hν ⟨c, hc⟩
      · simpa only [ξ, dite_eq_right hc] using G.zero_mem_lie
    obtain ⟨A, hA, hAξ⟩ := hRange ξ hξ (fun c hc => dite_eq_right hc)
    exact ⟨A, hA, fun c => (hAξ c.val c.property).trans (dite_eq_left c.property)⟩
  have hTS : hS T = h := by simp only [hS, hTL, h]
  have hSmall : (T.L : ℝ)^2 * α ≤ r := by
    rw [hTL, mul_comm]
    exact (le_div_iff₀ (pow_pos hLpos 2)).mp (hαb.trans (min_le_right _ _))
  have hRow := support_row_chart_plaquettes T hW hRM₂ U hP
  have hR := hRows T hTS hRM₂ U₀ α hα (hSmall.trans (min_le_left _ _)) hGField
  obtain ⟨hXA, hXD⟩ := relativeAverage_expansion_at_zero_of_rows T U₀
    (fun c => (hR c (hRow c)).1) (fun c => (hR c (hRow c)).2)
  let t := r / (2 * (T.L : ℝ))
  have hTpos : 0 < (T.L : ℝ) := by rwa [hTL]
  have ht : 0 < t := div_pos hr (mul_pos (by norm_num) hTpos)
  have htSmall : (T.L : ℝ) * t ≤ r := by
    dsimp only [t]
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos (by norm_num) hTpos)]
    calc
      _ ≤ 2 * ((T.L : ℝ) * r) := le_mul_of_one_le_left (mul_nonneg hTpos.le hr.le) (by norm_num)
      _ = _ := by ring
  let F := supportedRealForms T hG W
  have hWithin : ∀ᶠ A : F in 𝓝 (0 : F), ∀ μ x, vectorBlockSpacing T x * ‖A.val μ x‖ < t := by
    refine eventually_all.2 fun μ => eventually_all.2 fun x => ?_
    have hA : ContinuousAt (fun A : F => A.val μ x) (0 : F) :=
      (analyticAt_coord μ x (0 : F).val).continuousAt.comp
        (show ContinuousAt (fun A : F => A.val) (0 : F) from continuousAt_subtype_val)
    exact (hA.norm.const_mul (vectorBlockSpacing T x)).eventually_lt continuousAt_const (by
      simpa only [Submodule.coe_zero, Pi.zero_apply, norm_zero, mul_zero] using ht)
  have hNearReal : ∀ᶠ A : F in 𝓝 (0 : F), ∀ c, relativeAverage T U₀ A.val c ∈ G.lie := by
    filter_upwards [hWithin] with A hA c
    have hrChart : r ≤ eChart := (min_le_right _ _).trans (min_le_left _ _)
    have hrReal : r ≤ eReal := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨b, hb, hLevels⟩ := hCharts T hTS (fun l hl => RetainedInteriorAveragesStep.level_size T hl)
      hRM₂ U₀ α t hα (hSmall.trans hrChart) hGField ht.le (htSmall.trans hrChart) A.val hA c (hRow c)
    exact hReal T hTS U₀ hGField A.val A.property.1 ((T.L : ℝ)^2 * α) ((T.L : ℝ) * t)
      (mul_nonneg (sq_nonneg _) hα) (hSmall.trans hrReal) (mul_nonneg hTpos.le ht.le)
      (htSmall.trans hrReal) c b hb hLevels
  exact support_kernel_curve_of_range T hG hGc hconn hW hRM₂ U hU hε hChart hRange hXA hXD hNearReal

/-- Proposition `prop:constraint-chart` (v) for the physical fields, data and action on `W`. -/
theorem retained_supported_constraint_chart_theorem (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) (hL : 3 ≤ L) :
    RetainedSupportedConstraintChartTheorem hG hGc L hL := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨ε, hε, hChart⟩ := retained_supported_constraint_chart hG hGc hconn h hh
  obtain ⟨εb, hεb, hB, hTangent⟩ := retained_supported_constraint_tangents hG hGc hconn L hL
  refine ⟨ε, min ε εb, hε, lt_min hε hεb, min_le_left _ _, (min_le_right _ _).trans hB, ?_⟩
  intro T hTL hRM W hW U hU α hα hSmall hP
  have hTS : hS T = h := by simp only [hS, hTL, h]
  have hLocal := hChart T hTS hRM W hW U hU α hα hSmall hP
  exact ⟨hLocal, fun hRM₄ hαb => hTangent T hTL hRM₄ W hW U hU hα (hαb.trans (min_le_right _ _)) hε hP hLocal⟩

end

end CoreLean.RetainedVariational
