import CoreLean.RetainedCriticalSupportedVariation
import CoreLean.RetainedLandauGaugeRegularity
import CoreLean.RetainedVariationalDataCovariance
import CoreLean.RetainedAdmissiblePairComplete

/-! Gauge covariance of the physical regular fibre on a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  LatticePaths RelativeAverage PairConcrete SupportCont SmallFieldBlocks SFBounds RetainedAxialRepresentative
  RetainedAdmissiblePair
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- Gauge action on a supported configuration, read on the support's positive bonds. -/
def gaugeSupportedConfig (W : Set Fine[S]) (u : Fine[S] → Matˣ) (U : SupportedConfig S W N) : SupportedConfig S W N :=
  restrictSupport S W ((supportedConfigValue S W U).gauge u)

/-- Regularity of the data plaquettes whose corners belong to the support. -/
def SupportedRegularData (W : Set Fine[S]) (V : LBond S → Matˣ) (ε : ℝ) : Prop :=
  ∀ j μ ν x, IsDataPlaquette S j μ ν x →
    (∀ a b, levelPoint S j (dataCorner S j μ ν x a b) ∈ S.ef '' W) →
    hs ((plaq (dataAtLevel S V j) μ ν x : Mat) - 1) ≤ ε

/-- Unit gauge transformations preserve regularity of the supported data,
including the exterior edges read at the preceding scale. -/
theorem SupportedRegularData.gauge {W : Set Fine[S]} {V : LBond S → Matˣ} {ε : ℝ}
    (hV : SupportedRegularData S W V ε) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (u : Fine[S] → Matˣ) (hu : ∀ x, u x ∈ G.carrier) :
    SupportedRegularData S W (gaugeLayerData S V u) ε := by
  intro j μ ν x hp hw
  rw [dataPlaquette_gauge S V u hRM j μ ν x hp]
  change hs (Ad (u (crd S 0 (levelPoint S j x))) (plaq (dataAtLevel S V j) μ ν x : Mat) - 1) ≤ ε
  rw [Ad_sub_one, GaugeGroup.hs_Ad (hu _)]
  exact hV j μ ν x hp hw

private theorem gauge_supported_apply (W : Set Fine[S]) (u : Fine[S] → Matˣ) (U : SupportedConfig S W N)
    (b : supportBondSet S W) : gaugeSupportedConfig S W u U b =
      u b.val.2 * U b * (u (b.val.2 + unit _ b.val.1))⁻¹ := by
  unfold gaugeSupportedConfig restrictSupport Config.gauge
  have h := congrFun (support_config_restrict S W U) b
  change supportedConfigValue S W U b.val.1 b.val.2 = U b at h
  rw [h]

private theorem gauge_supported_inv (W : Set Fine[S]) (u : Fine[S] → Matˣ) (U : SupportedConfig S W N) :
    gaugeSupportedConfig S W (fun x => (u x)⁻¹) (gaugeSupportedConfig S W u U) = U := by
  funext b
  rw [gauge_supported_apply, gauge_supported_apply]
  simp only [inv_inv]
  group

private theorem gauge_supported_fibre (W : Set Fine[S]) (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (u : Fine[S] → Matˣ) (V₀ : LBond S → Matˣ)
    (U : SupportedConfig S W N) (hU : U ∈ SupportedDataFibre S W V₀) :
    gaugeSupportedConfig S W u U ∈ SupportedDataFibre S W (gaugeLayerData S V₀ u) := by
  intro c hc
  let F := supportedConfigValue S W U
  change layerData S (supportedConfigValue S W (restrictSupport S W (F.gauge u))) c = gaugeLayerData S V₀ u c
  rw [support_layerData_local S hW hRM _ (F.gauge u) (support_config_value_on S W _) c hc,
    layerData_gauge]
  have hData : layerData S F c = V₀ c := hU c hc
  simp only [gaugeLayerData, hData]

/-- A real gauge preserves the plaquette and current bounds on the support. -/
theorem gauge_supported_regular (hG : G.LieInput) (W : Set Fine[S])
    (hComplex : G.carrier ≤ G.complexified) (u : Fine[S] → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
    (U : SupportedConfig S W N) {α : ℝ} (hU : SupportedRegularField S hG W U α) :
    SupportedRegularField S hG W (gaugeSupportedConfig S W u U) α := by
  let F := supportedConfigValue S W U
  let F' := supportedConfigValue S W (gaugeSupportedConfig S W u U)
  have hLinks (i : Fin 4) (x : Fine[S]) (hx : x ∈ bondsOf W i) : F' i x = F.gauge u i x :=
    support_config_value_on S W (F.gauge u) i x hx
  refine ⟨fun b => ?_, ?_⟩
  · rw [gauge_supported_apply]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hu _) (hU.1 b)) (G.carrier.inv_mem (hu _))
  change RetainedBaseFieldBounds hG W F' α
  intro j hj
  refine ⟨?_, ?_⟩
  · intro i k x hx
    have hxW : PlaqIn W i k x := ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩
    have hP := support_plaq_local S F' (F.gauge u) i k x
      (fun b hb => hLinks b.1 b.2 ((supportPlaquetteLinks_inside S W i k x).mpr hxW hb))
    rw [hP, plaq_gauge]
    change hs (Ad (u x) (plaq F i k x : Mat) - 1) ≤ _
    rw [Ad_sub_one, GaugeGroup.hs_Ad (hu x)]
    exact (hU.2 j hj).1 i k x hx
  · intro i x hx hx' hStar
    change ‖current (aC S) hG F' i x‖ ≤ _
    have hCur := support_current_local S hG F' (F.gauge u) i x
      (fun b hb => hLinks b.1 b.2 ((supportCurrentLinks_inside S W i x).mpr hStar hb))
    rw [hCur, gauge_current_covariance hG hComplex (aC S) F u hu]
    change ‖Ad (u x) (current (aC S) hG F i x)‖ ≤ _
    rw [GaugeGroup.opNorm_Ad (hu x)]
    exact (hU.2 j hj).2 i x hx hx' hStar

private theorem gauge_supported_chart_plaquettes (hG : G.LieInput) (W : Set Fine[S])
    (U : SupportedConfig S W N) {α : ℝ} (hU : SupportedRegularField S hG W U α) :
    SupportedChartPlaquettes S W U α := by
  intro j hj i k x _ hx
  have hAt (y : Fine[S]) (hy : y ∈ W ∩ S.ef ⁻¹' S.Ω j) : y ∈ W ∩ S.toDomSeq.Ω j :=
    ⟨hy.1, S.mem_toDomSeq_Ω.mpr hy.2⟩
  exact (hU.2 j hj).1 i k x ⟨hAt _ hx.1, hAt _ hx.2.1, hAt _ hx.2.2.1, hAt _ hx.2.2.2⟩

/-- The gauge action preserves the physical regular support fibre, its
action and its minimisers. At the supported stationarity threshold it
also preserves the physical critical equation. -/
theorem retained_support_problem_covariance (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : SeqDom, S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set Fine[S]), SupportCollar S W → ∀ (α : ℝ), 0 ≤ α → α ≤ δ →
    ∀ (V₀ : LBond S → Matˣ) (u : Fine[S] → Matˣ), (∀ x, u x ∈ G.carrier) →
      let V' := gaugeLayerData S V₀ u
      let F := fun V => SupportedDataFibre S W V ∩ {U | SupportedRegularField S hG W U α}
      Set.BijOn (gaugeSupportedConfig S W u) (F V₀) (F V') ∧
      (∀ U, supportAction S W (gaugeSupportedConfig S W u U) = supportAction S W U) ∧
      (∀ U ∈ F V₀, SupportedCriticalField S hG W U → SupportedCriticalField S hG W (gaugeSupportedConfig S W u U)) ∧
      (∀ U, SupportedMinimalField S hG W α V₀ U → SupportedMinimalField S hG W α V' (gaugeSupportedConfig S W u U)) ∧
      (∀ ε, SupportedRegularData S W V₀ ε → SupportedRegularData S W V' ε) := by
  obtain ⟨δ, hδ, hCrit⟩ := retained_critical_supported hG hGc hconn L hL
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨δ, hδ, ?_⟩
  intro S hSL hRM W hW α hα hαδ V₀ u hu V' F
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := (by omega : 2 * S.L ≤ 4 * S.L).trans hRM
  let U' (U : SupportedConfig S W N) := gaugeSupportedConfig S W u U
  let v (x : Fine[S]) := (u x)⁻¹
  have hv (x : Fine[S]) : v x ∈ G.carrier := G.carrier.inv_mem (hu x)
  have hMap (U : SupportedConfig S W N) (hU : U ∈ F V₀) : U' U ∈ F V' :=
    ⟨gauge_supported_fibre S W hW hRM₂ u V₀ U hU.1, gauge_supported_regular S hG W hComplex u hu U hU.2⟩
  have hBack (Y : SupportedConfig S W N) (hY : Y ∈ F V') : gaugeSupportedConfig S W v Y ∈ F V₀ := by
    have hF := gauge_supported_fibre S W hW hRM₂ v V' Y hY.1
    rw [gaugeLayerData_inv S V₀ u] at hF
    exact ⟨hF, gauge_supported_regular S hG W hComplex v hv Y hY.2⟩
  have hRight (Y : SupportedConfig S W N) : U' (gaugeSupportedConfig S W v Y) = Y := by
    simpa only [v, inv_inv] using gauge_supported_inv S W v Y
  have hAction (U : SupportedConfig S W N) : supportAction S W (U' U) = supportAction S W U := by
    rw [show U = restrictSupport S W (supportedConfigValue S W U) from (support_config_restrict S W U).symm]
    simp only [U', gaugeSupportedConfig, support_config_restrict, supportAction_gauge]
  refine ⟨⟨hMap, ?_, ?_⟩, hAction, ?_, ?_, fun ε hV => hV.gauge S hRM₂ u hu⟩
  · intro U _ Y _ h
    exact (gauge_supported_inv S W u U).symm.trans
      ((congrArg (gaugeSupportedConfig S W v) h).trans (gauge_supported_inv S W u Y))
  · intro Y hY
    exact ⟨_, hBack Y hY, hRight Y⟩
  · intro U hU hC
    have hReg := (hMap U hU).2
    have hc := (hCrit S hSL hRM W hW U hU.2.1 α hα hαδ
      (gauge_supported_chart_plaquettes S hG W U hU.2)).1.mp hC
    have hStat : StationaryInSupportedDataFibre S G W (U' U) :=
      retained_supported_stationary_gauge S G W hW hRM₂ _ u hu
        (by simpa only [support_config_restrict] using hc)
    exact (hCrit S hSL hRM W hW (U' U) hReg.1 α hα hαδ
      (gauge_supported_chart_plaquettes S hG W (U' U) hReg)).1.mpr hStat
  · intro U hU
    refine ⟨(hMap U ⟨hU.1, hU.2.1⟩).1, (hMap U ⟨hU.1, hU.2.1⟩).2, ?_⟩
    intro Y hY hReg
    have hBackY := hBack Y ⟨hY, hReg⟩
    have h := hU.2.2 _ hBackY.1 hBackY.2
    rw [← hAction U, ← hAction (gaugeSupportedConfig S W v Y), hRight Y] at h
    exact h

private theorem gauge_supported_fix_scale_zero (u : Fine[S] → Matˣ) (hu : FixesDetermining S u)
    (x : Fine[S]) (hx : (determiningBlockOfFine S x).val.1 = 0) : u x = 1 := by
  let p := determiningBlockOfFine S x
  obtain ⟨y, hy, hScale, hCentre⟩ := determiningBlock_fine_centre S p
  have hxCentre := hCentre x (mem_determiningBlockOfFine S x)
  have hxScale : S.toDomSeq.sc x = 0 := by rw [← sc_bc, hxCentre, hScale]; exact hx
  have hyx : y.val = x := by
    rw [← hxCentre, bc, hxScale]
    exact cen_zero S x
  have hP : p.val.2 = S.ef x := by rw [← hy, hyx]
  have h := hu p
  rw [ups_crd S p.property.1 p.property.2.1.2, hP, crd_zero_emb] at h
  exact h

/-- The extension by identity commutes with a gauge fixing the
determining set. -/
theorem supportedConfigValue_gauge_of_fixes_determining (W : Set (Fine[S])) (hW : SupportCollar S W)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : SupportedConfig S W N)
    (u : Fine[S] → Matˣ) (hu : FixesDetermining S u) :
    supportedConfigValue S W (gaugeSupportedConfig S W u U) = (supportedConfigValue S W U).gauge u := by
  classical
  apply support_gauge_extension
  · intro i x hx
    have hb : (i,x) ∉ supportBondSet S W := hx
    simp only [supportedConfigValue,dite_eq_right hb]
  · intro i x hx
    have ⟨h₁,h₂⟩ := support_off_bond_determining_zero S hW hRM i x hx
    exact ⟨gauge_supported_fix_scale_zero S u hu x h₁,
      gauge_supported_fix_scale_zero S u hu (x+unit _ i) h₂⟩

/-- Two supported configurations in the same orbit of gauges fixing the
determining set agree if both are in the axial gauge of the reference. -/
theorem retained_support_axial_unique (W : Set Fine[S]) (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U₀ : Cfg[S])
    (U U' : SupportedConfig S W N) (u : Fine[S] → Matˣ)
    (hu : ∀ x, u x ∈ G.carrier) (hFix : FixesDetermining S u)
    (hU' : gaugeSupportedConfig S W u U = U')
    (hChart₀ : AxialTransportData G S .mean U₀)
    (hChart : AxialTransportData G S .mean (supportedConfigValue S W U))
    (hAx : InAxialGauge S .mean U₀ (supportedConfigValue S W U))
    (hAx' : InAxialGauge S .mean U₀ (supportedConfigValue S W U')) : U' = U := by
  classical
  let F := supportedConfigValue S W U
  have hExt : supportedConfigValue S W (gaugeSupportedConfig S W u U) = F.gauge u :=
    supportedConfigValue_gauge_of_fixes_determining S W hW hRM U u hFix
  have hEq : supportedConfigValue S W U' = F.gauge u := by rwa [hU'] at hExt
  have hAxu : InAxialGauge S .mean U₀ (F.gauge u) := hEq ▸ hAx'
  have hId (V : Cfg[S]) : V.gauge (fun _ => 1) = V := by
    funext i x
    simp [Config.gauge]
  have huRep : IsAxialRepresentative G S .mean U₀ F u := ⟨hu, hFix, hAxu⟩
  have hIdRep : IsAxialRepresentative G S .mean U₀ F (fun _ => 1) :=
    ⟨fun _ => G.carrier.one_mem, fun _ => rfl, (hId F).symm ▸ hAx⟩
  have hu₁ := (retained_axial_representative_unique S .mean U₀ F hChart₀ hChart).unique huRep hIdRep
  rw [← hU', gaugeSupportedConfig, hu₁, hId, support_config_restrict]

/-- A small supported regular field supplies the physical transport charts
used for axial uniqueness. -/
theorem retained_support_axial_chart (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (W : Set Fine[S]), SupportCollar S W → ∀ (U : SupportedConfig S W N) (α : ℝ),
      0 ≤ α → (S.L : ℝ)^2 * α ≤ c → SupportedRegularField S hG W U α →
      AxialTransportData G S .mean (supportedConfigValue S W U) := by
  obtain ⟨c₄, _, c, C₁, C₂, _, _, hc, _, _, _, _, _, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh (r₀ := 1) zero_lt_one
  refine ⟨c, hc, ?_⟩
  intro S hS hRM W hW U α hα hαc hU
  let F := supportedConfigValue S W U
  have hLinks := supportedConfigValue_isGField S G W U hU.1
  have hPlaq := support_determining_plaquettes S hW hRM U hα (gauge_supported_chart_plaquettes S hG W U hU)
  have hAt : AdmissiblePairAt G S F 0 0 c₄ C₁ C₂ :=
    (hPair S hS F 0 0 α hα hαc hLinks hPlaq (fun _ _ => by
      simp only [Pi.zero_apply, norm_zero, mul_zero]
      have h : 0 ≤ c / 2 := div_nonneg hc.le (by norm_num)
      exact ⟨h, h⟩)).1
  have hTrans := (hAt.mean_transports (fun _ _ => G.zero_mem_lie) (fun _ _ => G.zero_mem_lie)).1
  simpa only [smul_zero, moveC_zero] using hTrans

end

end CoreLean.RetainedVariational
