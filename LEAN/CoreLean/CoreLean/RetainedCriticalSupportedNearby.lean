module

public import CoreLean.RetainedCriticalSupportedEstimates
public import CoreLean.RetainedCriticalNearbyChart
public import CoreLean.RetainedNestedDirichlet

@[expose] public section

/-! Local minimisation at the real supported fixed reconstruction. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedGauge RetainedAxialRepresentative BlockFormDirichlet LayerBump WalkLocal SFBounds Set Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section
variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ => 1) A

/-- The nearby axial coordinates and the data equivalence use the same
small radius at an arbitrary continuation of the prescribed support. -/
theorem retained_critical_supported_nearby_chart (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε t : ℝ, 0 < ε ∧ 0 < t ∧ t ≤ Real.log 2 ∧
    ∀ (S : SeqDom), S.L = L → 2*S.L ≤ S.R*S.L^S.mM →
      (∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (W : Set (Site (SequenceAverages.N0 S))), SupportCollar S W →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2*α ≤ ε →
        LatticeKappa.IsGField G U → AdmissibilityPlaquettesOn S U W α →
        (∀ j ≤ S.k, BlockHolonomies.PlaqBoundHS U (W ∩ S.toDomSeq.Ω j)
          (α*(a0 S/sp S.L S.k j)^2)) → LayerConstraintRowPlaquettes S U α →
        RetainedCriticalNearbyChartAt S G U t ∧
        ∀ A B : Form1 N (SequenceAverages.N0 S),
          landauValueNorm (S := S) (fun _ => 1) (-1) A < t →
          landauValueNorm (S := S) (fun _ => 1) (-1) B < t →
          (layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U B) ↔
            relativeAverage S U A = relativeAverage S U B) := by
  let h := (L-1)/2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨eN,tN,heN,htN,hChart⟩ := retained_critical_nearby_chart_of_local_plaquettes hG hGc L hL
  obtain ⟨eF,heF,hFibre⟩ := retained_constraintChart_data_fibre_of_local_charts G hGc h hh
  let ε := min eN eF
  let t := min tN (min eF (Real.log 2))
  refine ⟨ε,t,lt_min heN heF,lt_min htN (lt_min heF (Real.log_pos one_lt_two)),
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro S hSL hRM hn W hW U α hα hαε hU hLocal hP hRows
  have hS : hS S = h := by simp only [hS,hSL,h]
  have hr : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hBlock (p : BPt S) (hp : 1 ≤ p.val.1) : DeterminingBlockPlaquetteChart S p U α := by
    apply determiningBlock_chart_plaquettes_local S p hp hr U hα W
      (fun _ hx hd => support_pair_chart_cover S hW p hp hx hd)
    intro μ ν x _ hx
    have hm (y : Site (SequenceAverages.N0 S)) (hy : y ∈ W ∩ (S.ef ⁻¹' S.Ω (p.val.1-1))) :
        y ∈ W ∩ S.toDomSeq.Ω (p.val.1-1) :=
      ⟨hy.1,S.mem_toDomSeq_Ω.2 hy.2⟩
    exact hP _ ((Nat.sub_le _ _).trans p.property.1) μ ν x ⟨hm _ hx.1,hm _ hx.2.1,hm _ hx.2.2.1,hm _ hx.2.2.2⟩
  have hN := hChart S hSL hRM hn U α hα (hαε.trans (min_le_left _ _)) hU W hLocal hBlock
  have hTN : t ≤ tN := min_le_left _ _
  refine ⟨⟨fun A hA hAt => hN.representative A hA (hAt.trans_le hTN),
    fun A hA hAt => hN.inverse A hA (hAt.trans_le hTN)⟩,?_⟩
  have hFull := (hFibre S hS hRM U α hα (hαε.trans (min_le_right _ _)) hU hBlock (by
    intro c μ ν x hμν hx
    by_cases hj : 0 < c.scale
    · exact hRows c hj μ ν x hμν hx
    · exact False.elim (no_plaquette_at_scale_zero S c (by omega) μ ν x hμν
        ⟨hx.1.2,hx.2.1.2,hx.2.2.1.2,hx.2.2.2.2⟩))).1
  have hEntry (A : Form1 N (SequenceAverages.N0 S)) (hA : landauValueNorm (S := S) (fun _ => 1) (-1) A < t)
      (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : vectorBlockSpacing S x*‖A μ x‖ < eF := by
    have h := (landauValue_sample_le (S := S) (fun _ => 1) (-1) A μ x).trans_lt
      (hA.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    simpa only [landauSiteWeight,one_mul,neg_neg,Real.rpow_one] using h
  exact fun A B hA hB => hFull A B (hEntry A hA) (hEntry B hB)

private theorem supported_nearby_small_link_of_value (A : Forms) {t : ℝ}
    (hAt : v[A] < t) (ht : t ≤ Real.log 2) (μ : Fin 4) (x : Fine) : ‖aC S • A μ x‖ < Real.log 2 := by
  have hs : a0 S ≤ vectorBlockSpacing S x := by
    simpa only [a0,sp,vectorBlockSpacing,pow_zero,one_mul,mul_comm] using
      S.sp_mono (Nat.zero_le (S.toDomSeq.sc x))
  have h := (landauValue_sample_le (S := S) (fun _ => 1) (-1) A μ x).trans_lt hAt
  have h' : vectorBlockSpacing S x * ‖A μ x‖ < t := by
    simpa only [landauSiteWeight,one_mul,neg_neg,Real.rpow_one] using h
  rw [norm_smul,aC,Complex.norm_real,Real.norm_of_nonneg (a0_pos S).le]
  exact ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans_lt h').trans_le ht

omit [NeZero N] in
private theorem supported_nearby_principal_fixed_exterior (ΩD : Set Torus)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (U : Cfg) (A : Forms)
    (hA : ∀ μ x, x ∉ bondsOf (S.ef ⁻¹' ΩD) μ → A μ x = 0)
    (hAd : RetainedGauge.Admissible S .mean U
      (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A)))) :
    ∀ μ x, x ∉ bondsOf (S.ef ⁻¹' ΩD) μ → constraintChartMove S U A μ x = U μ x := by
  intro μ x hx
  let u := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A))
  have hOff := retained_nested_outside_scale_zero ΩD hWide μ x hx
  have h₀ := retained_admissible_eq_one_exterior U u hAd x
    (fun h => hOff (Or.inl (S.mem_toDomSeq_Ω.2 h)))
  have h₁ := retained_admissible_eq_one_exterior U u hAd (x+unit _ μ)
    (fun h => hOff (Or.inr (S.mem_toDomSeq_Ω.2 h)))
  change u x * (expU (Complex.I • (aC S • A μ x))*U μ x) * (u (x+unit _ μ))⁻¹ = U μ x
  rw [h₀,h₁,hA μ x hx,smul_zero,smul_zero,expU_zero,inv_one,one_mul,one_mul,mul_one]

/-- The physical first reconstruction gives an ambient local minimum
on its data fibre, with the operators of the supported Dirichlet domain. -/
theorem retained_critical_supported_nearby_minimum (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (D : Forms → Rows[ΩD]) (b : Rows[ΩD]) (X₁ : Forms)
    {r θ C₅ a₄ t β c_ap C_ap : ℝ} (hr : 2*a₄ < r) (ht : t ≤ Real.log 2)
    (hβ : 0 ≤ β) (hβc : β ≤ c_ap) (hβs : (S.L : ℝ)*β ≤ (2 : ℝ)⁻¹ ^ 14)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hCollar : SupportCollar S (S.ef ⁻¹' ΩD))
    (hChart : RetainedCriticalNearbyChartAt S G U t)
    (hCorrection : RetainedLandauCorrectionWithResidualAt S hG ΩD U S.k c_ap C_ap
      (admissibilityRemainder (S.truncate S.k) U) (RetainedGauge.Admissible (S.truncate S.k) .mean U)) :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let K := retainedFunctionalGauge hG ΩD U
    let B := dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)
    let A₁ := X₁-H (D X₁)
    let T (A : Forms) := A-H (D A)
    let M := constraintChartMove S U A₁
    let E (A : Forms) := (action (AverageHolo.moveC U (aC S • T A))).re
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D →
    IsSupportedRealForm S G W A₁ → K A₁ = 0 → retainedLinearisingConstraint ΩD U A₁ = b →
    v[A₁] < t → n[U,A₁] < min (a₄/4) β → n[U,B] ≤ a₄/2 →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) → K ∘ₗ H = 0 →
    (∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → v[A] < t → ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie) →
    (∀ A A' : Forms, (∀ μ x, A μ x ∈ G.lie) → (∀ μ x, A' μ x ∈ G.lie) → v[A] < t → v[A'] < t →
      layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U A') →
      relativeAverage S U A = relativeAverage S U A') →
    (∀ Z ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b, Z ≠ X₁ → E X₁ < E Z) →
    IsLocalMinOn (fun V : Cfg => (action V).re) (DataFibre S G (layerData S M)) M := by
  intro W J H K B A₁ T M E hLin hA₁ hKA₁ hQA₁ hA₁v hA₁n hBn hHr hKH hR hData hStrict
  let F := 𝓝[DataFibre S G (layerData S M)] M
  let u := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A₁))
  let v (V : Cfg) := axialRepresentative S .mean U V
  let X (V : Cfg) := axialChartCoordinate S U V u
  obtain ⟨hu,hAd,_⟩ := hChart.representative A₁ hA₁.1 hA₁v
  obtain ⟨hX,hNear⟩ := hChart.inverse A₁ hA₁.1 hA₁v
  have hCanon (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lie) (hAt : v[A] < t)
      (w : Fine → Matˣ) (hw : ∀ x, w x ∈ G.carrier) (hAdm : RetainedGauge.Admissible S .mean U w)
      (hAx : InAxialGauge S .mean U ((AverageHolo.moveC U (aC S • A)).gauge w)) :
      constraintChartMove S U A = (AverageHolo.moveC U (aC S • A)).gauge w :=
    (hChart.representative A hA hAt).2.2 w hw hAdm hAx
  obtain ⟨Y,hY,hYprop⟩ := retained_critical_nearby_landau_fields_on_domain hG ΩD U A₁
    hβ hβc hβs (hA₁n.trans_le (min_le_right _ _)) hA₁v hKA₁ hCorrection hu hAd.2.1 hX hNear hCanon
  have hSmallY : ∀ᶠ V in F, v[Y V] < t ∧ n[U,Y V] < a₄/4 := by
    have hc : Continuous (fun A : Forms => v[A]) := by
      simp only [←retainedLinearisingFineScale_norm]
      exact (retainedLinearisingFineScale S).continuous.norm
    exact (hY.eventually (hc.continuousAt.eventually_lt continuousAt_const hA₁v)).and
      (hY.eventually ((landauFieldNorm_one_continuous U).continuousAt.eventually_lt continuousAt_const
        (hA₁n.trans_le (min_le_left _ _))))
  have hOff := supported_nearby_principal_fixed_exterior ΩD hWide U A₁ hA₁.2 hAd.2.1
  change ∀ᶠ V in F, (action M).re ≤ (action V).re
  filter_upwards [hYprop,hSmallY] with V hV hYn
  obtain ⟨hYr,hKY,hYData,hAct⟩ := hV
  have hQA : retainedLinearisingConstraint ΩD U (Y V) = b := by
    rw [← hQA₁]
    funext c
    exact congrFun (hData (Y V) A₁ hYr hA₁.1 hYn.1 hA₁v hYData) c.val
  let Ψ := constraintChartMove S U (Y V)
  let w := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • Y V))
  have hAdm : RetainedGauge.Admissible S .mean U w := (hChart.representative (Y V) hYr hYn.1).2.1.2.1
  have hEq (μ : Fin 4) (x : Fine) (hx : x ∉ bondsOf W μ) : Ψ μ x = U μ x := by
    have h := retained_nested_outside_scale_zero ΩD hWide μ x hx
    calc
      _ = layerData S Ψ (supportZeroBond S μ x h) := (support_layerData_exterior S Ψ μ x h).symm
      _ = layerData S M (supportZeroBond S μ x h) := congrFun hYData _
      _ = M μ x := support_layerData_exterior S M μ x h
      _ = _ := hOff μ x hx
  have hM : Ψ.gauge (fun x => (w x)⁻¹) = AverageHolo.moveC U (aC S • Y V) :=
    RelativeAverage.gauge_gauge_inv _ w
  have hYs := (retained_plaquette_representative_support hCollar U Ψ w (Y V) hAdm hEq hM
    (fun μ x => supported_nearby_small_link_of_value (Y V) hYn.1 ht μ x)).2
  have hPY : piF1 hG W (Y V) = Y V := by
    funext μ x
    change (bondsOf W μ).indicator (fun y => piProj hG (Y V μ y)) x = Y V μ x
    by_cases hx : x ∈ bondsOf W μ
    · rw [Set.indicator_of_mem hx,proj_of_mem hG (G.lie_subset_lieC (hYr μ x))]
    · rw [Set.indicator_of_notMem hx,hYs μ x hx]
  obtain ⟨Z,hZ,hTZ⟩ := retained_critical_supported_slice_lift hG ΩD U D b (Y V) hr
    hLin hPY hYr hKY hQA hYn.2.le hBn hHr (hR (Y V) hYr hYn.1) hKH
  have he : (action M).re = E X₁ := by rw [show M = constraintChartMove S U A₁ from rfl,constraintChartMove_action]
  have hE : (action V).re = E Z := by
    rw [hAct,constraintChartMove_action]
    change _ = (action (AverageHolo.moveC U (aC S • T Z))).re
    rw [show T Z = Y V from hTZ]
  rw [he,hE]
  by_cases h : Z = X₁
  · rw [h]
  · exact (hStrict Z hZ h).le

/-- A local minimum on the ambient fibre gives supported stationarity
by extending competitors with the prescribed exterior links. -/
theorem retained_critical_supported_stationary_of_ambient_minimum (W : Set Fine)
    (hW : SupportCollar S W) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg)
    (hU : LatticeKappa.IsGField G U)
    (hMin : IsLocalMinOn (fun V : Cfg => (action V).re) (DataFibre S G (layerData S U)) U) :
    StationaryInSupportedDataFibre S G W (restrictSupport S W U) := by
  classical
  let U₀ := restrictSupport S W U
  let K := SupportedDataFibre S W (layerData S (supportedConfigValue S W U₀))
  let lift (V : SupportedConfig S W N) : Cfg :=
    fun μ x => if hx : (μ,x) ∈ supportBondSet S W then V ⟨(μ,x),hx⟩ else U μ x
  have hLift (V : SupportedConfig S W N) : restrictSupport S W (lift V) = V := by
    funext b
    exact dite_eq_left b.property
  have hLift₀ : lift U₀ = U := by
    funext μ x
    by_cases hx : (μ,x) ∈ supportBondSet S W
    · exact dite_eq_left hx
    · exact dite_eq_right hx
  have hCont : Continuous lift := by
    refine continuous_pi fun μ => continuous_pi fun x => ?_
    by_cases hx : (μ,x) ∈ supportBondSet S W
    · let b : supportBondSet S W := ⟨(μ,x),hx⟩
      have h : Continuous (fun V : SupportedConfig S W N => V b) := continuous_apply b
      simpa only [lift,dite_eq_left hx,b] using h
    · simpa only [lift,dite_eq_right hx] using (continuous_const (y := U μ x))
  have hData (V : SupportedConfig S W N) (hV : V ∈ K) : layerData S (lift V) = layerData S U := by
    funext c
    by_cases hc : c ∈ retainedLayerBonds S (S.ef '' W)
    · rw [← supportSetting_restricted_data S W hW hRM (lift V) c hc,hLift,hV c hc]
      exact supportSetting_restricted_data S W hW hRM U c hc
    · have hsc : c.scale = 0 := Nat.eq_zero_of_not_pos fun h => hc (support_positive_row S hW hRM c h)
      have hx : (c.val.2.2,initialFine S c) ∉ supportBondSet S W :=
        fun h => hc ((support_zero_row_retained S c hsc).2 h)
      rw [support_layerData_zero S _ c hsc,support_layerData_zero S U c hsc]
      exact dite_eq_right hx
  change ∀ᶠ V in 𝓝[DataFibre S G (layerData S U)] U, (action U).re ≤ (action V).re at hMin
  have hT : Tendsto lift (𝓝[K] U₀) (𝓝 U) :=
    hLift₀ ▸ hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hN := hT.eventually (eventually_nhdsWithin_iff.mp hMin)
  apply retained_critical_supported_stationary_of_local_comparison W U₀
  filter_upwards [hN,self_mem_nhdsWithin] with V hV hVdata hGfield
  have hGV : LatticeKappa.IsGField G (lift V) := by
    intro μ x
    by_cases hx : (μ,x) ∈ supportBondSet S W
    · rw [show lift V μ x = V ⟨(μ,x),hx⟩ from dite_eq_left hx]
      exact hGfield _
    · rw [show lift V μ x = U μ x from dite_eq_right hx]
      exact hU μ x
  have hCompare : (action U).re ≤ (action (lift V)).re := hV ⟨hGV,hData V hVdata⟩
  have hEq (μ : Fin 4) (x : Fine) (hx : (μ,x) ∉ supportInteriorBonds S) : lift V μ x = U μ x := by
    have h := congrFun (hData V hVdata) (supportZeroBond S μ x hx)
    rwa [support_layerData_exterior S _ μ x hx,support_layerData_exterior S U μ x hx] at h
  have hOffset := supportAction_offset_of_eq_off_active S hW U (lift V) hEq
  rw [hLift] at hOffset
  exact (sub_nonneg.1 (show 0 ≤ supportAction S W V - supportAction S W U₀ by linarith only [hOffset,hCompare]))

/-- A local minimum of the principal representative is critical on the
physical support before that representative's gauge transformation. -/
theorem retained_critical_supported_of_principal_ambient_minimum
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ)
    (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), S.L = L → 4*S.L ≤ S.R*S.L^S.mM →
      ∀ (W : Set (Site (SequenceAverages.N0 S))), SupportCollar S W →
      ∀ (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) (α ρ : ℝ),
      LatticeKappa.IsGField G U → (∀ μ x, A μ x ∈ G.lie) → 0 ≤ α → 0 ≤ ρ →
      landauFieldNorm U (fun _ => 1) A ≤ ρ →
      (∀ j ≤ S.k, BlockHolonomies.PlaqBoundHS U (S.toDomSeq.Ω j ∩ W) (α*(a0 S/sp S.L S.k j)^2)) →
      Real.sqrt N*α ≤ 1/512 → (S.L : ℝ)^2*ρ ≤ 1/512 → Real.sqrt N*α+10*((S.L : ℝ)^2*ρ) ≤ c →
      let V := AverageHolo.moveC U (aC S • A)
      let u := principalAdmissibleTransformation S .mean U V
      let M := constraintChartMove S U A
      (∀ x, u x ∈ G.carrier) →
      IsLocalMinOn (fun F : Config N (SequenceAverages.N0 S) => (action F).re)
        (DataFibre S G (layerData S M)) M →
      SupportedCriticalField S hG W (restrictSupport S W V) := by
  obtain ⟨c,hc,hCrit⟩ := retained_critical_supported hG hGc hconn L hL
  refine ⟨c,hc,?_⟩
  intro S hSL hRM W hW U A α ρ hU hA hα hρ hAn hP hαs hρs hBounds V u M hu hMin
  have hRM₂ : 2*S.L ≤ S.R*S.L^S.mM := by omega
  have hV : LatticeKappa.IsGField G V := fun μ x => G.carrier.mul_mem
    (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hA μ x) (a0 S))) (hU μ x)
  have hM : LatticeKappa.IsGField G M := fun μ x =>
    G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hV μ x))
      (G.carrier.inv_mem (hu (x+unit _ μ)))
  have hStat := retained_critical_supported_stationary_of_ambient_minimum W hW hRM₂ M hM hMin
  have hStat' := retained_supported_stationary_gauge S G W hW hRM₂ M
    (fun x => (u x)⁻¹) (fun x => G.carrier.inv_mem (hu x)) hStat
  have he : M.gauge (fun x => (u x)⁻¹) = V := RelativeAverage.gauge_gauge_inv V u
  rw [he] at hStat'
  have hPla := retained_critical_supported_moved_plaquettes S G W U hU A hα hρ hP hαs hρs hAn
  exact (hCrit S hSL hRM W hW (restrictSupport S W V) (fun b => hV b.val.1 b.val.2)
    _ (by positivity) hBounds hPla).1.2 hStat'

end

end CoreLean.RetainedVariational
