import CoreLean.RetainedCriticalSupportedReconstruction
import CoreLean.RetainedCriticalNearbyChart
import CoreLean.RetainedSupportExteriorMove
import CoreLean.RetainedSupportedMinimalOrbitUniform

/-! The same-fibre comparison for the real minimal orbit on the support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedAxialRepresentative
  WalkLocal PairConcrete BlockFormDirichlet LayerBump LatticePaths SupportCont LatticeKappa SFBounds
  Blocks QLieC RelativeAverage SmallFieldBlocks SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The two canonical continuations have the same global layer data. -/
theorem retained_supported_same_fibre_layerData (W : Set Fine) (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V : LBond S → Matˣ) (U X : SupportedConfig S W N)
    (hU : U ∈ SupportedDataFibre S W V) (hX : X ∈ SupportedDataFibre S W V) :
    layerData S (supportedConfigValue S W X) = layerData S (supportedConfigValue S W U) := by
  classical
  funext c
  by_cases hc : c ∈ retainedLayerBonds S (S.ef '' W)
  · exact (hX c hc).trans (hU c hc).symm
  · have h₀ : c.scale = 0 := Nat.eq_zero_of_not_pos fun hp => hc (support_positive_row S hW hRM c hp)
    have hOff : (c.val.2.2, initialFine S c) ∉ supportBondSet S W :=
      fun h => hc ((support_zero_row_retained S c h₀).2 h)
    rw [support_layerData_zero S _ c h₀, support_layerData_zero S _ c h₀]
    simp only [supportedConfigValue, dite_eq_right hOff]

omit [NeZero N] in
private theorem supported_comparison_zero_centre (x : Fine)
    (hx : (determiningBlockOfFine S x).val.1 = 0) :
    (determiningBlockOfFine S x).val.2 = S.ef x := by
  let p := determiningBlockOfFine S x
  obtain ⟨y, hy, hScale, hCentre⟩ := determiningBlock_fine_centre S p
  have hxCentre := hCentre x (mem_determiningBlockOfFine S x)
  have hxScale : S.toDomSeq.sc x = 0 := by rw [← sc_bc, hxCentre, hScale]; exact hx
  have hyx : y.val = x := by rw [← hxCentre, bc, hxScale]; exact cen_zero S x
  show p.val.2 = S.ef x
  rw [← hy, hyx]

omit [NeZero N] in
private theorem supported_comparison_admissible_zero (U : Cfg) (u : Fine → Matˣ)
    (h : RetainedGauge.Admissible S .mean U u)
    (x : Fine) (hx : (determiningBlockOfFine S x).val.1 = 0) : u x = 1 := by
  have hAt := h (determiningBlockOfFine S x)
  rw [hx, supported_comparison_zero_centre x hx, crd_zero_emb] at hAt
  exact hAt

omit [NeZero N] in
private theorem supported_comparison_fix_zero (u : Fine → Matˣ)
    (h : FixesDetermining S u) (x : Fine) (hx : (determiningBlockOfFine S x).val.1 = 0) :
    u x = 1 := by
  let p := determiningBlockOfFine S x
  have hAt := h p
  rwa [ups_crd S p.property.1 p.property.2.1.2, supported_comparison_zero_centre x hx, crd_zero_emb] at hAt

/-- The actual critical slice compares same-fibre supported fields in
the reference axial gauge, with equality only for the reference field. -/
theorem retained_supported_normalized_same_fibre_comparison (hG : G.LieInput)
    (W : Set Fine) (Ω : Set Torus) (hW : SupportCollar S W) (hΩ : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U X : SupportedConfig S W N) (V : LBond S → Matˣ)
    (hU : ∀ b, U b ∈ G.carrier) (hUF : U ∈ SupportedDataFibre S W V)
    (hXF : X ∈ SupportedDataFibre S W V)
    (D : Forms → retainedLayerBonds S Ω → Mat) {r θ C₅ a₄ ε B₂ t : ℝ}
    (ha : 0 ≤ a₄) (hr : 2 * a₄ < r) (hε : B₂ * ε ≤ a₄ / 4) (hSize : 0 ≤ B₂ * ε) (ht : 0 < t) :
    let F := supportedConfigValue S W U
    let Y := supportedConfigValue S W X
    let J := current (aC S) hG F
    let H := retainedLinearisingHpi hG Ω F J
    let K := retainedFunctionalGauge hG Ω F
    let E (A : Forms) := (action (AverageHolo.moveC F (aC S • (A - H (D A))))).re
    InAxialGauge S .mean F Y → RetainedCriticalNearbyChartAt S G F t →
    RetainedPlaquetteLandauSupportedAt hG Ω F Y ε B₂ →
    RetainedLinearisingAt hG Ω F 0 J r θ C₅ D → D 0 = 0 →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) → K ∘ₗ H = 0 →
    (∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → (∀ μ x, A μ x ∈ G.lie) →
      landauValueNorm (fun _ => 1) (-1) A ≤ B₂ * ε → ∀ c, retainedConstraintRemainder Ω F A c ∈ G.lie) →
    (∀ X ∈ RetainedSupportedCriticalSlice hG Ω F a₄ 0, X ≠ 0 → E 0 < E X) →
    supportAction S W U ≤ supportAction S W X ∧
      (supportAction S W U = supportAction S W X → X = U) := by
  intro F Y J H K E hAx hNear hLandau hLin hD hH hKH hReal hStrict
  let W₀ := S.ef ⁻¹' Ω
  have hW₀ : SupportCollar S W₀ := fun x y hy hx => retained_nested_wide_margin Ω hΩ y hy _ hx
  have hWide := (retained_landau_wide_domain_conditions Ω hΩ).1
  have hF := supportedConfigValue_isGField S G W U hU
  have hData : layerData S Y = layerData S F := retained_supported_same_fibre_layerData W hW hRM V U X hUF hXF
  have hOff (i : Fin 4) (x : Fine) (hx : (i, x) ∉ supportInteriorBonds S) : Y i x = F i x := by
    have h := congrFun hData (supportZeroBond S i x hx)
    rwa [support_layerData_exterior S Y i x hx, support_layerData_exterior S F i x hx] at h
  have hOffset₀ := supportAction_offset_of_eq_off_active S hW₀ F Y hOff
  have hOffset := supportAction_offset_of_eq_off_active S hW F Y hOff
  rw [support_config_restrict, support_config_restrict] at hOffset
  obtain ⟨hCompare, hEqual⟩ :=
    retained_critical_supported_same_fibre_comparison_with_equality hG Ω F Y hF hWide hW₀ D ha hr
      hε hSize hLandau hData hLin hD hH hKH hReal hStrict
  refine ⟨by linarith only [hOffset₀, hOffset, hCompare], ?_⟩
  intro hEq
  have hInner : supportAction S W₀ (restrictSupport S W₀ F) = supportAction S W₀ (restrictSupport S W₀ Y) := by
    linarith only [hOffset₀, hOffset, hEq]
  obtain ⟨u, hu, hAdm, hRep⟩ := hEqual hInner
  let v (x : Fine) := (u x)⁻¹
  have hMove : Y.gauge v = F := by
    funext i x
    by_cases hx : x ∈ bondsOf W₀ i
    · exact congrFun hRep ⟨(i, x), hx⟩
    · have ⟨h₁, h₂⟩ := support_off_bond_determining_zero S hW₀ hRM i x hx
      have he := retained_support_fibre_exterior_agrees W Ω hΩ V X U hXF hUF i x hx
      simp only [v, Config.gauge, supported_comparison_admissible_zero F u hAdm x h₁,
        supported_comparison_admissible_zero F u hAdm (x + unit _ i) h₂, _root_.inv_one, one_mul, mul_one]
      exact he
  have hUmove : F.gauge u = Y := by
    rw [← hMove]
    simpa only [v, inv_inv] using gauge_gauge_inv Y v
  have hAx' : InAxialGauge S .mean F (F.gauge u) := hUmove.symm ▸ hAx
  have hv0 : landauValueNorm (fun _ => 1) (-1) (0 : Forms) = 0 := by
    rw [← retainedLinearisingFineScale_norm, map_zero, norm_zero]
  have hRef := (hNear.representative 0 (fun _ _ => G.zero_mem_lie) (hv0.symm ▸ ht)).2.2 u hu hAdm
  simp only [constraintChartMove_zero, smul_zero, RelativeAverage.moveC_zero] at hRef
  have hFY : F = Y := (hRef hAx').trans hUmove
  have h := congrArg (restrictSupport S W) hFY
  simpa only [F, Y, support_config_restrict] using h.symm

/-- The normalized comparison gives the full supported orbit comparison
by the actual axial gauge that fixes the determining set. -/
theorem retained_supported_orbit_comparison_of_normalized (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ cAx cCov : ℝ, 0 < cAx ∧ 0 < cCov ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Site (SequenceAverages.N0 S))), SupportCollar S W →
    ∀ (V : LBond S → Matˣ) (aV0 : ℝ), 0 ≤ aV0 → aV0 ≤ cCov → (S.L : ℝ)^2 * aV0 ≤ cAx →
      (∀ U X : SupportedConfig S W N, U ∈ SupportedDataFibre S W V → X ∈ SupportedDataFibre S W V →
        SupportedRegularField S hG W U aV0 → SupportedRegularField S hG W X aV0 →
        SupportedCriticalField S hG W U →
        InAxialGauge S .mean (supportedConfigValue S W U) (supportedConfigValue S W X) →
        supportAction S W U ≤ supportAction S W X ∧ (supportAction S W U = supportAction S W X → X = U)) →
      RetainedSupportedOrbitComparisonAt hG S W V aV0 := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨cAx, hcAx, hChart⟩ := retained_support_axial_chart G hG hGc h hh
  obtain ⟨cCov, hcCov, hCov⟩ := retained_support_problem_covariance hG hGc hconn L hL
  refine ⟨cAx, cCov, hcAx, hcCov, ?_⟩
  intro S hSL hRM W hW V aV0 h0 hCovCut hAxCut hCompare U hUF hUR hUC X hXF hXR
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hS : hS S = h := by simp only [hS, hSL, h]
  let F := supportedConfigValue S W U
  let Y := supportedConfigValue S W X
  let g := axialRepresentative S .mean F Y
  have hg : IsAxialRepresentative G S .mean F Y g :=
    (retained_axial_representative.{0} G S .mean).representative F Y
      (hChart S hS hRM₂ W hW U aV0 h0 hAxCut hUR) (hChart S hS hRM₂ W hW X aV0 h0 hAxCut hXR)
  let X' := gaugeSupportedConfig S W g X
  have hExt : supportedConfigValue S W X' = Y.gauge g := by
    apply support_gauge_extension
    · intro i x hx
      exact dite_eq_right hx
    · intro i x hx
      obtain ⟨h₁, h₂⟩ := support_off_bond_determining_zero S hW hRM₂ i x hx
      exact ⟨supported_comparison_fix_zero g hg.2.1 x h₁, supported_comparison_fix_zero g hg.2.1 _ h₂⟩
  have hX' : X' ∈ SupportedDataFibre S W V :=
    retained_support_gauge_fixed_data S W hW hRM₂ V X hXF g hg.2.1
  obtain ⟨hBij, hAction, _, _, _⟩ := hCov S hSL hRM₂ W hW aV0 h0 hCovCut V g hg.1
  have hReg' : SupportedRegularField S hG W X' aV0 :=
    (hBij.1 (show X ∈ SupportedDataFibre S W V ∩ {Y | SupportedRegularField S hG W Y aV0} from ⟨hXF, hXR⟩)).2
  have hAx : InAxialGauge S .mean F (supportedConfigValue S W X') := hExt.symm ▸ hg.2.2
  have h := hCompare U X' hUF hX' hUR hReg' hUC hAx
  have hAct : supportAction S W X' = supportAction S W X := hAction X
  rw [hAct] at h
  refine ⟨h.1, fun he => ?_⟩
  have hEq := h.2 he
  let v (x : Site (SequenceAverages.N0 S)) := (g x)⁻¹
  have hv (x : Site (SequenceAverages.N0 S)) : v x ∈ G.carrier := G.carrier.inv_mem (hg.1 x)
  have hvFix : FixesDetermining S v := fun p => by simp only [v, hg.2.1 p, _root_.inv_one]
  have hCancel : gaugeSupportedConfig S W v X' = X := by
    unfold gaugeSupportedConfig
    rw [hExt]
    have h := gauge_gauge_inv Y g
    change restrictSupport S W ((Y.gauge g).gauge v) = X
    rw [show (Y.gauge g).gauge v = Y from h, support_config_restrict]
  exact ⟨v, hv, hvFix, hCancel.symm.trans (congrArg (gaugeSupportedConfig S W v) hEq)⟩

end

end CoreLean.RetainedVariational