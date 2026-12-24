module

public import CoreLean.RetainedCriticalSupportedVariation
public import CoreLean.RetainedPairDiscGeometry
public import CoreLean.RetainedPlaquetteFieldsGeneral

@[expose] public section

/-! The real charts and stationary fields for the supported reconstruction. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedGauge BlockFormDirichlet LayerBump WalkLocal SFBounds LatticePaths ConcretePairing SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- The supported constraint chart and the reality of the actual
nonlinear constraint remainder on the reference continuation. -/
theorem retained_critical_supported_charts (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ η t ε : ℝ, 0 < η ∧ 0 < t ∧ 0 < ε ∧ t ≤ ε ∧
      ∀ (S : SeqDom), S.L = L → 2*S.L ≤ S.R*S.L^S.mM →
      (∀ l < S.k, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg[S]) (α : ℝ),
        let W := S.ef ⁻¹' ΩD
        SupportCollar S W → 0 ≤ α → (S.L : ℝ)^2*α ≤ η → LatticeKappa.IsGField G U →
        (∀ j ≤ S.k, BlockHolonomies.PlaqBoundHS U (S.toDomSeq.Ω j ∩ W)
          (α*(a0 S / sp S.L S.k j)^2)) →
        LayerConstraintRowPlaquettes S U α →
        (∀ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) →
          ∀ c, Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A c ∈ G.lie) →
        SupportedConstraintChart hG S W (restrictSupport S W U) ε ∧
        ∀ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) → landauValueNorm (S := S) (fun _ => 1) (-1) A < t →
          ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie := by
  let h := (L-1)/2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨eC,heC,hRows⟩ := retained_layerConstraintChart_of_positive_row_plaquettes G hGc h hh
  obtain ⟨eR,heR,hReal⟩ := relativeAverage_real_on_row_chart G hGc h hh
  obtain ⟨ε,hε,hChart⟩ := retained_supported_constraint_chart hG hGc hconn h hh
  let η := min eC (min eR ε)
  let t := η/(2*(L : ℝ))
  have hη : 0 < η := lt_min heC (lt_min heR hε)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hTr : 0 < (2*(L : ℝ)) := by positivity
  refine ⟨η,t,ε,hη,div_pos hη hTr,hε,(div_le_self hη.le (by linarith)).trans
    ((min_le_right _ _).trans (min_le_right _ _)),?_⟩
  intro S hSL hRM hn ΩD U α W hW hα hαη hU hP hRow hQ
  have hS : hS S = h := by simp only [hS,hSL,h]
  have hΩ (j : ℕ) (x : Fine[S]) (hx : x ∈ W ∩ (S.ef ⁻¹' S.Ω j)) :
      x ∈ S.toDomSeq.Ω j ∩ W := ⟨S.mem_toDomSeq_Ω.2 hx.2,hx.1⟩
  have hPS : SupportedChartPlaquettes S W (restrictSupport S W U) α := by
    intro j hj μ ν x _ hx
    have hxW : PlaqIn W μ ν x := ⟨hx.1.1,hx.2.1.1,hx.2.2.1.1,hx.2.2.2.1⟩
    have hEq := support_plaq_local S (supportedConfigValue S W (restrictSupport S W U)) U μ ν x
      (fun b hb => support_config_value_on S W U b.1 b.2 ((supportPlaquetteLinks_inside S W μ ν x).mpr hxW hb))
    rw [hEq]
    exact hP j hj μ ν x ⟨hΩ _ _ hx.1,hΩ _ _ hx.2.1,hΩ _ _ hx.2.2.1,hΩ _ _ hx.2.2.2⟩
  refine ⟨hChart S hS hRM W hW (restrictSupport S W U) (fun b => hU b.val.1 b.val.2)
    α hα (hαη.trans ((min_le_right _ _).trans (min_le_right _ _))) hPS,?_⟩
  intro A hA hAn c
  have hSt : (S.L : ℝ)*t ≤ η := by
    have hL' : (S.L : ℝ) = (L : ℝ) := by exact_mod_cast hSL
    rw [hL',show (L : ℝ)*t = η/2 by dsimp only [t]; field_simp]
    exact half_le_self hη.le
  have hSample (μ : Fin 4) (x : Fine[S]) : vectorBlockSpacing S x * ‖A μ x‖ < t := by
    have H := (landauValue_sample_le (S := S) (fun _ => 1) (-1) A μ x).trans_lt hAn
    simpa only [landauSiteWeight,neg_neg,Real.rpow_one,one_mul] using H
  obtain ⟨b,hb,hC⟩ := hRows S hS hn hRM U α t hα (hαη.trans (min_le_left _ _)) hU
    (div_nonneg hη.le hTr.le) (hSt.trans (min_le_left _ _)) A hSample c.val (hRow c.val)
  have hRel := hReal S hS U hU A hA ((S.L : ℝ)^2*α) ((S.L : ℝ)*t)
    (by positivity) (hαη.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hη.le hTr.le))
    (hSt.trans ((min_le_right _ _).trans (min_le_left _ _))) c.val b hb hC
  have he : retainedConstraintRemainder ΩD U A c = relativeAverage S U A c.val -
      Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A c.val := by
    unfold relativeAverage retainedConstraintRemainder
    abel
  rw [he,sub_eq_add_neg]
  exact hG.add_mem _ hRel _ (G.neg_mem_lie (hQ A hA c.val))

/-- Rescaling a physical Landau field gives the local regularity bounds of the pair chart. -/
theorem reg_cov_field_of_landau_norm (S : SeqDom) (U : Cfg[S]) (A : Forms[S])
    {σ : ℝ} (hA : landauFieldNorm U (fun _ => 1) A ≤ σ) :
    RegCovFieldOn S Set.univ U (aC S • A) σ := by
  have hN : ‖aC S‖ = a0 S := by simp only [aC,Complex.norm_real,Real.norm_of_nonneg (a0_pos S).le]
  have hi (j : ℕ) (x : Fine[S]) (hx : S.ef x ∈ S.Ω j) : j ≤ S.k := by
    by_contra! h
    rw [S.Ω_top _ h] at hx
    exact hx
  constructor
  · intro j μ x _ hx _
    change (S.L : ℝ)^j * ‖aC S • A μ x‖ ≤ σ
    rw [norm_smul,hN,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (regional_spacing_le (hi j x hx) hx) (norm_nonneg _)).trans
      (gauge_field_norm_pointwise U A hA μ x).1
  · intro j μ ν x _ _ hx _ _ _
    have he : Ad (U μ x) (aC S • A ν (x+unit _ μ)) - aC S • A ν x =
        (aC S)^2 • Dfw (aC S) U μ (A ν) x := by
      rw [Ad_smul,←smul_sub,Dfw,smul_smul,pow_two,mul_assoc,mul_inv_cancel₀ (aC_ne S),mul_one]
    change ((S.L : ℝ)^j)^2 * ‖Ad (U μ x) (aC S • A ν (x+unit _ μ)) - aC S • A ν x‖ ≤ σ
    rw [he,norm_smul,norm_pow,hN,←mul_assoc,←mul_pow]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Lattices.sp_pos S.Lpos j).le (regional_spacing_le (hi j x hx) hx) 2) (norm_nonneg _)).trans
      ((gauge_field_norm_pointwise U A hA ν x).2 μ)

/-- The moved field satisfies the plaquette bounds for the supported
stationarity chart, with quantitative dependence on the physical first-order norm. -/
theorem retained_critical_supported_moved_plaquettes (S : SeqDom) (G : GaugeGroup N)
    (W : Set Fine[S]) (U : Cfg[S]) (hU : LatticeKappa.IsGField G U) (A : Forms[S])
    {α σ : ℝ} (hα : 0 ≤ α) (hσ : 0 ≤ σ)
    (hP : ∀ j ≤ S.k, BlockHolonomies.PlaqBoundHS U (S.toDomSeq.Ω j ∩ W)
      (α*(a0 S / sp S.L S.k j)^2))
    (hαsmall : Real.sqrt N*α ≤ 1/512) (hσsmall : (S.L : ℝ)^2*σ ≤ 1/512)
    (hA : landauFieldNorm U (fun _ => 1) A ≤ σ) :
    SupportedChartPlaquettes S W (restrictSupport S W (AverageHolo.moveC U (aC S • A)))
      (Real.sqrt N*α+10*((S.L : ℝ)^2*σ)) := by
  have hReg₀ := reg_cov_field_of_landau_norm S U A hA
  have hReg : RegCovFieldOn S Set.univ U (retainedPairDiscRelative S A 1) σ := by
    simpa only [retainedPairDiscRelative,one_smul] using hReg₀
  have hDisc := retained_pair_disc_plaquettes_on U hU A 1 W hσ hα hReg hP hαsmall hσsmall
  intro j hj μ ν x hμν hx
  let V := AverageHolo.moveC U (aC S • A)
  have hxW : PlaqIn W μ ν x := ⟨hx.1.1,hx.2.1.1,hx.2.2.1.1,hx.2.2.2.1⟩
  have hEq := support_plaq_local S (supportedConfigValue S W (restrictSupport S W V)) V μ ν x
    (fun b hb => support_config_value_on S W V b.1 b.2
      ((supportPlaquetteLinks_inside S W μ ν x).mpr hxW hb))
  change hs ((plaq (supportedConfigValue S W (restrictSupport S W V)) μ ν x : Mat)-1) ≤ _
  rw [hEq]
  have hMem (y : Fine[S]) (hy : y ∈ W ∩ (S.ef ⁻¹' S.Ω j)) : y ∈ S.toDomSeq.Ω j ∩ W :=
    ⟨S.mem_toDomSeq_Ω.2 hy.2,hy.1⟩
  have hV : retainedPairDiscField S U A 1 = V := by
    unfold retainedPairDiscField retainedPairDiscRelative
    rw [one_smul]
  have H := (hDisc j hj).1 μ ν x hμν ⟨hMem _ hx.1,hMem _ hx.2.1,hMem _ hx.2.2.1,hMem _ hx.2.2.2⟩
  rw [hV] at H
  exact (hs_le_opNorm (NeZero.pos N) _).trans H

/-- A supported critical moved field gives supported stationarity in the
principal chart, at the quantitative local plaquette cutoff. -/
theorem retained_critical_supported_chart_stationarity (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ η : ℝ, 0 < η ∧ ∀ (S : SeqDom), S.L = L → 4*S.L ≤ S.R*S.L^S.mM →
      ∀ (W : Set Fine[S]), SupportCollar S W → ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
      ∀ (A : Forms[S]) (α σ ε : ℝ), 0 ≤ α → 0 ≤ σ →
        Real.sqrt N*α ≤ 1/512 → (S.L : ℝ)^2*σ ≤ 1/512 →
        Real.sqrt N*α+10*((S.L : ℝ)^2*σ) ≤ η →
        (∀ j ≤ S.k, BlockHolonomies.PlaqBoundHS U (S.toDomSeq.Ω j ∩ W)
          (α*(a0 S / sp S.L S.k j)^2)) →
        landauFieldNorm U (fun _ => 1) A ≤ σ → σ < ε → IsSupportedRealForm S G W A →
        SupportedConstraintChart hG S W (restrictSupport S W U) ε →
        SupportedCriticalField S hG W (restrictSupport S W (AverageHolo.moveC U (aC S • A))) →
        StationaryInSupportedDataFibre S G W
          (restrictSupport S W (constraintChartMove S (supportedConfigValue S W (restrictSupport S W U)) A)) := by
  obtain ⟨η,hη,hStat⟩ := retained_critical_supported hG hGc hconn L hL
  refine ⟨η,hη,?_⟩
  intro S hSL hRM W hW U hU A α σ ε hα hσ hαsmall hσsmall hBound hP hA hε hAr hChart hCrit
  let M := AverageHolo.moveC U (aC S • A)
  let V := supportedConfigValue S W (restrictSupport S W U)
  let M₀ := AverageHolo.moveC V (aC S • A)
  let u := RetainedGauge.principalAdmissibleTransformation S .mean V M₀
  have hRM₂ : 2*S.L ≤ S.R*S.L^S.mM := by omega
  have hMoveReal : LatticeKappa.IsGField G M := by
    intro μ x
    exact G.carrier.mul_mem
      (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hAr.1 μ x) (a0 S))) (hU μ x)
  have hP' := retained_critical_supported_moved_plaquettes S G W U hU A hα hσ hP hαsmall hσsmall hA
  have hStatM := (hStat S hSL hRM W hW (restrictSupport S W M) (fun b => hMoveReal b.val.1 b.val.2)
    (Real.sqrt N*α+10*((S.L : ℝ)^2*σ)) (by positivity) hBound hP').1.1 hCrit
  have hEq : restrictSupport S W M₀ = restrictSupport S W M := by
    funext b
    change expU (Complex.I • (aC S • A b.val.1 b.val.2))*V b.val.1 b.val.2 =
      expU (Complex.I • (aC S • A b.val.1 b.val.2))*U b.val.1 b.val.2
    have H : V b.val.1 b.val.2 = U b.val.1 b.val.2 := support_config_value_on S W U b.val.1 b.val.2 b.property
    rw [H]
  have hSmall (μ : Fin 4) (x : Fine[S]) : vectorBlockSpacing S x * ‖A μ x‖ < ε :=
    (gauge_field_norm_pointwise U A hA μ x).1.trans_lt hε
  have hu : ∀ x, u x ∈ G.carrier := (hChart.representative A hAr hSmall).2.2.1
  have hStat₀ : StationaryInSupportedDataFibre S G W (restrictSupport S W M₀) := hEq.symm ▸ hStatM
  exact retained_supported_stationary_gauge S G W hW hRM₂ M₀ u hu hStat₀

/-- The linearising transform preserves real support, has the exact
retained constraint, and has the existing value and first-order bounds. -/
theorem retained_critical_supported_transform_chart (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg[S])
    (D : Forms[S] → retainedLayerBonds S ΩD → Mat) {Bd θ c₄ κ κ' C₅ ρ : ℝ} :
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let T (A : Forms[S]) := A - H (D A)
    let r := retainedLinearisingRadius S.L c₄ κ κ' Bd
    ρ ≤ r →
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D → RetainedLinearisingPairAt ΩD U H Bd θ c₄ κ κ' D →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) →
    (∀ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) → landauValueNorm (S := S) (fun _ => 1) (-1) A < ρ →
      ∀ c, D A c ∈ G.lie) →
    ∀ A : Forms[S], IsSupportedRealForm S G (S.ef ⁻¹' ΩD) A → landauValueNorm (fun _ => 1) (-1) A < ρ →
      IsSupportedRealForm S G (S.ef ⁻¹' ΩD) (T A) ∧
      retainedLinearisingConstraint ΩD U (T A) = retainedLinearisingAverage ΩD U A ∧
      landauValueNorm (fun _ => 1) (-1) (T A) ≤ 3*landauValueNorm (fun _ => 1) (-1) A ∧
      landauFieldNorm U (fun _ => 1) (T A - A) ≤ C₅*(landauValueNorm (fun _ => 1) (-1) A)^2 ∧
      AnalyticAt ℂ T A := by
  intro J H T r hρ hLin hPair hH hDreal A hA ha
  have hBase : AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms[S])) = U := by
    have hTrunc : truncD S (S.ef ⁻¹' ΩD) (0 : Forms[S]) = 0 := by
      funext i x
      unfold truncD
      split <;> rfl
    rw [hTrunc,RelativeAverage.moveC_zero]
  have hA' := ha.le.trans hρ
  have hLin' := hLin.2.2.1
  dsimp only at hLin'
  rw [hBase] at hLin'
  obtain ⟨hData,hDiff⟩ := hLin' A (fun μ x => G.lie_subset_lieC (hA.1 μ x)) hA'
  have hAD : AnalyticAt ℂ D A := hPair.analytic A hA'
  have hHD := retainedDivergence_Hpi_supported hG ΩD U J (D A)
  have hSupp := retained_critical_projection_zero_off S hG (S.ef ⁻¹' ΩD) (H (D A)) hHD
  refine ⟨⟨?_,?_⟩,hData,(hPair.transform_bound A hA').2,hDiff,
    analyticAt_id.sub ((H.toContinuousLinearMap.analyticAt (D A)).comp hAD)⟩
  · intro μ x
    change A μ x - H (D A) μ x ∈ G.lie
    rw [sub_eq_add_neg]
    exact hG.add_mem _ (hA.1 μ x) _ (G.neg_mem_lie (hH _ (hDreal A hA.1 ha) μ x))
  · intro μ x hx
    change A μ x - H (D A) μ x = 0
    rw [hA.2 μ x hx,hSupp μ x hx,sub_self]

private theorem supportedTransform_entry_lt (S : SeqDom) (B : Forms[S]) {ρ ε : ℝ}
    (hB : landauValueNorm (S := S) (fun _ => 1) (-1) B < 3*ρ) (hε : 3*ρ ≤ ε)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing S x * ‖B μ x‖ < ε := by
  have h := (landauValue_sample_le (S := S) (fun _ => 1) (-1) B μ x).trans_lt hB
  simpa only [landauSiteWeight,Real.rpow_one,neg_neg,one_mul] using h.trans_le hε

/-- The kernel equation for the actual supported critical field after
linearisation, with the stationary curve supplied by the physical chart. -/
theorem retained_critical_supported_kernel_equation_of_stationarity (S : SeqDom) (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Cfg[S]) (hU : LatticeKappa.IsGField G U) (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (hn : ∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (D : Forms[S] → retainedLayerBonds S ΩD → Mat) {Bd θ c₄ κ κ' C₅ ρ b ε : ℝ}
    (hC₅ : 0 ≤ C₅) :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let T (A : Forms[S]) := A - H (D A)
    let r := retainedLinearisingRadius S.L c₄ κ κ' Bd
    let σ := b+C₅*b^2
    let P := piF1 hG W
    SupportCollar S W → WideDom S W →
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D → RetainedLinearisingPairAt ΩD U H Bd θ c₄ κ κ' D →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) →
    (∀ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) → landauValueNorm (S := S) (fun _ => 1) (-1) A < ρ →
      ∀ c, D A c ∈ G.lie) →
    SupportedConstraintChart hG S W (restrictSupport S W U) ε →
    RetainedFunctionalAtBackground hG ΩD U J r D →
    (∀ A : lieForms (n := SequenceAverages.N0 S) hG, landauValueNorm (S := S) (fun _ => 1) (-1) A.val < ρ →
      AnalyticAt ℂ (fun X : lieForms (n := SequenceAverages.N0 S) hG =>
        retainedPotential hG ΩD U J D X.val) A) →
    b < ρ → ρ ≤ r → 3*ρ ≤ ε →
    (∀ B : Forms[S], landauFieldNorm U (fun _ => 1) B ≤ σ → IsSupportedRealForm S G W B →
      SupportedCriticalField S hG W (restrictSupport S W (AverageHolo.moveC U (aC S • B))) →
      StationaryInSupportedDataFibre S G W
        (restrictSupport S W (constraintChartMove S (supportedConfigValue S W (restrictSupport S W U)) B))) →
    ∀ A : Forms[S], P A = A → (∀ μ x, A μ x ∈ G.lie) → landauFieldNorm U (fun _ => 1) A ≤ b →
      SupportedCriticalField S hG W (restrictSupport S W (AverageHolo.moveC U (aC S • T A))) →
      ∀ δ : Forms[S], (∀ μ x, δ μ x ∈ G.lie) →
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U δ = 0 →
        pairForm1 (aC S) δ (J + (hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG ΩD U J) A +
          retainedPotentialGradient hG (fun X : lieForms (n := SequenceAverages.N0 S) hG =>
            retainedPotential hG ΩD U J D X.val) (retainedLieProjection hG A)) = 0 := by
  intro W J H T r σ P hW hWide hLin hPair hH hDreal hChart hFunc hPot hbρ hρ he hStation A hPA hA hAn hCrit δ hδ hδQ
  have hRM₂ : 2*S.L ≤ S.R*S.L^S.mM := by omega
  have hNorm : landauValueNorm (fun _ => 1) (-1) A ≤ b := (le_max_left _ _).trans hAn
  have hAρ := hNorm.trans_lt hbρ
  have hAS : IsSupportedRealForm S G W A := ⟨hA,retained_critical_projection_zero_off S hG W A hPA⟩
  have hδS := retained_supported_kernel_form S G W hW U δ hδ hδQ
  let Aₗ : lieForms (n := SequenceAverages.N0 S) hG := ⟨A,fun μ x => G.lie_subset_lieC (hA μ x)⟩
  let δₗ : lieForms (n := SequenceAverages.N0 S) hG := ⟨δ,fun μ x => G.lie_subset_lieC (hδ μ x)⟩
  have hProps := retained_critical_supported_transform_chart S hG ΩD U D hρ hLin hPair hH hDreal
  obtain ⟨hTreal,_,_,hTD,hTan⟩ := hProps A hAS hAρ
  have hTbound : landauFieldNorm U (fun _ => 1) (T A) ≤ σ := by
    have hAB := (landauFieldNorm_add_le U _ (fun _ => zero_le_one) A (T A - A)).trans
      (add_le_add hAn (hTD.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) A) hNorm 2) hC₅)))
    rw [add_comm A,sub_add_cancel] at hAB
    exact hAB
  have hStat := hStation (T A) hTbound hTreal hCrit
  have hQδ : retainedLinearisingAverage ΩD U δ = 0 := by
    change retainedLayerRestrictL ΩD (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U δ) = 0
    rw [hδQ,map_zero]
  have hPδ : P δ = δ := by
    funext μ x
    change (bondsOf W μ).indicator (fun y => piProj hG (δ μ y)) x = δ μ x
    by_cases hx : x ∈ bondsOf W μ
    · rw [Set.indicator_of_mem hx,proj_of_mem hG (G.lie_subset_lieC (hδ μ x))]
    · rw [Set.indicator_of_notMem hx,hδS.2 μ x hx]
  let Δ := hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG ΩD U J
  have hSym : pairForm1 (aC S) A (Δ δ) = pairForm1 (aC S) δ (Δ A) := by
    dsimp only [Δ]
    simp only [LinearMap.sub_apply,map_sub]
    rw [pairForm1_symm _ A (hessLin _ _ _ _ δ),
      hess_symm S hG (retainedFunctionalData ΩD U J) δ A hPδ hPA,
      pairForm1_symm _ A (dirichletDelta2 hG ΩD U J δ),dirichletDelta2,symOp_symm (pairForm1_symm _)]
  have hSmallTransform (B : Forms[S]) (hB : IsSupportedRealForm S G W B)
      (hv : landauValueNorm (S := S) (fun _ => 1) (-1) B < ρ) :
      IsSupportedRealForm S G W (T B) ∧ (∀ μ x, vectorBlockSpacing S x * ‖T B μ x‖ < ε) ∧
        retainedLinearisingConstraint ΩD U (T B) = retainedLinearisingAverage ΩD U B := by
    obtain ⟨hReal,hData,hVal,_,_⟩ := hProps B hB hv
    have hV : landauValueNorm (S := S) (fun _ => 1) (-1) (T B) < 3*ρ :=
      hVal.trans_lt (mul_lt_mul_of_pos_left hv (by norm_num))
    exact ⟨hReal,supportedTransform_entry_lt S (T B) hV he,hData⟩
  have hN : AnalyticAt ℂ (fun X : lieForms (n := SequenceAverages.N0 S) hG =>
      retainedPotential hG ΩD U J D X.val) Aₗ := hPot Aₗ hAρ
  rw [show retainedLieProjection hG A = Aₗ from retainedLieProjection_self hG Aₗ]
  with_reducible
    exact retained_critical_supported_kernel_variation S hG ΩD U hU hρ D Aₗ δₗ hRM₂ hn hW hWide
      hAS hδS hQδ hAρ hChart hTan hSmallTransform hStat hFunc hN hSym

/-- The kernel equation for the actual supported critical field after
linearisation, with the stationary curve supplied by the physical chart. -/
theorem retained_critical_supported_kernel_equation (S : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Cfg[S]) (hU : LatticeKappa.IsGField G U) (hL : 3 ≤ S.L) (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (hn : ∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (D : Forms[S] → retainedLayerBonds S ΩD → Mat) {Bd θ c₄ κ κ' C₅ ρ b ε α : ℝ}
    (hC₅ : 0 ≤ C₅) (hα : 0 ≤ α) (hαsmall : Real.sqrt N*α ≤ 1/512) :
    ∃ η : ℝ, 0 < η ∧
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let T (A : Forms[S]) := A - H (D A)
    let r := retainedLinearisingRadius S.L c₄ κ κ' Bd
    let σ := b+C₅*b^2
    let P := piF1 hG W
    SupportCollar S W → WideDom S W →
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D → RetainedLinearisingPairAt ΩD U H Bd θ c₄ κ κ' D →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) →
    (∀ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) → landauValueNorm (S := S) (fun _ => 1) (-1) A < ρ →
      ∀ c, D A c ∈ G.lie) →
    (∀ j ≤ S.k, BlockHolonomies.PlaqBoundHS U (S.toDomSeq.Ω j ∩ W)
      (α*(a0 S / sp S.L S.k j)^2)) →
    SupportedConstraintChart hG S W (restrictSupport S W U) ε →
    RetainedFunctionalAtBackground hG ΩD U J r D →
    (∀ A : lieForms (n := SequenceAverages.N0 S) hG, landauValueNorm (S := S) (fun _ => 1) (-1) A.val < ρ →
      AnalyticAt ℂ (fun X : lieForms (n := SequenceAverages.N0 S) hG =>
        retainedPotential hG ΩD U J D X.val) A) →
    b < ρ → ρ ≤ r → 3*ρ ≤ ε → σ < ε → (S.L : ℝ)^2*σ ≤ 1/512 →
    Real.sqrt N*α+10*((S.L : ℝ)^2*σ) ≤ η →
    ∀ A : Forms[S], P A = A → (∀ μ x, A μ x ∈ G.lie) → landauFieldNorm U (fun _ => 1) A ≤ b →
      SupportedCriticalField S hG W (restrictSupport S W (AverageHolo.moveC U (aC S • T A))) →
      ∀ δ : Forms[S], (∀ μ x, δ μ x ∈ G.lie) →
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U δ = 0 →
        pairForm1 (aC S) δ (J + (hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG ΩD U J) A +
          retainedPotentialGradient hG (fun X : lieForms (n := SequenceAverages.N0 S) hG =>
            retainedPotential hG ΩD U J D X.val) (retainedLieProjection hG A)) = 0 := by
  obtain ⟨η,hη,hStation⟩ := retained_critical_supported_chart_stationarity G hG hGc hconn S.L hL
  refine ⟨η,hη,?_⟩
  intro W J H T r σ P hW hWide hLin hPair hH hDreal hP hChart hFunc hPot hbρ hρ he hσε hσsmall hFieldSmall
  have hStation' (B : Forms[S]) (hB : landauFieldNorm U (fun _ => 1) B ≤ σ)
      (hReal : IsSupportedRealForm S G W B) (hCrit : SupportedCriticalField S hG W
        (restrictSupport S W (AverageHolo.moveC U (aC S • B)))) :
      StationaryInSupportedDataFibre S G W
        (restrictSupport S W (constraintChartMove S (supportedConfigValue S W (restrictSupport S W U)) B)) := by
    have hσ : 0 ≤ σ := (landauFieldNorm_nonneg U (fun _ => 1) (fun _ => zero_le_one) B).trans hB
    exact hStation S rfl hRM W hW U hU B α σ ε hα hσ hαsmall hσsmall hFieldSmall hP hB hσε hReal hChart hCrit
  with_reducible
    exact retained_critical_supported_kernel_equation_of_stationarity S hG ΩD U hU hRM hn D hC₅
      hW hWide hLin hPair hH hDreal hChart hFunc hPot hbρ hρ he hStation'

end

end CoreLean.RetainedVariational
