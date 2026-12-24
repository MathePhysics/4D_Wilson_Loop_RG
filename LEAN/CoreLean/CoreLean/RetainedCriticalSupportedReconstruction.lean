module

public import CoreLean.RetainedCriticalCurrentContinuation
public import CoreLean.RetainedCriticalSupportedCharts
public import CoreLean.RetainedCriticalSupportedLandau
public import CoreLean.RetainedCriticalZero
public import CoreLean.RetainedMinimalOrbitUniqueness

@[expose] public section

/-! The real first reconstruction and its comparison with the second fixed map. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete ConcretePairing
  RetainedGauge BlockFormDirichlet WalkLocal SFBounds Set CompressedInverse Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section
variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- The compression used by the second equation gives exactly the gauge
condition of the supported affine slice. -/
theorem retained_critical_supported_gauge_eq (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (A : Forms) (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
    (RsD S hG (fun _ => True) LogU U 1 (S.ef ⁻¹' ΩD) ∘ₗ retainedFluctuationDs hG ΩD U) A =
      retainedFunctionalGauge hG ΩD U A := by
  unfold retainedFluctuationDs retainedFunctionalGauge
  simp only [LinearMap.comp_apply,hA,retainedFluctuation_RsD_piF0]

/-- The supported first fixed centre reconstructs a real, supported
Landau field with the actual nonlinear retained data. -/
theorem retained_critical_supported_first_data (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (D : Forms → Rows[ΩD]) (b : Rows[ΩD]) (B : Forms)
    {r θ C₅ a₄ : ℝ} (hB : B ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b)
    (hSize : landauValueNorm (fun _ => 1) (-1) B ≤ r) :
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let A := B - H (D B)
    let W := S.ef ⁻¹' ΩD
    let P := piF1 hG W
    let K := retainedFunctionalGauge hG ΩD U
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) →
    (∀ c, D B c ∈ G.lie) → K ∘ₗ H = 0 →
    P A = A ∧ IsSupportedRealForm S G W A ∧
      (RsD S hG (fun _ => True) LogU U 1 W ∘ₗ retainedFluctuationDs hG ΩD U) A = 0 ∧
      retainedLinearisingConstraint ΩD U A = b := by
  intro J H A W P K hLin hH hD hKH
  have hPH : P (H (D B)) = H (D B) := retainedDivergence_Hpi_supported hG ΩD U J (D B)
  have hPA : P A = A := by dsimp only [A]; rw [map_sub,hB.2.1,hPH]
  have hAr (μ : Fin 4) (x : Fine) : A μ x ∈ G.lie := by
    change B μ x - H (D B) μ x ∈ G.lie
    rw [sub_eq_add_neg]
    exact hG.add_mem _ (hB.1 μ x) _ (G.neg_mem_lie (hH _ hD μ x))
  have hKA : K A = 0 := by
    have h := LinearMap.congr_fun hKH (D B)
    change K (H (D B)) = 0 at h
    dsimp only [A]
    rw [map_sub,hB.2.2.2.1,h,sub_self]
  have hComp := retained_critical_supported_gauge_eq hG ΩD U A hPA
  refine ⟨hPA,⟨hAr,retained_critical_projection_zero_off S hG W A hPA⟩,hComp.trans hKA,?_⟩
  have hMove : AverageHolo.moveC U (truncD S W (0 : Forms)) = U := by
    have hz : truncD S W (0 : Forms) = 0 := by
      funext μ x
      unfold truncD
      split <;> rfl
    rw [hz,RelativeAverage.moveC_zero]
  have hAt := hLin.2.2.1
  dsimp only at hAt
  rw [hMove] at hAt
  exact ((hAt B (fun μ x => G.lie_subset_lieC (hB.1 μ x)) hSize).1).trans hB.2.2.1

/-- A local supported Landau comparison turns the first reconstruction into
the physical critical field, and the converse identifies the two fixed reconstructions. -/
theorem retained_critical_supported_first_identification (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (D : Forms → Rows[ΩD]) (F₀ F₁ : Lie[hG] → Forms) (b : Rows[ΩD])
    {a₅ : ℝ} :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let H₀ := dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD
    let H₁ := dirichletH1 hG ΩD U J ∘ₗ retainedLayerExtendL ΩD
    let A₀ := retainedDivergenceFixedSolution hG ΩD U J D F₀ H₀
    let A₁ := retainedDivergenceFixedSolution hG ΩD U J D F₁ H₁
    let M (A : Forms) := restrictSupport S W (AverageHolo.moveC U (aC S • A))
    let P := piF1 hG W
    let K := RsD S hG (fun _ => True) LogU U 1 W ∘ₗ retainedFluctuationDs hG ΩD U
    let Q := retainedLinearisingConstraint ΩD U
    let n := landauFieldNorm U (fun _ => 1)
    (∀ A : Forms, P A = A → (∀ μ x, A μ x ∈ G.lie) → K A = 0 → n A ≤ a₅ →
      SupportedCriticalField S hG W (M A) → A = A₀ (Q A)) →
    (StationaryInSupportedDataFibre S G W (M (A₁ b)) → SupportedCriticalField S hG W (M (A₁ b))) →
    (∀ᶠ V in 𝓝[SupportedDataFibre S W (layerData S (supportedConfigValue S W (M (A₁ b))))] (M (A₁ b)),
      (∀ c, V c ∈ G.carrier) → supportAction S W (M (A₁ b)) ≤ supportAction S W V) →
    P (A₁ b) = A₁ b → (∀ μ x, A₁ b μ x ∈ G.lie) → K (A₁ b) = 0 →
    Q (A₁ b) = b → n (A₁ b) ≤ a₅ →
    A₀ b = A₁ b ∧ P (A₀ b) = A₀ b ∧ IsSupportedRealForm S G W (A₀ b) ∧
      K (A₀ b) = 0 ∧ Q (A₀ b) = b ∧ SupportedCriticalField S hG W (M (A₀ b)) := by
  intro W J H₀ H₁ A₀ A₁ M P K Q n hCon hStat hComp hP hR hK hQ hn
  have hCrit := hStat (retained_critical_supported_stationary_of_local_comparison W (M (A₁ b)) hComp)
  have he : A₁ b = A₀ b := (hCon (A₁ b) hP hR hK hn hCrit).trans (congrArg A₀ hQ)
  refine ⟨he.symm,?_⟩
  rw [← he]
  exact ⟨hP,⟨hR,retained_critical_projection_zero_off S hG W (A₁ b) hP⟩,hK,hQ,hCrit⟩

/-- At zero data change, the actual supported critical slice compares
the physical field with every sufficiently small supported Landau representative. -/
theorem retained_critical_supported_same_fibre_comparison_with_equality (hG : G.LieInput) (ΩD : Set Torus)
    (U V : Cfg) (hU : LatticeKappa.IsGField G U)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hCollar : SupportCollar S (S.ef ⁻¹' ΩD))
    (D : Forms → Rows[ΩD]) {r θ C₅ a₄ ε B₂ : ℝ} (ha : 0 ≤ a₄) (hr : 2*a₄ < r)
    (hBudget : B₂*ε ≤ a₄/4) (hSize : 0 ≤ B₂*ε)
    (hV : RetainedPlaquetteLandauSupportedAt hG ΩD U V ε B₂)
    (hData : layerData S V = layerData S U) :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let K := retainedFunctionalGauge hG ΩD U
    let E (A : Forms) := (action (AverageHolo.moveC U (aC S • (A-H (D A))))).re
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D → D 0 = 0 →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) → K ∘ₗ H = 0 →
    (∀ A : Forms, piF1 hG W A = A → (∀ μ x, A μ x ∈ G.lie) →
      landauValueNorm (fun _ => 1) (-1) A ≤ B₂*ε → ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie) →
    (∀ X ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ 0, X ≠ 0 → E 0 < E X) →
    supportAction S W (restrictSupport S W U) ≤ supportAction S W (restrictSupport S W V) ∧
    (supportAction S W (restrictSupport S W U) = supportAction S W (restrictSupport S W V) →
      ∃ u : Fine → Matˣ, (∀ x, u x ∈ G.carrier) ∧ RetainedGauge.Admissible S .mean U u ∧
        restrictSupport S W (V.gauge (fun x => (u x)⁻¹)) = restrictSupport S W U) := by
  intro W J H K E hLin hD hH hKH hReal hMin
  obtain ⟨Y,u,hPY,hYr,hKY,hYn,hYData,hAct,hu,hAdm,hRep⟩ :=
    retained_critical_supported_landau_representative_with_gauge hG ΩD hWide U V hU hSize hV
  have hQY : retainedLinearisingConstraint ΩD U Y = 0 := by
    funext c
    rw [hYData,hData,minimal_orbit_constraint_self]
    rfl
  have hZeroT : (0 : Forms) - H (D 0) = 0 := by rw [hD,map_zero,sub_zero]
  have hA : IsSupportedRealForm S G W (0 - H (D 0)) := by
    rw [hZeroT]
    exact ⟨fun _ _ => G.zero_mem_lie,fun _ _ _ => rfl⟩
  have hZeroQ : retainedLinearisingConstraint ΩD U (0 - H (D 0)) = 0 := by
    rw [hZeroT]
    funext c
    exact congrFun (relativeAverage_zero S U) c.val
  have hn₀ : landauFieldNorm U (fun _ => 1)
      (dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD (0 : Rows[ΩD]))) ≤ a₄/2 := by
    rw [map_zero,map_zero]
    have hn : landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) = 0 := by
      rw [← retainedDivergenceFixedFieldEquiv_norm hG U,
        (retainedDivergenceFixedFieldEquiv hG U).map_zero,norm_zero]
    exact hn.trans_le (div_nonneg ha (by norm_num))
  let M (A : Forms) := supportAction S W (restrictSupport S W (AverageHolo.moveC U (aC S • A)))
  have hYR := hReal Y hPY hYr ((le_max_left _ _).trans hYn)
  have hComp : M (0 - H (D 0)) ≤ M Y ∧
      (M (0 - H (D 0)) = M Y → Y = 0 - H (D 0)) := by
    with_reducible
      exact retained_critical_supported_compare_landau_field hG ΩD U D 0 0 Y (θ := θ) (C₅ := C₅)
        hr hCollar hLin hA hZeroQ hPY hYr hKY hQY (hYn.trans hBudget) hn₀ hH
        hYR hKH hMin
  have hBase : M (0 - H (D 0)) = supportAction S W (restrictSupport S W U) := by
    rw [hZeroT]
    simp only [M, smul_zero, RelativeAverage.moveC_zero]
  have hCompAct : M Y = supportAction S W (restrictSupport S W V) := hAct.symm
  rw [hBase, hCompAct] at hComp
  refine ⟨hComp.1, fun hEq => ⟨u, hu, hAdm, ?_⟩⟩
  have hY : Y = 0 := (hComp.2 hEq).trans hZeroT
  rwa [hY, smul_zero, RelativeAverage.moveC_zero] at hRep
theorem retained_critical_supported_same_fibre_comparison (hG : G.LieInput) (ΩD : Set Torus)
    (U V : Cfg) (hU : LatticeKappa.IsGField G U)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hCollar : SupportCollar S (S.ef ⁻¹' ΩD))
    (D : Forms → Rows[ΩD]) {r θ C₅ a₄ ε B₂ : ℝ} (ha : 0 ≤ a₄) (hr : 2*a₄ < r)
    (hBudget : B₂*ε ≤ a₄/4) (hSize : 0 ≤ B₂*ε)
    (hV : RetainedPlaquetteLandauSupportedAt hG ΩD U V ε B₂)
    (hData : layerData S V = layerData S U) :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let K := retainedFunctionalGauge hG ΩD U
    let E (A : Forms) := (action (AverageHolo.moveC U (aC S • (A-H (D A))))).re
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D → D 0 = 0 →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) → K ∘ₗ H = 0 →
    (∀ A : Forms, piF1 hG W A = A → (∀ μ x, A μ x ∈ G.lie) →
      landauValueNorm (fun _ => 1) (-1) A ≤ a₄/4 → ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie) →
    (∀ X ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ 0, X ≠ 0 → E 0 < E X) →
    supportAction S W (restrictSupport S W U) ≤ supportAction S W (restrictSupport S W V) := by
  intro W J H K E hLin hD hH hKH hReal hMin
  exact (retained_critical_supported_same_fibre_comparison_with_equality hG ΩD U V hU hWide hCollar D
    ha hr hBudget hSize hV hData hLin hD hH hKH (fun A hPA hAr hAn => hReal A hPA hAr (hAn.trans hBudget)) hMin).1

end

end CoreLean.RetainedVariational
