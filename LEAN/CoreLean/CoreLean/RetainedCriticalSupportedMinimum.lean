module

public import CoreLean.RetainedCriticalSupportedSlice

@[expose] public section

/-! The real first fixed point and physical comparison on the supported slice. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete ConcretePairing
  RetainedGauge BlockFormDirichlet WalkLocal SFBounds Set CompressedInverse Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section
variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "⟪" A ", " B "⟫" => pairForm1 (aC S) A B

/-- The real affine slice has its unique minimum at the first physical fixed solution. -/
theorem retained_critical_supported_slice_minimum (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set Torus) (U : Cfg) (D : Forms → Rows[ΩD]) (F₁ : Lie[hG] → Forms)
    (b : Rows[ΩD]) {a₃ a₄ : ℝ} (ha₄ : 0 < a₄) (hr : 2*a₄ < a₃)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hUnits : RetainedPropagatorInvertible hG ΩD U) :
    let J := current (aC S) hG U
    let P₀ := piF1 hG (S.ef ⁻¹' ΩD)
    let F := dirichletG1 hG ΩD U J
    let C := retainedFluctuationCovariance hG ΩD U J
    let P := retainedFluctuationProjection hG ΩD U J
    let T := retainedFluctuationFinePrecision hG ΩD U J
    let H := retainedLinearisingHpi hG ΩD U J
    let B := dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)
    let A := F₁ (retainedLieProjection hG B)+B
    let f (X : Lie[hG]) := retainedPotentialPi hG ΩD U J D X.val
    let E (X : Forms) := (action (AverageHolo.moveC U (aC S • (X-H (D X))))).re
    IsUnit (ckern P₀ (dirichletG1Operator hG ΩD U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG U F)) →
    C = P ∘ₗ F →
    (∀ Z : retainedRealFluctuations hG ΩD U, P Z.val = Z.val) →
    (∀ Z ∈ retainedRealForms hG ΩD, C Z ∈ retainedRealFluctuations hG ΩD U) →
    (∀ Z : Forms, P₀ Z = Z → (∀ μ x, Z μ x ∈ G.lie) → ∀ μ x, T Z μ x ∈ G.lie) →
    (∀ Z : Forms, P₀ Z = Z → (∀ μ x, Z μ x ∈ G.lie) → Z ≠ 0 → 0 < (⟪F Z,Z⟫).re) →
    RetainedFunctionalAtBackground hG ΩD U J a₃ D → RetainedPotentialProperties hG a₃ f →
    (∀ μ x, J μ x ∈ G.lie) →
    (∀ Z : Lie[hG], (∀ μ x, Z.val μ x ∈ G.lie) →
      landauValueNorm (fun _ => 1) (-1) Z.val < a₃ → ∀ μ x, retainedPotentialGradient hG f Z μ x ∈ G.lie) →
    (∀ Z : Forms, (∀ μ x, Z μ x ∈ G.lie) →
      ∀ c : retainedLayerBonds S ΩD, retainedLinearisingAverage ΩD U Z c ∈ G.lieC) →
    P₀ B = B → (∀ μ x, B μ x ∈ G.lie) → retainedLinearisingAverage ΩD U B = b →
    retainedFunctionalGauge hG ΩD U B = 0 → landauFieldNorm U (fun _ => 1) B ≤ a₄ →
    (∀ Z : Lie[hG], landauFieldNorm U (fun _ => 1) Z.val ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG ΩD U J D Z) (F₁ Z)) →
    A ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b ∧
      ∀ X ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b, X ≠ A → E A < E X := by
  intro J P₀ F C P T H B A f E hFine hLayer hCF hP hC hTreal hFpos hFunc hPot hJr hNπ hQr
    hPB hBr hQB hKB hBn hFixed
  let Bₗ := retainedLieProjection hG B
  let W := F₁ Bₗ
  have hBl : Bₗ.val = B := by
    let Z : Lie[hG] := ⟨B,fun μ x => G.lie_subset_lieC (hBr μ x)⟩
    exact congrArg Subtype.val (retainedLieProjection_self hG Z)
  have hBln : landauFieldNorm U (fun _ => 1) Bₗ.val ≤ a₄ := by rwa [hBl]
  have hW := hFixed Bₗ hBln
  have hMem : A ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b :=
    retained_critical_supported_slice_center_mem hG hGc ΩD U D b W ha₄.le hr hPB hBr hQB hKB hBn
      hCF hC hJr hNπ hQr hW
  refine ⟨hMem,?_⟩
  have hSym := retainedFluctuationFinePrecision_symm hG ΩD U J hUnits hFine
  have hSta (Z : retainedRealFluctuations hG ΩD U) (hQ : Q[U] Z.val = 0) :
      ⟪Z.val,J+T A+retainedPotentialGradient hG f (retainedLieProjection hG A)⟫ = 0 := by
    have hPZ : P₀ Z.val = Z.val := Z.property.1.1.1
    with_reducible
      exact retained_critical_supported_slice_source hG ΩD U hUnits D b W (a₄ := a₄) hPB hW hFine hLayer hCF
        Z.val hPZ hQ (hP Z)
  have hPos (X : Lie[hG]) (hX : X.val ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b)
      (Z : retainedRealFluctuations hG ΩD U) (hne : Z ≠ 0) :
      0 < retainedCriticalSliceHessianOn hG ΩD U f X Z Z := by
    have hXB : landauFieldNorm U (fun _ => 1) (X.val-Bₗ.val) ≤ a₄ := by
      rw [hBl]
      exact hX.2.2.2.2
    have hXr : ∀ μ x, X.val μ x ∈ G.lie := hX.1
    with_reducible
      exact retainedCritical_slice_hessian_pos_on_domain hG hGc ΩD U D F₁ ha₄ hr hUnits
        Bₗ X hXr hBln hXB hFine hLayer hCF hP hC hTreal hFpos hFixed hPot hNπ Z hne
  with_reducible
    exact retained_critical_supported_slice_strict_comparison hG ΩD U D b A hr hRM hWide hMem hBn
      hSym hFunc hPot hSta hPos

/-- A small supported Landau competitor with the specified nonlinear data lifts into the real slice. -/
theorem retained_critical_supported_slice_lift (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (D : Forms → Rows[ΩD]) (b : Rows[ΩD]) (Y : Forms)
    {r θ C₅ a₄ : ℝ} (hr : 2*a₄ < r) :
    let J := current (aC S) hG U
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let H := retainedLinearisingHpi hG ΩD U J
    let K := retainedFunctionalGauge hG ΩD U
    let B := dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)
    let n := landauFieldNorm U (fun _ => 1)
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D →
    P Y = Y → (∀ μ x, Y μ x ∈ G.lie) → K Y = 0 →
    retainedLinearisingConstraint ΩD U Y = b → n Y ≤ a₄/4 → n B ≤ a₄/2 →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) →
    (∀ c, retainedConstraintRemainder ΩD U Y c ∈ G.lie) →
    K ∘ₗ H = 0 →
    ∃ X ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b, X-H (D X) = Y := by
  intro J P H K B n hLin hPY hYr hKY hQY hYn hBn hH hRY hKH
  have hn : 0 ≤ n Y := landauFieldNorm_nonneg U (fun _ => 1) (fun _ => zero_le_one) Y
  have hYv : landauValueNorm (fun _ => 1) (-1) Y ≤ r/4 :=
    (le_max_left _ _).trans (hYn.trans (by linarith only [hr,hYn,hn]))
  obtain ⟨X,hPX,hXr,hTX,hKX,hQX,_,hXn⟩ :=
    retained_critical_real_preimage_on_domain S hG ΩD U D Y hLin hPY hYr hKY hYv hH hRY hKH
  have hSize : n (X-B) ≤ a₄ := by
    have hSum := landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) X (-B)
    have hNeg : n (-B) ≤ n B := by
      have h := landauFieldNorm_smul_le U (fun _ => 1) (-1 : ℂ) B
      simpa only [neg_smul,one_smul,norm_neg,norm_one,one_mul] using h
    change n (X + -B) ≤ n X + n (-B) at hSum
    rw [← sub_eq_add_neg] at hSum
    exact hSum.trans (by linarith only [hXn,hYn,hBn,hNeg])
  exact ⟨X,⟨hXr,hPX,hQX.trans hQY,hKX,hSize⟩,hTX⟩

/-- On a supported fibre the action difference of two small moves agrees with the ambient one. -/
theorem retained_critical_supported_action_comparison (ΩD : Set Torus)
    (U : Cfg) (A Y : Forms) (hCollar : SupportCollar S (S.ef ⁻¹' ΩD))
    (hA : IsSupportedRealForm S G (S.ef ⁻¹' ΩD) A)
    (hY : IsSupportedRealForm S G (S.ef ⁻¹' ΩD) Y)
    (hData : retainedLinearisingConstraint ΩD U A = retainedLinearisingConstraint ΩD U Y) :
    let UA := AverageHolo.moveC U (aC S • A)
    let UY := AverageHolo.moveC U (aC S • Y)
    let W := S.ef ⁻¹' ΩD
    (action UY).re - (action UA).re =
      supportAction S W (restrictSupport S W UY) - supportAction S W (restrictSupport S W UA) := by
  intro UA UY W
  have he (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) :
      relativeAverage S U A c = relativeAverage S U Y c :=
    congrFun hData ⟨c,⟨Set.image_preimage_subset _ _ hc.1,Set.image_preimage_subset _ _ hc.2⟩⟩
  have hlinks (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : (μ,x) ∉ supportInteriorBonds S) :
      UY μ x = UA μ x := by
    have hAY := supported_relative_average_eq_off_active S G W U A Y hA hY he μ x hx
    simp only [UA,UY,AverageHolo.moveC,Pi.smul_apply,hAY]
  have hoff := supportAction_offset_of_eq_off_active S hCollar UA UY hlinks
  linarith only [hoff]

/-- A small Landau representative in the same supported fibre has action
at least that of the reconstructed first centre. Equality determines the representative. -/
theorem retained_critical_supported_compare_landau_field (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (D : Forms → Rows[ΩD]) (b : Rows[ΩD]) (X₁ Y : Forms)
    {r θ C₅ a₄ : ℝ} (hr : 2*a₄ < r) (hCollar : SupportCollar S (S.ef ⁻¹' ΩD)) :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let P := piF1 hG W
    let H := retainedLinearisingHpi hG ΩD U J
    let K := retainedFunctionalGauge hG ΩD U
    let B := dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)
    let n := landauFieldNorm U (fun _ => 1)
    let X (A : Forms) := A-H (D A)
    let M (A : Forms) := AverageHolo.moveC U (aC S • A)
    let E (A : Forms) := supportAction S W (restrictSupport S W (M A))
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D →
    IsSupportedRealForm S G W (X X₁) →
    retainedLinearisingConstraint ΩD U (X X₁) = b →
    P Y = Y → (∀ μ x, Y μ x ∈ G.lie) → K Y = 0 →
    retainedLinearisingConstraint ΩD U Y = b → n Y ≤ a₄/4 → n B ≤ a₄/2 →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) →
    (∀ c, retainedConstraintRemainder ΩD U Y c ∈ G.lie) →
    K ∘ₗ H = 0 →
    (∀ Z ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b, Z ≠ X₁ →
      (action (M (X X₁))).re < (action (M (X Z))).re) →
    E (X X₁) ≤ E Y ∧ (E (X X₁) = E Y → Y = X X₁) := by
  intro W J P H K B n X M E hLin hX₁ hQ₁ hPY hYr hKY hQY hYn hBn hH hRY hKH hMin
  obtain ⟨Z,hZ,hXZ⟩ :=
    retained_critical_supported_slice_lift hG ΩD U D b Y hr hLin hPY hYr hKY hQY hYn hBn hH hRY hKH
  have hXs : X Z = Y := hXZ
  by_cases hZ₁ : Z = X₁
  · have hY : Y = X X₁ := hXs.symm.trans (congrArg X hZ₁)
    exact ⟨(congrArg E hY).symm.le,fun _ => hY⟩
  have hY : IsSupportedRealForm S G W Y := ⟨hYr,retained_critical_projection_zero_off S hG W Y hPY⟩
  have hoff : (action (M Y)).re - (action (M (X X₁))).re = E Y-E (X X₁) :=
    retained_critical_supported_action_comparison ΩD U (X X₁) Y hCollar hX₁ hY (hQ₁.trans hQY.symm)
  have hlt : (action (M (X X₁))).re < (action (M Y)).re := by
    have h := hMin Z hZ hZ₁
    rwa [hXs] at h
  have hE : E (X X₁) < E Y := by linarith only [hoff,hlt]
  exact ⟨hE.le,fun he => (hE.ne he).elim⟩

/-- Local supported action comparison implies stationarity on every real curve of the fibre. -/
theorem retained_critical_supported_stationary_of_local_comparison
    (W : Set (Site (SequenceAverages.N0 S))) (U : SupportedConfig S W N)
    (hMin : ∀ᶠ V in 𝓝[SupportedDataFibre S W (layerData S (supportedConfigValue S W U))] U,
      (∀ b, V b ∈ G.carrier) → supportAction S W U ≤ supportAction S W V) :
    StationaryInSupportedDataFibre S G W U := by
  classical
  intro γ hγ₀ hγ hFibre
  have hCont : ContinuousAt γ 0 := by
    rw [continuousAt_pi]
    intro b
    change ContinuousAt (fun t => γ t b) 0
    exact continuousAt_link_of_entries (fun t => γ t b) (hγ b).continuousAt
  have hT : Tendsto γ (𝓝 0) (𝓝[SupportedDataFibre S W (layerData S (supportedConfigValue S W U))] U) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ₀ ▸ hCont.tendsto,hFibre.mono fun _ h => h.2⟩
  have hLocal : IsLocalMin (fun t => supportAction S W (γ t)) 0 := by
    filter_upwards [hT.eventually hMin,hFibre] with t ht hft
    change supportAction S W (γ 0) ≤ supportAction S W (γ t)
    rw [hγ₀]
    exact ht hft.1
  exact hLocal.deriv_eq_zero

/-- At zero layer data the physical first fixed point vanishes when the
supported covariance kills the reference current. -/
theorem retained_critical_supported_first_zero (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (D : Forms → Rows[ΩD]) (F₁ : Lie[hG] → Forms)
    {a₄ : ℝ} (ha₄ : 0 ≤ a₄) :
    let J := current (aC S) hG U
    let C := retainedFluctuationCovariance hG ΩD U J
    let H₁ := dirichletH1 hG ΩD U J ∘ₗ retainedLayerExtendL ΩD
    C J = 0 → D 0 = 0 →
    retainedPotentialGradient hG (fun A : Lie[hG] => retainedPotentialPi hG ΩD U J D A.val) 0 = 0 →
    RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG ΩD U J D 0) (F₁ 0) →
    F₁ 0 = 0 ∧ retainedDivergenceFixedSolution hG ΩD U J D F₁ H₁ 0 = 0 := by
  intro J C H₁ hCJ hD hN hFixed
  have hn : landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) = 0 := by
    rw [← retainedDivergenceFixedFieldEquiv_norm hG U,map_zero,norm_zero]
  have hMap : retainedDivergenceFixedMapOne hG ΩD U J D 0 0 = 0 := by
    change -C J - C (retainedPotentialGradient hG
      (fun A : Lie[hG] => retainedPotentialPi hG ΩD U J D A.val) (0+0)) = 0
    rw [add_zero,hCJ,hN,map_zero,neg_zero,sub_zero]
  have hF₁ : F₁ 0 = 0 := (hFixed.2.2.2.2.1 0 (hn.trans_le ha₄) hMap).symm
  refine ⟨hF₁,?_⟩
  unfold retainedDivergenceFixedSolution
  dsimp only
  rw [map_zero,map_zero,hF₁,add_zero,hD,map_zero,sub_zero]

end

end CoreLean.RetainedVariational
