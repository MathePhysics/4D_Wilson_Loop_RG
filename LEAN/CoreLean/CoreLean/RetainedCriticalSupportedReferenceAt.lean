module

public import CoreLean.RetainedCriticalSupportedReferenceConsequences
public import CoreLean.RetainedCriticalRadii
public import CoreLean.RetainedSupportedBackgroundFixedChart

@[expose] public section

/-! Critical reconstruction at the same physical supported reference and fixed-point witnesses. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedGauge BlockFormDirichlet WalkLocal SFBounds Set Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section
variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ => 1) A

/-- The conclusions at the physical reference have one common linearising
map, fixed points, and reconstructed field. -/
theorem retained_critical_supported_at_of_reference_with_reconstructions (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set Torus) (U : Cfg) (p : Forms)
    (hU : LatticeKappa.IsGField G U) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hAlg : RetainedCriticalSupportedOperatorAlgebra hG ΩD U)
    (hWide : S.IsWide ΩD) (hCollar : SupportCollar S (S.ef ⁻¹' ΩD)) (hm : 2 ≤ S.mM)
    (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (hn : ∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hp : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → current (aC S) hG U μ x = p μ x)
    {α α' δ Bg θ Bd κRef γb CT β CQ c₄ κ κ' a₃' a₄ C₄ C₆ r₃ C₂ C₃ C_Q C_Q' : ℝ}
    (hα : 0 ≤ α) (hα' : α' ≤ a₄/C₆) (hBd : 1 ≤ Bd) (hC₆ : 1 ≤ C₆) (ha₄ : 0 < a₄)
    (hθ : 0 < θ) (hθδ : θ ≤ δ/16) (hδ : 0 ≤ δ) (hc₄ : 0 < c₄) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hκeq : κ = (C₂+1)*(S.L : ℝ)^2) (hκ'eq : κ' = (C₃+1)*(S.L : ℝ)*retainedAverageWeightLoss S δ)
    (hRem : RetainedConstraintRemainderAt ΩD U δ c₄ r₃ C₂ C₃ C_Q C_Q')
    (hOp : RetainedDivergenceOperatorsAt hG ΩD U 0 0 0 p δ Bg θ Bd κRef γb CT 0 β ((S.L : ℝ)^3*α) CQ)
    (hF : RetainedDivergenceFixedPointsAt hG ΩD U 0 0 0 p
      β ((S.L : ℝ)^3*α) Bd (θ/2) c₄ κ κ' a₃' a₄ C₄ C₆)
    (hCurrent : (S.L : ℝ)^3*α ≤ a₄/C₆)
    (hAvg : RetainedAverageWeighted S hG U δ CQ)
    (hQreal : ∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie)
    (hQcomplex : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A →
      ∀ c : retainedLayerBonds S ΩD, Qseq S (fun _ => True) logM U A c.val ∈ G.lieC)
    {t ε βN c_ap C_ap η a ρ a₅ B₅ : ℝ} (ht : 0 < t) (htLog : t ≤ Real.log 2)
    (hβ : 0 ≤ βN) (hβc : βN ≤ c_ap) (hβs : (S.L : ℝ)*βN ≤ (2 : ℝ)⁻¹ ^ 14)
    (hNear : RetainedCriticalNearbyChartAt S G U t)
    (hCorrection : 0 < S.k → RetainedLandauCorrectionWithResidualAt S hG ΩD U S.k c_ap C_ap
      (admissibilityRemainder (S.truncate S.k) U) (RetainedGauge.Admissible (S.truncate S.k) .mean U))
    (hChart : SupportedConstraintChart hG S (S.ef ⁻¹' ΩD) (restrictSupport S (S.ef ⁻¹' ΩD) U) ε)
    (hCreal : ∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → v[A] < t →
      ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie)
    (hData : ∀ A A' : Forms, v[A] < t → v[A'] < t →
      layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U A') →
      relativeAverage S U A = relativeAverage S U A') :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let P := piF1 hG W
    let q := 2*retainedAverageWeightLoss S δ
    let r := retainedLinearisingRadius S.L c₄ κ κ' Bd
    let C₅ := (1+κ')*(1+Bd)*(2*κ+18*κ'+72*S.L/c₄)
    let Ψ (A : Forms) := restrictSupport S W (AverageHolo.moveC U (aC S • A))
    2*a₄ < r → t ≤ ε → α ≤ a₅ →
    CriticalRadii (2*Bd) C₆ ((S.L : ℝ)^3) q C₅ r t a₄ (min (a₄/4) βN) η a ρ a₅ →
    (∀ A : Forms, n[U,A] ≤ η → IsSupportedRealForm S G W A →
      SupportedCriticalField S hG W (Ψ A) →
      StationaryInSupportedDataFibre S G W
        (restrictSupport S W (constraintChartMove S (supportedConfigValue S W (restrictSupport S W U)) A))) →
    (∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → v[A] < t → n[U,A] ≤ η →
      (let V := constraintChartMove S U A
       IsLocalMinOn (fun F : Cfg => (action F).re) (DataFibre S G (layerData S V)) V) →
      SupportedCriticalField S hG W (Ψ A)) →
    (∀ (A : Forms) (b : Rows[ΩD]), retainedLinearisingLayerNorm ΩD (fun _ => 1) b ≤ a₅ →
      P A = A → (∀ μ x, A μ x ∈ G.lie) →
      retainedFunctionalGauge hG ΩD U A = 0 → SupportedCriticalField S hG W (Ψ A) →
      n[U,A] ≤ C₆*((S.L : ℝ)^3*α+retainedLinearisingLayerNorm ΩD (fun _ => 1) b) →
      n[U,A] + landauValueNorm (fun _ => 1) (-3) (P (Ds2 (aC S) U (D1 (aC S) U A))) +
        landauValueNorm (fun _ => 1) (-3) (P (fun μ => Lap (aC S) U (A μ))) ≤
        B₅*(α'+retainedLinearisingLayerNorm ΩD (fun _ => 1) b)) →
    α' ≤ a₄/C₆ ∧
    ∃ (D : Forms → Rows[ΩD]) (F₀ F₁ : Lie[hG] → Forms),
      RetainedLinearisingAt hG ΩD U 0 J r (θ/2) C₅ D ∧
      RetainedLinearisingPairAt ΩD U (retainedLinearisingHpi hG ΩD U J) Bd (θ/2) c₄ κ κ' D ∧
      (∀ b : Rows[ΩD], (∀ c, b c ∈ G.lieC) →
        let nb := Bd*retainedLinearisingLayerNorm ΩD (fun _ => 1) b
        n[U,dirichletH0 hG ΩD U (retainedLayerExtendL ΩD b)] ≤ nb ∧
        n[U,dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)] ≤ nb) ∧
      (∀ A : Lie[hG], n[U,A.val] ≤ a₄ →
        RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D A) (F₀ A) ∧
        RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG ΩD U J D A) (F₁ A)) ∧
      RetainedPlaquetteCriticalSupportedConclusion hG ΩD U D F₀ F₁ α' a₅ B₅ ∧
      RetainedSupportedBackgroundFixedChart hG ΩD U Bd (θ/2) c₄ κ κ' a₄ D F₀ ∧
      RetainedSupportedFirstSolutionAnalyticAt hG ΩD U D F₁ Bd a₄ ∧
      RetainedFunctionalAtBackground hG ΩD U J r D ∧
      RetainedPotentialProperties hG r (fun A : Lie[hG] => retainedPotentialPi hG ΩD U J D A.val) ∧
      ∀ A : Lie[hG], n[U,A.val] ≤ a₄ → AnalyticAt ℂ F₁ A ∧
        ∀ᶠ B in nhds A,
          retainedDivergenceFixedMapOne hG ΩD U J D B (retainedLieProjection hG (F₁ B)) = F₁ B := by
  intro W J P q r C₅ Ψ hr htε hαa hRad hStat hCritical hNorms
  have hRM₂ : 2*S.L ≤ S.R*S.L^S.mM := by omega
  have hrm : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hRM₂
  have hWF := (retained_landau_wide_domain_conditions ΩD hWide).1
  have hC₅ : 0 ≤ C₅ := by dsimp only [C₅]; positivity
  have hq : 0 ≤ q := by dsimp only [q,retainedAverageWeightLoss]; positivity
  have hrP : 0 < r := lt_trans (mul_pos (by norm_num) ha₄) hr
  obtain ⟨D,F₀,F₁,hLin,hPair,hFixed,hFixedAn,hReconstruct⟩ :=
    retained_critical_supported_fixed_reference hG ΩD U p hWF hm hrm hp hCurrent hF
  obtain ⟨hHBound,hLift⟩ := retained_critical_supported_lift_bounds hG ΩD U p hWF hm hrm hp hθ.le hBd hOp
  obtain ⟨hFunc,hPot,hPotPi⟩ := retained_critical_functional_and_potentials_on_domain hG ΩD U D hδ hc₄ hC₃
    hκ.le hrP hAlg.units hUc hRem hLin hPair hAlg.currentClauses
  have hθ' : 0 < θ/2 := by positivity
  have hθδ' : θ/2 ≤ δ/8 := by linarith only [hθδ,hδ]
  have hR (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lie) (hv : v[A] < r) : ∀ c, D A c ∈ G.lie :=
    (retained_critical_reference_transform_real_on_domain hG hGc ΩD U D hBd hθ' hθδ'
      hc₄ hC₂ hC₃ hκeq hκ'eq hRem hCreal ht hLin hPair hHBound hAlg.liftPiReal A hA hv).1
  have hC (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lie) (hv : v[A] ≤ a) : ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie := by
    exact hCreal A hA (hv.trans_lt (by linarith only [hRad.converse_ray,hRad.chart,hRad.a_pos]))
  have hQnorm (A : Forms) :
      retainedLinearisingLayerNorm ΩD (fun _ => 1) (retainedLinearisingAverage ΩD U A) ≤ q*v[A] :=
    retained_critical_reference_Q_bound_on_domain hG ΩD U hδ hAvg A
  have hLift₀ (b : Rows[ΩD]) :
      n[U,(dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD) b] ≤
      Bd*retainedLinearisingLayerNorm ΩD (fun _ => 1) b := (hLift b).1
  have hLift₁ (b : Rows[ΩD]) :
      n[U,dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)] ≤
      Bd*retainedLinearisingLayerNorm ΩD (fun _ => 1) b := (hLift b).2
  have hConvRadius : (2+2*q*Bd)*a ≤ a₄ := by
    have hh := hRad.converse_lift
    have hP := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hq) (mul_nonneg (zero_le_one.trans hBd) hRad.a_pos.le)
    nlinarith only [hh,hP]
  have hConv := retained_critical_supported_reference_converse hG ΩD U hU hAlg D F₀ hWF hCollar hRM hn
    (Bd := Bd) (θ := θ/2) (c₄ := c₄) (κ := κ) (κ' := κ') (ρ := ρ) (B_H := Bd) (q := q)
    hC₅ (zero_le_one.trans hBd) hq hRad.a_pos.le hRad.converse_ball hConvRadius hRad.converse_ray
    hRad.linearising_ball (hRad.chart.trans htε) hLin hPair hFunc hPot hR hC hQreal hQcomplex hQnorm
    (fun b _ => hLift₀ b) (fun A hA => (hFixed A hA).1) hChart
    (fun A hA => hStat A (hA.trans hRad.converse_move))
  have hZero := retained_critical_supported_reference_zero hG ΩD U hAlg D F₀ hWide hCollar hRM₂ hrP.le ha₄.le
    hLin hPot hQreal hQcomplex (fun A hA => (hFixed A hA).1)
  have hF₀ : RetainedSupportedBackgroundFixedChart hG ΩD U Bd (θ/2) c₄ κ κ' a₄ D F₀ :=
    ⟨hPair,hLin,fun A hA => (hFixed A hA).1,fun b hb hbn => (hReconstruct b hb hbn).2.2.2.1⟩
  refine ⟨hα',D,F₀,F₁,hLin,hPair,fun b _ => ⟨hLift₀ b,hLift₁ b⟩,hFixed,?_,hF₀,
    fun b hb hbn => (hReconstruct b hb hbn).2.2.2.2,hFunc,hPotPi,hFixedAn⟩
  refine retained_plaquette_critical_supported_conclusion_at hG ΩD U D F₀ F₁ hRad.a5_le ?_ hConv hZero
  intro b hbr hb₅ A
  let nb := retainedLinearisingLayerNorm ΩD (fun _ => 1) b
  let ℓ := dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)
  let X := F₁ (retainedLieProjection hG ℓ)+ℓ
  have hbn : 0 ≤ nb := retainedLinearisingLayerNorm_nonneg ΩD _ (fun _ => zero_le_one) b
  have hB := hRad.estimates α nb hα hαa hbn hb₅
  have hLnb : Bd*nb ≤ a₄/2 := by linarith only [hB.1]
  have hLiftSmall : n[U,ℓ] ≤ a₄/2 := (hLift₁ b).trans hLnb
  have hnb₄ : Bd*nb ≤ a₄ := hLnb.trans (half_le_self ha₄.le)
  have hRec := hReconstruct b (fun c => G.lie_subset_lieC (hbr c)) hnb₄
  have hAn : n[U,A] ≤ C₆*((S.L : ℝ)^3*α+nb) := hRec.2.2.1
  have hAη : n[U,A] ≤ min a η := by
    apply hAn.trans
    have hK : 1 ≤ (S.L : ℝ)^3 := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have hSum : (S.L : ℝ)^3*α+nb ≤ (S.L : ℝ)^3*(α+nb) := by
      rw [mul_add]
      exact add_le_add (le_refl _) (le_mul_of_one_le_left hbn hK)
    exact ((mul_le_mul_of_nonneg_left hSum (zero_le_one.trans hC₆)).trans_eq (by ring)).trans hB.2.2.2.2
  have hAB : n[U,A] < min t (min (a₄/4) βN) := by
    have h := hAn.trans_lt hB.2.2.2.1
    exact lt_min (h.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (h.trans_le (min_le_left _ _))
  have hMin := retained_critical_supported_reference_slice_minimum hG hGc ΩD U D F₁ b hbr hU hAlg
    ha₄ hr hWF hRM₂ hFunc hPotPi hR hQcomplex hQreal (hLiftSmall.trans (half_le_self ha₄.le))
    (fun A hA => (hFixed A hA).2)
  obtain ⟨hPA,hAr,hKA,hQA,hCA⟩ := retained_critical_supported_first_solution_at hG ΩD U D F₁ b
    hr htLog hβ hβc hβs hWF hCollar hRM₂ hNear hCorrection hLin hMin.1 hLiftSmall hAB
    hAlg.liftPiReal (retained_critical_supported_reference_gauge hG ΩD U hAlg).1 hR hCreal hData hMin.2
    (fun hAr hLocal => hCritical A hAr ((le_max_left _ _).trans_lt
      (hAB.trans_le (min_le_left _ _))) (hAη.trans (min_le_right _ _)) hLocal)
  exact ⟨hPA,hAr.1,hKA,hQA,hCA,hAη.trans (min_le_left _ _),hNorms A b hb₅ hPA hAr.1 hKA hCA hAn⟩

/-- The original real critical reconstruction entry at the supported reference. -/
theorem retained_critical_supported_at_of_reference_with_chart (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set Torus) (U : Cfg) (p : Forms)
    (hU : LatticeKappa.IsGField G U) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hAlg : RetainedCriticalSupportedOperatorAlgebra hG ΩD U)
    (hWide : S.IsWide ΩD) (hCollar : SupportCollar S (S.ef ⁻¹' ΩD)) (hm : 2 ≤ S.mM)
    (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (hn : ∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hp : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → current (aC S) hG U μ x = p μ x)
    {α α' δ Bg θ Bd κRef γb CT β CQ c₄ κ κ' a₃' a₄ C₄ C₆ r₃ C₂ C₃ C_Q C_Q' : ℝ}
    (hα : 0 ≤ α) (hα' : α' ≤ a₄/C₆) (hBd : 1 ≤ Bd) (hC₆ : 1 ≤ C₆) (ha₄ : 0 < a₄)
    (hθ : 0 < θ) (hθδ : θ ≤ δ/16) (hδ : 0 ≤ δ) (hc₄ : 0 < c₄) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hκeq : κ = (C₂+1)*(S.L : ℝ)^2) (hκ'eq : κ' = (C₃+1)*(S.L : ℝ)*retainedAverageWeightLoss S δ)
    (hRem : RetainedConstraintRemainderAt ΩD U δ c₄ r₃ C₂ C₃ C_Q C_Q')
    (hOp : RetainedDivergenceOperatorsAt hG ΩD U 0 0 0 p δ Bg θ Bd κRef γb CT 0 β ((S.L : ℝ)^3*α) CQ)
    (hF : RetainedDivergenceFixedPointsAt hG ΩD U 0 0 0 p
      β ((S.L : ℝ)^3*α) Bd (θ/2) c₄ κ κ' a₃' a₄ C₄ C₆)
    (hCurrent : (S.L : ℝ)^3*α ≤ a₄/C₆)
    (hAvg : RetainedAverageWeighted S hG U δ CQ)
    (hQreal : ∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie)
    (hQcomplex : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A →
      ∀ c : retainedLayerBonds S ΩD, Qseq S (fun _ => True) logM U A c.val ∈ G.lieC)
    {t ε βN c_ap C_ap η a ρ a₅ B₅ : ℝ} (ht : 0 < t) (htLog : t ≤ Real.log 2)
    (hβ : 0 ≤ βN) (hβc : βN ≤ c_ap) (hβs : (S.L : ℝ)*βN ≤ (2 : ℝ)⁻¹ ^ 14)
    (hNear : RetainedCriticalNearbyChartAt S G U t)
    (hCorrection : 0 < S.k → RetainedLandauCorrectionWithResidualAt S hG ΩD U S.k c_ap C_ap
      (admissibilityRemainder (S.truncate S.k) U) (RetainedGauge.Admissible (S.truncate S.k) .mean U))
    (hChart : SupportedConstraintChart hG S (S.ef ⁻¹' ΩD) (restrictSupport S (S.ef ⁻¹' ΩD) U) ε)
    (hCreal : ∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → v[A] < t →
      ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie)
    (hData : ∀ A A' : Forms, v[A] < t → v[A'] < t →
      layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U A') →
      relativeAverage S U A = relativeAverage S U A') :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let P := piF1 hG W
    let q := 2*retainedAverageWeightLoss S δ
    let r := retainedLinearisingRadius S.L c₄ κ κ' Bd
    let C₅ := (1+κ')*(1+Bd)*(2*κ+18*κ'+72*S.L/c₄)
    let Ψ (A : Forms) := restrictSupport S W (AverageHolo.moveC U (aC S • A))
    2*a₄ < r → t ≤ ε → α ≤ a₅ →
    CriticalRadii (2*Bd) C₆ ((S.L : ℝ)^3) q C₅ r t a₄ (min (a₄/4) βN) η a ρ a₅ →
    (∀ A : Forms, n[U,A] ≤ η → IsSupportedRealForm S G W A →
      SupportedCriticalField S hG W (Ψ A) →
      StationaryInSupportedDataFibre S G W
        (restrictSupport S W (constraintChartMove S (supportedConfigValue S W (restrictSupport S W U)) A))) →
    (∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → v[A] < t → n[U,A] ≤ η →
      (let V := constraintChartMove S U A
       IsLocalMinOn (fun F : Cfg => (action F).re) (DataFibre S G (layerData S V)) V) →
      SupportedCriticalField S hG W (Ψ A)) →
    (∀ (A : Forms) (b : Rows[ΩD]), retainedLinearisingLayerNorm ΩD (fun _ => 1) b ≤ a₅ →
      P A = A → (∀ μ x, A μ x ∈ G.lie) →
      retainedFunctionalGauge hG ΩD U A = 0 → SupportedCriticalField S hG W (Ψ A) →
      n[U,A] ≤ C₆*((S.L : ℝ)^3*α+retainedLinearisingLayerNorm ΩD (fun _ => 1) b) →
      n[U,A] + landauValueNorm (fun _ => 1) (-3) (P (Ds2 (aC S) U (D1 (aC S) U A))) +
        landauValueNorm (fun _ => 1) (-3) (P (fun μ => Lap (aC S) U (A μ))) ≤
        B₅*(α'+retainedLinearisingLayerNorm ΩD (fun _ => 1) b)) →
    α' ≤ a₄/C₆ ∧
    ∃ (D : Forms → Rows[ΩD]) (F₀ F₁ : Lie[hG] → Forms),
      RetainedLinearisingAt hG ΩD U 0 J r (θ/2) C₅ D ∧
      RetainedLinearisingPairAt ΩD U (retainedLinearisingHpi hG ΩD U J) Bd (θ/2) c₄ κ κ' D ∧
      (∀ b : Rows[ΩD], (∀ c, b c ∈ G.lieC) →
        let nb := Bd*retainedLinearisingLayerNorm ΩD (fun _ => 1) b
        n[U,dirichletH0 hG ΩD U (retainedLayerExtendL ΩD b)] ≤ nb ∧
        n[U,dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)] ≤ nb) ∧
      (∀ A : Lie[hG], n[U,A.val] ≤ a₄ →
        RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D A) (F₀ A) ∧
        RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG ΩD U J D A) (F₁ A)) ∧
      RetainedPlaquetteCriticalSupportedConclusion hG ΩD U D F₀ F₁ α' a₅ B₅ ∧
      RetainedSupportedBackgroundFixedChart hG ΩD U Bd (θ/2) c₄ κ κ' a₄ D F₀ := by
  intro W J P q r C₅ Ψ hr htε hαa hRad hStat hCritical hNorms
  obtain ⟨hSmall,D,F₀,F₁,hLin,hPair,hLift,hFixed,hConclusion,hFixedChart,_⟩ :=
    retained_critical_supported_at_of_reference_with_reconstructions hG hGc ΩD U p hU hUc hAlg hWide hCollar hm hRM hn hp
      hα hα' hBd hC₆ ha₄ hθ hθδ hδ hc₄ hκ hκ' hC₂ hC₃ hκeq hκ'eq hRem hOp hF hCurrent hAvg
      hQreal hQcomplex ht htLog hβ hβc hβs hNear hCorrection hChart hCreal hData
      hr htε hαa hRad hStat hCritical hNorms
  exact ⟨hSmall,D,F₀,F₁,hLin,hPair,hLift,hFixed,hConclusion,hFixedChart⟩

theorem retained_critical_supported_at_of_reference (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set Torus) (U : Cfg) (p : Forms)
    (hU : LatticeKappa.IsGField G U) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hAlg : RetainedCriticalSupportedOperatorAlgebra hG ΩD U)
    (hWide : S.IsWide ΩD) (hCollar : SupportCollar S (S.ef ⁻¹' ΩD)) (hm : 2 ≤ S.mM)
    (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (hn : ∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hp : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → current (aC S) hG U μ x = p μ x)
    {α α' δ Bg θ Bd κRef γb CT β CQ c₄ κ κ' a₃' a₄ C₄ C₆ r₃ C₂ C₃ C_Q C_Q' : ℝ}
    (hα : 0 ≤ α) (hα' : α' ≤ a₄/C₆) (hBd : 1 ≤ Bd) (hC₆ : 1 ≤ C₆) (ha₄ : 0 < a₄)
    (hθ : 0 < θ) (hθδ : θ ≤ δ/16) (hδ : 0 ≤ δ) (hc₄ : 0 < c₄) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hκeq : κ = (C₂+1)*(S.L : ℝ)^2) (hκ'eq : κ' = (C₃+1)*(S.L : ℝ)*retainedAverageWeightLoss S δ)
    (hRem : RetainedConstraintRemainderAt ΩD U δ c₄ r₃ C₂ C₃ C_Q C_Q')
    (hOp : RetainedDivergenceOperatorsAt hG ΩD U 0 0 0 p δ Bg θ Bd κRef γb CT 0 β ((S.L : ℝ)^3*α) CQ)
    (hF : RetainedDivergenceFixedPointsAt hG ΩD U 0 0 0 p
      β ((S.L : ℝ)^3*α) Bd (θ/2) c₄ κ κ' a₃' a₄ C₄ C₆)
    (hCurrent : (S.L : ℝ)^3*α ≤ a₄/C₆)
    (hAvg : RetainedAverageWeighted S hG U δ CQ)
    (hQreal : ∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie)
    (hQcomplex : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A →
      ∀ c : retainedLayerBonds S ΩD, Qseq S (fun _ => True) logM U A c.val ∈ G.lieC)
    {t ε βN c_ap C_ap η a ρ a₅ B₅ : ℝ} (ht : 0 < t) (htLog : t ≤ Real.log 2)
    (hβ : 0 ≤ βN) (hβc : βN ≤ c_ap) (hβs : (S.L : ℝ)*βN ≤ (2 : ℝ)⁻¹ ^ 14)
    (hNear : RetainedCriticalNearbyChartAt S G U t)
    (hCorrection : 0 < S.k → RetainedLandauCorrectionWithResidualAt S hG ΩD U S.k c_ap C_ap
      (admissibilityRemainder (S.truncate S.k) U) (RetainedGauge.Admissible (S.truncate S.k) .mean U))
    (hChart : SupportedConstraintChart hG S (S.ef ⁻¹' ΩD) (restrictSupport S (S.ef ⁻¹' ΩD) U) ε)
    (hCreal : ∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → v[A] < t →
      ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie)
    (hData : ∀ A A' : Forms, v[A] < t → v[A'] < t →
      layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U A') →
      relativeAverage S U A = relativeAverage S U A') :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let P := piF1 hG W
    let q := 2*retainedAverageWeightLoss S δ
    let r := retainedLinearisingRadius S.L c₄ κ κ' Bd
    let C₅ := (1+κ')*(1+Bd)*(2*κ+18*κ'+72*S.L/c₄)
    let Ψ (A : Forms) := restrictSupport S W (AverageHolo.moveC U (aC S • A))
    2*a₄ < r → t ≤ ε → α ≤ a₅ →
    CriticalRadii (2*Bd) C₆ ((S.L : ℝ)^3) q C₅ r t a₄ (min (a₄/4) βN) η a ρ a₅ →
    (∀ A : Forms, n[U,A] ≤ η → IsSupportedRealForm S G W A →
      SupportedCriticalField S hG W (Ψ A) →
      StationaryInSupportedDataFibre S G W
        (restrictSupport S W (constraintChartMove S (supportedConfigValue S W (restrictSupport S W U)) A))) →
    (∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → v[A] < t → n[U,A] ≤ η →
      (let V := constraintChartMove S U A
       IsLocalMinOn (fun F : Cfg => (action F).re) (DataFibre S G (layerData S V)) V) →
      SupportedCriticalField S hG W (Ψ A)) →
    (∀ (A : Forms) (b : Rows[ΩD]), retainedLinearisingLayerNorm ΩD (fun _ => 1) b ≤ a₅ →
      P A = A → (∀ μ x, A μ x ∈ G.lie) →
      retainedFunctionalGauge hG ΩD U A = 0 → SupportedCriticalField S hG W (Ψ A) →
      n[U,A] ≤ C₆*((S.L : ℝ)^3*α+retainedLinearisingLayerNorm ΩD (fun _ => 1) b) →
      n[U,A] + landauValueNorm (fun _ => 1) (-3) (P (Ds2 (aC S) U (D1 (aC S) U A))) +
        landauValueNorm (fun _ => 1) (-3) (P (fun μ => Lap (aC S) U (A μ))) ≤
        B₅*(α'+retainedLinearisingLayerNorm ΩD (fun _ => 1) b)) →
    α' ≤ a₄/C₆ ∧
    ∃ (D : Forms → Rows[ΩD]) (F₀ F₁ : Lie[hG] → Forms),
      RetainedLinearisingAt hG ΩD U 0 J r (θ/2) C₅ D ∧
      RetainedLinearisingPairAt ΩD U (retainedLinearisingHpi hG ΩD U J) Bd (θ/2) c₄ κ κ' D ∧
      (∀ b : Rows[ΩD], (∀ c, b c ∈ G.lieC) →
        let nb := Bd*retainedLinearisingLayerNorm ΩD (fun _ => 1) b
        n[U,dirichletH0 hG ΩD U (retainedLayerExtendL ΩD b)] ≤ nb ∧
        n[U,dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)] ≤ nb) ∧
      (∀ A : Lie[hG], n[U,A.val] ≤ a₄ →
        RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D A) (F₀ A) ∧
        RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG ΩD U J D A) (F₁ A)) ∧
      RetainedPlaquetteCriticalSupportedConclusion hG ΩD U D F₀ F₁ α' a₅ B₅ := by
  intro W J P q r C₅ Ψ hr htε hαa hRad hStat hCritical hNorms
  obtain ⟨hSmall,D,F₀,F₁,hLin,hPair,hLift,hFixed,hConclusion,_⟩ :=
    retained_critical_supported_at_of_reference_with_chart hG hGc ΩD U p hU hUc hAlg hWide hCollar hm hRM hn hp
      hα hα' hBd hC₆ ha₄ hθ hθδ hδ hc₄ hκ hκ' hC₂ hC₃ hκeq hκ'eq hRem hOp hF hCurrent hAvg
      hQreal hQcomplex ht htLog hβ hβc hβs hNear hCorrection hChart hCreal hData
      hr htε hαa hRad hStat hCritical hNorms
  exact ⟨hSmall,D,F₀,F₁,hLin,hPair,hLift,hFixed,hConclusion⟩

end

end CoreLean.RetainedVariational
