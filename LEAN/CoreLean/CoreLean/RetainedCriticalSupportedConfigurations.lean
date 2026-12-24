module

public import CoreLean.RetainedCriticalSupportedNearby

@[expose] public section

/-! The actual two critical reconstructions on a supported Dirichlet domain. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedGauge BlockFormDirichlet WalkLocal SFBounds Set Filter Topology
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
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ => 1) A

/-- The first fixed reconstruction is real and supported with its
prescribed data. The local Landau comparison gives its criticality. -/
theorem retained_critical_supported_first_solution_at (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (D : Forms → Rows[ΩD]) (F₁ : Lie[hG] → Forms) (b : Rows[ΩD])
    {r θ C₅ a₄ t β c_ap C_ap : ℝ} (hr : 2*a₄ < r) (ht : t ≤ Real.log 2)
    (hβ : 0 ≤ β) (hβc : β ≤ c_ap) (hβs : (S.L : ℝ)*β ≤ (2 : ℝ)⁻¹ ^ 14)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hCollar : SupportCollar S (S.ef ⁻¹' ΩD))
    (hRM : 2*S.L ≤ S.R*S.L^S.mM) (hChart : RetainedCriticalNearbyChartAt S G U t)
    (hCorrection : 0 < S.k → RetainedLandauCorrectionWithResidualAt S hG ΩD U S.k c_ap C_ap
      (admissibilityRemainder (S.truncate S.k) U) (RetainedGauge.Admissible (S.truncate S.k) .mean U)) :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let P := piF1 hG W
    let H := retainedLinearisingHpi hG ΩD U J
    let K := retainedFunctionalGauge hG ΩD U
    let B := dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)
    let X₁ := F₁ (retainedLieProjection hG B)+B
    let A₁ := X₁-H (D X₁)
    let T (A : Forms) := A-H (D A)
    let M := constraintChartMove S U A₁
    let E (A : Forms) := (action (AverageHolo.moveC U (aC S • T A))).re
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D →
    X₁ ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b →
    n[U,B] ≤ a₄/2 → n[U,A₁] < min t (min (a₄/4) β) →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) → K ∘ₗ H = 0 →
    (∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → v[A] < r → ∀ c, D A c ∈ G.lie) →
    (∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → v[A] < t → ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie) →
    (∀ A A' : Forms, v[A] < t → v[A'] < t →
      layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U A') →
      relativeAverage S U A = relativeAverage S U A') →
    (∀ Z ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b, Z ≠ X₁ → E X₁ < E Z) →
    ((∀ μ x, A₁ μ x ∈ G.lie) →
      IsLocalMinOn (fun V : Cfg => (action V).re) (DataFibre S G (layerData S M)) M →
      SupportedCriticalField S hG W (restrictSupport S W (AverageHolo.moveC U (aC S • A₁)))) →
    P A₁ = A₁ ∧ IsSupportedRealForm S G W A₁ ∧ K A₁ = 0 ∧
      retainedLinearisingConstraint ΩD U A₁ = b ∧
      SupportedCriticalField S hG W (restrictSupport S W (AverageHolo.moveC U (aC S • A₁))) := by
  intro W J P H K B X₁ A₁ T M E hLin hMem hBn hAn hH hKH hD hR hData hStrict hCritical
  have hB : landauFieldNorm U (fun _ => 1) (X₁-B) ≤ a₄ := hMem.2.2.2.2
  have ha : 0 ≤ a₄ := (landauFieldNorm_nonneg U (fun _ => 1) (fun _ => zero_le_one) (X₁-B)).trans hB
  have hXv : v[X₁] < r := by
    have h := landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) (X₁-B) B
    rw [sub_add_cancel] at h
    exact (le_max_left _ _).trans_lt (h.trans_lt (by linarith only [hB,hBn,hr,ha]))
  have hXr : ∀ μ x, X₁ μ x ∈ G.lie := hMem.1
  have hFirst : P A₁ = A₁ ∧ IsSupportedRealForm S G W A₁ ∧
      (RsD S hG (fun _ => True) LogU U 1 W ∘ₗ retainedFluctuationDs hG ΩD U) A₁ = 0 ∧
      retainedLinearisingConstraint ΩD U A₁ = b := by
    with_reducible
      exact retained_critical_supported_first_data hG ΩD U D b X₁
        (θ := θ) (C₅ := C₅) hMem hXv.le hLin hH (hD X₁ hXr hXv) hKH
  obtain ⟨hPA,hAr,hK,hQA⟩ := hFirst
  have hGaugeEq : (RsD S hG (fun _ => True) LogU U 1 W ∘ₗ retainedFluctuationDs hG ΩD U) A₁ =
      K A₁ := retained_critical_supported_gauge_eq hG ΩD U A₁ hPA
  have hKA : K A₁ = 0 := by rw [← hGaugeEq]; exact hK
  refine ⟨hPA,hAr,hKA,hQA,?_⟩
  by_cases hk : S.k = 0
  · exact (retained_support_critical_iff S hG W hCollar hRM _).1 (retained_critical_zero_depth hG _ hk)
  have hAv : v[A₁] < t := (le_max_left _ _).trans_lt (hAn.trans_le (min_le_left _ _))
  have hAs : n[U,A₁] < min (a₄/4) β := hAn.trans_le (min_le_right _ _)
  exact hCritical hAr.1 (retained_critical_supported_nearby_minimum hG ΩD U D b X₁ hr ht
    hβ hβc hβs hWide hCollar hChart (hCorrection (Nat.pos_of_ne_zero hk))
    hLin hAr hKA hQA hAv hAs hBn hH hKH hR (fun A A' _ _ => hData A A') hStrict)

/-- The three physical clauses at a supported reference use the same
linearising map and both actual fixed solutions. -/
theorem retained_plaquette_critical_supported_conclusion_at (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (D : Forms → Rows[ΩD]) (F₀ F₁ : Lie[hG] → Forms)
    {α a a₅ B₅ : ℝ} (ha : a₅ ≤ a) :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let H₀ := dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD
    let H₁ := dirichletH1 hG ΩD U J ∘ₗ retainedLayerExtendL ΩD
    let A₀ := retainedDivergenceFixedSolution hG ΩD U J D F₀ H₀
    let A₁ := retainedDivergenceFixedSolution hG ΩD U J D F₁ H₁
    let P := piF1 hG W
    let K := retainedFunctionalGauge hG ΩD U
    let Q := retainedLinearisingConstraint ΩD U
    let nb := retainedLinearisingLayerNorm ΩD (fun _ => 1)
    let Crit (A : Forms) := SupportedCriticalField S hG W
      (restrictSupport S W (AverageHolo.moveC U (aC S • A)))
    (∀ b : Rows[ΩD], (∀ c, b c ∈ G.lie) → nb b ≤ a₅ →
      let A := A₁ b
      P A = A ∧ (∀ μ x, A μ x ∈ G.lie) ∧ K A = 0 ∧ Q A = b ∧ Crit A ∧ n[U,A] ≤ a ∧
      n[U,A] + landauValueNorm (fun _ => 1) (-3) (P (Ds2 (aC S) U (D1 (aC S) U A))) +
        landauValueNorm (fun _ => 1) (-3) (P (fun μ => Lap (aC S) U (A μ))) ≤ B₅*(α+nb b)) →
    (∀ A : Forms, P A = A → (∀ μ x, A μ x ∈ G.lie) → K A = 0 → n[U,A] ≤ a → Crit A → A = A₀ (Q A)) →
    (SupportedCriticalField S hG W (restrictSupport S W U) →
      retainedFluctuationCovariance hG ΩD U J J = 0 ∧ retainedSecondProjectedGreen hG ΩD U J J = 0 ∧ A₀ 0 = 0) →
    RetainedPlaquetteCriticalSupportedConclusion hG ΩD U D F₀ F₁ α a₅ B₅ := by
  intro W J H₀ H₁ A₀ A₁ P K Q nb Crit hFirst hCon hZero
  refine ⟨?_,?_,hZero⟩
  · intro b hb hnb A V
    obtain ⟨hP,hR,hK,hQ,hC,hN,hB⟩ := hFirst b hb hnb
    have he : A₁ b = A₀ b := (hCon (A₁ b) hP hR hK hN hC).trans (congrArg A₀ hQ)
    have hRD := (retained_critical_supported_gauge_eq hG ΩD U (A₁ b) hP).trans hK
    refine ⟨he.symm,?_⟩
    change P (A₀ b) = A₀ b ∧ (∀ μ x, A₀ b μ x ∈ G.lie) ∧
      (RsD S hG (fun _ => True) LogU U 1 W ∘ₗ retainedFluctuationDs hG ΩD U) (A₀ b) = 0 ∧
      Q (A₀ b) = b ∧ Crit (A₀ b) ∧
      n[U,A₀ b] + landauValueNorm (fun _ => 1) (-3) (P (Ds2 (aC S) U (D1 (aC S) U (A₀ b)))) +
        landauValueNorm (fun _ => 1) (-3) (P (fun μ => Lap (aC S) U (A₀ b μ))) ≤ B₅*(α+nb b)
    rw [← he]
    exact ⟨hP,hR,hRD,hQ,hC,hB⟩
  · intro A hP hR hRD hN hC
    have hK := (retained_critical_supported_gauge_eq hG ΩD U A hP).symm.trans hRD
    exact hCon A hP hR hK (hN.trans ha) hC

/-- The three physical clauses at a supported reference use the same
linearising map and both actual fixed solutions. -/
theorem retained_plaquette_critical_supported_at (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (D : Forms → Rows[ΩD]) (F₀ F₁ : Lie[hG] → Forms)
    {α a₄ B_H C₆ a a₅ B₅ : ℝ} (hα : α ≤ a₄/C₆) (ha : a₅ ≤ a) :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let H₀ := dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD
    let H₁ := dirichletH1 hG ΩD U J ∘ₗ retainedLayerExtendL ΩD
    let A₀ := retainedDivergenceFixedSolution hG ΩD U J D F₀ H₀
    let A₁ := retainedDivergenceFixedSolution hG ΩD U J D F₁ H₁
    let P := piF1 hG W
    let K := retainedFunctionalGauge hG ΩD U
    let Q := retainedLinearisingConstraint ΩD U
    let nb := retainedLinearisingLayerNorm ΩD (fun _ => 1)
    let Crit (A : Forms) := SupportedCriticalField S hG W
      (restrictSupport S W (AverageHolo.moveC U (aC S • A)))
    (∀ b : Rows[ΩD], (∀ c, b c ∈ G.lieC) → n[U,H₀ b] ≤ B_H*nb b ∧ n[U,H₁ b] ≤ B_H*nb b) →
    (∀ A : Lie[hG], n[U,A.val] ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D A) (F₀ A) ∧
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG ΩD U J D A) (F₁ A)) →
    (∀ b : Rows[ΩD], (∀ c, b c ∈ G.lie) → nb b ≤ a₅ →
      let A := A₁ b
      P A = A ∧ (∀ μ x, A μ x ∈ G.lie) ∧ K A = 0 ∧ Q A = b ∧ Crit A ∧ n[U,A] ≤ a ∧
      n[U,A] + landauValueNorm (fun _ => 1) (-3) (P (Ds2 (aC S) U (D1 (aC S) U A))) +
        landauValueNorm (fun _ => 1) (-3) (P (fun μ => Lap (aC S) U (A μ))) ≤ B₅*(α+nb b)) →
    (∀ A : Forms, P A = A → (∀ μ x, A μ x ∈ G.lie) → K A = 0 → n[U,A] ≤ a → Crit A → A = A₀ (Q A)) →
    (SupportedCriticalField S hG W (restrictSupport S W U) →
      retainedFluctuationCovariance hG ΩD U J J = 0 ∧ retainedSecondProjectedGreen hG ΩD U J J = 0 ∧ A₀ 0 = 0) →
    RetainedPlaquetteCriticalSupportedAt hG ΩD U α a₄ B_H C₆ a₅ B₅ := by
  intro W J H₀ H₁ A₀ A₁ P K Q nb Crit hLift hFixed hFirst hCon hZero
  exact ⟨hα,hLift,D,F₀,F₁,hFixed,
    retained_plaquette_critical_supported_conclusion_at hG ΩD U D F₀ F₁ ha hFirst hCon hZero⟩

end

end CoreLean.RetainedVariational
