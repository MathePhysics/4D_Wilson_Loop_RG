module

public import CoreLean.RetainedBasePairSetting
public import CoreLean.RetainedDivergenceOperatorChart

@[expose] public section

/-! Uniform application of the pair and divergence operators in the physical base setting. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages WalkBridge SFBounds LatticePaths BlockHolonomies
  SmallFieldBlocks PairConcrete RetainedGauge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

/-- The physical pair and divergence estimates in the rebased sequence.
The standing torus-size condition of the wide walk branch is supplied separately. -/
def RetainedBaseDivergenceApplication (hG : G.LieInput)
    (P : RetainedPropagatorCorollaryParameters S.L)
    (cPair cAvg c₆ cS θ ϱ c₅ B₂ CQ κ γb CT β cDiv Bd : ℝ) : Prop :=
  let R₁ := (P.size.R_sf : ℝ)
  let M₁ := (S.L : ℝ)^P.size.m₁
  let Creg := (1 + R₁ / 5) * B₂ * (S.L : ℝ)^3
  let K₁ := (20 * (S.L : ℝ) + 3 * R₁) * M₁ * (S.L : ℝ)^3
  let K₂ := 30 * (N : ℝ) * (S.L : ℝ)^3 * M₁ * Creg
  let cSet := min (c₅ / K₁) (retainedRegularSettingCutoff P N cPair cAvg c₆ cS / (1 + K₂))
  ∀ (hm : P.size.m₁ ≤ S.mM), 6 * (S.L : ℝ) * R₁ * M₁ ≤ RM →
  ∀ (ΩD : Set Torus), S.Ω 1 ⊆ ΩD →
    (∃ C : Set Torus, C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧
      ΩD = ⋃ c ∈ C, cell (sM S 0) c) →
  ∀ (Z : Set Fine), RetainedBaseNeighbourhood S P.size.m₁ P.size.R_sf ΩD Z →
  ∀ (U : Cfg) (α : ℝ), 0 ≤ α →
    (∀ μ x, x ∈ Z → x + unit _ μ ∈ Z → U μ x ∈ G.carrier) →
    RetainedBaseFieldBounds (S := S) hG Z U α → K₁ * α ≤ c₅ →
  ∃ hCells : RetainedBaseCells S P.size.m₁,
    let T := retainedBaseReblock S P.size.m₁ hm hCells
    let U₀ := retainedBaseGaugeExtension Z U
    let α₀ := Creg * α
    let εp := 30 * Real.sqrt N * (S.L : ℝ)^3 * M₁ * α₀
    ∀ (_ : S.IsWide ΩD), 16 ≤ ellT S.L S.mT →
      max ϱ (max (S.toContSeq.r1 (1 / 2) (θ / 2)) (6 * (S.L : ℝ) * R₁ * M₁)) ≤ RM →
    ∀ (X : Forms) (α₁ : ℝ), 0 ≤ α₁ → RetainedBaseComplexBounds G Z U X α₁ →
      α + α₁ ≤ cSet →
    let V := AverageHolo.moveC U₀ (truncD T (T.ef ⁻¹' ΩD) X)
    ∀ (J : Forms) (γ : ℝ), RetainedPairDivergenceSetting (S := T) G V J β γ → γ ≤ cDiv →
      (10 * T.L ^ T.mM < T.L ^ T.mT ∨
        (P.size.m_sf ≤ T.mM ∧ ∃ u : Fine → Matˣ,
          (∀ x, u x ∈ G.carrier) ∧ U₀ = (RelativeAverage.oneC (N := N)).gauge u)) →
      RetainedPairSetting (S := T) G ΩD U₀ X J P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp β γ ∧
      RetainedPairOperatorsAt (S := T) hG ΩD U₀ X J P.rate
        (retainedGlobalBoundConstant T P.rate (P.coefficient N)) θ Bd κ γb CT α₁ γ ∧
      ∃ (K : Form2 N (SequenceAverages.N0 T)) (ψ : Form0 N (SequenceAverages.N0 T))
        (p : Form1 N (SequenceAverages.N0 T)),
        RetainedPairDivergenceWitness (S := T) G V J β γ K ψ p ∧
        RetainedDivergenceOperatorsAt (S := T) hG ΩD U₀ X K ψ p P.rate
          (retainedGlobalBoundConstant T P.rate (P.coefficient N)) θ Bd κ γb CT α₁ β γ CQ

/-- The uniform base-setting conclusion through the pair and divergence operator propositions. -/
def RetainedBaseDivergenceSettingTheorem (hG : G.LieInput) (L : ℕ) (cAvg c₆ cS : ℝ) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (cPair θ ϱ CQ κ γb CT c₅ B₂ : ℝ),
    0 < cPair ∧ 0 < θ ∧ 0 < P.rate ∧ θ ≤ P.rate / 16 ∧ 3 ≤ CQ ∧
    1 ≤ κ ∧ 0 < γb ∧ 0 ≤ CT ∧ 0 < c₅ ∧ 0 ≤ B₂ ∧
    (∀ (S : SeqDom) (hSL : S.L = L),
      RetainedBaseSettingTheorem (S := S) hG (hSL.symm ▸ P) cPair cAvg c₆ cS θ ϱ c₅ B₂) ∧
    ∀ β : ℝ, 0 < β → β < 1 →
      ∃ cDiv Bd : ℝ, 0 < cDiv ∧ cDiv ≤ cPair ∧ 0 < Bd ∧
        ∀ (S : SeqDom) (hSL : S.L = L),
          RetainedBaseDivergenceApplication (S := S) hG (hSL.symm ▸ P)
            cPair cAvg c₆ cS θ ϱ c₅ B₂ CQ κ γb CT β cDiv Bd

omit [NeZero N] in
theorem retained_base_common_background (hL : 1 < (S.L : ℝ))
    (P : RetainedPropagatorCorollaryParameters S.L) (mBox : ℕ)
    (ΩD : Set Torus) (U : Cfg) (X : Forms) {cPair cAvg c₆ cS θ ϱ α₀ α₁ εp : ℝ}
    (h : RetainedPairBackgroundSetting G ΩD U X (retainedBaseCommonParameters hL P mBox)
      cPair cAvg c₆ cS θ ϱ α₀ α₁ εp) :
    RetainedPairBackgroundSetting G ΩD U X P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp := by
  obtain ⟨hGeo, hField⟩ := h
  obtain ⟨hWide, hR, hSep, hTor, branch⟩ := hGeo
  refine ⟨⟨hWide, hR, hSep, hTor, ?_⟩, hField⟩
  rcases branch with ⟨hm, hGrid⟩ | hTrivial
  · exact Or.inl ⟨(le_max_left _ _).trans hm, hGrid⟩
  · exact Or.inr hTrivial

/-- The already selected point 21 thresholds at a fixed set of propagator parameters. -/
private def BaseDivergenceOperatorApplication (hG : G.LieInput) (L : ℕ)
    (P : RetainedPropagatorCorollaryParameters L)
    (cPair cAvg c₆ cS θ ϱ CQ κ γb CT β cDiv Bd : ℝ) : Prop :=
  ∀ (T : SeqDom) (hTL : T.L = L)
    (ΩD : Set (Tor (ellT T.L T.mT))) (U : Config N (SequenceAverages.N0 T))
    (X : Form1 N (SequenceAverages.N0 T)) (K : Form2 N (SequenceAverages.N0 T))
    (ψ : Form0 N (SequenceAverages.N0 T)) (p : Form1 N (SequenceAverages.N0 T))
    (α₀ α₁ εp γ : ℝ),
    let P' : RetainedPropagatorCorollaryParameters T.L := hTL.symm ▸ P
    let V := AverageHolo.moveC U (truncD T (T.ef ⁻¹' ΩD) X)
    0 ≤ γ → γ ≤ cDiv →
    RetainedPairBackgroundSetting (S := T) G ΩD U X P' cPair cAvg c₆ cS θ ϱ α₀ α₁ εp →
    (10 * T.L ^ T.mM < T.L ^ T.mT ∨
      (P'.size.m_sf ≤ T.mM ∧ ∃ u : Site (SequenceAverages.N0 T) → Matˣ,
        (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
    RetainedPairDivergenceWitness (S := T) G V (landauDivergenceCurrent (S := T) V K ψ p) β γ K ψ p →
    RetainedDivergenceOperatorsAt (S := T) hG ΩD U X K ψ p P'.rate
      (retainedGlobalBoundConstant T P'.rate (P'.coefficient N)) θ Bd κ γb CT α₁ β γ CQ

private theorem retained_base_divergence_operator_common (hG : G.LieInput) {L : ℕ}
    (hL : 1 < (L : ℝ)) (P : RetainedPropagatorCorollaryParameters L) (mBox : ℕ)
    {cPair cAvg c₆ cS θ ϱ CQ κ γb CT β cDiv Bd : ℝ}
    (h : BaseDivergenceOperatorApplication hG L P cPair cAvg c₆ cS θ ϱ CQ κ γb CT β cDiv Bd) :
    BaseDivergenceOperatorApplication hG L (retainedBaseCommonParameters hL P mBox)
      cPair cAvg c₆ cS θ ϱ CQ κ γb CT β cDiv Bd := by
  intro T hTL
  subst L
  intro ΩD U X K ψ p α₀ α₁ εp γ Q' V hγ hγsmall hBg hWalk hCurrent
  have hOld := retained_base_common_background hL P mBox ΩD U X hBg
  exact h T rfl ΩD U X K ψ p α₀ α₁ εp γ hγ hγsmall hOld hWalk hCurrent

private theorem retained_base_apply_divergence_operators (hG : G.LieInput) {L : ℕ}
    (hSL : S.L = L) (P : RetainedPropagatorCorollaryParameters L)
    {cPair cAvg c₆ cS θ ϱ c₅ B₂ CQ κ γb CT β cDiv Bd : ℝ}
    (hBase : RetainedBaseSettingTheorem (S := S) hG (hSL.symm ▸ P) cPair cAvg c₆ cS θ ϱ c₅ B₂)
    (hDiv : BaseDivergenceOperatorApplication hG L P cPair cAvg c₆ cS θ ϱ CQ κ γb CT β cDiv Bd) :
    RetainedBaseDivergenceApplication (S := S) hG (hSL.symm ▸ P)
      cPair cAvg c₆ cS θ ϱ c₅ B₂ CQ κ γb CT β cDiv Bd := by
  subst L
  unfold RetainedBaseDivergenceApplication
  intro R₁ M₁ Creg K₁ K₂ cSet hm hRM ΩD hΩ hGrid Z hZ U α hα hU hField hSmall
  obtain ⟨hCells, _, _, _, hAt⟩ := hBase hm hRM ΩD hΩ hGrid Z hZ U α hα hU hField hSmall
  refine ⟨hCells, ?_⟩
  intro T U₀ α₀ εp hWide hTor hSep X α₁ hα₁ hX hSet V J γ hS6 hγc hWalk
  obtain ⟨hBackground, hPair⟩ := hAt hWide hTor hSep X α₁ hα₁ hX hSet
  have hPairJ := hPair J β γ hS6
  obtain ⟨_, _, hγ, K, ψ, p, hWitness⟩ := hS6
  have hJ : J = landauDivergenceCurrent (S := T) V K ψ p := hWitness.2.2.2.2.1
  have hWitness' : RetainedPairDivergenceWitness (S := T) G V
      (landauDivergenceCurrent (S := T) V K ψ p) β γ K ψ p := by
    rw [← hJ]
    exact hWitness
  have hOps := hDiv T rfl ΩD U₀ X K ψ p α₀ α₁ εp γ hγ hγc hBackground hWalk hWitness'
  refine ⟨hPairJ, ?_, K, ψ, p, hWitness, hOps⟩
  rw [hJ]
  exact hOps.1.1

theorem retained_base_setting_from_uniform_box (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) {L : ℕ}
    (P : RetainedPropagatorCorollaryParameters L) (cPair cAvg c₆ cS θ ϱ : ℝ)
    (hcAvg : 0 < cAvg) {c₅ B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (hGauge : RetainedBaseBoxGaugeAt hG L P.size.m₁ P.size.R_sf c₅ B₂) :
    ∀ (S : SeqDom) (hSL : S.L = L),
      RetainedBaseSettingTheorem (S := S) hG (hSL.symm ▸ P) cPair cAvg c₆ cS θ ϱ c₅ B₂ := by
  intro S hSL
  subst L
  exact retained_base_pair_setting_of_box_bounds hG hGc hconn P cPair cAvg c₆ cS θ ϱ hcAvg hB₂ hGauge
/-- The base hypotheses give the physical pair and divergence operators on
the same enlarged block exponent, with constants independent of the sequence. -/
theorem retained_base_divergence_setting (R : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {cAvg c₆ cS : ℝ} (hcAvg : 0 < cAvg) (hcS : cS ≤ retainedVectorSchauderGaugeCutoff N) :
    RetainedBaseDivergenceSettingTheorem hG R.L cAvg c₆ cS := by
  obtain ⟨P, cPair, θ, ϱ, CQ, κ, γb, CT, hcPair, hθ, hr, hθr, hCQ, hκ, hγb, hCT, hDiv⟩ :=
    retained_divergence_operators G hGc hG hconn R hcAvg hcS
  obtain ⟨mBox, hBox⟩ := retained_landau_box_at_least R G hG hGc hconn
  have hL : (1 : ℝ) < R.L := by exact_mod_cast (show 1 < R.L from lt_of_lt_of_le (by decide) R.three_le_L)
  let Q := retainedBaseCommonParameters hL P mBox
  have hR : 2 ≤ Q.size.R_sf := by
    have hR₁ := Q.size.R_sf_ge
    have hL₃ := R.three_le_L
    omega
  have hMargin : 2 ≤ Q.size.R_sf * R.L^Q.size.m₁ :=
    hR.trans (Nat.le_mul_of_pos_right _ (pow_pos R.Lpos _))
  obtain ⟨c₅, B₂, hc₅, hB₂, hGauge⟩ := hBox Q.size.m₁ Q.size.R_sf (le_max_right _ _)
    Q.size.R_sf_ge R.three_le_L R.L_odd hMargin
  have hBase := retained_base_setting_from_uniform_box hG hGc hconn Q cPair cAvg c₆ cS θ ϱ hcAvg hB₂ hGauge
  refine ⟨Q, cPair, θ, ϱ, CQ, κ, γb, CT, c₅, B₂, hcPair, hθ, hr, hθr,
    hCQ, hκ, hγb, hCT, hc₅, hB₂, hBase, ?_⟩
  intro β hβ hβ₁
  obtain ⟨cDiv, Bd, hcDiv, hcDivPair, hBd, hDivAt⟩ := hDiv β hβ hβ₁
  have hDivQ := retained_base_divergence_operator_common hG hL P mBox hDivAt
  exact ⟨cDiv, Bd, hcDiv, hcDivPair, hBd, fun S hSL =>
    retained_base_apply_divergence_operators hG hSL Q (hBase S hSL) hDivQ⟩

end

end CoreLean.WalkLocal
