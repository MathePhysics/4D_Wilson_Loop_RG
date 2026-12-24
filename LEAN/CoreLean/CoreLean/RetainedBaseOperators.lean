module

public import CoreLean.RetainedBaseDivergenceSetting
public import CoreLean.RetainedDivergenceFixedPoints
public import CoreLean.RetainedTripleFixedPoints

@[expose] public section

/-! The four physical operator applications in the base setting. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages WalkBridge SFBounds LatticePaths BlockHolonomies
  SmallFieldBlocks PairConcrete RetainedGauge Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

/-- All four propositions on the one rebased sequence. The application
of the triple theorem keeps the admissibility and smallness of its triple. -/
def RetainedBaseOperatorsApplication (hG : G.LieInput)
    (P : RetainedPropagatorCorollaryParameters S.L)
    (cPair cAvg c₆ cS θ ϱ c₅ B₂ CQ κRef γb CT β cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ B c₄t κt κt' a₅ C₇ : ℝ) :
    Prop :=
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
        (retainedGlobalBoundConstant T P.rate (P.coefficient N)) θ Bd κRef γb CT α₁ γ ∧
      ∃ (K : Form2 N (SequenceAverages.N0 T)) (ψ : Form0 N (SequenceAverages.N0 T))
        (p : Form1 N (SequenceAverages.N0 T)),
        RetainedPairDivergenceWitness (S := T) G V J β γ K ψ p ∧
        RetainedDivergenceOperatorsAt (S := T) hG ΩD U₀ X K ψ p P.rate
          (retainedGlobalBoundConstant T P.rate (P.coefficient N)) θ Bd κRef γb CT α₁ β γ CQ ∧
        RetainedDivergenceFixedPointsAt (S := T) hG ΩD U₀ X K ψ p β γ Bd (θ / 2)
          c₄ κ κ' a₃' a₄ C₄ C₆ ∧
        (γ ≤ 1 / C₇ →
          ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (q₀ : E)
            (Xf : E → Forms) (sf : E → Source) (op : E → RetainedTripleOperators (S := T) hG ΩD),
          let Vf (q : E) := AverageHolo.moveC U₀ (truncD T (T.ef ⁻¹' ΩD) (Xf q))
          Xf q₀ = X → sf q₀ = (K,ψ,p) →
          RetainedTripleParametersAnalytic (S := T) hG ΩD q₀ Xf sf op →
          (∀ᶠ q in 𝓝 q₀, RetainedBaseComplexBounds G Z U (Xf q) α₁ ∧
            RetainedPairDivergenceWitness (S := T) G (Vf q) (retainedTripleSource (Vf q) (sf q))
              β γ (sf q).1 (sf q).2.1 (sf q).2.2 ∧
            RetainedTripleOperatorBounds (S := T) hG ΩD (Vf q) (op q) β B (θ / 2)) →
          RetainedTripleFixedPointsAt (S := T) hG ΩD U₀ q₀ Xf sf op β B (θ / 2) γ c₄t κt κt' a₅ C₇)

/-- The uniform physical conclusion of the base-setting lemma. The box
and compatible pair thresholds are chosen before the domain and fields. -/
def RetainedBaseOperatorsTheorem (hG : G.LieInput) (L : ℕ) (cS : ℝ) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (cPair cAvg c₆ θ ϱ CQ κRef γb CT c₅ B₂ : ℝ),
    0 < cPair ∧ 0 < cAvg ∧ 0 < c₆ ∧ 0 < θ ∧ 0 < P.rate ∧ θ ≤ P.rate / 16 ∧ 3 ≤ CQ ∧
    1 ≤ κRef ∧ 0 < γb ∧ 0 ≤ CT ∧ 0 < c₅ ∧ 0 ≤ B₂ ∧
    (∀ (S : SeqDom) (hSL : S.L = L),
      RetainedBaseSettingTheorem (S := S) hG (hSL.symm ▸ P) cPair cAvg c₆ cS θ ϱ c₅ B₂) ∧
    ∀ β : ℝ, 0 < β → β < 1 →
      ∃ cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ cTr CTr : ℝ,
        0 < cDiv ∧ cDiv ≤ cPair ∧ 1 ≤ Bd ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧
        0 < a₃' ∧ a₃' ≤ retainedLinearisingRadius L c₄ κ κ' Bd ∧
        0 < a₄ ∧ a₄ ≤ a₃' / 4 ∧ 0 ≤ C₄ ∧ 1 ≤ C₆ ∧ 0 < cTr ∧ 0 < CTr ∧
        ∀ B : ℝ, 1 ≤ B →
          ∃ c₄t κt κt' a₅ C₇ : ℝ,
            0 < c₄t ∧ 0 < κt ∧ 0 < κt' ∧ 0 < a₅ ∧ 1 ≤ C₇ ∧
            cTr / B^3 ≤ a₅ ∧ C₇ ≤ CTr * B^7 ∧ 4*a₅ ≤ retainedLinearisingRadius L c₄t κt κt' B ∧
            ∀ (S : SeqDom) (hSL : S.L = L),
              RetainedBaseOperatorsApplication (S := S) hG (hSL.symm ▸ P)
                cPair cAvg c₆ cS θ ϱ c₅ B₂ CQ κRef γb CT β cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ B c₄t κt κt' a₅ C₇

/-- The four operator applications for a regular pair, on its given
sequence and with the actual divergence-source correction. -/
def RetainedRegularOperatorsApplication (hG : G.LieInput)
    (P : RetainedPropagatorCorollaryParameters S.L)
    (cPair cAvg c₆ cS θ ϱ CQ κRef γb CT β cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ B c₄t κt κt' a₅ C₇ : ℝ) : Prop :=
  ∀ (ΩD : Set Torus) (U : Cfg), RetainedPairSettingGeometry G ΩD U P θ ϱ →
    LatticeKappa.IsGField G U →
    (10 * S.L ^ S.mM < S.L ^ S.mT ∨
      (P.size.m_sf ≤ S.mM ∧ ∃ u : Fine → Matˣ,
        (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
  ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
    S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
    30 * (N : ℝ) * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀ + α₁ ≤
      retainedRegularSettingCutoff P N cPair cAvg c₆ cS →
  ∀ (X : Forms), (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X μ x ∈ G.lieC) →
    RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
  ∀ (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Forms)
    (γ : ℝ), 0 ≤ γ →
    (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ μ ν x, K μ ν x = -K ν μ x) →
    (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) →
    Transports.DivSize S.toDomSeq U (((aC S)^2) • K) (((aC S)^2) • ψ) (((aC S)^3) • p) β γ →
  let εp := 30 * Real.sqrt N * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀
  let γ' := 4 * (S.L : ℝ)^3 * γ
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
  let J := landauDivergenceCurrent U K ψ p
  let p' := retainedDivergenceCorrection U V K ψ p
  RetainedPairSetting G ΩD U X J P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp β γ' ∧
  (γ' ≤ cDiv →
    RetainedPairOperatorsAt hG ΩD U X J P.rate
      (retainedGlobalBoundConstant S P.rate (P.coefficient N)) θ Bd κRef γb CT α₁ γ' ∧
    RetainedDivergenceOperatorsAt hG ΩD U X K ψ p' P.rate
      (retainedGlobalBoundConstant S P.rate (P.coefficient N)) θ Bd κRef γb CT α₁ β γ' CQ ∧
    RetainedDivergenceFixedPointsAt hG ΩD U X K ψ p' β γ' Bd (θ / 2) c₄ κ κ' a₃' a₄ C₄ C₆) ∧
  (γ' ≤ 1 / C₇ →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (q₀ : E)
      (Xf : E → Forms) (sf : E → Source) (op : E → RetainedTripleOperators (S := S) hG ΩD),
    let Vf (q : E) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (Xf q))
    Xf q₀ = X → sf q₀ = (K, ψ, p') →
    RetainedTripleParametersAnalytic (S := S) hG ΩD q₀ Xf sf op →
    (∀ᶠ q in 𝓝 q₀,
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → Xf q μ x ∈ G.lieC) ∧
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U (Xf q) α₁ ∧
      RetainedPairDivergenceWitness G (Vf q) (retainedTripleSource (Vf q) (sf q))
        β γ' (sf q).1 (sf q).2.1 (sf q).2.2 ∧
      RetainedTripleOperatorBounds (S := S) hG ΩD (Vf q) (op q) β B (θ / 2)) →
    RetainedTripleFixedPointsAt (S := S) hG ΩD U q₀ Xf sf op β B (θ / 2) γ' c₄t κt κt' a₅ C₇)

/-- Clause (ii) of the regular-setting lemma, with common physical
cutoffs and the exponent shared by all four applications. -/
def RetainedRegularOperatorsTheorem (hG : G.LieInput) (L : ℕ) (cS : ℝ) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (cPair cAvg c₆ θ ϱ CQ κRef γb CT : ℝ),
    0 < cPair ∧ 0 < cAvg ∧ 0 < c₆ ∧ 0 < θ ∧ 0 < P.rate ∧ θ ≤ P.rate / 16 ∧
      3 ≤ CQ ∧ 1 ≤ κRef ∧ 0 < γb ∧ 0 ≤ CT ∧
    ∀ β : ℝ, 0 < β → β < 1 →
      ∃ cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ cTr CTr : ℝ,
        0 < cDiv ∧ cDiv ≤ cPair ∧ 1 ≤ Bd ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧
        0 < a₃' ∧ a₃' ≤ retainedLinearisingRadius L c₄ κ κ' Bd ∧
        0 < a₄ ∧ a₄ ≤ a₃' / 4 ∧ 0 ≤ C₄ ∧ 1 ≤ C₆ ∧ 0 < cTr ∧ 0 < CTr ∧
        ∀ B : ℝ, 1 ≤ B →
          ∃ c₄t κt κt' a₅ C₇ : ℝ,
            0 < c₄t ∧ 0 < κt ∧ 0 < κt' ∧ 0 < a₅ ∧ 1 ≤ C₇ ∧
            cTr / B^3 ≤ a₅ ∧ C₇ ≤ CTr * B^7 ∧ 4*a₅ ≤ retainedLinearisingRadius L c₄t κt κt' B ∧
            ∀ (T : SeqDom) (hTL : T.L = L),
              RetainedRegularOperatorsApplication (S := T) hG (hTL.symm ▸ P)
                cPair cAvg c₆ cS θ ϱ CQ κRef γb CT β cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ B c₄t κt κt' a₅ C₇

omit [NeZero N] in
private theorem retained_base_weaken_background
    (P : RetainedPropagatorCorollaryParameters S.L) (ΩD : Set Torus) (U : Cfg) (X : Forms)
    {cPair cPair' cAvg cAvg' c₆ c₆' cS θ ϱ α₀ α₁ εp : ℝ}
    (hPair : cPair ≤ cPair') (hAvg : cAvg ≤ cAvg') (h₆ : c₆ ≤ c₆')
    (h : RetainedPairBackgroundSetting G ΩD U X P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp) :
    RetainedPairBackgroundSetting G ΩD U X P cPair' cAvg' c₆' cS θ ϱ α₀ α₁ εp := by
  have hCut : P.cutoff N cAvg ≤ P.cutoff N cAvg' := by
    unfold RetainedPropagatorCorollaryParameters.cutoff retainedWalkThreshold
    exact div_le_div_of_nonneg_right
      (min_le_min_left _ (div_le_div_of_nonneg_right hAvg (by positivity))) (by positivity)
  obtain ⟨hGeo,hU,hReg,hα₀,hα₀cap,hP,hα₁,hX,hCov,hεp,hεpPair,hαpair,hεpAvg,hαAvg,hTotal,hGauge⟩ := h
  exact ⟨hGeo,hU,hReg,hα₀,hα₀cap.trans (div_le_div_of_nonneg_right hCut (by norm_num)),
    hP,hα₁,hX,hCov,hεp,hεpPair.trans hPair,hαpair.trans hPair,hεpAvg.trans hAvg,hαAvg.trans hAvg,
    hTotal.trans (div_le_div_of_nonneg_right h₆ (sq_nonneg _)),hGauge⟩

omit [NeZero N] in
private theorem retained_base_background_to_triple
    (P : RetainedPropagatorCorollaryParameters S.L) (ΩD : Set Torus) (U : Cfg) (X : Forms)
    {cPair cAvg c₆ cS θ ϱ α₀ α₁ εp : ℝ}
    (h : RetainedPairBackgroundSetting G ΩD U X P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp) :
    RetainedTriplePairBackground (G := G) ΩD U X P cPair cAvg c₆ θ ϱ α₀ α₁ εp := by
  obtain ⟨hGeo,hU,hReg,hα₀,hα₀cap,hP,hα₁,hX,hCov,hεp,hεpPair,hαpair,hεpAvg,hαAvg,hTotal,_⟩ := h
  exact ⟨hGeo,hU,hReg,hα₀,hα₀cap,hP,hα₁,hX,hCov,hεp,hεpPair,hαpair,hεpAvg,hαAvg,hTotal⟩

/-- The common physical operators and fixed-point bounds supplied by point 24. -/
private def BaseFixedOperatorsAt {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ)
    (P : RetainedPropagatorCorollaryParameters L)
    (cPair cAvg c₆ cS θ ϱ CQ κRef γb CT β cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ : ℝ) : Prop :=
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
      (retainedGlobalBoundConstant T P'.rate (P'.coefficient N)) θ Bd κRef γb CT α₁ β γ CQ ∧
    RetainedDivergenceFixedPointsAt (S := T) hG ΩD U X K ψ p β γ Bd (θ / 2)
      c₄ κ κ' a₃' a₄ C₄ C₆

/-- The application of the uniform triple theorem at its selected radius and rate. -/
private def BaseTripleFixedAt {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ)
    (cPair cAvg c₆ β θ B c₄ κ κ' a₅ C₇ : ℝ) : Prop :=
  ∀ (T : SeqDom), T.L = L →
    ∀ (ΩD : Set (Tor (ellT T.L T.mT))) (U : Config N (SequenceAverages.N0 T))
      (P : RetainedPropagatorCorollaryParameters T.L) (θb ϱ α₀ α₁ εp γ : ℝ),
      θ ≤ P.rate / 8 → T.toContSeq.r1 (1 / 2) θ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
      0 ≤ γ → γ ≤ 1 / C₇ →
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (q₀ : E)
        (X : E → Form1 N (SequenceAverages.N0 T))
        (s : E → Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T))
        (op : E → RetainedTripleOperators (S := T) hG ΩD),
        let V (q : E) := AverageHolo.moveC U (truncD T (T.ef ⁻¹' ΩD) (X q))
        RetainedTripleParametersAnalytic (S := T) hG ΩD q₀ X s op →
        (∀ᶠ q in 𝓝 q₀,
          RetainedTriplePairBackground (G := G) ΩD U (X q) P cPair cAvg c₆ θb ϱ α₀ α₁ εp ∧
          RetainedPairDivergenceWitness (S := T) G (V q) (retainedTripleSource (V q) (s q))
               β γ (s q).1 (s q).2.1 (s q).2.2 ∧ RetainedTripleOperatorBounds (S := T) hG ΩD (V q) (op q) β B θ) →
        RetainedTripleFixedPointsAt (S := T) hG ΩD U q₀ X s op β B θ γ c₄ κ κ' a₅ C₇

private theorem retained_base_apply_all_operators (hG : G.LieInput) {L : ℕ}
    (hSL : S.L = L) (hL : 1 < (L : ℝ)) (P : RetainedPropagatorCorollaryParameters L) (mBox : ℕ)
    {cPair cAvg c₆ cS θ ϱ c₅ B₂ CQ κRef γb CT β cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ B c₄t κt κt' a₅ C₇ : ℝ}
    (hRate : 0 < P.rate) (hθP : θ ≤ P.rate / 16)
    (hBase : RetainedBaseSettingTheorem (S := S) hG (hSL.symm ▸ retainedBaseCommonParameters hL P mBox)
      cPair cAvg c₆ cS θ ϱ c₅ B₂)
    (hFixed : BaseFixedOperatorsAt hG L P cPair cAvg c₆ cS θ ϱ CQ κRef γb CT β cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆)
    (hTriple : BaseTripleFixedAt hG L cPair cAvg c₆ β (θ / 2) B c₄t κt κt' a₅ C₇) :
    RetainedBaseOperatorsApplication (S := S) hG (hSL.symm ▸ retainedBaseCommonParameters hL P mBox)
      cPair cAvg c₆ cS θ ϱ c₅ B₂ CQ κRef γb CT β cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ B c₄t κt κt' a₅ C₇ := by
  subst L
  unfold RetainedBaseOperatorsApplication
  intro R₁ M₁ Creg K₁ K₂ cSet hm hRM ΩD hΩ hGrid Z hZ U α hα hU hField hSmall
  obtain ⟨hCells, _, _, _, hAt⟩ := hBase hm hRM ΩD hΩ hGrid Z hZ U α hα hU hField hSmall
  refine ⟨hCells, ?_⟩
  intro T U₀ α₀ εp hWide hTor hSep X α₁ hα₁ hX hSet V J γ hS6 hγc hWalk
  let Q := retainedBaseCommonParameters hL P mBox
  obtain ⟨hBg, hPair⟩ := hAt hWide hTor hSep X α₁ hα₁ hX hSet
  have hPairJ := hPair J β γ hS6
  obtain ⟨_, _, hγ, K, ψ, p, hWitness⟩ := hS6
  have hJ : J = landauDivergenceCurrent (S := T) V K ψ p := hWitness.2.2.2.2.1
  have hWitness' : RetainedPairDivergenceWitness (S := T) G V
      (landauDivergenceCurrent (S := T) V K ψ p) β γ K ψ p := hJ ▸ hWitness
  have hBgOld : RetainedPairBackgroundSetting (S := T) G ΩD U₀ X P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp :=
    retained_base_common_background (S := T) hL P mBox ΩD U₀ X hBg
  obtain ⟨hOps,hFix⟩ := hFixed T rfl ΩD U₀ X K ψ p α₀ α₁ εp γ hγ hγc hBgOld hWalk hWitness'
  have hPairOps : RetainedPairOperatorsAt (S := T) hG ΩD U₀ X J Q.rate
      (retainedGlobalBoundConstant T Q.rate (Q.coefficient N)) θ Bd κRef γb CT α₁ γ := by
    rw [hJ]
    exact hOps.1.1
  refine ⟨hPairJ,hPairOps,K,ψ,p,hWitness,hOps,hFix,?_⟩
  intro hγ₇ E _ _ _ q₀ Xf sf op Vf _ _ hParam hGerm
  have hθ : θ / 2 ≤ Q.rate / 8 := by
    change θ / 2 ≤ P.rate / 8
    linarith only [hθP,hRate]
  have hSepT : T.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hBg.1.2.2.1)
  refine hTriple T rfl ΩD U₀ Q θ ϱ α₀ α₁ εp γ hθ hSepT hγ hγ₇ E q₀ Xf sf op hParam ?_
  filter_upwards [hGerm] with q hq
  obtain ⟨hBgq,_⟩ := hAt hWide hTor hSep (Xf q) α₁ hα₁ hq.1 hSet
  exact ⟨retained_base_background_to_triple (S := T) Q ΩD U₀ (Xf q) hBgq,hq.2⟩

private theorem retained_pair_operator_setup (R : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {cS : ℝ} (hcS : cS ≤ retainedVectorSchauderGaugeCutoff N) :
    ∃ (P : RetainedPropagatorCorollaryParameters R.L) (cPair cAvg c₆ θ ϱ CQ κRef γb CT : ℝ),
      0 < cPair ∧ 0 < cAvg ∧ 0 < c₆ ∧ 0 < θ ∧ 0 < P.rate ∧ θ ≤ P.rate / 16 ∧
        3 ≤ CQ ∧ 1 ≤ κRef ∧ 0 < γb ∧ 0 ≤ CT ∧
      ∀ β : ℝ, 0 < β → β < 1 →
        ∃ cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ cTr CTr : ℝ,
          0 < cDiv ∧ cDiv ≤ cPair ∧ 1 ≤ Bd ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧
          0 < a₃' ∧ a₃' ≤ retainedLinearisingRadius R.L c₄ κ κ' Bd ∧
          0 < a₄ ∧ a₄ ≤ a₃' / 4 ∧ 0 ≤ C₄ ∧ 1 ≤ C₆ ∧ 0 < cTr ∧ 0 < CTr ∧
          BaseFixedOperatorsAt hG R.L P cPair cAvg c₆ cS θ ϱ CQ κRef γb CT β cDiv Bd
            c₄ κ κ' a₃' a₄ C₄ C₆ ∧
          ∀ B : ℝ, 1 ≤ B →
            ∃ c₄t κt κt' a₅ C₇ : ℝ,
              0 < c₄t ∧ 0 < κt ∧ 0 < κt' ∧ 0 < a₅ ∧ 1 ≤ C₇ ∧
              cTr / B^3 ≤ a₅ ∧ C₇ ≤ CTr * B^7 ∧ 4*a₅ ≤ retainedLinearisingRadius R.L c₄t κt κt' B ∧
              BaseTripleFixedAt hG R.L cPair cAvg c₆ β (θ / 2) B c₄t κt κt' a₅ C₇ := by
  let ε := min (1/512) ((48*Real.sqrt N)⁻¹)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₁ : ε ≤ 1/512 := min_le_left _ _
  have hε₂ : ε ≤ (48*Real.sqrt N)⁻¹ := min_le_right _ _
  obtain ⟨P,cPairD,θ,ϱ,CQ,κRef,γb,CT,hcPairD,hθ,hRate,hθr,hCQ,hκRef,hγb,hCT,hFixed⟩ :=
    retained_divergence_fixed_points_on_uniform_chart G hGc hG hconn R
      (cAvg := 1) (c₆ := ε) (by norm_num) hε.le hε₁ hε₂ hcS
  obtain ⟨cPairT,cAvgT,c₆T,cTr,CTr,hcPairT,hcAvgT,hc₆T,hcTr,hCTr,hTriple⟩ :=
    retained_triple_fixed_points_uniform_exponents G hG hGc hconn R.L R.three_le_L
      (θ := θ / 2) (div_pos hθ (by norm_num))
  let cPair := min cPairD cPairT
  let cAvg := min 1 cAvgT
  let c₆ := min ε c₆T
  have hcPair : 0 < cPair := lt_min hcPairD hcPairT
  have hcAvg : 0 < cAvg := lt_min zero_lt_one hcAvgT
  have hc₆ : 0 < c₆ := lt_min hε hc₆T
  refine ⟨P,cPair,cAvg,c₆,θ,ϱ,CQ,κRef,γb,CT,hcPair,hcAvg,hc₆,hθ,hRate,hθr,hCQ,hκRef,hγb,hCT,?_⟩
  intro β hβ hβ₁
  obtain ⟨cDivD,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,hcDivD,_,hBd,hc₄,hκ,hκ',ha₃',ha₃r,ha₄,ha₄',hC₄,hC₆,hAtD⟩ :=
    hFixed β hβ hβ₁
  let cDiv := min cDivD cPair
  have hcDiv : 0 < cDiv := lt_min hcDivD hcPair
  have hFixedAt : BaseFixedOperatorsAt hG R.L P cPair cAvg c₆ cS θ ϱ CQ κRef γb CT β cDiv Bd
      c₄ κ κ' a₃' a₄ C₄ C₆ := by
    intro S hSL ΩD U X K ψ p α₀ α₁ εp γ P' V hγ hγc hBg hWalk hSource
    have hBgD := retained_base_weaken_background P' ΩD U X
      (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) hBg
    obtain ⟨hF,a,CP,CR,r₃,C₂,C₃,C_Q,C_Q',_,_,_,_,_,hOps,_⟩ :=
      hAtD S hSL ΩD U X K ψ p α₀ α₁ εp γ hγ (hγc.trans (min_le_left _ _)) hBgD hWalk hSource
    refine ⟨?_,hF⟩
    have hCast : P'.rate = P.rate ∧ P'.coefficient N = P.coefficient N :=
      uniform_divergence_rate_cast hSL P
    change RetainedDivergenceOperatorsAt (S := S) hG ΩD U X K ψ p P'.rate
      (retainedGlobalBoundConstant S P'.rate (P'.coefficient N)) θ Bd κRef γb CT α₁ β γ CQ
    rw [hCast.1,hCast.2]
    exact hOps
  refine ⟨cDiv,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,cTr,CTr,hcDiv,min_le_right _ _,hBd,hc₄,hκ,hκ',
    ha₃',ha₃r,ha₄,ha₄',hC₄,hC₆,hcTr,hCTr,hFixedAt,?_⟩
  intro B hB
  obtain ⟨c₄t,κt,κt',a₅,C₇,hc₄t,hκt,hκt',ha₅,hC₇,ha₅B,hC₇B,ha₅r,hAtT⟩ := hTriple β B hB
  have hTripleAt : BaseTripleFixedAt hG R.L cPairT cAvgT c₆T β (θ / 2) B c₄t κt κt' a₅ C₇ := hAtT
  refine ⟨c₄t,κt,κt',a₅,C₇,hc₄t,hκt,hκt',ha₅,hC₇,ha₅B,hC₇B,ha₅r,?_⟩
  intro T hTL Ω U P' θb ϱ' α₀ α₁ εp γ hθ' hSum hγ hγ' E _ _ _ q₀ Xf sf op V hAn hGerm
  refine hTripleAt T hTL Ω U P' θb ϱ' α₀ α₁ εp γ hθ' hSum hγ hγ' E q₀ Xf sf op hAn ?_
  filter_upwards [hGerm] with q hq
  obtain ⟨hGeo,hU,hReg,hα₀,hα₀cap,hP,hα₁,hX,hCov,hεp,hεpPair,hαpair,hεpAvg,hαAvg,hTotal⟩ := hq.1
  have hCut : P'.cutoff N cAvg ≤ P'.cutoff N cAvgT := by
    unfold RetainedPropagatorCorollaryParameters.cutoff retainedWalkThreshold
    exact div_le_div_of_nonneg_right
      (min_le_min_left _ (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))) (by positivity)
  exact ⟨⟨hGeo,hU,hReg,hα₀,hα₀cap.trans (div_le_div_of_nonneg_right hCut (by norm_num)),
      hP,hα₁,hX,hCov,hεp,hεpPair.trans (min_le_right _ _),hαpair.trans (min_le_right _ _),
      hεpAvg.trans (min_le_right _ _),hαAvg.trans (min_le_right _ _),
      hTotal.trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))⟩,hq.2⟩

/-- The base-setting lemma gives all four applications on the same
rebased sequence and with common physical pair data. -/
theorem retained_base_operators (R : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {cS : ℝ} (hcS : cS ≤ retainedVectorSchauderGaugeCutoff N) :
    RetainedBaseOperatorsTheorem hG R.L cS := by
  obtain ⟨P,cPair,cAvg,c₆,θ,ϱ,CQ,κRef,γb,CT,hcPair,hcAvg,hc₆,hθ,hRate,hθr,hCQ,hκRef,hγb,hCT,hSetup⟩ :=
    retained_pair_operator_setup R G hG hGc hconn hcS
  obtain ⟨mBox,hBox⟩ := retained_landau_box_at_least R G hG hGc hconn
  have hL : (1 : ℝ) < R.L := by exact_mod_cast (show 1 < R.L from lt_of_lt_of_le (by decide) R.three_le_L)
  let Q := retainedBaseCommonParameters hL P mBox
  have hR : 2 ≤ Q.size.R_sf := by
    have hR₁ := Q.size.R_sf_ge
    have hL₃ := R.three_le_L
    omega
  have hMargin : 2 ≤ Q.size.R_sf * R.L^Q.size.m₁ :=
    hR.trans (Nat.le_mul_of_pos_right _ (pow_pos R.Lpos _))
  obtain ⟨c₅,B₂,hc₅,hB₂,hGauge⟩ := hBox Q.size.m₁ Q.size.R_sf (le_max_right _ _)
    Q.size.R_sf_ge R.three_le_L R.L_odd hMargin
  have hBase := retained_base_setting_from_uniform_box hG hGc hconn Q cPair cAvg c₆ cS θ ϱ hcAvg hB₂ hGauge
  refine ⟨Q,cPair,cAvg,c₆,θ,ϱ,CQ,κRef,γb,CT,c₅,B₂,hcPair,hcAvg,hc₆,hθ,hRate,hθr,
    hCQ,hκRef,hγb,hCT,hc₅,hB₂,hBase,?_⟩
  intro β hβ hβ₁
  obtain ⟨cDiv,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,cTr,CTr,hcDiv,hcDivP,hBd,hc₄,hκ,hκ',ha₃',ha₃r,ha₄,
    ha₄',hC₄,hC₆,hcTr,hCTr,hFixed,hTriple⟩ := hSetup β hβ hβ₁
  refine ⟨cDiv,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,cTr,CTr,hcDiv,hcDivP,hBd,hc₄,hκ,hκ',ha₃',ha₃r,ha₄,
    ha₄',hC₄,hC₆,hcTr,hCTr,?_⟩
  intro B hB
  obtain ⟨c₄t,κt,κt',a₅,C₇,hc₄t,hκt,hκt',ha₅,hC₇,ha₅B,hC₇B,ha₅r,hTripleAt⟩ := hTriple B hB
  refine ⟨c₄t,κt,κt',a₅,C₇,hc₄t,hκt,hκt',ha₅,hC₇,ha₅B,hC₇B,ha₅r,?_⟩
  intro S hSL
  exact retained_base_apply_all_operators hG hSL hL P mBox hRate hθr (hBase S hSL) hFixed hTripleAt

/-- A regular pair supplies the operators and both fixed-point
propositions at its actual converted divergence sources. -/
theorem retained_regular_pair_operators (R : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {cS : ℝ} (hcS : cS ≤ retainedVectorSchauderGaugeCutoff N) :
    RetainedRegularOperatorsTheorem hG R.L cS := by
  obtain ⟨P,cPair,cAvg,c₆,θ,ϱ,CQ,κRef,γb,CT,hcPair,hcAvg,hc₆,hθ,hRate,hθr,hCQ,hκRef,hγb,hCT,hSetup⟩ :=
    retained_pair_operator_setup R G hG hGc hconn hcS
  refine ⟨P,cPair,cAvg,c₆,θ,ϱ,CQ,κRef,γb,CT,hcPair,hcAvg,hc₆,hθ,hRate,hθr,hCQ,hκRef,hγb,hCT,?_⟩
  intro β hβ hβ₁
  obtain ⟨cDiv,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,cTr,CTr,hcDiv,hcDivP,hBd,hc₄,hκ,hκ',ha₃',ha₃r,ha₄,
    ha₄',hC₄,hC₆,hcTr,hCTr,hFixed,hTriple⟩ := hSetup β hβ hβ₁
  refine ⟨cDiv,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,cTr,CTr,hcDiv,hcDivP,hBd,hc₄,hκ,hκ',ha₃',ha₃r,ha₄,
    ha₄',hC₄,hC₆,hcTr,hCTr,?_⟩
  intro B hB
  obtain ⟨c₄t,κt,κt',a₅,C₇,hc₄t,hκt,hκt',ha₅,hC₇,ha₅B,hC₇B,ha₅r,hTripleAt⟩ := hTriple B hB
  refine ⟨c₄t,κt,κt',a₅,C₇,hc₄t,hκt,hκt',ha₅,hC₇,ha₅B,hC₇B,ha₅r,?_⟩
  intro T hTL Ω U hGeo hU hWalk α₀ α₁ hα₀ hα₁ hReg hSmall X hXc hX K ψ p γ hγ hK hSkew hψ hp hDiv
    εp γ' V J p'
  let P' := hTL.symm ▸ P
  have hRegular := retained_regular_pair_setting_with_source hG hGc hconn
    P' cPair cAvg c₆ cS θ ϱ hcAvg Ω U hGeo hU α₀ hα₀ hReg
  obtain ⟨hBg,hSource⟩ := hRegular X α₁ hα₁ hXc hX hSmall
  have hγ' : 0 ≤ γ' := by dsimp only [γ']; positivity
  have hWitness : RetainedPairDivergenceWitness G V J β γ' K ψ p' :=
    hSource β γ hβ hβ₁ hγ K ψ p hK hSkew hψ hp hDiv
  refine ⟨⟨hBg,hβ,hβ₁,hγ',K,ψ,p',hWitness⟩,?_,?_⟩
  · intro hγcut
    have hJ : J = landauDivergenceCurrent V K ψ p' := hWitness.2.2.2.2.1
    have hWitness' : RetainedPairDivergenceWitness G V (landauDivergenceCurrent V K ψ p') β γ' K ψ p' :=
      hJ ▸ hWitness
    obtain ⟨hOps,hFix⟩ := hFixed T hTL Ω U X K ψ p' α₀ α₁ εp γ' hγ' hγcut hBg hWalk hWitness'
    refine ⟨?_,hOps,hFix⟩
    rw [hJ]
    exact hOps.1.1
  · intro hγcut E _ _ _ q₀ Xf sf op Vf _ _ hAn hGerm
    have hRate' : P'.rate = P.rate := (uniform_divergence_rate_cast (N := N) hTL P).1
    have hθ' : θ / 2 ≤ P'.rate / 8 := by
      rw [hRate']
      linarith only [hθr, hRate]
    have hSum : T.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hGeo.2.2.1)
    refine hTripleAt T hTL Ω U P' θ ϱ α₀ α₁ εp γ' hθ' hSum hγ' hγcut E q₀ Xf sf op hAn ?_
    filter_upwards [hGerm] with q hq
    have hBgq := (hRegular (Xf q) α₁ hα₁ hq.1 hq.2.1 hSmall).1
    exact ⟨retained_base_background_to_triple P' Ω U (Xf q) hBgq,hq.2.2⟩

end

end CoreLean.WalkLocal
