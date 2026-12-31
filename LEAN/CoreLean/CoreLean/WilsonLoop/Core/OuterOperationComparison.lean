module

public import CoreLean.WilsonLoop.Core.OuterOperationExcess
public import CoreLean.WilsonLoop.Core.OuterFamilyCommon

/-!
# The comparison family in the units of the common sequence

Core, `prop:third-configuration` and `prop:chain-excess`. The comparison
field and the excess use the same transformation. In the contribution
of the second flow we retain the change from the old to the common unit.
-/

@[expose] public section

open Set Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label AverageHolo _root_.CoreLean.RetainedVariational SmallFieldBlocks SequenceIndex Transports LatticePaths LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

open RetainedSmallField
open Lattices WalkLocal


/-- The comparison with the second configuration, with the scale ratios
in the bounds for the first form and the current (`eq:chain-entry`). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_family_thirdScaled [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) (hlarge : 28 ≤ L) :
    ∃ δ C Cm Cd A₀ c ϱ ρ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ Cm ∧ 0 ≤ Cd ∧ 1 ≤ A₀ ∧ 0 < c ∧ 0 < ρ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C'.size)⦄, (∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) → (C'.cells n ℓ.ord_le).IsUnion Y₁ → (∀ X ∈ 𝒳, ((C'.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C'.pi n ℓ.ord_le).unionSites X ⊆ Y₁) → (C'.pi n ℓ.ord_le).IsUnion Y₂ → Y₁ ⊆ Y₂ →
      -- the real centres
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 < ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.supportPlus) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.supportPlus) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ ⦃V' : Data G C'.toScales⦄, IsRegularData 𝔫.cubeTest.hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) V' ε → ∀ ⦃η η' : ℝ⦄, 0 < η → 0 ≤ η' → A₀ * (η + η') ≤ ε → 2048 * η ≤ 1 →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))) (V'.toComplex i) η' (C'.complexAverages Z.field₁.toConfig i)) →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))) (V'.toComplex i) η' (C'.complexAverages Z.field₂.toConfig i)) →
      -- the links over the family
      ∀ ⦃A : ℂ → ℓ.ChainArguments N⦄, letI c₁ := fun z ↦ h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₁ Y₂ Y₃ Z (A z); letI c₂ := fun z ↦ h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₂ Y₃ Z (A z)
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.supportPlus)) ((ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η
        (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 (A (y * Complex.I)) Y₁) (A (y * Complex.I)).form₁ (c₂ (y * Complex.I)) i)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi ∩ C'.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) η
        (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 (A (y * Complex.I)).cutReference (A (y * Complex.I)).config) (A (y * Complex.I)).form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₃ Z (A (y * Complex.I))) i)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.supportPlus), b ∈ ℓ.toDomainSeq.layerBonds i hi → AnalyticAt ℂ (fun z ↦ (Z.pairLabelData P 𝒳 (A z) Y₁ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.supportPlus), b ∈ ℓ.toDomainSeq.layerBonds i hi → Z.pairLabelData P 𝒳 (A x) Y₁ i b.1 b.2 ∈ G.carrier) →
      ∀ ⦃U₀ : GField G C'.size⦄ ⦃B : ℂ → Form1 N C'.size⦄ ⦃k₂ : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄, ℓ.toDomainSeq.IsFamilyMoveOn G ρ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) U₀ B (fun z ↦ (A z).form₁) k₂ c₂ →
      -- the rows at each member
      ∀ ⦃κ₀ : ∀ i, Fin 4 × Site (C'.cellNum i) → ℝ⦄, (∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)), κ₀ i b ≤ 1 / 2 ^ 30) →
      ∀ ⦃ηg : Site C'.size → ℝ⦄, (∀ x, 0 < ηg x) → (∀ x, ηg x ≤ η) → (∀ x, ηg (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) ≤ ηg x) → (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ g : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ ηg x ∧ g x = expU (Complex.I • l)) ∧ ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)),
        ∃ Y ∈ G.lieC, ‖Y‖ ≤ κ₀ i b ∧ C'.complexAverages (c₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y) * (C'.complexAverages (c₂ (y * Complex.I))).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge g) i b.1 b.2) →
      ∀ ⦃κ : Site C'.size → ℝ⦄, (∀ x, 0 < κ x) →
      (∀ x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus), ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)),
        κ₀ i b ≤ κ x * Real.exp (δ * (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).siteDist (SmallFieldBlocks.bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) ((C'.cells i hi).centre b.2))) →
      -- the second link as a collar flow over the base, near a set `X`
      ∀ ⦃e' R' e'' R'' : ℕ⦄ [NeZero R'] ⦃he' : e' ≤ C'.mT⦄ ⦃he'' : e'' ≤ C'.mT⦄ ⦃𝔖 : LocalisedSetting (S := C'.toScales) he'' R'' he' R'⦄ ⦃ν : FlowNumbers⦄ ⦃Cfl cg t₀ τ₀ β : ℝ⦄ ⦃Cβ : ℝ → ℝ⦄ ⦃V : SupportField G 𝔖.X⦄ ⦃Zr : MinimiserCentre G C'.toScales⦄ ⦃σ ϱd s : Site C'.size → ℝ⦄ ⦃X : Finset (Site C'.size)⦄,
      C'.L ≤ R'' * C'.L ^ e'' → 0 ≤ t₀ → V ∈ regularFields 𝔖.D 𝔖.X hG t₀ → 0 ≤ ν.rate → 0 ≤ Cfl → 0 < β → β ≤ ν.βd → β ≤ 1 → (∀ x ∈ X, ∀ μ, (μ, x) ∈ bondsIn (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))) →
      (∀ x ∈ X, ∀ x', d1 x x' ≤ C'.L ^ 𝔖.D.toDomSeq.sc x → x' ∈ 𝔖.Y) → (∀ x ∈ X, (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x) → (∀ x ∈ X, 512 * (C'.L : ℝ) ^ 2 * Real.sqrt N * (t₀ + τ₀ + (Cfl + Cβ β) * σ x) ≤ 1) → (∀ x ∈ X, (Cfl + Cβ β) * σ x ≤ 1 / 8192) → τ₀ ≤ 1 / 4096 →
      (∀ x ∈ X, 4 * (C * κ x) ≤ 1 / 8192) → (∀ x ∈ X, ϱd x ≤ 1 / 8192) → (∀ x ∈ X, C * κ x ≤ s x) → (∀ b ∈ innerBondsIn X, ∀ μ ≠ b.1, C * κ (b.2 - unit _ μ) ≤ s b.2) →
      ∀ ⦃I : ℂ → FlowArgument N C'.toScales⦄ ⦃𝔶 𝔄 : ℂ → Form1 N C'.size⦄ ⦃gf : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄,
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Zr t₀ τ₀ (I (v * Complex.I)) (𝔶 (v * Complex.I)) (gf (v * Complex.I))) → (∀ v ∈ Set.Icc (-1 : ℝ) 1, IsBaseRep 𝔖 hG ν.βd τ₀ (V.extend 1).toConfig (I (v * Complex.I)).form (I (v * Complex.I)).config) →
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) (c₂ (v * Complex.I)) ((expMul (C'.spacing 0 : ℂ) (𝔶 (v * Complex.I)) (I (v * Complex.I)).config).gauge (k₂ (v * Complex.I)))) →
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn X, 𝔄 (v * Complex.I) b.1 b.2 ∈ G.lieC) ∧ ∀ x ∈ X, unitNorm (V.extend 1).toConfig (𝔄 (v * Complex.I)) ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).spacingAt x) x ≤ ϱd x) →
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X, ∀ x' ∈ 𝔖.Y, d1 x' x ≤ C'.L ^ 𝔖.D.toDomSeq.sc x → 𝔖.linkSource ν.rate β (V.extend 1).toConfig (I (v * Complex.I)).move (I (v * Complex.I)).exponent x' ≤ σ x) →
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ ((I z).config b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (v * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ 𝔶 z b.1 b.2) (v * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ 𝔄 z b.1 b.2) (v * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn X, (I x).config b.1 b.2 ∈ G.carrier ∧ 𝔶 x b.1 b.2 ∈ G.lie ∧ 𝔄 x b.1 b.2 ∈ G.lie) ∧ ∀ x' ∈ X, k₂ x x' ∈ G.carrier) →
      -- the excess
      ∃ (𝔡 : ℂ → Form1 N C'.size) (F : ℂ → SecondEntryForms N C'.size) (w : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        (∀ v ∈ Set.Icc (-1 : ℝ) 1, (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).IsExcessOn hG X β (V.extend 1).toConfig (expMul (C'.spacing 0 : ℂ) (𝔄 (v * Complex.I)) (I (v * Complex.I)).config) (I (v * Complex.I)).config
          (fun x ↦
            let q := (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).spacingAt x / 𝔖.D.spacingAt x
            8 * (4 * (C * κ x) + q * ((Cfl + Cβ β) * σ x) + ϱd x) +
              q ^ 2 * (5125 * N * ((Cfl + Cβ β) * σ x)) + 2 * 4 * s x) (𝔡 (v * Complex.I)) (F (v * Complex.I)) ∧
          EqOnBondsIn X (c₁ (v * Complex.I)) ((expMul (C'.spacing 0 : ℂ) (𝔡 (v * Complex.I)) (expMul (C'.spacing 0 : ℂ) (𝔄 (v * Complex.I)) (I (v * Complex.I)).config)).gauge (w (v * Complex.I))) ∧
          (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).HasOuterDecay G (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) X
            (expMul (C'.spacing 0 : ℂ) (𝔶 (v * Complex.I)) (I (v * Complex.I)).config)
            (expMul (C'.spacing 0 : ℂ) (𝔡 (v * Complex.I)) (expMul (C'.spacing 0 : ℂ) (𝔄 (v * Complex.I)) (I (v * Complex.I)).config))
            (Cm * ε) (fun x ↦ Cd * κ x) ∧
          ∀ x ∈ X, ∃ p ∈ G.complexified, ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (C * κ x) + 128 * ηg x ∧ w (v * Complex.I) x = p * k₂ (v * Complex.I) x) ∧
        (∀ v ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ 𝔡 z b.1 b.2) (v * Complex.I)) ∧ SecondEntryForms.IsAnalyticOn X F (v * Complex.I) ∧ ∀ x ∈ X, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (v * Complex.I)) ∧
        ∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn X, 𝔡 x b.1 b.2 ∈ G.lie) ∧ (F x).IsRealOn G X ∧ ∀ x' ∈ X, w x x' ∈ G.carrier := by
  rcases hK.exists_family_thirdConfigDecay hS hlarge with ⟨δ, C, Cm, Cd, A₀, c₁, ϱ₁, hδ, hC, hCm, hCd, hA, hc₁, hout⟩
  rcases hK.exists_analytic_thirdConfig hS with ⟨c₂, ϱ₂, C₂, ρ, hc₂, hC₂, hρ, hlink⟩
  refine ⟨δ, C, Cm, Cd, max A₀ 18, min c₁ c₂, max ϱ₁ ϱ₂, ρ, hδ, hC, hCm, hCd, hA.trans (le_max_left _ _), lt_min hc₁ hc₂, hρ, ?_⟩
  intro eMc hMc hϱ C' hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ hY₁c hsat hY₂ hY Z ε hε hεc hV₁ hZ₁ hV₂ hZ₂ V' hV' η η' hη hη' hAη hη32 hη₁ hη₂ A hm₁ hm₂ hDa hDr U₀ B k₂ hfam κ₀ hκ₀ ηg hηg hηg' hηb hex κ hκ hdom e' R' e'' R'' _ he' he'' 𝔖 ν Cfl cg t₀ τ₀ β Cβ V Zr σ ϱd s X
    hRM ht₀ hV hrate hCfl hβ hβd hβ₁ hXT hX hD hσs hσm hτ₀ hκX hϱd hκs hκs' I 𝔶 𝔄 gf hfl hbase hc₂eq h𝔄 hσ han hre
  have hsum : 0 ≤ η + η' := by linarith only [hη, hη']
  have hA₀ : A₀ * (η + η') ≤ ε := (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum).trans hAη
  have h18 : 18 * η ≤ ε := by linarith only [(mul_le_mul_of_nonneg_right (le_max_right A₀ 18) hsum).trans hAη, hη']
  -- the averages of the two configurations, and the comparison
  rcases hlink (eMc := eMc) (C' := C') (𝔫 := 𝔫) (n := n) (ℓ := ℓ) (P := P) (𝒳 := 𝒳)
    (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (ε := ε) (η := η) (A := A) (U₀ := U₀) (B := B) (k := k₂) hMc ((le_max_right _ _).trans hϱ) hL h𝔫 h𝒳 hY₁ hY₁c hsat hε (hεc.trans (min_le_right _ _)) hV₁ hZ₁ hη.le h18 hm₁ hDa hDr hfam with ⟨⟨an₁, an₂, re₁, re₂⟩, -, -⟩
  rcases hout (eMc := eMc) (C' := C') (𝔫 := 𝔫) (n := n) (ℓ := ℓ) (P := P) (𝒳 := 𝒳)
    (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (ε := ε) (η := η) (A := A) (η' := η') (V' := V') (κ₀ := κ₀) (κ := κ) hMc ((le_max_left _ _).trans hϱ) hL h𝔫 h𝒳 hY₁ hY₂ hY hε.le (hεc.trans (min_le_left _ _)) hV₁ hZ₁ hV₂ hZ₂ hV' hη hη' hA₀ hη₁ hη₂ hm₁ hm₂ an₁ an₂ re₁ re₂ hκ₀ hηg hηg' hex hκ hdom with ⟨g, H, k, ⟨-, hga, hgr⟩, hHr, hcmp⟩
  have hGc : G.carrier ≤ G.complexified := carrier_le_complexified G G.isClosed_mats (isConnected_iff_connectedSpace.2 inferInstance)
  have hXT' : X ⊆ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) := fun x hx ↦ (mem_bondsIn.1 (hXT x hx 0)).1
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ z x, u z x = (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge (g z) x * k₂ z x := ⟨_, fun _ _ ↦ rfl⟩
  have hua (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) (x : Site C'.size) (hx : x ∈ X) : AnalyticAt ℂ (fun z ↦ (u z x : Matrix (Fin N) (Fin N) ℂ)) (v * Complex.I) := by
    simp only [hu, Units.val_mul]
    exact (hga _ _).fun_mul (hfam.analyticAt_gauge v hv x (hXT' hx))
  have hk₂ (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) (x : Site C'.size) (hx : x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) : k₂ (v * Complex.I) x ∈ G.complexified ⊔ G.carrier ∧ ∀ Y, ‖Ad (k₂ (v * Complex.I) x)⁻¹ Y‖ ≤ 2 * ‖Y‖ := by
    have hx' : x ∈ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) ∩ ℓ.toDomainSeq.Ω 0 := Finset.mem_inter.2 ⟨hx, by rw [ℓ.toDomainSeq.Ω_zero]; exact Finset.mem_univ _⟩
    exact ⟨((hfam.isComplexMoveOn v hv).self_of_nhds 0 (Nat.zero_le _)).gauge_mem x hx',
      fun Y ↦ (((hfam.isComplexMoveOn v hv).self_of_nhds 0 (Nat.zero_le _)).gauge_le x hx' Y).2⟩
  have hreal : ∀ᶠ x : ℝ in 𝓝 0, ∀ x' ∈ X, u x x' ∈ G.carrier := hre.mono fun x h x' hx' ↦ by
    rw [hu]
    exact mul_mem (hgr _ _) (h.2 x' hx')
  -- the second configuration after the transformation
  have hV₂ (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) : EqOnBondsIn (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) ((h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₂ Y₃ Z (A (v * Complex.I))).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge (g (v * Complex.I))))
      ((expMul (C'.spacing 0 : ℂ) (𝔶 (v * Complex.I)) (I (v * Complex.I)).config).gauge (u (v * Complex.I))) := by
    intro b hb
    specialize hc₂eq v hv b hb
    beta_reduce at hc₂eq
    simp only [Config.gauge, hc₂eq, hu]
    group
  have hustab (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) : (∀ x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus), u (v * Complex.I) x ∈ G.lieCStabilizer) ∧ ∀ x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus), ∀ Y, ‖Ad (u (v * Complex.I) x)⁻¹ Y‖ ≤ 4 * ‖Y‖ := by
    refine ⟨fun x hx ↦ ?_, fun x hx Y ↦ ?_⟩
    · rw [hu]
      rcases (hcmp v hv).1 (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) with ⟨l, hl, -, e⟩
      refine mul_mem ?_ (sup_le (G.complexified_le_lieCStabilizer hG) G.carrier_le_lieCStabilizer (hk₂ v hv x hx).1)
      change g (v * Complex.I) (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) ∈ _
      rw [e]
      exact G.complexified_le_lieCStabilizer hG (expU_mem_complexified hG hl)
    · rcases (hcmp v hv).1 (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) with ⟨l, -, hl, e⟩
      have h₄ : u (v * Complex.I) x = expU (Complex.I • l) * k₂ (v * Complex.I) x := by
        rw [hu, ← e]
        rfl
      rw [h₄, mul_inv_rev, Ad_mul, ← expU_I_smul_neg]
      have h₅ : ‖Ad (expU (Complex.I • -l)) Y‖ ≤ 2 * ‖Y‖ := norm_Ad_expU_I_le (X := -l) (by rw [norm_neg]; linarith only [hl, hηg' (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x), hη32]) Y
      exact ((hk₂ v hv x hx).2 _).trans (by linarith only [h₅])
  have hreal' : ∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn X, (I x).config b.1 b.2 ∈ G.carrier ∧ 𝔶 x b.1 b.2 ∈ G.lie ∧ H x b.1 b.2 ∈ G.lie ∧ 𝔄 x b.1 b.2 ∈ G.lie) ∧ ∀ x' ∈ X, u x x' ∈ G.carrier := by
    filter_upwards [hre, hreal, hHr] with x e₁ e₂ e₃
    exact ⟨fun b hb ↦ ⟨(e₁.1 b hb).1, (e₁.1 b hb).2.1, e₃.1 _ _, (e₁.1 b hb).2.2⟩, e₂⟩
  -- the factor of the transformation before `k₂`
  have hηb' (x : Site C'.size) : 2048 * ηg x ≤ 1 := (mul_le_mul_of_nonneg_left (hηg' x) (by norm_num)).trans hη32
  have hp (v : ℝ) (hv : v ∈ Set.Icc (-1 : ℝ) 1) (x : Site C'.size) (hx : x ∈ X) : ∃ p ∈ G.complexified, ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (C * κ x) + 128 * ηg x ∧ k (v * Complex.I) x * u (v * Complex.I) x = p * k₂ (v * Complex.I) x := by
    rcases (hcmp v hv).1 (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) with ⟨l, hl, hl₁, e⟩
    have h₁ : ‖(k (v * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * κ x :=
      (le_add_of_nonneg_left (mul_nonneg (C'.spacing_pos _).le (norm_nonneg _))).trans ((hcmp v hv).2.2.2.1.size_le x (hXT' hx))
    have h₂ : ‖(expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 128 * ηg x := (norm_expU_I_smul_sub_one_le_two_mul (by linarith only [hl₁, hηb x, hηb' x])).trans (by linarith only [hl₁, hηb x])
    have h₃ : ‖(expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 := by
      have h₄ : ‖(expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ‖(expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1‖ + ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ := by simpa only [sub_add_cancel] using norm_add_le ((expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1) 1
      rw [norm_one] at h₄
      linarith only [h₂, h₄, hηb' x]
    refine ⟨k (v * Complex.I) x * expU (Complex.I • l), mul_mem ((hcmp v hv).2.2.2.1.gauge_mem_complexified x) (expU_mem_complexified hG hl), ?_, ?_⟩
    · have e₁ : ((k (v * Complex.I) x * expU (Complex.I • l) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 = ((k (v * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) - 1) * (expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) + ((expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
        rw [Units.val_mul, sub_mul, one_mul]
        abel
      rw [e₁]
      have h₅ : ‖((k (v * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) - 1) *
          (expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ C * κ x * 2 := (norm_mul_le ((k (v * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) - 1) (expU (Complex.I • l) : Matrix (Fin N) (Fin N) ℂ)).trans (mul_le_mul h₁ h₃ (norm_nonneg _) ((norm_nonneg _).trans h₁))
      exact (norm_add_le _ _).trans (by linarith only [h₅, h₂])
    · rw [hu, ← e, mul_assoc]
      rfl
  rcases DomainSeq.exists_family_scaledExcess
    (S := C'.toScales) (hG := hG) (𝔖 := 𝔖) (ν := ν) (Cfl := Cfl) (cg := cg) (Cβ := Cβ)
    (β := β) (V := V) (Z := Zr) (σ := σ) (t₀ := t₀) (τ₀ := τ₀) (I := I) (y := 𝔶) (𝔄 := 𝔄) (g := gf)
    (D := h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (X := X) (T := Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) (r := ϱd) (t := fun x ↦ C * κ x) (s := s) (M := 4) (u := u) (k := k) (H := H) (V₂ := fun z ↦ (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₂ Y₃ Z (A z)).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge (g z)))
    (c₁ := fun z ↦ h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₁ Y₂ Y₃ Z (A z))
    hGc hRM ht₀ hV hrate hCfl hβ hβd hβ₁ hXT hX hD (by norm_num) hσs hσm hτ₀ hκX hϱd (fun x hx ↦ by linarith only [hκX x hx]) hκs hκs' (fun v hv ↦ (hcmp v hv).2.2.2.1) hfl hbase hV₂ (fun v hv ↦ ⟨(hustab v hv).1, fun x hx ↦ (hustab v hv).2 x (hXT' hx)⟩) h𝔄 hσ (fun v hv b hb ↦ (han v hv b hb).1)
    (fun v hv b hb ↦ (han v hv b hb).2.1) (fun v hv b _ ↦ (hcmp v hv).2.1 b.1 b.2) (fun v hv b hb ↦ (han v hv b hb).2.2) hua hreal' with ⟨𝔡, F, h₁, h₂, h₃⟩
  · refine ⟨𝔡, F, fun z x ↦ k z x * u z x, fun v hv ↦ ⟨(h₁ v hv).1, (h₁ v hv).2,
      (hcmp v hv).2.2.2.2.outerDecayOfMove (X := X) (u := u (v * Complex.I))
        (hcmp v hv).2.2.2.1.toIsFormMove hXT' (hV₂ v hv) (hustab v hv).2 (h₁ v hv).2, hp v hv⟩, fun v hv ↦ ⟨(h₂ v hv).1, (h₂ v hv).2, fun x hx ↦ ?_⟩, ?_⟩
    · simp only [Units.val_mul]
      exact ((hcmp v hv).2.2.1 x).fun_mul (hua v hv x hx)
    · filter_upwards [h₃, hreal, hHr] with x e₁ e₂ e₃
      exact ⟨e₁.1, e₁.2, fun x' hx' ↦ mul_mem (e₃.2 x') (e₂ x' hx')⟩

end CoreLean.WilsonLoop

end
