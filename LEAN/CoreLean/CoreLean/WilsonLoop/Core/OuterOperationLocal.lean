module

public import CoreLean.WilsonLoop.Core.OuterOperationLinks
public import CoreLean.WilsonLoop.Core.OuterOperationComparison
public import CoreLean.WilsonLoop.Core.OuterFamilyBase
public import CoreLean.WilsonLoop.Core.ExcessFamily

/-!
# The outer family with the localised minimiser

Core, `prop:third-configuration`, `prop:chain-excess`, `prop:membership-chain`
and `prop:chain-membership`(iii). The estimates use the domains of the label.
The minimiser has the domains of the refinement on the reading set.
The second flow uses the same source bound for the excess and for the
Hölder estimate, at the exponent of `eq:chain-sources`.
-/

@[expose] public section

open Set Filter Topology Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label AverageHolo _root_.CoreLean.RetainedVariational SmallFieldBlocks SequenceIndex Transports LatticePaths LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

open RetainedSmallField

open Lattices SeqDom SequenceAverages PairConcrete

private theorem outerRadiiSmallOn {S : SeqDom} {ρ : StepRadii} (hL : 28 ≤ S.L)
    (hv : ρ.IsValid N S.L) (i : ℕ) : √N * ρ.ρ₀ i ≤ 1 / 512 ∧ ρ.ρ₁ i ≤ 1 / 1024 := by
  have hN₁ : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hL₁ : (28 : ℝ) ≤ (S.L : ℝ) := by exact_mod_cast hL
  have h₁ : (S.L : ℝ) ^ 2 * (ρ.ρ₀ i + ρ.ρ₁ i) ≤ 1 / (512 * √N) := hv.small i
  have h₂ : 0 ≤ ρ.ρ₀ i := hv.ρ₀_nonneg i
  have h₃ : 0 ≤ ρ.ρ₁ i := hv.ρ₁_nonneg i
  have h₅ : 2 * (ρ.ρ₀ i + ρ.ρ₁ i) ≤ (S.L : ℝ) ^ 2 * (ρ.ρ₀ i + ρ.ρ₁ i) :=
    mul_le_mul_of_nonneg_right ((by linarith only [hL₁] : (2 : ℝ) ≤ S.L).trans
      (le_self_pow₀ (by linarith only [hL₁]) two_ne_zero)) (add_nonneg h₂ h₃)
  have h₆ : 1 / (512 * √(N : ℝ)) ≤ 1 / 512 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hN₁])
  refine ⟨?_, by linarith only [h₅, h₁, h₆, h₂]⟩
  have h₇ : ρ.ρ₀ i ≤ 1 / (512 * √N) := by linarith only [h₁, h₂, h₃, h₅]
  exact (mul_le_mul_of_nonneg_left h₇ (zero_le_one.trans hN₁)).trans_eq (by field_simp)

/-- The outer family on a set with room for the common cubes, at the
scale of the label (`prop:chain-membership`(iii)). The transformation
`w` relates it to the third configuration for the gluing in `prop:third-pair`.
The excess is returned as well: near the old region it gives the bounds in the unit `a_h` (`OuterFamilyNear.lean`). -/
theorem MinimiserConstants.IsMinimalOrbit.exists_outerFamilyOn [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) (hlarge : 28 ≤ L) :
    ∃ δ C Cm Cd A₀ c ϱ rF Am Bm Kg : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ Cm ∧ 0 ≤ Cd ∧ 1 ≤ A₀ ∧ 0 < c ∧ 0 < rF ∧ 1 ≤ Am ∧ 1 ≤ Bm ∧ 0 < Kg ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C'.size)⦄, (∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) → (C'.cells n ℓ.ord_le).IsUnion Y₁ → (∀ X ∈ 𝒳, ((C'.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C'.pi n ℓ.ord_le).unionSites X ⊆ Y₁) → (C'.pi n ℓ.ord_le).IsUnion Y₂ → Y₁ ⊆ Y₂ →
      -- the real centres
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 < ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ ⦃V' : Data G C'.toScales⦄, IsRegularData 𝔫.cubeTest.hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V' ε → ∀ ⦃η η' : ℝ⦄, 0 < η → 0 ≤ η' → A₀ * (η + η') ≤ ε → 2048 * η ≤ 1 →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) η' (C'.complexAverages Z.field₁.toConfig i)) →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) η' (C'.complexAverages Z.field₂.toConfig i)) →
      -- the links over the family
      ∀ ⦃A : ℂ → ℓ.ChainArguments N⦄, letI c₁ := fun z ↦ h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z (A z); letI c₂ := fun z ↦ h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A z)
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η
        (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 (A (y * Complex.I)) Y₁) (A (y * Complex.I)).form₁ (c₂ (y * Complex.I)) i)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi ∩ C'.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) η
        (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 (A (y * Complex.I)).cutReference (A (y * Complex.I)).config) (A (y * Complex.I)).form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z (A (y * Complex.I))) i)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∈ ℓ.toDomainSeq.layerBonds i hi → AnalyticAt ℂ (fun z ↦ (Z.pairLabelData P 𝒳 (A z) Y₁ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∈ ℓ.toDomainSeq.layerBonds i hi → Z.pairLabelData P 𝒳 (A x) Y₁ i b.1 b.2 ∈ G.carrier) →
      ∀ ⦃U₀ : GField G C'.size⦄ ⦃B : ℂ → Form1 N C'.size⦄ ⦃k₂ : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄, ℓ.toDomainSeq.IsFamilyMoveOn G rF (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) U₀ B (fun z ↦ (A z).form₁) k₂ c₂ →
      -- the rows at each member
      ∀ ⦃κ₀ : ∀ i, Fin 4 × Site (C'.cellNum i) → ℝ⦄, (∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), κ₀ i b ≤ 1 / 2 ^ 30) →
      ∀ ⦃ηg : Site C'.size → ℝ⦄, (∀ x, 0 < ηg x) → (∀ x, ηg x ≤ η) → (∀ x, ηg (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) ≤ ηg x) → (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ g : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ ηg x ∧ g x = expU (Complex.I • l)) ∧ ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)),
        ∃ Y ∈ G.lieC, ‖Y‖ ≤ κ₀ i b ∧ C'.complexAverages (c₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y) * (C'.complexAverages (c₂ (y * Complex.I))).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge g) i b.1 b.2) →
      ∀ ⦃κ : Site C'.size → ℝ⦄, (∀ x, 0 < κ x) →
      (∀ x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport), ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)),
        κ₀ i b ≤ κ x * Real.exp (δ * (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).siteDist (SmallFieldBlocks.bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) ((C'.cells i hi).centre b.2))) →
      -- the second link as a collar flow over the base, near a set `X`
      ∀ ⦃e' R' e'' R'' : ℕ⦄ [NeZero R'] ⦃he' : e' ≤ C'.mT⦄ ⦃he'' : e'' ≤ C'.mT⦄ ⦃𝔖 : LocalisedSetting (S := C'.toScales) he'' R'' he' R'⦄ ⦃ν : FlowNumbers⦄ ⦃Cfl cg t₀ τ₀ : ℝ⦄ ⦃Cβ : ℝ → ℝ⦄ ⦃V : SupportField G 𝔖.X⦄ ⦃Zr : MinimiserCentre G C'.toScales⦄ ⦃σ ϱd s : Site C'.size → ℝ⦄ ⦃X : Finset (Site C'.size)⦄,
      C'.L ≤ R'' * C'.L ^ e'' → 0 ≤ t₀ → IsReferenceField 𝔖 hG t₀ V → 0 ≤ ν.rate → 0 ≤ Cfl → 0 ≤ Cβ ν.βd → 0 < ν.βd → ν.βd < 1 → (∀ x ∈ X, ∀ μ, (μ, x) ∈ bondsIn (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) →
      (∀ x ∈ X, ∀ x', d1 x x' ≤ C'.L ^ 𝔖.D.toDomSeq.sc x → x' ∈ 𝔖.Y) → (∀ x ∈ X, (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq.sc x ≤ 𝔖.D'.toDomSeq.sc x) → (∀ x ∈ X, 512 * (C'.L : ℝ) ^ 2 * Real.sqrt N * (t₀ + τ₀ + (Cfl + Cβ ν.βd) * σ x) ≤ 1) → (∀ x ∈ X, (Cfl + Cβ ν.βd) * σ x ≤ 1 / 8192) → τ₀ ≤ 1 / 4096 →
      (∀ x ∈ X, 4 * (C * κ x) ≤ 1 / 8192) → (∀ x ∈ X, ϱd x ≤ 1 / 8192) → (∀ x ∈ X, C * κ x ≤ s x) → (∀ b ∈ innerBondsIn X, ∀ μ ≠ b.1, C * κ (b.2 - unit _ μ) ≤ s b.2) →
      ∀ ⦃I : ℂ → FlowArgument N C'.toScales⦄ ⦃𝔶 𝔄 : ℂ → Form1 N C'.size⦄ ⦃gf : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄,
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Zr t₀ τ₀ (I (v * Complex.I)) (𝔶 (v * Complex.I)) (gf (v * Complex.I))) → (∀ v ∈ Set.Icc (-1 : ℝ) 1, 𝔖.IsFlowBase hG ν V Zr τ₀ (I (v * Complex.I)).toFlowBase) →
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (c₂ (v * Complex.I)) ((expMul (C'.spacing 0 : ℂ) (𝔶 (v * Complex.I)) (I (v * Complex.I)).config).gauge (k₂ (v * Complex.I)))) →
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn X, 𝔄 (v * Complex.I) b.1 b.2 ∈ G.lieC) ∧ ∀ x ∈ X, unitNorm (V.extend 1).toConfig (𝔄 (v * Complex.I)) ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).spacingAt x) x ≤ ϱd x) →
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X, ∀ x' ∈ 𝔖.Y, d1 x' x ≤ C'.L ^ 𝔖.D.toDomSeq.sc x → 𝔖.linkSource ν.rate ν.βd (V.extend 1).toConfig (I (v * Complex.I)).move (I (v * Complex.I)).exponent x' ≤ σ x) →
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ ((I z).config b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (v * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ 𝔶 z b.1 b.2) (v * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ 𝔄 z b.1 b.2) (v * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn X, (I x).config b.1 b.2 ∈ G.carrier ∧ 𝔶 x b.1 b.2 ∈ G.lie ∧ 𝔄 x b.1 b.2 ∈ G.lie) ∧ ∀ x' ∈ X, k₂ x x' ∈ G.carrier) →

      -- The label of the argument and that of the reading set
      ∀ ⦃hD₀ : C'.eM ≤ C'.mT⦄ ⦃R₀ : ℕ⦄ [NeZero R₀]
        (D₀ : DomainSeq C'.toScales C'.eM hD₀ R₀) ⦃ρ : StepRadii⦄
        ⦃Ω Ω' : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))⦄
        ⦃Y Y' : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))⦄
        ⦃Λ : ℕ → Finset (Site C'.size)⦄,
      ρ.IsValid N D₀.toSeqDom.L → 4 < C'.size → Ω 0 = Set.univ → Ω' 0 = Set.univ →
      (∀ i, Ω' i = C'.toTorus (Λ i)) → Y' = C'.toTorus X → Y' ⊆ Y →
      let U := (V.extend 1).toConfig
      let Ub := fun z ↦ expMul (C'.spacing 0 : ℂ) (𝔄 z) (I z).config
      let D' := h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁
      let T' := Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)
      let β := (1 + ν.βd) / 2
      let rX := fun x ↦
        let q := D'.spacingAt x / 𝔖.D.spacingAt x
        8 * (4 * (C * κ x) + q * ((Cfl + Cβ ν.βd) * σ x) + ϱd x) +
          q ^ 2 * (5125 * N * ((Cfl + Cβ ν.βd) * σ x)) + 2 * 4 * s x
      ∀ ⦃A' : ℂ → Form1 N C'.size⦄ ⦃P₀ : ℂ → BaseForms N D₀.toSeqDom⦄,
      (∀ z, (P₀ z).A = Form1.cast D₀.size_eq_N0 (A' z)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I;
        ExplicitConditions D₀.toSeqDom G ν.βd Ω n Y (fun i ↦ ρ.θ * layerFactor ρ.β n i)
          ρ.ρ₀ ρ.ρ₁ ρ.CJ ((Ub z).cast D₀.size_eq_N0)
          (Form1.cast D₀.size_eq_N0 (current (C'.spacing 0 : ℂ) hG (I z).config))
          (U.cast D₀.size_eq_N0) (P₀ z).A (P₀ z).K (P₀ z).ψ (P₀ z).p) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom β Ω n Y
        (fun i ↦ ρ.θ * layerFactor ρ.β n i * ρ.ρ₁ i) (U.cast D₀.size_eq_N0)
        (Form1.cast D₀.size_eq_N0 (I (y * Complex.I)).form)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D₀.toSeqDom) Y P₀ (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, FormsReal (S := D₀.toSeqDom) G Y (P₀ x)) →
      -- The margins and the two allowances
      4 * C'.L ≤ 27 * C'.L ^ 𝔫.toBoundaryParams.eMc →
      (∀ x ∈ X, D'.unitCube x ⊆ T') → (∀ x ∈ X, D'.unitCube x ⊆ 𝔖.Y) →
      (C'.L : ℝ) ^ 2 * τ₀ ≤ 1 / 2048 →
      8 * holderDecayCost C'.toScales β (Cm * ε) < 1 / 256 →
      (∀ x ∈ X, rX x ≤ 1 / 1024) →
      (∀ x ∈ X, ∀ i ≤ n, x ∈ layerOf Λ n X i →
        ∀ m, InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) →
        i ≤ D'.toDomSeq.sc x ∧ D'.toDomSeq.sc x ≤ m ∧
        (i = m → 20 * ρ.CJ * ρ.Cα * rX x ≤
          min (ρ.β * ρ.θ / 2) ((1 - ρ.θ) * (1 - ρ.β)) * 2⁻¹ ^ (n - m) * ρ.ρ₀ m) ∧
        (i < m → 20 * ρ.CJ * ρ.Cα * (C'.spacing i / D'.spacingAt x * rX x) ≤
          min (ρ.β * ρ.θ / 2) ((1 - ρ.θ) * (1 - ρ.β)) * ρ.ρ₀ i) ∧
        holderRadiiRoom ρ.θ ρ.β ρ.ρ₁ n i m
          (C'.spacing i / D'.spacingAt x * (327680 * holderDecayCost C'.toScales β (Cd * κ x)) +
            C'.spacing i / 𝔖.D'.spacingAt x * ((C'.L : ℝ) ^ 2 * (Cfl * σ x)))) →
      -- The averages of the base with their centre, and the charts of the two sequences.  In the boxes `V'` is a transform of these averages.
      ∀ ⦃V₀ : Data G C'.toScales⦄ ⦃Z₀ : MinimiserCentre G C'.toScales⦄ ⦃h u q : Site C'.size → G.carrier⦄
        ⦃α s₀ B₃ ϱ' : ℝ⦄,
      IsRegularData 𝔫.cubeTest.hr D' T' V₀ ε →
      D'.IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG T' 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε V₀ Z₀ →
      ϱ' ≤ 27 * (C'.L : ℝ) ^ eMc →
      let q₀ := outerArgumentRadius ρ.θ ρ.β n ρ.ρ₁
      let t := outerBaseRadius L q₀ s₀ Cfl cg Kg
      η ≤ s₀ → 0 ≤ α → α ≤ c → t ≤ c → Am * (136 + 1539 * Bm) * t ≤ ε →
      -- The reference centre of the second flow and the bounds of its sources
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y →
      0 ≤ ν.a₀v → ν.a₀v ≤ flowGaugeRadius hr hG L → t₀ ≤ flowGaugeRadius hr hG L →
      (∀ x ∈ 𝔖.X, ∀ m < 𝔖.D.toDomSeq.sc x,
        (TransportRule.mean C'.toScales hr hG).chainStep hr (V.extend 1) m x = 1) →
      𝔖.IsReferenceCentre hr hG ν V Zr → 0 ≤ Zr.bound → Zr.bound * Zr.radius ≤ flowGaugeRadius hr hG L →
      q₀ ≤ flowGaugeRadius hr hG L → 0 ≤ cg → cg * s₀ ≤ 1 → Kg * q₀ ≤ 1 →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ 𝔖.Y, ∀ μ,
        𝔖.D'.spacingAt x * ‖(I (y * Complex.I)).form μ x‖ ≤ q₀) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1,
        𝔖.IsFlowSource ν.rate s₀ V (I (y * Complex.I)).move (I (y * Complex.I)).exponent) →
      let D := ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁
      let T := Y₁ ∩ ℓ.linkSupport
    ℓ.toDomainSeq.OuterAveragesAgree D 𝔫.cubeTest.hr T Z.field₂ →
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ D.layerBonds i hi ∩ C'.bondsWithin i hi T,
      C'.PlaqLeOnBlocks hi b Z.base α ∧
      (b ∉ ℓ.toDomainSeq.layerBonds i hi →
        ∃ u : Site C'.size → G.carrier,
          IsBaseStepChart (S := C'.toScales) hi b Z.base u Z.field₂.toConfig t ∧
          IsBaseStepChart (S := C'.toScales) hi b Z.base u (ℓ.toDomainSeq.gaugedMove (A (y * Complex.I)).form₁
            (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A (y * Complex.I)))) t) ∧
      (b ∈ ℓ.toDomainSeq.layerBonds i hi →
        b ∉ C'.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) →
        (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∈ C'.bondsWithin i hi (ℓ.componentInterior X) →
          G.IsMoveOn {b} ((Z.labelData X).toComplex i) s₀ ((A (y * Complex.I)).labelData X i)) ∧
        ((∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∉ C'.bondsWithin i hi (ℓ.componentInterior X)) →
          EqOnBondsIn (C'.bondCells hi b) (A (y * Complex.I)).config (Ub (y * Complex.I)) ∧
          EqOnBondsIn (C'.bondCells hi b) Z.base.toConfig U ∧
          ∀ a ∈ bondsIn (C'.bondCells hi b),
            (a.2.cast D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet D₀.toSeqDom Y) a.1 ∧
            ∃ m, InLayer D₀.toSeqDom Ω n m (a.2.cast D₀.size_eq_N0) ∧ i ≤ m + 1) ∨ Ub (y * Complex.I) a.1 a.2 = U a.1 a.2))) →
    (∀ i (hi : i ≤ C'.k), ∀ b ∈ D'.layerBonds i hi ∩ C'.bondsWithin i hi T',
      C'.PlaqLeOnBlocks hi b Z.base α ∧
        ∃ u : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          IsBaseStepChart (S := C'.toScales) hi b Z.base (D'.cellGauge h) (Z.field₂.toConfig.gauge u) t ∧
          ∃ Y ∈ G.lieC, ‖Y‖ ≤ s₀ ∧ C'.complexAverages Z.field₁.toConfig i b.1 b.2 =
            expU (Complex.I • Y) * (C'.complexAverages Z.field₂.toConfig i).gauge
              (fun y ↦ u ((C'.cells i hi).centre y)) b.1 b.2) →
    (∀ i (hi : i ≤ C'.k), ∀ b ∈ D'.layerBonds i hi ∩ C'.bondsWithin i hi T',
      V₀ i b.1 b.2 = Data.averages 𝔫.cubeTest.hr Z.base i b.1 b.2) →
      EqOnBondsIn X U (Z₀.field.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) →
      (∀ x ∈ X, q x * u x = h (bc D'.toDomSeq x)) →
      (∀ x ∈ X, C * κ x ≤ s₀) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X, ∃ e ∈ G.complexified,
        ‖(e : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ s₀ ∧
        k₂ (y * Complex.I) x = e * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) * (gf (y * Complex.I) x)⁻¹) →
      ∃ (W : ℂ → Config N (SequenceAverages.N0 D₀.toSeqDom)) (F : ℂ → BaseForms N D₀.toSeqDom)
        (w : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x,
          AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D₀.toSeqDom) Y' F (y * Complex.I)) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X,
          AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
        (∀ᶠ x : ℝ in 𝓝 0, (∀ μ a, W x μ a ∈ G.carrier) ∧
          FormsReal (S := D₀.toSeqDom) G Y' (F x) ∧ ∀ a ∈ X, w x a ∈ G.carrier) ∧
        ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I;
          let W' := (W z).cast D₀.size_eq_N0.symm;
          EqOnBondsIn X (c₁ z) (W'.gauge (w z)) ∧
          (∀ x ∈ X, ∃ p ∈ G.complexified, ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (C * κ x) + 128 * ηg x ∧ w z x = p * k₂ z x) ∧
          ExplicitConditions D₀.toSeqDom G ν.βd Ω' n Y' (ρ.factor .large n)
            ρ.ρ₀ ρ.ρ₁ ρ.CJ (W z) (current (aC D₀.toSeqDom) hG (W z))
            (U.cast D₀.size_eq_N0) (F z).A (F z).K (F z).ψ (F z).p ∧
          HasHolderBound D₀.toSeqDom β Ω' n Y' (fun i ↦ ρ.factor .large n i * ρ.ρ₁ i)
            (U.cast D₀.size_eq_N0) (F z).A ∧
          -- the Hölder bound at a lower scale, in the shells, and in the unit of the old region
          (∀ ⦃n' : ℕ⦄ ⦃Ω'' : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))⦄ ⦃Y'' : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))⦄
            ⦃Λ' : ℕ → Finset (Site C'.size)⦄ ⦃X' : Finset (Site C'.size)⦄ ⦃r : ℕ → ℝ⦄, n' ≤ n → Ω'' 0 = Set.univ → (∀ i, Ω'' i = C'.toTorus (Λ' i)) →
            Y'' = C'.toTorus X' → X' ⊆ X → Y'' ⊆ Y →
            (∀ x ∈ X', ∀ i ≤ n', x ∈ layerOf Λ' n' X' i → ∀ m, InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) →
              i ≤ D'.toDomSeq.sc x ∧ D'.toDomSeq.sc x ≤ m ∧
              holderRadiiTarget C'.toScales ρ.θ ρ.β ρ.ρ₁ n i m
                (C'.spacing i / D'.spacingAt x * (327680 * holderDecayCost C'.toScales β (Cd * κ x)) +
                  C'.spacing i / 𝔖.D'.spacingAt x * ((C'.L : ℝ) ^ 2 * (Cfl * σ x))) (r i)) →
            HasHolderBound D₀.toSeqDom β Ω'' n' Y'' r (U.cast D₀.size_eq_N0) (F z).A) ∧
          (∃ (𝔢 : Form1 N C'.size) (Fe : SecondEntryForms N C'.size), F z = (P₀ z).withExcess D₀ (A' z) 𝔢 Fe ∧
            EqOnBondsIn X W' (expMul (C'.spacing 0 : ℂ) 𝔢 (Ub z)) ∧ D'.IsExcessOn hG X ν.βd U (Ub z) (I z).config rX 𝔢 Fe) ∧
          K.IsMinimiserBase hr hG Kd C'.toScales ϱ' ε (Am * (136 + 1539 * Bm) * t) n D'.Ω X U W' := by
  rcases hK.exists_family_thirdScaled hS hlarge with
    ⟨δ, C, Cm, Cd, A₀, c₁, ϱ₁, rF, hδ, hC, hCm, hCd, hA₀, hc₁, hrF, hout⟩
  rcases hS.exists_outerBase hK with ⟨c₂, Am, Bm, ϱ₂, hc₂, hAm, hBm, hmin⟩
  rcases (LocalisedSetting.exists_flowGauge hr hG L).choose_spec with ⟨Kg,hcG,hKg,hgauge⟩
  refine ⟨δ, C, Cm, Cd, A₀, min c₁ (min c₂ (1 / 512)), max ϱ₁ ϱ₂, rF, Am, Bm, Kg, hδ, hC, hCm, hCd,
    hA₀, lt_min hc₁ (lt_min hc₂ (by norm_num)), hrF, hAm, hBm, hKg, ?_⟩
  intro eMc hMc hϱ C' hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ hY₁c hsat hY₂ hY Z ε hε hεc
    hV₁ hZ₁ hV₂ hZ₂ V' hV' η η' hη hη' hAη hη32 hη₁ hη₂ A hm₁ hm₂ hDa hDr U₀ B k₂
    hfam κ₀ hκ₀ ηg hηg hηg' hηb hex κ hκ hdom e' R' e'' R'' _ he' he'' 𝔖 ν Cfl cg t₀ τ₀ Cβ V Zr σ ϱd s X
    hRM ht₀ hV hrate hCfl hCβ hβd hβd₁ hXT hX hD hσs hσm hτ₀ hκX hϱd hκs hκs'
    I 𝔶 𝔄 gf hfl hbase hc₂eq h𝔄 hσ han hre hD₀ R₀ _ D₀ ρ Ω Ω' Y Y' Λ hρ hN h0 h0'
    hΩ' hY' hXY U Ub D' T' β rX A' P₀ hPA harg hHB hPa hPr hMc' hT hmargin hsmall
    hcost hrX hlayer V₀ Z₀ h u q α s₀ B₃ ϱ' hV₀ hZ₀ hϱ' q₀ t hηs hα hαc htc hdist
    huniq hcollar ha₀ ha₀c ht₀c hax hcentre hbound hrad hqc hcg hcgs hKq hvals hsources D T
    hreal hlabel hcommon hav hU hq hκt hg
  have hv : ρ.IsValid N D₀.toSeqDom.L := hρ
  have hL' : 28 ≤ D₀.toSeqDom.L := hL
  have hθ : 0 ≤ ρ.θ := by linarith only [hv.half_le]
  have hsm (i : ℕ) : √N * ρ.ρ₀ i ≤ 1 / 512 ∧ ρ.ρ₁ i ≤ 1 / 1024 :=
    outerRadiiSmallOn (S := D₀.toSeqDom) (ρ := ρ) hL' hv i
  -- Choose the move, the forms of the second entry and the transformation together.
  rcases hout (eMc := eMc) (C' := C') (𝔫 := 𝔫) (n := n) (ℓ := ℓ) (P := P) (𝒳 := 𝒳)
    (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (ε := ε) (V' := V') (η := η) (η' := η')
    (A := A) (U₀ := U₀) (B := B) (k₂ := k₂) (κ₀ := κ₀) (κ := κ)
    (e' := e') (R' := R') (e'' := e'') (R'' := R'') (he' := he') (he'' := he'')
    (𝔖 := 𝔖) (ν := ν) (Cfl := Cfl) (cg := cg) (t₀ := t₀) (τ₀ := τ₀) (β := ν.βd)
    (Cβ := Cβ) (V := V) (Zr := Zr) (σ := σ) (ϱd := ϱd) (s := s) (X := X)
    (I := I) (𝔶 := 𝔶) (𝔄 := 𝔄) (gf := gf)
    hMc ((le_max_left _ _).trans hϱ) hL h𝔫 h𝒳 hY₁ hY₁c hsat hY₂ hY hε
    (hεc.trans (min_le_left _ _)) hV₁ hZ₁ hV₂ hZ₂ hV' hη hη' hAη hη32 hη₁ hη₂
    hm₁ hm₂ hDa hDr hfam hκ₀ hηg hηg' hηb hex hκ hdom hRM ht₀ hV.mem_regularFields hrate hCfl hβd le_rfl
    hβd₁.le hXT hX (fun x hx ↦ (hD x hx).trans (𝔖.sc_le x)) hσs hσm hτ₀
    hκX hϱd hκs hκs' hfl (fun y hy ↦ (hbase y hy).isBaseRep) hc₂eq h𝔄 hσ han hre with ⟨𝔡, F, w, hmove, ha, hreal'⟩
  have hUb (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (b : Fin 4 × Site C'.size) (hb : b ∈ bondsIn X) :
      AnalyticAt ℂ (fun z ↦ (Ub z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) :=
    analyticAt_expMul (a := (C'.spacing 0 : ℂ)) (A := 𝔄) (U := fun z ↦ (I z).config)
      (ν := b.1) (x := b.2) (han y hy b hb).2.2 (han y hy b hb).1
  have hr' : ∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn X,
      Ub x b.1 b.2 ∈ G.carrier ∧ 𝔡 x b.1 b.2 ∈ G.lie) ∧
      FormsReal (S := D₀.toSeqDom) G Y (P₀ x) ∧ (F x).IsRealOn G X := by
    filter_upwards [hre, hreal', hPr] with x hx hx' hx''
    exact ⟨fun b hb ↦ ⟨expMul_apply_mem_carrier (A := 𝔄 x)
      (U := (I x).config) (μ := b.1) (x := b.2) (C'.spacing 0) (hx.1 b hb).2.2
      (hx.1 b hb).1, hx'.1 b hb⟩, hx'', hx'.2.1⟩
  rcases exists_family_of_isExcessOn (C := C') (D := D') (G := G) D₀ hG
    (β := ρ.β) (βd := ν.βd) (θ := ρ.θ) (CJ := ρ.CJ) (Cα := ρ.Cα)
    (ρ₀ := ρ.ρ₀) (ρ₁ := ρ.ρ₁) (n := n) (j := n) (Ω := Ω) (Y := Y)
    (U := U) (X := X) (ρ := rX) (Ω' := Λ) (Ub := Ub) (W₀ := fun z ↦ (I z).config)
    (A' := A') (𝔡 := 𝔡) (P := P₀) (F := F)
    hL hN hθ hv.lt_one.le hv.β_nonneg hv.β_le hβd.le hv.one_le_CJ hv.one_le_Cα
    hv.ρ₀_nonneg hv.ρ₁_nonneg hv.growth₀ hv.growth₁ hv.ρ₀_le (fun i ↦ (hsm i).1)
    (fun i ↦ (hsm i).2) h0 (hY' ▸ hXY) hrX le_rfl
    (fun x hx i hin hi m hm ↦ by
      rcases hlayer x hx i hin hi m hm with ⟨p₁,p₂,p₃,p₄,-⟩
      exact ⟨p₁,p₂,p₃,p₄⟩)
    hPA harg (fun y hy ↦ (hmove y hy).1) hUb (fun y hy ↦ (ha y hy).1) hPa
    (fun y hy ↦ (ha y hy).2.1) hr' with ⟨W,hW,hWa,hEa,hEr,hE,-⟩
  let J := fun z ↦ (P₀ z).withExcess D₀ (A' z) (𝔡 z) (F z)
  let W' := fun z ↦ (W z).cast D₀.size_eq_N0.symm
  let c := fun z ↦ h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z (A z)
  rw [← hY'] at hEa hEr hE
  rw [← funext hΩ'] at hE
  simp only [lt_self_iff_false, ite_false] at hE
  have hconf (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
      EqOnBondsIn X (c (y * Complex.I)) ((W' (y * Complex.I)).gauge (w (y * Complex.I))) := by
    intro b hb
    have he : W' (y * Complex.I) b.1 b.2 = W (y * Complex.I) b.1 (b.2.cast D₀.size_eq_N0) := by
      unfold W'
      simpa only [Site.cast_symm_cast] using Config.cast_apply_cast D₀.size_eq_N0.symm
        (W (y * Complex.I)) b.1 (b.2.cast D₀.size_eq_N0)
    refine ((hmove y hy).2.1 b hb).trans ?_
    rw [Config.gauge, Config.gauge, he, hW _ b hb]
  -- Measure the distance in the same gauge, before taking the restriction to each term.
  specialize hmin (eMc := eMc) (C' := C') (𝔫 := 𝔫) (n := n) (ℓ := ℓ) (P := P) (𝒳 := 𝒳)
    (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (Z₀ := Z₀) (V₀ := V₀) (ε := ε)
    (A' := A) (h := h) (α := α) (θ := ρ.θ) (b := ρ.β) (s := s₀)
    (Cfl := Cfl) (cg := cg) (Kg := Kg) (η := η) (ρ₁ := ρ.ρ₁)
    (Λ := D'.Ω) (X := X) (U := U) (W := W') (u := u) (q := q) (w := w) (k₂ := k₂)
    (κ := fun x ↦ C * κ x) (ϱ' := ϱ') hMc ((le_max_right _ _).trans hϱ)
    hL h𝔫 h𝒳 hY₁ hε.le (hεc.trans ((min_le_right _ _).trans (min_le_left _ _))) hV₁ hZ₁ hV₀ hZ₀ (hη.le.trans hηs)
    hCfl hηs hα (hαc.trans ((min_le_right _ _).trans (min_le_left _ _))) (htc.trans ((min_le_right _ _).trans (min_le_left _ _))) hdist
    hreal (fun y hy i hi b hb ↦ by
      rcases hlabel y hy i hi b hb with ⟨hr,ho,hinner⟩
      refine ⟨hr,ho,fun hb' hn ↦ ?_⟩
      rcases hinner hb' hn with ⟨hcomp,hout'⟩
      refine ⟨hcomp,fun houtside ↦ ?_⟩
      rcases hout' houtside with ⟨hw,hu,hcell⟩
      specialize harg y hy
      dsimp only at harg
      rw [hPA] at harg
      exact ExplicitConditions.outerArgumentChart (C := C') (n := n) (hi := hi) (d := b)
        (U := U) (V := Z.base) (W := (A (y * Complex.I)).config) (Ub := Ub (y * Complex.I))
        (F := A' (y * Complex.I)) (θ := ρ.θ) (b := ρ.β) (ρ₀ := ρ.ρ₀) (ρ₁ := ρ.ρ₁)
        (Ω := Ω) (Y := Y) D₀ hG harg hw hu hcell)
    hcommon hav (fun _ _ ↦ Finset.Subset.refl _) (fun x hx ↦ (mem_bondsIn.1 (hXT x hx 0)).1)
    hU hconf hq hκt (fun y hy x hx ↦ (hmove y hy).2.2.2 x hx |>.imp fun p hp ↦ ⟨hp.1, hp.2.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hηg' x) (by norm_num))), hp.2.2⟩) (fun y hy x hx ↦ by
      have hx' : x ∈ 𝔖.Y := hX x hx x (by simp [d1_self])
      rcases hg y hy x hx with ⟨e, he, hen, ek⟩
      exact ⟨e, he, gf (y * Complex.I) x, (hfl y hy).gauge_mem x hx', hen,
        hgauge (S := C'.toScales) (q := q₀) (Cfl := Cfl) (cg := cg) (s := s₀) (Cβ := Cβ)
          (y := 𝔶 (y * Complex.I)) (g := gf (y * Complex.I)) h𝔫.L_eq 𝔖 ν B₃
          huniq hcollar ha₀ (ha₀c.trans (flowGaugeRadius_le_flowGauge hr hG L)) V Zr t₀ τ₀ (I (y * Complex.I)) hV ht₀ (ht₀c.trans (flowGaugeRadius_le_flowGauge hr hG L)) hax hcentre
          hbound (hrad.trans (flowGaugeRadius_le_flowGauge hr hG L)) (hbase y hy) (le_max_left _ _) (hqc.trans (flowGaugeRadius_le_flowGauge hr hG L)) (hvals y hy) (hfl y hy)
          (hsources y hy) hcg (hη.le.trans hηs) hcgs hKq x hx', ek⟩) hϱ'
  refine ⟨W, J, w, hWa, hEa, fun y hy ↦ (ha y hy).2.2, ?_, ?_⟩
  · filter_upwards [hEr, hreal'] with x hx hx'
    exact ⟨hx.1, hx.2, hx'.2.2⟩
  intro y hy z Wz
  refine ⟨hconf y hy, (hmove y hy).2.2.2, hE y hy, ?_⟩
  rw [← and_assoc]
  refine ⟨?_, ⟨𝔡 z, F z, rfl, fun b hb ↦ ?_, (hmove y hy).1⟩, hmin y hy⟩
  swap
  · refine Eq.trans ?_ (hW z b hb)
    exact (Config.cast_apply_cast D₀.size_eq_N0.symm (W z) b.1 (b.2.cast D₀.size_eq_N0)).symm.trans (by rw [Site.cast_symm_cast]) |>.symm
  let M := movedForm (C'.spacing 0) (𝔡 z) (A' z)
  have hbd (d : Fin 4 × Site C'.size) (hd : d ∈ bondsIn X) :
      d.2.cast D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet D₀.toSeqDom Y') d.1 := by
    rw [hY']
    exact (cast_mem_bondsOf_fineSet_iff (D₀.ef_preimage_toTorus X)).2 hd
  have heq : EqOnBondsIn X (expMul (C'.spacing 0 : ℂ) (𝔡 z) (Ub z))
      (expMul (C'.spacing 0 : ℂ) M U) := by
    intro d hd
    have hv' : W z d.1 (d.2.cast D₀.size_eq_N0) = expMul (aC D₀.toSeqDom)
        (Form1.cast D₀.size_eq_N0 M) (U.cast D₀.size_eq_N0) d.1 (d.2.cast D₀.size_eq_N0) :=
      (hE y hy).rep _ _ (hbd d hd)
    rw [hW z d hd, expMul, expMul, Form1.cast_apply_cast, Config.cast_apply_cast,
      D₀.aC_toSeqDom] at hv'
    exact hv'
  have hval (d : Fin 4 × Site C'.size) (hd : d ∈ bondsIn X) : C'.spacing 0 * ‖M d.1 d.2‖ ≤ 1 / 2 := by
    obtain ⟨i,hi⟩ : ∃ i, InLayer D₀.toSeqDom Ω' n i (d.2.cast D₀.size_eq_N0) :=
      (exists_inLayer (S := D₀.toSeqDom) (Ω := Ω') h0' n _).imp fun _ hm ↦ hm.1
    have hv' : sp D₀.toSeqDom.L D₀.toSeqDom.k i *
        ‖Form1.cast D₀.size_eq_N0 M d.1 (d.2.cast D₀.size_eq_N0)‖ ≤
        layerFactorPlus ρ.θ ρ.β n i * ρ.ρ₁ i := (hE y hy).form_sup i _ hi _ (hbd d hd)
    rw [D₀.sp_toSeqDom, Form1.cast_apply_cast] at hv'
    have hf : layerFactorPlus ρ.θ ρ.β n i ≤ 1 :=
      layerFactorPlus_le_one hθ hv.lt_one.le hv.β_nonneg (hv.β_le.trans (by norm_num)) n i
    exact (mul_le_mul_of_nonneg_right (C'.spacing_monotone (Nat.zero_le i)) (norm_nonneg _)).trans
      (hv'.trans ((mul_le_of_le_one_left (hv.ρ₁_nonneg i) hf).trans ((hsm i).2.trans (by norm_num))))
  have hglobal : Cfl * s₀ ≤ 1 / 512 := by
    have hs₀ : 0 ≤ s₀ := hη.le.trans hηs
    have hq₀ : 0 ≤ q₀ := le_max_left _ _
    have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (by omega)
    have hval₀ : Cfl * s₀ ≤ L * (Cfl * s₀) :=
      le_mul_of_one_le_left (mul_nonneg hCfl hs₀) hL₁
    have hsum : L * (Cfl * s₀) + L * q₀ ≤
        2 * (L * (Cfl * s₀) + L * q₀) := by
      have hn : 0 ≤ L * (Cfl * s₀) + L * q₀ := by positivity
      linarith only [hn]
    have hfull : 2 * (s₀ + max (2 * (L * (Cfl * s₀) + L * q₀))
        (2 * (cg * s₀) + Kg * q₀)) ≤ 1 / 512 :=
      (le_max_right _ _).trans (htc.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hhalf : 2 * (L * (Cfl * s₀) + L * q₀) ≤
        max (2 * (L * (Cfl * s₀) + L * q₀)) (2 * (cg * s₀) + Kg * q₀) := le_max_left _ _
    linarith only [hs₀, hval₀, hsum, hfull, hhalf, mul_nonneg (Nat.cast_nonneg L) hq₀]
  have hsrc (x : Site C'.size) (hx : x ∈ X) :
      (C'.L : ℝ) ^ 2 * (Cfl * σ x) ≤ 1 / 512 := by
    have hx' : x ∈ 𝔖.Y := hX x hx x (by simp [d1_self])
    have hσ₀ : 0 ≤ σ x :=
      (LocalisedSetting.linkSource_nonneg (𝔖 := 𝔖) (δ := ν.rate) (β := ν.βd) (U := U)
        (A := (I z).move) (E := (I z).exponent) (x := x)).trans
          (hσ y hy x hx x hx' (by simp [d1_self]))
    have hτ : 0 ≤ τ₀ :=
      (unitNorm_nonneg (S := C'.toScales) (U := U) (c := (I z).form) (x := x)
        (𝔖.D.spacingAt_pos x).le).trans ((hbase y hy).isBaseRep.unitNorm_le x hx')
    have hle : Cfl * σ x ≤ t₀ + τ₀ + (Cfl + Cβ ν.βd) * σ x :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCβ) hσ₀).trans
        (le_add_of_nonneg_left (add_nonneg ht₀ hτ))
    have hn : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
    have hcmp : 512 * ((C'.L : ℝ) ^ 2 * (Cfl * σ x)) ≤ 1 := by
      rw [← mul_assoc]
      refine le_trans ?_ (hσs x hx)
      exact mul_le_mul (le_mul_of_one_le_right (by positivity) hn) hle
        (mul_nonneg hCfl hσ₀) (by positivity)
    linarith only [hcmp]
  have hflowOn {n' : ℕ} {Ω'' : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {Y'' : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
      {Λ' : ℕ → Finset (Site C'.size)} {X' : Finset (Site C'.size)} {r : ℕ → ℝ} (hn' : n' ≤ n) (h0'' : Ω'' 0 = Set.univ)
      (hΩ'' : ∀ i, Ω'' i = C'.toTorus (Λ' i)) (hY'' : Y'' = C'.toTorus X') (hX' : X' ⊆ X) (hYY : Y'' ⊆ Y)
      (hlay : ∀ x ∈ X', ∀ i ≤ n', x ∈ layerOf Λ' n' X' i → ∀ m, InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) →
        i ≤ D'.toDomSeq.sc x ∧ D'.toDomSeq.sc x ≤ m ∧
        holderRadiiTarget C'.toScales ρ.θ ρ.β ρ.ρ₁ n i m
          (C'.spacing i / D'.spacingAt x * (327680 * holderDecayCost C'.toScales β (Cd * κ x)) +
            C'.spacing i / 𝔖.D'.spacingAt x * ((C'.L : ℝ) ^ 2 * (Cfl * σ x))) (r i)) :
      HasHolderBound D₀.toSeqDom β Ω'' n' Y'' r (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 M) := by
    have hrel : D'.HasOuterDecay G T' X' (expMul (C'.spacing 0 : ℂ) (𝔶 z) (I z).config) (expMul (C'.spacing 0 : ℂ) (𝔡 z) (Ub z)) (Cm * ε) (fun x ↦ Cd * κ x) := by
      obtain ⟨V₂, H, g', h₁, h₂, h₃, h₄⟩ := (hmove y hy).2.2.1
      exact ⟨V₂, H, g', h₁, h₂, h₃, fun b hb ↦ h₄ b (bondsIn_mono hX' hb)⟩
    exact outerRadiiFlow (S := C'.toScales) (n := n) (n' := n') (θ := ρ.θ) (b := ρ.β) (ρ₁ := ρ.ρ₁) (r := r)
      (Ω := Ω) (Ω' := Ω'') (Y := Y) (Y' := Y'') (Λ := Λ') (X := X') (T := T')
      (D := D') (𝔖 := 𝔖) (ν := ν) (V := V) (I := I z) (E := 𝔶 z)
      (W := expMul (C'.spacing 0 : ℂ) (𝔡 z) (Ub z)) (F := M) (m₀ := Cm * ε)
      (κ := fun x ↦ Cd * κ x) D₀ hn' hΩ'' hY'' hL hθ hv.lt_one.le hv.β_nonneg hv.β_le
      hv.ρ₁_nonneg hv.growth₁ h0 h0'' hYY (hfl y hy) (hbase y hy).isBaseRep hrate hCfl hRM hMc'
      (fun x hx ↦ hX x (hX' hx)) (fun x hx ↦ hT x (hX' hx)) (fun x hx ↦ hD x (hX' hx)) (fun x hx ↦ hmargin x (hX' hx)) hτ₀ hsmall hrel (mul_nonneg hCm hε.le)
      (fun x _ ↦ mul_nonneg hCd (hκ x).le) (fun b hb ↦ heq b (bondsIn_mono hX' hb)) (fun b hb ↦ hval b (bondsIn_mono hX' hb)) (by linarith only [hβd])
      (by linarith only [hβd₁]) hcost (hHB y hy)
      (σ := σ) (s₀ := s₀) (hsources y hy) hglobal (fun x hx ↦ hσ y hy x (hX' hx)) (fun x hx ↦ hsrc x (hX' hx)) hlay
  refine ⟨hflowOn (n' := n) (Ω'' := Ω') (Y'' := Y') (Λ' := Λ) (X' := X) (r := fun i ↦ ρ.factor .large n i * ρ.ρ₁ i) le_rfl h0' hΩ' hY' Finset.Subset.rfl hXY
    (fun x hx i hin hi m hm ↦ ?_), fun n' Ω'' Y'' Λ' X' r hn' h0'' hΩ'' hY'' hX' hYY hlay ↦
      hflowOn (n' := n') (Ω'' := Ω'') (Y'' := Y'') (Λ' := Λ') (X' := X') (r := r) hn' h0'' hΩ'' hY'' hX' hYY hlay⟩
  rcases hlayer x hx i hin hi m hm with ⟨p₁,p₂,-,-,p₃⟩
  exact ⟨p₁, p₂, p₃.target (D := D₀) hL hθ hv.lt_one.le hv.β_nonneg hv.β_le hv.ρ₁_nonneg hv.growth₁ hin (p₁.trans p₂)⟩

end CoreLean.WilsonLoop

end
