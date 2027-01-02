module

public import CoreLean.WilsonLoop.Core.BaseStepData
public import CoreLean.WilsonLoop.Core.BaseStepGauge
public import CoreLean.WilsonLoop.Core.OuterBase

/-!
# The distance of the minimiser from the input values and the sources

Core, `def:chain-base`, `lem:frame-base` and `prop:third-configuration`.
The argument of the minimiser theorem is measured afresh on both
sequences. The common bound includes the values of the forms in block
units, the data sources in the components and the endpoint factors.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label AverageHolo RetainedVariational SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- The third configuration as a minimiser over the argument gauge field
(`prop:chain-membership`(iii)). The bound `t` for the inputs includes the
second transformation estimated by `LocalisedSetting.exists_flowGauge`. -/
theorem HasSupportMovedMinimiser.exists_isMinimiserBase_of_values
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A B ϱ : ℝ, 0 < c ∧ 1 ≤ A ∧ 1 ≤ B ∧
    ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
    ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄
        ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳)
        ⦃Y₁ Y₂ Y₃ : Finset (Site C'.size)⦄,
      (∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃Z₀ : MinimiserCentre G C'.toScales⦄ ⦃V₀ : Data G C'.toScales⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport)
        (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport)
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
        (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data
        (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁)
        (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V₀ ε →
      (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε V₀ Z₀ →
      ∀ ⦃A' : ℓ.ChainArguments N⦄ ⦃h : Site C'.size → G.carrier⦄ ⦃α t : ℝ⦄,
      0 ≤ α → α ≤ c → 0 ≤ t → t ≤ c →
      A * (136 + 1539 * B) * t ≤ ε →
    let D := ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁
    let D' := h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁
    let T := Y₁ ∩ ℓ.linkSupport
    let T' := Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)
    ℓ.toDomainSeq.OuterAveragesAgree D 𝔫.cubeTest.hr T Z.field₂ →
    (∀ i (hi : i ≤ C'.k), ∀ b ∈ D.layerBonds i hi ∩ C'.bondsWithin i hi T,
      C'.PlaqLeOnBlocks hi b Z.base α ∧
      (b ∉ ℓ.toDomainSeq.layerBonds i hi →
        ∃ u : Site C'.size → G.carrier,
          IsBaseStepChart (S := C'.toScales) hi b Z.base u Z.field₂.toConfig t ∧
          IsBaseStepChart (S := C'.toScales) hi b Z.base u (ℓ.toDomainSeq.gaugedMove A'.form₁
            (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A')) t) ∧
      (b ∈ ℓ.toDomainSeq.layerBonds i hi →
        b ∉ C'.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) →
        (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∈ C'.bondsWithin i hi (ℓ.componentInterior X) →
          G.IsMoveOn {b} ((Z.labelData X).toComplex i) t (A'.labelData X i)) ∧
        ((∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∉ C'.bondsWithin i hi (ℓ.componentInterior X)) →
          IsBaseStepChart (S := C'.toScales) hi b Z.base (fun _ ↦ 1) A'.config t))) →
    (∀ i (hi : i ≤ C'.k), ∀ b ∈ D'.layerBonds i hi ∩ C'.bondsWithin i hi T',
      C'.PlaqLeOnBlocks hi b Z.base α ∧
        ∃ u : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          IsBaseStepChart (S := C'.toScales) hi b Z.base (D'.cellGauge h) (Z.field₂.toConfig.gauge u) t ∧
          ∃ Y ∈ G.lieC, ‖Y‖ ≤ t ∧ C'.complexAverages Z.field₁.toConfig i b.1 b.2 =
            expU (Complex.I • Y) * (C'.complexAverages Z.field₂.toConfig i).gauge
              (fun y ↦ u ((C'.cells i hi).centre y)) b.1 b.2) →
    (∀ i (hi : i ≤ C'.k), ∀ b ∈ D'.layerBonds i hi ∩ C'.bondsWithin i hi T',
      V₀ i b.1 b.2 = Data.averages 𝔫.cubeTest.hr Z.base i b.1 b.2) →
      ∀ ⦃j : ℕ⦄ ⦃Λ : ℕ → Finset (Site C'.size)⦄ ⦃X : Finset (Site C'.size)⦄
        ⦃U W : Config N C'.size⦄ ⦃u q : Site C'.size → G.carrier⦄
        ⦃w k₂ : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄,
      (∀ l ≤ j, Λ l ⊆ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).Ω l) →
      X ⊆ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) →
      EqOnBondsIn X U (Z₀.field.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) →
      EqOnBondsIn X (h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z A') (W.gauge w) →
      (∀ x ∈ X, q x * u x = h (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x)) →
      ∀ ⦃κ : Site C'.size → ℝ⦄,
      (∀ x ∈ X, κ x ≤ t) →
      (∀ x ∈ X, ∃ p ∈ G.complexified, ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        2 * κ x + 128 * (3 * B * t) ∧ w x = p * k₂ x) →
      (∀ x ∈ X, ∃ e ∈ G.complexified, ∃ g ∈ G.complexified,
        ‖(e : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ t ∧
        ‖(g : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ t ∧
        k₂ x = e * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) * g⁻¹) →
      ∀ ⦃ϱ' : ℝ⦄, ϱ' ≤ 27 * (C'.L : ℝ) ^ eMc →
        K.IsMinimiserBase hr hG Kd C'.toScales ϱ' ε (A * (136 + 1539 * B) * t) j Λ X U W := by
  obtain ⟨c, A, ϱ, hc, hA, H⟩ := hS.exists_isMinimiserBase_thirdConfig hK
  obtain ⟨d, B, hd, hB, F⟩ := exists_baseStepData hr hG L
  obtain ⟨r₀, hr₀, J⟩ := G.exists_expU_mul_of_near
  refine ⟨min c (min d (r₀ / 4)), A, B, ϱ, by positivity, hA, hB, ?_⟩
  intro eMc hMc hϱ C' hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ Z Z₀ V₀ ε hε hεc
    hV₁ hZ₁ hV₀ hZ₀ A' h α t hα hαc ht htc he D D' T T' hreal hlabel hcommon hav
    j Λ X U W u q w k₂ hΛ hX hU hW hq κ hκ hp hg ϱ' hϱ'
  obtain rfl := h𝔫.r_eq
  have hB₀ := zero_le_one.trans hB
  obtain ⟨hm, hm'⟩ := F h𝔫.L_eq h𝒳 𝔫.toBoundaryParams Y₁ Z A'
    (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A') (D'.cellGauge h)
    hα (hαc.trans ((min_le_right _ _).trans (min_le_left _ _))) ht
    (htc.trans ((min_le_right _ _).trans (min_le_left _ _))) D' hreal hlabel hcommon
  let a := 2 * t + 128 * (3 * B * t)
  let b := 8 * t
  let m := 4 * (a + 4 * b)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hm₀ : 0 ≤ m := by unfold m; positivity
  have eq : A * (136 + 1539 * B) * t = A * (m + 3 * B * t) := by
    unfold m a b
    ring
  rw [eq] at he ⊢
  refine H (Y₂ := Y₂) (Y₃ := Y₃) (A' := A') (q := q) (w := w) (k₂ := k₂)
    (a := a) (b := b) (h := h) hMc hϱ hL h𝔫 h𝒳 hY₁ hε (hεc.trans (min_le_left _ _))
    hV₁ hZ₁ hV₀ hZ₀ hm₀ (by positivity) he ?_ ?_ hΛ hX hU hW hq ?_ ?_ ha hb le_rfl hϱ'
  · intro i hi d' hd'
    obtain ⟨Y, hY, hYn, eY⟩ := hm' i hi d' hd'
    refine ⟨Y, hY, hYn, eY.trans ?_⟩
    rw [Data.toComplex_gauge, Data.toComplex_gauge, ComplexData.gauge_apply_of_le _ _ hi,
      ComplexData.gauge_apply_of_le _ _ hi, Config.gauge, Config.gauge, Data.toComplex_apply,
      Data.toComplex_apply, hav i hi d' hd']
  · intro i hi
    exact (hm i hi).mono subset_rfl (by
      unfold m a b
      linarith only [ht, mul_nonneg hB₀ ht])
  · intro x hx
    obtain ⟨p, hpc, hpn, ew⟩ := hp x hx
    exact ⟨p, hpc, hpn.trans (by unfold a; linarith only [hκ x hx]), ew⟩
  · intro x hx
    obtain ⟨e, hec, g, hgc, hen, hgn, ek⟩ := hg x hx
    have hr' := htc.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨l, hl, hln, el⟩ := J hec hgc (q x).2 hen hgn (by linarith only [hr'])
    exact ⟨l, hl, hln.trans (by unfold b; linarith only), ek.trans el⟩

end CoreLean.WilsonLoop

end
