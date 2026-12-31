module

public import CoreLean.WilsonLoop.Core.ChainSecondTransform
public import CoreLean.WilsonLoop.Core.StageOuterComparison
public import CoreLean.WilsonLoop.Core.ThirdOuterMove
public import CoreLean.WilsonLoop.Core.ThirdOuterRows

/-!
# The third configuration as a move of the second one

Core, `prop:third-configuration` with `eq:chain-excess`: outside `𝒲₂` the third configuration is a small smooth move of the second one, whose size at a site is the weighted supremum of the differences of the data.

* `HasSupportMovedMinimiser.exists_crude_secondConfig`: **the averages of `c₂` are near real data**.
* `MinimiserConstants.IsMinimalOrbit.exists_thirdConfig_outer`: **the comparison**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The averages of `c₂` are near real data** (Core, the proof of `prop:third-configuration`): in the setting of `exists_relative_thirdConfig` the averages of `c₂` on the bonds of the layers of the refinement on `Y₁ ∖ 𝒲₂` are a move of the data `V'` by at most `A(η + η')`. -/
theorem HasSupportMovedMinimiser.exists_crude_secondConfig [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A ϱ : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C.size)⦄, (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) → (C.pi n ℓ.ord_le).IsUnion Y₂ → Y₁ ⊆ Y₂ →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ ⦃V' : Data G C.toScales⦄, IsRegularData 𝔫.cubeTest.hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V' ε → ∀ ⦃η η' : ℝ⦄, 0 ≤ η → 0 ≤ η' → A * (η + η') ≤ ε →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) η' (C.complexAverages Z.field₂.toConfig i)) →
      ∀ ⦃A' : ℓ.ChainArguments N⦄, (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi ∩ C.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) η
        (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 A'.cutReference A'.config) A'.form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z A') i)) →
      ∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) (A * (η + η'))
        (C.complexAverages (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A') i) := by
  obtain ⟨c, A, ϱ, hc, hA, hres⟩ := hS.exists_centredMinimiser_restrict_eq hK
  refine ⟨c, A, ϱ, hc, hA, ?_⟩
  intro eMc hMc hϱ₁ C hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ hY₂ hY Z ε hε hεc hV₂ hZ₂ V' hV' η η' hη hη' hAη hη₂ A' hm₂ i hi
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₂, hW₂⟩ := h𝔟.exists_support_outerSeqOn_linkSupport h𝒳 hL hY₂
  obtain ⟨W', hW'⟩ := h𝔟.exists_support_commonSeqOn h𝒳 hL hY₁.choose_spec
  have hpow : (C.L : ℝ) ^ 𝔫.cubeTest.eMc ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left (C.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)
  have hfit (D : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₂
  rw [← hW₂] at hV₂ hm₂ hZ₂
  rw [← hW'] at hV' hη₂ ⊢
  obtain ⟨Z', hZ'⟩ := (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).exists_isCentreAt (hr := 𝔫.cubeTest.hr) (hG := 𝔫.cubeTest.hG) (W := W'.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε) V'
  obtain ⟨m₂, -, -⟩ := hres C.two_le_mT (hfit _) (hϱ₁.trans hpow) hMc le_rfl (hfit _) (hϱ₁.trans hpow) hMc le_rfl W₂ W' (by rw [hW', hW₂]; exact inter_subset_inter_right hY) (h𝒳.commonSeqOn_Ω_subset_outerSeqOn _ hL hY) hε hεc hV₂ hZ₂ hV' hZ' hη hη' hAη hη₂ hm₂
  have h := m₂ i hi
  rw [hW₂] at h
  exact h

/-- **The third configuration as a move of the second one** (Core, `prop:third-configuration` with `eq:chain-excess`): there are constants, depending on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let the regular data of the second and of the third link and of their common refinement be regular
with a constant `ε ≤ c`, with averages within `η'` of each other, and let the data of `c₁` and `c₂` be moves of the regular data by at most `η`.  Let the kinds of bonds of `exists_rows_thirdConfig` have the bounds which are named there.  Then there is `g`, within `η` of `1`, such that `c₁` is on `Y₁ ∖ 𝒲₂` a smooth move with the bound of the currents (`IsCurrentMove`) of
`c₂^{g ∘ c'}` of the size `C₀κ(x)`, for every function `κ` for which `κ(x)e^{δd'(x,b)}` dominates the bounds of the bonds `b`; and the averages of `c₁` are `e^{iY}` times those of `c₂^{g ∘ c'}` with `‖Y(b)‖` at most every bound which dominates those of the kinds of `b`. Outside the interiors of the components and the neighbourhood of `𝒲₂` the transformation `g` is within `l₂` of `1`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_thirdConfig_outer [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ δ₀ C₀ A₀ c ϱ : ℝ, 0 < δ₀ ∧ 0 ≤ C₀ ∧ 1 ≤ A₀ ∧ 0 < c ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.cubeTest.a₀v ≤ averageRadius hr hG L →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C.size)⦄, (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) →
      (∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) → (C.pi n ℓ.ord_le).IsUnion Y₂ → Y₁ ⊆ Y₂ →
      -- the real centres
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ ⦃V' : Data G C.toScales⦄, IsRegularData 𝔫.cubeTest.hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V' ε → ∀ ⦃η η' : ℝ⦄, 0 ≤ η → 0 ≤ η' → A₀ * (η + η') ≤ ε → A₀ * (η + η') ≤ 1 / 32 →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) η' (C.complexAverages Z.field₁.toConfig i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) η' (C.complexAverages Z.field₂.toConfig i)) →
      -- the links at the pair
      ∀ ⦃A : ℓ.ChainArguments N⦄, letI c₁ := h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z A; letI c₂ := h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentredMinimiserDefined 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) A.form₁ c₂) →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentredMinimiserDefined 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 A.cutReference A.config) A.form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z A)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) A.form₁ c₂ i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi ∩ C.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) η (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 A.cutReference A.config) A.form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z A) i)) →
      -- the kinds of bonds
      ∀ ⦃gs gC gb : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄ ⦃ϑ δ τ t : ∀ i, Fin 4 × Site (C.cellNum i) → ℝ⦄ ⦃σ : ℕ → ℝ⦄ ⦃l₀ l₂ : ℝ⦄,
      (0 ≤ l₀) →
      (l₀ ≤ η) →
      (0 ≤ l₂) →
      (l₂ ≤ η) →
      (l₀ ≤ 1 / 3072) →
      (l₂ ≤ 1 / 1536) →
      (∀ X (hX : X ∈ 𝒳), X ∈ ℓ.componentsIn 𝒳 Y₁ → ∃ (ZX : ℓ.RealCentre P X 𝔫.cubeTest.hG) (V₀ F : ComplexData N C.toScales) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ) (B : StageForms N C n P),
      A.labelData X = (h𝒳 X hX).pairLabelData hL 𝔫 ZX ((h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages A.config n) V₀ B' F) B 0 ∧ ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (i < n → G.IsMoveOn {b} 1 (ϑ i b) (V₀ i)) ∧ (i = n → A.cutReference i b.1 b.2 = V₀ i b.1 b.2) ∧ 0 ≤ ϑ i b ∧ B' i b ∈ G.lieC ∧ ‖B' i b‖ ≤ δ i b ∧ ϑ i b + δ i b ≤ 1 / 768) →
      (∀ z ∈ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ gC z = expU (Complex.I • l)) →
      (∀ z ∈ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), z ∈ (siteNbhd (ℓ.chainNbhd P 𝒳 2) (6 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) → ∃ l ∈ G.lieC, ‖l‖ ≤ l₀ ∧ gC z = expU (Complex.I • l)) →
      (∀ X (hX : X ∈ 𝒳), X ∈ ℓ.componentsIn 𝒳 Y₁ → ∀ z ∈ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), z ∈ ℓ.componentInterior X → z ∉ (siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) → SmallFieldBlocks.bc (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq z = z → gC z = 1) →
      (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, ∀ m (hm : P.oldOrder n + m < n), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le ∩ C.bondsWithin (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), b ∈ ℓ.toDomainSeq.layerBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le →
      b ∈ C.bondsWithin (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le (ℓ.componentInterior X) → b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm → τ (P.oldOrder n + m) b ≤ 1 / 512 ∧
      ∃ Y₀ ∈ G.lieC, ‖Y₀‖ ≤ τ (P.oldOrder n + m) b ∧ C.complexAverages c₁ (P.oldOrder n + m) b.1 b.2 = expU (Complex.I • Y₀) * (C.complexAverages c₂ (P.oldOrder n + m)).gauge (fun y ↦ gC ((C.cells (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).centre y)) b.1 b.2) →
      (∀ z ∈ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), z ∈ (siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) → SmallFieldBlocks.bc (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).toDomSeq z = z → ∃ l ∈ G.lieC, ‖l‖ ≤ l₀ ∧ gs z = expU (Complex.I • l)) →
      (∀ i (hi : i ≤ C.k), i < P.oldOrder n → ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), b ∈ C.bondsWithin i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) → ∃ Y₀ ∈ G.lieC, ‖Y₀‖ ≤ σ i ∧ C.complexAverages c₁ i b.1 b.2 = expU (Complex.I • Y₀) * (C.complexAverages c₂ i).gauge (fun y ↦ gs ((C.cells i hi).centre y)) b.1 b.2) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁).boundaryBonds n Y₁ i hi, b ∈ C.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) → (∀ y, (y = b.2 ∨ y = b.2 + unit _ b.1) → ∃ l ∈ G.lieC, ‖l‖ ≤ l₂ ∧ gb ((C.cells i hi).centre y) = expU (Complex.I • l)) ∧
      ∃ Y₀ ∈ G.lieC, ‖Y₀‖ ≤ t i b ∧ C.complexAverages c₁ i b.1 b.2 = expU (Complex.I • Y₀) * (C.complexAverages c₂ i).gauge (fun y ↦ gb ((C.cells i hi).centre y)) b.1 b.2) →
      (∀ i < P.oldOrder n, σ i ≤ 1 / 16) → (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁).boundaryBonds n Y₁ i hi, t i b ≤ 1 / 16) →
      -- the comparison
      ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) ∧
        (∀ z, (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, z ∉ ℓ.componentInterior X) → z ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)) → ∃ l ∈ G.lieC, ‖l‖ ≤ l₂ ∧ g z = expU (Complex.I • l)) ∧
        -- the rows
        (∀ ⦃κ₀ : ∀ i, Fin 4 × Site (C.cellNum i) → ℝ⦄, (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), 0 ≤ κ₀ i b ∧
          (b ∈ C.bondsMeeting i hi (siteNbhd Y₁ᶜ (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n))) → 48 * l₂ ≤ κ₀ i b) ∧ ((∃ (X : _) (hX : X ∈ 𝒳), b ∈ (h𝒳 X hX).boxBonds hL i hi) → 12 * (ϑ i b + δ i b) + (if i = P.oldOrder n ∧ b ∈ C.bondsMeeting i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) then 48 * l₀ else 0) ≤ κ₀ i b) ∧
          ((∃ (X : _) (_ : X ∈ 𝒳) (m : ℕ) (hm : P.oldOrder n + m < n) (e : i = P.oldOrder n + m), (b.1, b.2.cast (congrArg C.cellNum e)) ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) → 8 * τ i b + (if i = P.oldOrder n ∧ b ∈ C.bondsMeeting i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) then 48 * l₀ else 0) ≤ κ₀ i b) ∧
          (i < P.oldOrder n → b ∈ C.bondsWithin i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) → σ i ≤ κ₀ i b) ∧ (b ∈ (h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁).boundaryBonds n Y₁ i hi → t i b ≤ κ₀ i b)) →
          ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), ∃ Y ∈ G.lieC, ‖Y‖ ≤ κ₀ i b ∧ C.complexAverages c₁ i b.1 b.2 = expU (Complex.I • Y) * (C.complexAverages c₂).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge g) i b.1 b.2) ∧
        ∀ ⦃κ : Site C.size → ℝ⦄, (∀ x ∈ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), 0 ≤ κ x) →
        (∀ x ∈ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), letI w := κ x * Real.exp (δ₀ * (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).siteDist (SmallFieldBlocks.bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) ((C.cells i hi).centre b.2))
          (b ∈ C.bondsMeeting i hi (siteNbhd Y₁ᶜ (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n))) → 48 * l₂ ≤ w) ∧ ((∃ (X : _) (hX : X ∈ 𝒳), b ∈ (h𝒳 X hX).boxBonds hL i hi) → 12 * (ϑ i b + δ i b) + (if i = P.oldOrder n ∧ b ∈ C.bondsMeeting i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) then 48 * l₀ else 0) ≤ w) ∧
          ((∃ (X : _) (_ : X ∈ 𝒳) (m : ℕ) (hm : P.oldOrder n + m < n) (e : i = P.oldOrder n + m), (b.1, b.2.cast (congrArg C.cellNum e)) ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) → 8 * τ i b + (if i = P.oldOrder n ∧ b ∈ C.bondsMeeting i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) then 48 * l₀ else 0) ≤ w) ∧
          (i < P.oldOrder n → b ∈ C.bondsWithin i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) → σ i ≤ w) ∧ (b ∈ (h𝒳.thirdSetting 𝔫.toBoundaryParams hL Y₁).boundaryBonds n Y₁ i hi → t i b ≤ w)) →
        ∃ (𝔡 : Form1 N C.size) (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).IsCurrentMove hG (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (c₂.gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge g)) (fun x ↦ C₀ * κ x) 𝔡 k c₁ := by
  obtain ⟨δ₀, C₀, A₂, c₃, ϱ₁, hδ₀, hC₀, hA₂, hc₃, Hrel⟩ := hK.exists_relative_thirdConfig hS
  obtain ⟨c₄, A₃, ϱ₂, hc₄, hA₃, Hcr⟩ := hS.exists_crude_secondConfig hK
  obtain ⟨c₅, hc₅, Hav⟩ := hK.exists_averages_config_eq
  have hCd : 0 < Kd.Cd := zero_lt_one.trans_le Kd.one_le_Cd
  have hB₆ := Kd.B₆_nonneg
  refine ⟨δ₀, C₀, max A₂ A₃, min (min c₃ c₄) (min c₅ (min (c₅ / Kd.Cd) (c₅ / (Kd.B₆ * Kd.Cd + 1)))), max ϱ₁ ϱ₂, hδ₀, hC₀, hA₂.trans (le_max_left _ _), by positivity, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 ha₀ n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ hYX hY₂ hY Z ε hε hεc hV₁ hZ₁ hV₂ hZ₂ V' hV' η η' hη hη' hAη hAη' hη₁ hη₂ A hdef₁ hdef₂ hm₁ hm₂ gs gC gb ϑ δ τ t σ l₀ l₂ hl₀ hl₀₁ hl₂ hl₂₁ hls₀ hls₂ hlab hgC hgC₀ hgC₁ hstage hgs hsurf hbd hσ ht
  simp only [le_min_iff] at hεc
  obtain ⟨⟨hε₁, hε₂⟩, -, hε₃, hε₄⟩ := hεc
  have hsum : 0 ≤ η + η' := add_nonneg hη hη'
  have hA₂η : A₂ * (η + η') ≤ ε := (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum).trans hAη
  have hA₃η := mul_le_mul_of_nonneg_right (le_max_right A₂ A₃) hsum
  -- the averages are the data
  have hrad : Kd.Cd * ε ≤ c₅ := by rwa [le_div_iff₀ hCd, mul_comm] at hε₃
  have hrad' : Kd.B₆ * (Kd.Cd * ε) ≤ c₅ := by
    rw [le_div_iff₀ (by positivity)] at hε₄
    linarith only [hε₄, hε]
  have hr₂ : Z.radius = Kd.Cd * ε := hZ₂.radius_eq
  have hb₂ : Z.bound = Kd.B₆ := hZ₂.bound_eq
  obtain ⟨e₂, e₁⟩ := Hav hMc hL h𝔫 ha₀ h𝒳 hY₁ hY₂ (Y₃ := Y₃) (Z := Z) (hB₆.trans_eq hb₂.symm) (hr₂.trans_le hrad) (by rw [hb₂, hr₂]; exact hrad') (A := A)
  -- the averages of `c₂` are near data in `G`
  have hcr := Hcr hMc ((le_max_right _ _).trans hϱ) hL h𝔫 h𝒳 (Y₃ := Y₃) hY₁ hY₂ hY hε hε₂ hV₂ hZ₂ hV' hη hη' (hA₃η.trans hAη) hη₂ hm₂
  obtain ⟨g, Yr, hg, hgo, -, hrow⟩ := h𝒳.exists_rows_thirdConfig (𝔫 := 𝔫) (hL := hL) (Y₂ := Y₂) (Z := Z) (A := A) (H₁ := A.form₁) (H₂ := A.form₂) (U₁ := h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A) (U₂ := h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z A) (gs := gs) (gC := gC) (gb := gb) (ϑ := ϑ) (δ := δ) (τ := τ) (t := t)
    (σ := σ) (lam := fun _ _ ↦ 0) (l₀ := l₀) (l₁ := η) (l₂ := l₂) (M₁ := C.complexAverages (h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z A)) (M₂ := C.complexAverages (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A)) hG hYX hY
    (fun i hi b hb hbW ↦ e₁ hdef₁ i hi b hb (Scales.bondsWithin_mono (inter_subset_inter_left inter_subset_right) hbW)) (fun i hi b hb hbW ↦ e₂ hdef₂ i hi b hb (Scales.bondsWithin_mono (inter_subset_inter_right hY) hbW))
    (fun i hi b hb ↦ by
      obtain ⟨T, hT, hTn, e⟩ := hcr i hi b hb
      have hTn' : ‖T‖ ≤ 1 / 32 := hTn.trans (hA₃η.trans hAη')
      have hreal : (V'.toComplex i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) ∈ G.carrier := (V' i b.1 b.2).2
      rw [e]
      refine ⟨mul_mem (Subgroup.mem_sup_left (expU_mem_complexified hG hT)) (Subgroup.mem_sup_right hreal), fun X ↦ (norm_Ad_mul_le_two (G := G) ?_ hreal X).1⟩
      have := norm_expU_I_smul_sub_one_le_two_mul (hTn'.trans (by norm_num))
      linarith only [this, hTn'])
    hl₀ hl₀₁ hl₂ hl₂₁ hls₀ hls₂ hlab hgC hgC₀ (fun _ _ ↦ ⟨le_rfl, by norm_num⟩) (fun X hX i hi b hb _ y hy hyX hyn hbc ↦ ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.le, by
      obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 (mem_inter.1 hb).2
      rw [smul_zero, expU_zero]
      exact hgC₁ X (mem_componentsIn.1 hX).1 hX _ (by rcases hy with rfl | rfl <;> assumption) hyX hyn hbc⟩) hstage hgs hsurf hbd
  simp only [mul_zero, add_zero] at hrow
  refine ⟨g, hg, hgo, fun κ₀ hκ₀ i hi b hb ↦ ?_, fun κ hκ hdom ↦ ?_⟩
  · obtain ⟨hYl, e, hk⟩ := hrow i hi b hb
    obtain ⟨d₀, d₁, d₂, d₃, d₄, d₅⟩ := hκ₀ i hi b hb
    refine ⟨Yr i b, hYl, ?_, e⟩
    rcases hk with h0 | ⟨hb', hy⟩ | ⟨hB, -, hy⟩ | ⟨hB, -, hy⟩ | ⟨hih, hbn, hy⟩ | ⟨hbb, hy⟩
    · exact h0.trans d₀
    · exact hy.trans (d₁ hb')
    · exact hy.trans (d₂ hB)
    · exact hy.trans (d₃ hB)
    · exact hy.trans (d₄ hih hbn)
    · exact hy.trans (d₅ hbb)
  have hh₀ : (fun x ↦ g x * (((fun _ ↦ 1 : Site C.size → G.carrier) x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = g := funext fun x ↦ by rw [OneMemClass.coe_one, mul_one]
  have key := Hrel hMc ((le_max_left _ _).trans hϱ) hL h𝔫 h𝒳 (Y₃ := Y₃) hY₁ hY₂ hY hε hε₁ hV₁ hZ₁ hV₂ hZ₂ (h₀ := fun _ ↦ 1) hV' hη hη' hA₂η
    (fun i hi ↦ by
      have e : (V'.gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge fun _ ↦ (1 : G.carrier))).toComplex i = V'.toComplex i := V'.toComplex_gauge_one hi
      rw [e]
      exact hη₁ i hi) hη₂ hm₁ hm₂ (g := g) hg (Y := Yr) (κ := κ) hκ
  rw [hh₀] at key
  have hite {p : Prop} [Decidable p] : (if p then 48 * l₀ else 0) ≤ 1 / 64 := by
    split_ifs
    · linarith only [hls₀]
    · norm_num
  refine key (fun i hi b hb ↦ ⟨?_, (hrow i hi b hb).2.1⟩) fun x hx i hi b hb ↦ ?_
  · rcases (hrow i hi b hb).2.2 with h0 | ⟨-, hy⟩ | ⟨-, h₆, hy⟩ | ⟨-, h₆, hy⟩ | ⟨hih, -, hy⟩ | ⟨hbb, hy⟩
    · exact h0.trans (by norm_num)
    · linarith only [hy, hls₂]
    · have := hite (p := i = P.oldOrder n ∧ b ∈ C.bondsMeeting i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))))
      linarith only [hy, h₆, this]
    · have := hite (p := i = P.oldOrder n ∧ b ∈ C.bondsMeeting i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))))
      linarith only [hy, h₆, this]
    · exact hy.trans (hσ i hih)
    · exact hy.trans (ht i hi b hbb)
  · obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := hdom x hx i hi b hb
    rcases (hrow i hi b hb).2.2 with h0 | ⟨hb', hy⟩ | ⟨hB, -, hy⟩ | ⟨hB, -, hy⟩ | ⟨hih, hbn, hy⟩ | ⟨hbb, hy⟩
    · refine h0.trans ?_
      exact mul_nonneg (hκ x hx) (Real.exp_pos _).le
    · exact hy.trans (d₁ hb')
    · exact hy.trans (d₂ hB)
    · exact hy.trans (d₃ hB)
    · exact hy.trans (d₄ hih hbn)
    · exact hy.trans (d₅ hbb)

end CoreLean.WilsonLoop

end
