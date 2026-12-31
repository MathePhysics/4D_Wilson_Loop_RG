module

public import CoreLean.WilsonLoop.Core.CentredMinimiserFamily
public import CoreLean.WilsonLoop.Core.ThirdOuterComparison

/-!
# The third configuration against the second outside `𝒲₂` over a family of pairs

Core, `prop:chain-membership`(iii), `def:evaluation-pairs`(ii): over the members of a family of pairs, holomorphic along the segment from `-i` to `i` and real at the real parameters near zero, the third configuration is outside `𝒲₂` a move of a transform of the second one, with a form and with transformations which are holomorphic in the
parameter and real at the real parameters.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_family_thirdConfig`: **the comparison over a family**.
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The third configuration against the second outside `𝒲₂` over a family** (Core, `prop:chain-membership`(iii), with `prop:third-configuration`): there are `δ > 0`, `C ≥ 0`, `A₀ ≥ 1`, `c > 0` and `ϱ`, depending on `G` and on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let the regular data of the second and
of the third link and of their common refinement be regular with a constant `ε ≤ c`, with averages within `η'` of each other.  Let `A(z)` be a family of arguments of the chain, for which at every point of the segment from `-i` to `i` the data of `c₁` and `c₂` are moves of the regular data by at most `η`, and for which the averages of
`c₁(z)` and `c₂(z)` are holomorphic on the segment and real at the real `z` near zero.  At every point of the segment let them have the rows of `exists_thirdConfig_outer`, with bounds `κ₀(b) ≤ κ(x)e^{δd'(x,b)}`.  Then there are `g(z)`, `𝔡(z)` and `k(z)`, holomorphic on the segment and real at the real `z` near zero, such that `c₁` is on `Y₁ ∖ 𝒲₂` a smooth
move with the bound of the currents of `c₂^{g ∘ c'}`, of the size `Cκ(x)`, at every point of the segment. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_family_thirdConfig [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ δ C A₀ c ϱ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 1 ≤ A₀ ∧ 0 < c ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C'.size)⦄, (∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) → (C'.pi n ℓ.ord_le).IsUnion Y₂ → Y₁ ⊆ Y₂ →
      -- the real centres
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c → IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ ⦃V' : Data G C'.toScales⦄, IsRegularData 𝔫.cubeTest.hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V' ε → ∀ ⦃η η' : ℝ⦄, 0 < η → 0 ≤ η' → A₀ * (η + η') ≤ ε →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) η' (C'.complexAverages Z.field₁.toConfig i)) →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) η' (C'.complexAverages Z.field₂.toConfig i)) →
      -- the links over the family
      ∀ ⦃A : ℂ → ℓ.ChainArguments N⦄, letI c₁ := fun z ↦ h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z (A z); letI c₂ := fun z ↦ h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A z)
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η
        (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 (A (y * Complex.I)) Y₁) (A (y * Complex.I)).form₁ (c₂ (y * Complex.I)) i)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi ∩ C'.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) η
        (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 (A (y * Complex.I)).cutReference (A (y * Complex.I)).config) (A (y * Complex.I)).form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z (A (y * Complex.I))) i)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), AnalyticAt ℂ (fun z ↦ (C'.complexAverages (c₁ z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), AnalyticAt ℂ (fun z ↦ (C'.complexAverages (c₂ z) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), C'.complexAverages (c₁ x) i b.1 b.2 ∈ G.carrier) →
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), C'.complexAverages (c₂ x) i b.1 b.2 ∈ G.carrier) →
      -- the rows at each member
      ∀ ⦃κ₀ : ∀ i, Fin 4 × Site (C'.cellNum i) → ℝ⦄, (∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), κ₀ i b ≤ 1 / 2 ^ 30) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ g : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) ∧ ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)),
        ∃ Y ∈ G.lieC, ‖Y‖ ≤ κ₀ i b ∧ C'.complexAverages (c₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y) * (C'.complexAverages (c₂ (y * Complex.I))).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge g) i b.1 b.2) →
      ∀ ⦃κ : Site C'.size → ℝ⦄, (∀ x, 0 < κ x) →
      (∀ x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport), ∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)),
        κ₀ i b ≤ κ x * Real.exp (δ * (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).siteDist (SmallFieldBlocks.bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x) ((C'.cells i hi).centre b.2))) →
      -- the comparison
      ∃ (g : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔡 : ℂ → Form1 N C'.size) (k : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        ((∀ z x, ∃ l ∈ G.lieC, g z x = expU (Complex.I • l)) ∧ (∀ z x, AnalyticAt ℂ (fun z ↦ (g z x : Matrix (Fin N) (Fin N) ℂ)) z) ∧ ∀ (t : ℝ) x, g t x ∈ G.carrier) ∧
        (∀ᶠ t : ℝ in 𝓝 0, (∀ μ x, 𝔡 t μ x ∈ G.lie) ∧ ∀ x, k t x ∈ G.carrier) ∧
        ∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ 64 * η ∧ g (y * Complex.I) x = expU (Complex.I • l)) ∧ (∀ μ x, AnalyticAt ℂ (fun z ↦ 𝔡 z μ x) (y * Complex.I)) ∧ (∀ x, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
          (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).IsCurrentMove hG (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) ((c₂ (y * Complex.I)).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge (g (y * Complex.I)))) (fun x ↦ C * κ x) (𝔡 (y * Complex.I)) (k (y * Complex.I)) (c₁ (y * Complex.I)) := by
  obtain ⟨δ, C, c, A₀, ϱ, hδ, hC, hc, hA, hfam⟩ := hK.exists_relative_family_of_common hS
  refine ⟨δ, C, A₀, c, ϱ, hδ, hC, hA, hc, ?_⟩
  intro eMc hMc hϱ₁ C' hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ hY₂ hY Z ε hε hεc hV₁ hZ₁ hV₂ hZ₂ V' hV' η η' hη hη' hAη hη₁ hη₂ A hm₁ hm₂ an₁ an₂ re₁ re₂ κ₀ hκ₀ hex κ hκ hdom
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  obtain ⟨W₂, hW₂⟩ := h𝔟.exists_support_outerSeqOn_linkSupport h𝒳 hL hY₂
  obtain ⟨W', hW'⟩ := h𝔟.exists_support_commonSeqOn h𝒳 hL hY₁.choose_spec
  have hpow : (C'.L : ℝ) ^ 𝔫.cubeTest.eMc ≤ ((27 * C'.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left (C'.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)
  have hfit (D : DomainSeq C'.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  rw [← hW₁, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₁
  rw [← hW₂, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₂
  rw [← hW₁] at hV₁ hm₁
  rw [← hW₂] at hV₂ hm₂
  rw [← hW'] at hV' hη₁ hη₂ an₁ an₂ re₁ re₂ hκ₀ hex hdom ⊢
  have key := hfam C'.two_le_mT (hfit _) (hϱ₁.trans hpow) hMc le_rfl (hfit _) (hϱ₁.trans hpow) hMc le_rfl (hfit _) (hϱ₁.trans hpow) hMc le_rfl W₁ W₂ W'
    (by rw [hW', hW₁]; exact inter_subset_inter_left inter_subset_right) (by rw [hW', hW₂]; exact inter_subset_inter_right hY) (h𝒳.commonSeqOn_Ω_subset_labelSeqOn _ hL) (h𝒳.commonSeqOn_Ω_subset_outerSeqOn _ hL hY)
    hε hεc hV₁ hZ₁ hV₂ hZ₂ hV' hη hη' hAη hη₁ hη₂ (V₁ := fun z ↦ ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 (A z) Y₁) (A z).form₁ (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A z)))
    (V₂ := fun z ↦ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 (A z).cutReference (A z).config) (A z).form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z (A z))) hm₁ hm₂
  rw [hW₁, hW₂] at key
  exact key an₁ an₂ re₁ re₂ hκ₀ hex hκ hdom

end CoreLean.WilsonLoop

end
