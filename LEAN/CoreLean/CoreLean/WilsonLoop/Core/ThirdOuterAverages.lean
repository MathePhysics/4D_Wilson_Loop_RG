module

public import CoreLean.WilsonLoop.Core.AverageRadius
public import CoreLean.WilsonLoop.Core.CentredMinimiserRegular
public import CoreLean.WilsonLoop.Core.ThirdOuterMove
public import CoreLean.WilsonLoop.Core.ThirdLinkSupport

/-!
# The averages of the second and the third configuration

Core, the proof of `prop:third-configuration`, "The form of the data": on the bonds of the layers of their sequences the averages of the second and of the third configuration of a chain are the data of their links, since a minimiser in the axial gauge
has its data as its averages, at complex data by holomorphy.

* `MinimiserConstants.IsMinimalOrbit.exists_averages_config_eq`: **the averages of `c₂` and `c₁`**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}

/-- **The averages of `c₂` and `c₁` are the data of their links** (Core, the proof of `prop:third-configuration`): there is `c > 0`, depending on `G`, `r` and `L` only, with the following property.  Let the numbers of the centre of the chain be at most
`c`.  If the second configuration is defined, its average at a bond of a layer of its sequence in its support is the datum of the second link: `𝖵^c[𝐔]` on the bonds of the outer part, and the average of the gauged move of `c₃` on the outer bonds.
If the third configuration is defined, its average at such a bond of its sequence is the datum of the third link: `𝖵^{(0)}[𝐔]` on the bonds of the label, and the average of the gauged move of `c₂` on the outer bonds. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_averages_config_eq (hK : K.IsMinimalOrbit hr hG) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.cubeTest.a₀v ≤ averageRadius hr hG L →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C.size)⦄, (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) → (C.pi n ℓ.ord_le).IsUnion Y₂ →
      ∀ ⦃Z : ℓ.ChainCentre G⦄, 0 ≤ Z.bound → Z.radius ≤ c → Z.bound * Z.radius ≤ c → ∀ ⦃A : ℓ.ChainArguments N⦄,
      ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentredMinimiserDefined 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL Z)
          (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 A.cutReference A.config) A.form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z A)) →
        ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi, b ∈ C.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) →
          C.complexAverages (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A) i b.1 b.2 =
            outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 A.cutReference A.config) A.form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z A) i b.1 b.2) ∧
      ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentredMinimiserDefined 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z)
          (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) A.form₁ (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A)) →
        ∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi, b ∈ C.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport) →
          C.complexAverages (h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z A) i b.1 b.2 =
            ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) A.form₁ (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A) i b.1 b.2) := by
  obtain ⟨hc, hav⟩ := (DomainSeq.exists_complexAverages_minimiserAt_eq (G := G) hr hG L).choose_spec
  refine ⟨averageRadius hr hG L, hc, ?_⟩
  intro eMc hMc C hL 𝔫 h𝔫 ha₀ n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ hY₂ Z hB hρ hBρ A
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hfit (D : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  obtain ⟨W₂, hW₂⟩ := h𝔟.exists_support_outerSeqOn_linkSupport h𝒳 hL hY₂
  have h2 : 2 ≤ K.R₂ * C.L ^ K.eM₁ := by
    have h₁ := K.twentyOne_mul_le_R₂
    have h₂ := C.L_pos
    exact le_trans (by omega) (Nat.le_mul_of_pos_right K.R₂ (pow_pos h₂ _))
  refine ⟨fun hdef i hi b hb hbW ↦ ?_, fun hdef i hi b hb hbW ↦ ?_⟩
  · have H := hK.minimiserHyp (hfit _) W₂
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (hW₂ ▸ hbW)
    exact hav rfl C.two_le_mT _ H.two_mul_L_le _ (hW₂ ▸ W₂.hasCollar h2) _ _ (h𝔫.a₀v_eq ▸ H.a₀v_nonneg) ha₀ hB hρ hBρ _ hdef i hi b hb (hW₂ ▸ H.containsLayerBlocks i hi b hb h₁ h₂)
  · have H := hK.minimiserHyp (hfit _) W₁
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (hW₁ ▸ hbW)
    exact hav rfl C.two_le_mT _ H.two_mul_L_le _ (hW₁ ▸ W₁.hasCollar h2) _ _ (h𝔫.a₀v_eq ▸ H.a₀v_nonneg) ha₀ hB hρ hBρ _ hdef i hi b hb (hW₁ ▸ H.containsLayerBlocks i hi b hb h₁ h₂)

end CoreLean.WilsonLoop

end
