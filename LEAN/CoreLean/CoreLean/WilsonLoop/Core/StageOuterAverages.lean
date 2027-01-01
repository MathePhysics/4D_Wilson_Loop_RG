module

public import CoreLean.WilsonLoop.Core.StageOuterMove
public import CoreLean.WilsonLoop.Core.ThirdOuterAverages

/-!
# The averages of the last stage of a component

Core, `def:label-data`(ii), the proof of `prop:third-configuration`: the averages of the configuration `c^{(N)}_X` on the bonds of the layers of its sequence are its data.  On the bonds of the common refinement of its sequence and that of the second configuration the averages of both are moves of the common regular
data, so that they differ by a fixed small amount.  This crude bound is used next to the complement of `X` only.

* `MinimiserConstants.IsMinimalOrbit.exists_averages_stageConfig_eq`: **the averages are the data**.
* `HasSupportMovedMinimiser.exists_crude_stageConfig`: **the crude bound**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **The averages of the last stage are its data** (Core, `def:label-data`(ii), the proof of `prop:third-configuration`): there is `c > 0`, depending on `G`, `r` and `L` only, with the following property.  Let the numbers of the centre be at most `c`, and let the data of the label in the component be
defined.  Then the average of `c^{(N)}_X` at a bond of a layer of its sequence with both ends in `X ∩ W'` is the datum there. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_averages_stageConfig_eq (hK : K.IsMinimalOrbit hr hG) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃eMc : ℕ⦄ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.cubeTest.a₀v ≤ averageRadius hr hG L →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : OperationParams⦄ ⦃X : Finset (C.pi n ℓ.ord_le).Idx⦄ (hX : ℓ.IsSmallOld P X) ⦃Z : ℓ.RealCentre P X 𝔫.cubeTest.hG⦄, 0 ≤ Z.bound → Z.radius ≤ c → Z.bound * Z.radius ≤ c →
      ∀ ⦃W : ComplexData N C.toScales⦄ ⦃B : StageForms N C n P⦄, hX.IsLabelDataDefined hL 𝔫 Z W B → ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.componentSupport X) →
        C.complexAverages (hX.pairLabelConfig hL 𝔫 Z W B P.depth) i b.1 b.2 = W i b.1 b.2 := by
  obtain ⟨hc, hav⟩ := (DomainSeq.exists_complexAverages_minimiserAt_eq (G := G) hr hG L).choose_spec
  refine ⟨averageRadius hr hG L, hc, ?_⟩
  intro eMc C hL 𝔫 h𝔫 ha₀ n ℓ P X hX Z hB hρ hBρ W B hdef i hi b hb hbW
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have hdep : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
  have hwide := (h𝔫.stageSupport hX hL P.depth).isWide (by have := K.twentyOne_mul_le_R₂; have := K.one_lt_L; omega)
  obtain ⟨hd, hcfg⟩ := (hdef.config P.depth hdep.le).centredMinimiser_eq (Z := hX.stageCentre hL 𝔫 Z P.depth) hB hwide H.two_mul_L_le
  have h := hav rfl C.two_le_mT _ H.two_mul_L_le _ H.hasCollar _ (hX.stageCentre hL 𝔫 Z P.depth) (h𝔫.a₀v_eq ▸ H.a₀v_nonneg) ha₀ hB hρ hBρ _ hd i hi b hb (H.containsLayerBlocks i hi b hb h₁ h₂)
  have hW : hX.pairLabelData hL 𝔫 Z W B P.depth = W := hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega)
  exact (congrArg (fun U ↦ C.complexAverages U i b.1 b.2) hcfg.symm).trans (h.trans (congrArg (fun V : ComplexData N C.toScales ↦ V i b.1 b.2) hW))

/-- **Two configurations whose averages are moves of common data** (Core, the proof of `prop:third-configuration`): if `W₁` and `W₂` are moves of `V` by at most `t`, `t ≤ 1/32`, then `W₁` is a move of `W₂` by at most `3t`. -/
theorem _root_.CoreLean.GaugeGroup.IsMoveOn.of_common (hG : G.LieInput) {n : ℕ} {T : Finset (Fin 4 × Site n)} {V W₁ W₂ : Config N n} {t : ℝ} (h₁ : G.IsMoveOn T V t W₁) (h₂ : G.IsMoveOn T V t W₂) (ht : t ≤ 1 / 32) : G.IsMoveOn T W₂ (3 * t) W₁ := by
  have h : G.IsMoveOn T W₂ t V := fun b hb ↦ by
    obtain ⟨B, hB, hBn, e⟩ := h₂ b hb
    refine ⟨-B, (G.lieCSubmodule hG).neg_mem hB, (norm_neg B).trans_le hBn, ?_⟩
    rw [smul_neg, ← expU_inv, e, inv_mul_cancel_left]
  exact (h.trans hG h₁ (by linarith)).mono subset_rfl (by linarith)

/-- **The crude bound** (Core, the proof of `prop:third-configuration`, `lem:third-exists`): there are `c > 0`, `A ≥ 1` and `ϱ`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, such that in the situation of `exists_relative_stageConfig`, with `h₀ = 1` and `A(η + η') ≤ min(ε, 1/32)`, the
averages of `c^{(N)}_X` are on all bonds of the layers of the common refinement in `(X₀ ∩ W') ∖ 𝒲₂` a move of those of `c₂` by at most `3A(η + η')`. -/
theorem HasSupportMovedMinimiser.exists_crude_stageConfig [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A ϱ : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃X X₀ : Finset (C'.pi n ℓ.ord_le).Idx⦄ (hX : X ∈ 𝒳), X₀ ⊆ X → ∀ ⦃Y₂ Y₃ : Finset (Site C'.size)⦄, (C'.pi n ℓ.ord_le).IsUnion Y₂ → (C'.pi n ℓ.ord_le).unionSites X₀ ⊆ Y₂ →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃Zc : ℓ.RealCentre P X 𝔫.cubeTest.hG⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c → (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd ε Zc →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data
        (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ ⦃V' : Data G C'.toScales⦄, letI D' := h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites X₀); letI W' := (C'.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)
      IsRegularData 𝔫.cubeTest.hr D' W' V' ε → ∀ ⦃η η' : ℝ⦄, 0 ≤ η → 0 ≤ η' → A * (η + η') ≤ ε → A * (η + η') ≤ 1 / 32 →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn (D'.layerBonds i hi ∩ C'.bondsWithin i hi W') (V'.toComplex i) η' (C'.complexAverages (Zc.field P.depth).toConfig i)) →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn (D'.layerBonds i hi ∩ C'.bondsWithin i hi W') (V'.toComplex i) η' (C'.complexAverages Z.field₂.toConfig i)) →
      ∀ ⦃W : ComplexData N C'.toScales⦄ ⦃B : StageForms N C' n P⦄, (h𝒳 X hX).IsLabelDataDefined hL 𝔫 Zc W B →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∩ C'.bondsWithin i hi (ℓ.componentSupport X)) (((h𝒳 X hX).realLabelData hL 𝔫 Zc.data Zc.coord P.depth).toComplex i) η ((h𝒳 X hX).pairLabelData hL 𝔫 Zc W B P.depth i)) →
      ∀ ⦃A' : ℓ.ChainArguments N⦄,
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi ∩ C'.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) η
        (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 A'.cutReference A'.config) A'.form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₃ Z A') i)) →
      ∀ i (hi : i ≤ C'.k), G.IsMoveOn (D'.layerBonds i hi ∩ C'.bondsWithin i hi W') (C'.complexAverages (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A') i) (3 * (A * (η + η')))
        (C'.complexAverages ((h𝒳 X hX).pairLabelConfig hL 𝔫 Zc W B P.depth) i) := by
  obtain ⟨c, A, ϱ, hc, hA, hres⟩ := hS.exists_centredMinimiser_restrict_eq hK
  refine ⟨c, A, ϱ, hc, hA, ?_⟩
  intro eMc hMc hϱ₁ C' hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X X₀ hX hX₀ Y₂ Y₃ hY₂ hY Z Zc ε hε hεc hZc hV₂ hZ₂ V' hV' η η' hη hη' hAη hAη' hη₁ hη₂ W B hdef hm₁ A' hm₂ i hi
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hdepth : P.oldOrder n + P.depth ≤ n := (Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le).le
  let W₁ := h𝔫.stageSupport (h𝒳 X hX) hL P.depth
  obtain ⟨W₂, hW₂⟩ := h𝔟.exists_support_outerSeqOn_linkSupport h𝒳 hL hY₂
  obtain ⟨W', hW'⟩ := h𝔟.exists_support_outerSeqOn_linkSupport h𝒳 hL (CubeGrid.isUnion_unionSites X₀)
  have hpow : (C'.L : ℝ) ^ 𝔫.cubeTest.eMc ≤ ((27 * C'.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left (C'.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)
  have hfit (D : DomainSeq C'.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  have hZ₁ : ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG W₁.sites K.a₀v K.a₁v Kd ε ((h𝒳 X hX).realLabelData hL 𝔫 Zc.data Zc.coord P.depth) ((h𝒳 X hX).stageCentre hL 𝔫 Zc P.depth) := by
    rw [← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq]
    exact ⟨rfl, (hZc.restrict_field P.depth hdepth).trans (h𝔫.localMinimiser_eq_axialMinimiser h𝔱 (h𝒳 X hX) hL P.depth _), hZc.radius_eq, hZc.bound_eq⟩
  have hwide := W₁.isWide (by have := K.twentyOne_mul_le_R₂; have := K.one_lt_L; omega)
  have hcfg := ((hdef.config P.depth hdepth).centredMinimiser_eq (Z := (h𝒳 X hX).stageCentre hL 𝔫 Zc P.depth) (Kd.B₆_nonneg.trans_eq hZc.bound_eq.symm) hwide (by
    change 2 * C'.L ≤ 27 * C'.L ^ 𝔫.cubeTest.eMc
    exact Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by have := 𝔫.one_le_eMc; omega) _))).2
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₂
  rw [← hW₂] at hV₂ hm₂ hZ₂
  rw [← hW'] at hV' hη₁ hη₂ ⊢
  obtain ⟨Z', hZ'⟩ := (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites X₀)).exists_isCentreAt (hr := 𝔫.cubeTest.hr) (hG := 𝔫.cubeTest.hG) (W := W'.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε) V'
  obtain ⟨m₁, -, -⟩ := hres C'.two_le_mT (hfit _) (hϱ₁.trans hpow) hMc le_rfl (hfit _) (hϱ₁.trans hpow) hMc le_rfl W₁ W' (by rw [hW']; exact inter_subset_inter (CubeGrid.unionSites_mono hX₀) (inter_subset_right.trans ℓ.linkSupport_subset_supportPlus)) (h𝒳.outerSeqOn_Ω_subset_stageLocalSeq hX hX₀ hL 𝔫) hε hεc
    (hZc.isRegularData P.depth hdepth) hZ₁ hV' hZ' hη hη' hAη hη₁ hm₁
  obtain ⟨m₂, -, -⟩ := hres C'.two_le_mT (hfit _) (hϱ₁.trans hpow) hMc le_rfl (hfit _) (hϱ₁.trans hpow) hMc le_rfl W₂ W' (by rw [hW', hW₂]; exact inter_subset_inter_right hY)
    (DomainSeq.localisedSeq_Ω_mono (hle := le_rfl) (hR := le_rfl) (fun _ ↦ subset_rfl) hY) hε hεc hV₂ hZ₂ hV' hZ' hη hη' hAη hη₂ hm₂
  rw [← show _ = (h𝒳 X hX).pairLabelConfig hL 𝔫 Zc W B P.depth from hcfg]
  have h := (m₁ i hi).of_common 𝔫.cubeTest.hG (m₂ i hi) hAη'
  rw [hW₂] at h
  exact h

end CoreLean.WilsonLoop

end
