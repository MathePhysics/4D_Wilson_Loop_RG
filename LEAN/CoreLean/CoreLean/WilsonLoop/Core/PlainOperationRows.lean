module

public import CoreLean.WilsonLoop.Core.PlainChainRecursion
public import CoreLean.WilsonLoop.Core.PlainOperationCut

/-!
# The rows of the third link on the cut domain

Core, `lem:chain-far`, the differences of the data. A new bond of the
cut takes the averages of the third configurations. A common inner
bond takes the averages of the argument. Only the common outer bonds
require the estimate on the preceding link.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The datum on the cut domain, with the averages of `V` on the cut
bonds and the original link data elsewhere. -/
def plainCutDatum {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (𝔟 : BoundaryParams C G)
    (Y : Finset (Site C.size)) (B : ComplexData N C.toScales) (H : Form1 N C.size)
    (P V : Config N C.size) : ComplexData N C.toScales :=
  ComplexData.piecewise (ℓ.labelSeqOn 𝔟 Y).layerBonds
    (ℓ.toDomainSeq.linkData B H P) (C.complexAverages V)

/-- The decaying row input of `IsComparisonMap.plainFrame_of_row_decay`
for the third link. All components meeting the domain are allowed.
Both data are tested against the same reference averages on the cut
support, including on bonds which are new to the cut. -/
theorem AreSmallOld.exists_plainCutRows (hG : G.LieInput) (L : ℕ) :
    ∃ ρ₁ ρ₂ K : ℝ, 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < K ∧
    ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
      (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) (J : ℓ.ChainDomains)
      (Zp Za : ℓ.ChainCentre G) (I : ℓ.ChainArguments N)
      (Z : MinimiserCentre G C.toScales) {s A η : ℝ},
    0 ≤ s → s ≤ 1 / 4 → 0 ≤ A → 0 ≤ η →
    let D := ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 J.Y₁)
    let D₀ := h𝒳.chainNewSeq hL
    let W := ℓ.plainCut 𝒳 J.Y₁ ∩ ℓ.supportPlus
    let Y₂ := (C.pi n ℓ.ord_le).unionSites J.Y₂
    let Y₃ := (C.pi n ℓ.ord_le).unionSites J.Y₃
    let U₁ := h𝒳.plainSecond hL 𝔟 J Zp I.config
    let U₂ := h𝒳.secondConfig 𝔟 hL ℓ.supportPlus Y₂ Y₃ Za I
    let V₁ := ℓ.plainCutDatum 𝔟 J.Y₁ (C.complexAverages I.config) 0 U₁
      (h𝒳.plainThird hL 𝔟 J Zp I.config)
    let V₂ := ℓ.plainCutDatum 𝔟 J.Y₁ (Za.pairLabelData P 𝒳 I J.Y₁) I.form₁ U₂
      (h𝒳.thirdConfig 𝔟 hL ℓ.supportPlus J.Y₁ Y₂ Y₃ Za I)
    (∀ i (hi : i ≤ C.k), G.IsMoveOn (D.layerBonds i hi ∩ C.bondsWithin i hi W)
      (Z.data.toComplex i) s (V₁ i)) →
    (∀ i (hi : i ≤ C.k), G.IsMoveOn (D.layerBonds i hi ∩ C.bondsWithin i hi W)
      (Z.data.toComplex i) s (V₂ i)) →
    (∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.labelSeqOn 𝔟 J.Y₁).layerBonds i hi,
      b ∈ C.bondsWithin i hi W → (C.cells i hi).centre b.2 ∉ ℓ.treatedRegion 𝒳 →
      b ∉ ℓ.toDomainSeq.layerBonds i hi → ∀ r : ℝ,
      (∀ v ∈ ℓ.treatedRegion 𝒳, r ≤ D₀.siteDist ((C.cells i hi).centre b.2) v) →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ ρ₁ ∧ t ≤ ρ₂ ∧ t ≤ 1 / 16 ∧ t ≤ A * Real.exp (-(η * r)) ∧
        ℓ.toDomainSeq.PlainOuterPatch G U₁ U₂ I.form₁ hi b ρ₁ ρ₂ t) →
    let b₁ := D.centredRows W Z V₁
    let b₂ := D.centredRows W Z V₂
    b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s ∧ b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s ∧
    ∀ c : LBond D.toSeqDom, ∀ r : ℝ,
      (∀ v ∈ ℓ.treatedRegion 𝒳, r ≤ D₀.siteDist
        ((C.cells c.scale c.2.1).centre (D.lbondSite c)) v) →
      ‖b₂ c - b₁ c‖ ≤ (2 * s + K * A) * Real.exp (-(η * r)) := by
  obtain ⟨ρ₁, ρ₂, K, hρ₁, hρ₂, hK, hrow⟩ := exists_norm_outerRow_sub hG L
  refine ⟨ρ₁, ρ₂, K, hρ₁, hρ₂, hK, ?_⟩
  intro C hCL hm n ℓ P 𝒳 h𝒳 hL 𝔟 J Zp Za I Z s A η hs hs' hA hη D D₀ W Y₂ Y₃ U₁ U₂
    V₁ V₂ h₁ h₂ hout b₁ b₂
  have hlog : s < Real.log 2 := by linarith only [hs', Real.log_two_gt_d9]
  have hp := DomainSeq.centredRows_mem_rowPolydiscC hG hs hlog h₁
  have ha := DomainSeq.centredRows_mem_rowPolydiscC hG hs hlog h₂
  refine ⟨hp, ha, ?_⟩
  intro c r hr
  let b := (c.1.2.2, D.lbondSite c)
  let x := (C.cells c.scale c.2.1).centre b.2
  by_cases hx : x ∈ ℓ.treatedRegion 𝒳
  · have hr₀ := (hr x hx).trans_eq (D₀.siteDist_self x)
    have hwt := Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hη hr₀))
    refine (norm_sub_le _ _).trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hwt))
    have h₃ := (norm_le_pi_norm b₁ c).trans hp.2
    have h₄ := (norm_le_pi_norm b₂ c).trans ha.2
    linarith only [h₃, h₄, mul_nonneg hK.le hA]
  let data := fun V : ComplexData N C.toScales ↦
    (ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi W) V Z.data.toComplex).toLayer D
  have same (h : data V₂ c = data V₁ c) : b₂ c - b₁ c = 0 := by
    change layerRows (data V₂) _ c - layerRows (data V₁) _ c = 0
    rw [layerRows, layerRows, h, sub_self]
  change ‖b₂ c - b₁ c‖ ≤ _
  by_cases hw : b ∈ C.bondsWithin c.scale c.2.1 W
  swap
  · have he (V : ComplexData N C.toScales) : data V c = Z.data.toComplex c.scale b.1 b.2 :=
      ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ C.bondsWithin i hi W) c.2.1 hw
    rw [same ((he _).trans (he _).symm), norm_zero]
    positivity
  have hb : b ∈ (ℓ.labelSeqOn 𝔟 J.Y₁).layerBonds c.scale c.2.1 :=
    (plainCut_layerBonds (b := b) hL hx).1 (D.mem_layerBonds_lbondSite c)
  have hv (V : ComplexData N C.toScales) : data V c = V c.scale b.1 b.2 :=
    ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ C.bondsWithin i hi W) c.2.1 hw
  have he (B : ComplexData N C.toScales) (H : Form1 N C.size) (U V : Config N C.size) :
      data (ℓ.plainCutDatum 𝔟 J.Y₁ B H U V) c = ℓ.toDomainSeq.linkData B H U c.scale b.1 b.2 :=
    (hv _).trans (ComplexData.piecewise_apply_of_mem c.2.1 hb)
  by_cases hi : b ∈ ℓ.toDomainSeq.layerBonds c.scale c.2.1
  · have heq : data V₂ c = data V₁ c := by
      unfold V₂ V₁
      rw [he, he, DomainSeq.linkData_of_mem (i := c.scale) c.2.1 hi,
        DomainSeq.linkData_of_mem (i := c.scale) c.2.1 hi]
      exact h𝒳.plainCut_data I (Scales.bondsWithin_mono inter_subset_left hw)
    rw [same heq, norm_zero]
    positivity
  obtain ⟨t, ht, ht₁, ht₂, ht₃, htr, U, U', A₁, A₂, F, k₁, k₂, w, hP,
    heq, hU, hg, hn⟩ := hout _ _ b hb hw hx hi r hr
  have hv₁ : data V₁ c = C.complexAverage c.scale c.2.1 U₁ b.1 b.2 := by
    unfold V₁
    rw [he, DomainSeq.linkData_of_notMem (i := c.scale) c.2.1 hi, DomainSeq.gaugedMove_zero]
  have hv₂ : data V₂ c =
      C.complexAverage c.scale c.2.1 (ℓ.toDomainSeq.gaugedMove I.form₁ U₂) b.1 b.2 := by
    unfold V₂
    rw [he, DomainSeq.linkData_of_notMem (i := c.scale) c.2.1 hi]
  have bound (V : ComplexData N C.toScales) (hV : G.IsMoveOn
      (D.layerBonds c.scale c.2.1 ∩ C.bondsWithin c.scale c.2.1 W)
      (Z.data.toComplex c.scale) s (V c.scale)) :
      ‖(data V c * (Z.data.toLayer D c)⁻¹).val - 1‖ ≤ 1 / 2 := by
    rw [hv]
    exact (hV.norm_mul_inv_sub_one_le (by linarith only [hs'])
      (mem_inter.2 ⟨D.mem_layerBonds_lbondSite c, hw⟩)).trans (by linarith only [hs'])
  have hn' : ‖(data V₁ c).val‖ * ‖((data V₁ c)⁻¹).val‖ ≤ 2 := hv₁.symm ▸ hn
  refine (hrow hCL hm ℓ.toDomainSeq ht ht₁ ht₂ ht₃ hP heq hU hg hv₁ hv₂ hn'
    (bound V₁ (h₁ _ _)) (bound V₂ (h₂ _ _))).trans ?_
  refine (mul_le_mul_of_nonneg_left htr hK.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le

end CoreLean.WilsonLoop.Label

end
