module

public import CoreLean.WilsonLoop.Core.ComparisonAction
public import CoreLean.WilsonLoop.Core.ComparisonAverages
public import CoreLean.WilsonLoop.Core.LinearisedMoveAverages
public import CoreLean.WilsonLoop.Core.RegionStationaryTest

/-!
# The action near a region where the rows of the comparison vanish

Let `U₀` be a stationary field, `φ(B)` the family of moves of `prop:comparison`(ii), (iii) over it,
and `I` a region with a collar in one layer such that the rows `b` vanish at the bonds of the layers
with a block which meets `I`.  The change of the action of the plaquettes with a corner in `I` from
`U₀` to `e^{ia₀φ(b)}U₀` is then of the second order in `b` up to the plaquettes of `U₀` near `I`
with *no* corner in `I`; rows far away enter with the decay of `eq:comparison`.

This is Step A of `prop:wilson-local-complex` for the plaquettes on which the test function of the
box gives nothing.  The rows are complex there, and the stationarity is that of a real field: the
first variation is complex linear in the rows.

## Main statements

* `CoreLean.RetainedVariational.norm_fderiv_apply_le_of_lie`: a bound of the first variation at the
  rows of `𝔤` holds at those of `𝔤^c`, with the factor `2`.
* `CoreLean.RetainedVariational.exists_norm_plaquetteActionOn_meetWeight_sub_le`: Step A for the
  plaquettes with a corner in the region.

## References

* Core, `prop:comparison`(ii), (iii), `eq:comparison`, `lem:data-action-derivatives`,
  `prop:wilson-local-complex` (Step A).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ComplexStarModule

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete WalkLocal WilsonLoop RetainedUnit
  SmallFieldBlocks LatticePaths BlockHolonomies WalkFamilies BlockFormDirichlet
  BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The first variation at complex rows**: a bound of the complex linear function `T' ∘ T` at the
rows `b` of `𝔤` with `‖b‖_∞ ≤ β` which vanish on a set of bonds holds, with the factor `2`, at the
rows of `𝔤^c` with these properties. -/
theorem norm_fderiv_apply_le_of_lie {S : SeqDom} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (T : (LBond S → Mat) →L[ℂ] E)
    (T' : E →L[ℂ] F) {Z : Set (LBond S)} {β B : ℝ}
    (h : ∀ b : LBond S → Mat, (∀ c, b c ∈ G.lie) → ‖b‖ ≤ β → (∀ c ∈ Z, b c = 0) → ‖T' (T b)‖ ≤ B)
    {b : LBond S → Mat} (hb : ∀ c, b c ∈ G.lieC) (hbβ : ‖b‖ ≤ β) (hbZ : ∀ c ∈ Z, b c = 0) :
    ‖T' (T b)‖ ≤ 2 * B := by
  have hbdec : b = (fun c ↦ (ℜ (b c) : Mat)) + Complex.I • fun c ↦ (ℑ (b c) : Mat) :=
    funext fun c ↦ (realPart_add_I_smul_imaginaryPart (b c)).symm
  have hβ := (norm_nonneg b).trans hbβ
  have h1 := h (fun c ↦ (ℜ (b c) : Mat)) (fun c ↦ G.realPart_mem_lie (hb c))
    ((pi_norm_le_iff_of_nonneg hβ).2 fun c ↦ (realPart.norm_le (b c)).trans
      ((norm_le_pi_norm b c).trans hbβ)) fun c hc ↦ by simp [hbZ c hc]
  have h2 := h (fun c ↦ (ℑ (b c) : Mat)) (fun c ↦ G.imaginaryPart_mem_lie (hb c))
    ((pi_norm_le_iff_of_nonneg hβ).2 fun c ↦ (imaginaryPart.norm_le (b c)).trans
      ((norm_le_pi_norm b c).trans hbβ)) fun c hc ↦ by simp [hbZ c hc]
  rw [hbdec, map_add, map_smul, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  linarith

/-- **The action near a region where the rows vanish** (Core, `prop:wilson-local-complex`, Step A).
Let `U₀` be a stationary field on the support `W` with plaquettes of at most `α (a₀/a_i)²` in the
layers, `α ≤ δ`, let `(φ, w)` be the family of moves of `prop:comparison`(ii), (iii) over `U₀`, and
let `I` be a region with a collar in the layer `j` such that the plaquettes of `U₀` within `10 a_j`
of `I` with no corner in `I` are at most `ε (a₀/a_j)²`.  Let `b'` be rows of `𝔤^c` with
`‖b'‖_∞ ≤ r/2` which vanish at the bonds of the layers with a site of `I` in their blocks, and `b`
rows with `‖b‖_∞ ≤ r/2` such that every bond `c` with `b(c) ≠ b'(c)` has the distance of at least
`D(c)` from the plaquettes with a corner in `I`.  Then the action `A_I` of the plaquettes with a
corner in `I` satisfies

`|A_I(e^{ia₀φ(b)}U₀) - A_I(U₀)| ≤ C (ε ‖b'‖_∞ (a₀/a_j)⁴ |{x ∉ I : dist(x, I) ≤ 10 a_j}|
  + ‖b'‖_∞ ∑_c ‖b'(c)‖ + ∑_c e^{-δ₂D(c)/2} ‖b(c) - b'(c)‖)`.

The numbers `δ, r > 0` and `C` depend on `L`, `G` and the numbers `Q` of `prop:comparison` only. -/
theorem exists_norm_plaquetteActionOn_meetWeight_sub_le [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (hGc : IsClosed G.mats) {L : ℕ} (hL : 3 ≤ L)
    (Q : ComparisonConstants) :
    ∃ δ > 0, ∃ r > 0, r ≤ Q.ρ ∧ ∃ C ≥ 0, ∀ S : SeqDom, S.L = L → 2 ≤ S.mM →
      4 * S.L ≤ S.R * S.L ^ S.mM →
      summationR1 S.L (1 / 2) Q.δ₂ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ X : Set (Tor (ellT S.L S.mT)), S.IsWide X →
      ∀ W : Finset (Site (SequenceAverages.N0 S)), S.ef ⁻¹' X = W →
      ∀ U : SupportedConfig S W N, SupportedCriticalField S hG W U → (∀ b, U b ∈ G.carrier) →
      ∀ α : ℝ, 0 ≤ α → α ≤ δ → SupportedChartPlaquettes S W U α →
      ∀ (Ω : Set (Tor (ellT S.L S.mT))) (V₀ : LBond S → Matˣ)
        (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S))
        (w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → Matˣ),
      IsSupportedComparisonOn S hG W Ω V₀ (supportedConfigValue S W U) Q φ w →
      ∀ (j : ℕ) (I : Set (Site (SequenceAverages.N0 S))), HasLayerCollar S W j I →
      ∀ ε : ℝ, 0 ≤ ε → PlaqBoundHS (supportedConfigValue S W U)
        (collarSites S j I 10) (ε * (a0 S / sp S.L S.k j) ^ 2) →
      ∀ b ∈ rowPolydiscC G (LBond S) (r / 2), ∀ b' ∈ rowPolydiscC G (LBond S) (r / 2),
      (∀ c : LBond S, (∃ x ∈ I, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2) → b' c = 0) →
      ∀ D : LBond S → ℝ, (∀ p ∈ plaquettesIn W, ¬PlaqIn Iᶜ p.2.1 p.2.2 p.1 → ∀ c, b c ≠ b' c →
        D c ≤ S.dF (bc S.toDomSeq p.1) (initialFine S c)) →
      ‖plaquetteActionOn W (meetWeight I) (expMul (aC S) (φ b) (supportedConfigValue S W U)) -
          plaquetteActionOn W (meetWeight I) (supportedConfigValue S W U)‖ ≤
        C * (ε * ‖b'‖ * (#(collarSites S j I 10) * (a0 S / sp S.L S.k j) ^ 4) +
          ‖b'‖ * ∑ c, ‖b' c‖ + ∑ c, Real.exp (-(Q.δ₂ * D c / 2)) * ‖b c - b' c‖) := by
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hcrit₁⟩ :=
    exists_norm_fderiv_plaquetteActionOn_meetWeight_le (G := G) hG hL
  obtain ⟨δ₂, hδ₂, havg⟩ := exists_Qseq_fderiv_eq_zero (G := G) hG hGc hL
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hB₆ := Q.B₆_nonneg
  have hc := summationC1_nonneg L (1 / 2) Q.δ₂
  have hN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  set M : ℝ := 16 * Q.B₆ * summationC1 L (1 / 2) Q.δ₂ with hM
  have hM0 : 0 ≤ M := by positivity
  set r : ℝ := min Q.ρ (1 / 8192 / (M + 1)) with hr
  have hr0 : 0 < r := lt_min Q.ρ_pos (by positivity)
  have hMr : M * r ≤ 1 / 8192 := by
    have h1 : M * r ≤ M * (1 / 8192 / (M + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hM0
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  refine ⟨min δ₁ (min (δ₂ / (L : ℝ) ^ 2) (1 / 512 / ((Real.sqrt N + 1) * (L : ℝ) ^ 2))),
    by positivity, r, hr0, min_le_left _ _, 2 * C₁ * M + 168 * M / r + 84 * M, by positivity, ?_⟩
  intro S hSL hmM hRM hR X hWide W hWeq U hcrit hU α hα hαδ hP Ω V₀ φ w hφ j I hI ε hε hPε
    b hb b' hb' hbI D hD
  subst hSL
  have hUG := supportedConfigValue_isGField S G W U hU
  have hcollar : SupportCollar S (W : Set _) := fun x y hy hxy ↦ by
    rw [← hWeq]
    exact (retained_landau_wide_domain_conditions _ hWide).2 y hy _ hxy
  have hα₂ : (S.L : ℝ) ^ 2 * α ≤ δ₂ := by
    have := hαδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀' hL0] at this
  have hαs : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512 := by
    have := hαδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [(by positivity : 0 ≤ (S.L : ℝ) ^ 2 * α)]
  have hPB : ∀ j ≤ S.k, PlaqBoundHS (supportedConfigValue S W U)
      ((W : Set _) ∩ S.toDomSeq.Ω j) (α * (a0 S / sp S.L S.k j) ^ 2) := fun j hj ↦
    hP.plaqBoundHS hα hj
  have hrr : r / 2 ≤ r := by linarith
  have hrQ : r ≤ Q.ρ := min_le_left _ _
  have hsmall : ∀ {d : LBond S → Mat}, ‖d‖ ≤ r → M * ‖d‖ ≤ 1 / 8192 := fun hd ↦
    (mul_le_mul_of_nonneg_left hd hM0).trans hMr
  have hv : ∀ p, |meetWeight I p| ≤ 1 := fun p ↦ by
    rw [abs_of_nonneg (meetWeight_mem_Icc I p).1]
    exact (meetWeight_mem_Icc I p).2
  have hsum : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 80 * (1 / 8192) ≤ 1 := by linarith
  -- the rows far away
  have h1 : ‖plaquetteActionOn W (meetWeight I)
        (expMul (aC S) (φ b) (supportedConfigValue S W U)) - plaquetteActionOn W (meetWeight I)
          (expMul (aC S) (φ b') (supportedConfigValue S W U))‖ ≤
      84 * M * (∑ c, Real.exp (-(Q.δ₂ * D c / 2)) * ‖b c - b' c‖) := by
    refine (hφ.norm_plaquetteActionOn_sub_le hUG hPB hα hαs (ρ := 1 / 8192) (by norm_num) hRM hR
      (rowPolydiscC_mono (hrr.trans hrQ) hb') (rowPolydiscC_mono (hrr.trans hrQ) hb)
      (hsmall (hb'.2.trans hrr)) (hsmall (hb.2.trans hrr)) zero_le_one hv
      fun p hp h0 c hcc ↦ hD p hp (meetWeight_ne_zero_iff.1 h0) c hcc.symm).trans ?_
    calc _ = 84 * M * (Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 80 * (1 / 8192)) *
          (∑ c, Real.exp (-(Q.δ₂ * D c / 2)) * ‖b c - b' c‖) := by rw [hM]; ring
      _ ≤ 84 * M * 1 * (∑ c, Real.exp (-(Q.δ₂ * D c / 2)) * ‖b c - b' c‖) := by gcongr
      _ = _ := by ring
  -- the second order
  have h2 := hφ.norm_plaquetteActionOn_sub_fderiv_le hUG hPB hα hαs (ρ := 1 / 8192) (by norm_num)
    hRM hR hr0 hrQ hMr hb' zero_le_one hv
  have h2' : 2688 * Q.B₆ * summationC1 S.L (1 / 2) Q.δ₂ *
      (Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 80 * (1 / 8192)) * 1 / r * ‖b'‖ * ∑ c, ‖b' c‖ ≤
        168 * M / r * (‖b'‖ * ∑ c, ‖b' c‖) := by
    calc _ = 168 * M / r * (Real.sqrt N * ((S.L : ℝ) ^ 2 * α) + 80 * (1 / 8192)) *
          (‖b'‖ * ∑ c, ‖b' c‖) := by rw [hM]; ring
      _ ≤ 168 * M / r * 1 * (‖b'‖ * ∑ c, ‖b' c‖) := by gcongr
      _ = _ := by ring
  -- the first order
  have h3 := norm_fderiv_apply_le_of_lie (G := G) (fderiv ℂ φ 0) (fderiv ℂ (fun X ↦
      plaquetteActionOn W (meetWeight I) (expMul (aC S) X (supportedConfigValue S W U))) 0)
    (Z := {c | ∃ x ∈ I, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2}) (β := ‖b'‖)
    (B := C₁ * ε * (M * ‖b'‖) * (#(collarSites S j I 10) * (a0 S / sp S.L S.k j) ^ 4))
    (fun d hd hdb hdZ ↦ hcrit₁ S rfl hRM W hcollar U hcrit hU α hα (hαδ.trans (min_le_left _ _)) hP
      j I hI ε hε hPε _ (hφ.fderiv_mem_lie hGc hd) (fun c hcW hcI ↦ ?_) _ (by positivity)
      fun x hx μ ν ↦ ?_) hb'.1 le_rfl hbI
  · have h4 : plaquetteActionOn W (meetWeight I)
          (expMul (aC S) (φ b) (supportedConfigValue S W U)) -
        plaquetteActionOn W (meetWeight I) (supportedConfigValue S W U) =
        (plaquetteActionOn W (meetWeight I)
          (expMul (aC S) (φ b) (supportedConfigValue S W U)) - plaquetteActionOn W (meetWeight I)
            (expMul (aC S) (φ b') (supportedConfigValue S W U))) +
        (plaquetteActionOn W (meetWeight I)
            (expMul (aC S) (φ b') (supportedConfigValue S W U)) -
          plaquetteActionOn W (meetWeight I) (supportedConfigValue S W U) -
          fderiv ℂ (fun X ↦ plaquetteActionOn W (meetWeight I)
            (expMul (aC S) X (supportedConfigValue S W U))) 0 (fderiv ℂ φ 0 b')) +
        fderiv ℂ (fun X ↦ plaquetteActionOn W (meetWeight I)
            (expMul (aC S) X (supportedConfigValue S W U))) 0 (fderiv ℂ φ 0 b') := by abel
    rw [h4]
    refine (norm_add₃_le.trans (add_le_add (add_le_add h1 (h2.trans h2')) h3)).trans ?_
    set X₁ : ℝ := ε * ‖b'‖ * (#(collarSites S j I 10) * (a0 S / sp S.L S.k j) ^ 4) with hX₁
    set X₂ : ℝ := ‖b'‖ * ∑ c, ‖b' c‖ with hX₂
    set X₃ : ℝ := ∑ c, Real.exp (-(Q.δ₂ * D c / 2)) * ‖b c - b' c‖ with hX₃
    have h5 : 0 ≤ X₁ := by positivity
    have h6 : 0 ≤ X₂ := by positivity
    have h7 : 0 ≤ X₃ := by positivity
    have h8 : 0 ≤ 2 * C₁ * M := by positivity
    have h9 : 0 ≤ 168 * M / r := by positivity
    have h10 : 2 * (C₁ * ε * (M * ‖b'‖) *
        (#(collarSites S j I 10) * (a0 S / sp S.L S.k j) ^ 4)) = 2 * C₁ * M * X₁ := by
      rw [hX₁]
      ring
    rw [h10]
    nlinarith [mul_nonneg h8 h6, mul_nonneg h8 h7, mul_nonneg h9 h5, mul_nonneg h9 h7,
      mul_nonneg hM0 h5, mul_nonneg hM0 h6]
  · -- the averages which vanish
    refine havg S rfl hmM (by omega) X hWide W hWeq U hU α hα hα₂ hP Ω Q.ρ Q.ρ_pos φ w
      hφ.toIsLandauMoveFamilyOn hφ.mem_lie V₀ hφ.layerData_eq d
      (fun c ↦ G.lie_subset_lieC (hd c)) c hcW fun c' hc' ↦ ?_
    exact hdZ _ (hI.exists_mem_of_uses (by omega) hcI hc')
  · -- the bounds of the form
    have h4 := hφ.isPlaquetteFormBound_fderiv hUG (fun c ↦ G.lie_subset_lieC (hd c)) μ ν x
    rw [(hI.mem_and_sc_eq_of_mem_collarSites (by norm_num) hx).2] at h4
    refine h4.mono ?_
    have h5 := retainedComparisonMoment_le_mul_norm Q.δ₂_pos (by omega) hR d (blockPoint x)
    calc _ ≤ 2 * Q.B₆ * (8 * summationC1 S.L (1 / 2) Q.δ₂ * ‖d‖) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = M * ‖d‖ := by rw [hM]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdb hM0

end CoreLean.RetainedVariational
