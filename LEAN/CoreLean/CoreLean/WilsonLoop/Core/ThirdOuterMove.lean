module

public import CoreLean.WilsonLoop.Core.CentredMinimiserCommon
public import CoreLean.WilsonLoop.Core.ComplexComparison
public import CoreLean.WilsonLoop.Core.ThirdConfigRegular
public import CoreLean.WilsonLoop.Core.ThirdOuterDomains

/-!
# The third configuration against the second outside `𝒲₂`

Core, `prop:third-configuration`, `prop:chain-excess`: outside `𝒲₂` the third configuration `c₁` of a chain is a smooth move of the second configuration `c₂`, after a gauge transformation.  Both are minimisers of the refinement of the sequence of the
label on `Y₁ ∖ 𝒲₂` at their own averages.  If these differ on the layer `i` by at most `β₁a_i + β₂`, then the move at a site of the layer `j` is at most a multiple of `β₁a_j + β₂`.

* `MinimiserConstants.IsMinimalOrbit.exists_relative_thirdConfig`: **the comparison**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The size of a layer seen with decay from a site** (Core, `lem:distance`(ii)): for a bond `b` of the layer `i` and a site `x` of the layer `j` of a sequence of domains, `β₁a_i + β₂ ≤ (L²β₁a_j + β₂) e^{δd(x,b)}`, for `log L ≤ δRM`. -/
theorem DomainSeq.spacing_le_mul_exp_siteDist {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (hRM : 2 * S.L ≤ R * S.L ^ e) {δ : ℝ} (hδ : 0 ≤ δ) (hlog : Real.log S.L ≤ δ * ((R * S.L ^ e : ℕ) : ℝ)) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (x : Site S.size) {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D.layerBonds i hi) :
    β₁ * S.spacing i + β₂ ≤ (S.L ^ 2 * β₁ * S.spacing (D.toDomSeq.sc x) + β₂) * Real.exp (δ * D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells i hi).centre b.2)) := by
  have hs (j) : 0 ≤ β₁ * S.spacing j + β₂ := add_nonneg (mul_nonneg hβ₁ (S.spacing_pos j).le) hβ₂
  have hn (c : LBond D.toSeqDom) : ‖(((β₁ * S.spacing c.scale + β₂ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))‖ = β₁ * S.spacing c.scale + β₂ := by
    rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (hs _)]
  have h := DomainSeq.rowGrowthLE_of_le_spacing (D := D) hRM hδ hlog hβ₁ hβ₂ (fun c ↦ (hn c).le) x (D.toLBond hi b hb)
  rw [hn, D.lbondSite_toLBond] at h
  exact h

/-- **The third configuration against the second outside `𝒲₂`** (Core, `prop:third-configuration` with `eq:chain-excess`): there are `C ≥ 0`, `A ≥ 1`, `c > 0` and `ϱ`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, with
the following property.  Let `Y₁ ⊆ Y₂` be domains, and let the regular data of the second and of the third link, and data `V'` for the refinement `D'` on `(Y₁ ∩ W⁺) ∖ 𝒲₂`, be regular with a constant `ε ≤ c`.  Let the averages of `c₂^r` be a move
of `V'`, and those of `c₁^r` a move of `V'^{h̄₀}`, by at most `η'`, for `h₀` with values in `G`, and the data of the two links moves of the regular data by at most `η`, with `A(η + η') ≤ ε`.  Let `g = e^{iλ}`, `‖λ‖ ≤ η`, and let the averages of
`c₁` be `e^{iY}` times those of `c₂` transformed by `h̄ = (gh₀) ∘ c'`, with `‖Y(c)‖ ≤ β₁a_i + β₂ ≤ 1/16` on the bonds of the layer `i` of `D'`.  Then `c₁` is there a smooth move of `c₂^{h̄}`, of the size `C(β₁a_j + β₂)` at a site of the layer
`j` of `D'`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_relative_thirdConfig [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ C A c ϱ : ℝ, 0 ≤ C ∧ 1 ≤ A ∧ 0 < c ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳) ⦃Y₁ Y₂ Y₃ : Finset (Site C'.size)⦄, (C'.pi n ℓ.ord_le).IsUnion Y₁ → (C'.pi n ℓ.ord_le).IsUnion Y₂ → Y₁ ⊆ Y₂ →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.supportPlus) (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.supportPlus) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data
        (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ ⦃V' : Data G C'.toScales⦄ ⦃h₀ : Site C'.size → G.carrier⦄, IsRegularData 𝔫.cubeTest.hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁) (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) V' ε → ∀ ⦃η η' : ℝ⦄, 0 ≤ η → 0 ≤ η' → A * (η + η') ≤ ε →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)))
        ((V'.gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge h₀)).toComplex i) η' (C'.complexAverages Z.field₁.toConfig i)) →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))) (V'.toComplex i) η' (C'.complexAverages Z.field₂.toConfig i)) →
      ∀ ⦃A' : ℓ.ChainArguments N⦄, (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.supportPlus)) ((ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) η
        (ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A' Y₁) A'.form₁ (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₂ Y₃ Z A') i)) →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi ∩ C'.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) η
        (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 A'.cutReference A'.config) A'.form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₃ Z A') i)) →
      ∀ ⦃g : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) → ∀ ⦃Y : ∀ i, Fin 4 × Site (C'.cellNum i) → Matrix (Fin N) (Fin N) ℂ⦄ ⦃β₁ β₂ : ℝ⦄, 0 ≤ β₁ → 0 ≤ β₂ →
      (∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)), ‖Y i b‖ ≤ 1 / 16 ∧ ‖Y i b‖ ≤ β₁ * C'.spacing i + β₂ ∧
        C'.complexAverages (h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₁ Y₂ Y₃ Z A') i b.1 b.2 = expU (Complex.I • Y i b) *
          (C'.complexAverages (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₂ Y₃ Z A')).gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) i b.1 b.2) →
      ∃ (𝔡 : Form1 N C'.size) (k : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).IsSmoothLayerMove G (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))
        ((h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₂ Y₃ Z A').gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge fun x ↦ g x * (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)))
        (fun x ↦ C * (β₁ * C'.spacing ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq.sc x) + β₂)) 𝔡 k (h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₁ Y₂ Y₃ Z A') := by
  obtain ⟨δ, C, C₁, C₂, c, A, ϱ, hδ, hC, hC₁, hC₂, hc, hA, hcom⟩ := hK.exists_relative_of_common hS
  refine ⟨C * L ^ 2, A, c, max ϱ (Real.log L / (δ / 2)), by positivity, hA, hc, ?_⟩
  intro eMc hMc hϱ C' hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ hY₂ hY Z ε hε hεc hV₁ hZ₁ hV₂ hZ₂ V' h₀ hV' η η' hη hη' hAη hη₁ hη₂ A' hm₁ hm₂ g hg Y β₁ β₂ hβ₁ hβ₂ hrow
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_supportPlus (ℓ := ℓ) (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi hY₁)
  obtain ⟨W₂, hW₂⟩ := h𝔟.exists_support_outerSeqOn h𝒳 hL hY₂
  obtain ⟨W', hW'⟩ := h𝔟.exists_support_commonSeqOn h𝒳 hL hY₁
  have hpow : (C'.L : ℝ) ^ 𝔫.cubeTest.eMc ≤ ((27 * C'.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left (C'.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)
  have hfit (D : DomainSeq C'.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  have hL₁ : (1 : ℝ) ≤ C'.L := by exact_mod_cast C'.L_pos
  rw [← hW₁, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₁
  rw [← hW₂, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ₂
  rw [← hW₁] at hV₁ hm₁
  rw [← hW₂] at hV₂ hm₂
  rw [← hW'] at hV' hη₁ hη₂ hrow ⊢
  obtain ⟨Z', hZ'⟩ := (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).exists_isCentreAt (hr := 𝔫.cubeTest.hr) (hG := 𝔫.cubeTest.hG) (W := W'.sites) (a₀v := K.a₀v) (a₁v := K.a₁v) (Kd := Kd) (ε := ε)
    (V'.gauge ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).cellGauge h₀))
  obtain ⟨H, w, -, hmain⟩ := hcom C'.two_le_mT (hfit _) (hϱ₁.trans hpow) hMc le_rfl (hfit _) (hϱ₁.trans hpow) hMc le_rfl (hfit _) (hϱ₁.trans hpow) hMc le_rfl W₁ W₂ W'
    (by rw [hW', hW₁]; exact inter_subset_inter_left inter_subset_right) (by rw [hW', hW₂]; exact inter_subset_inter_right hY) (h𝒳.commonSeqOn_Ω_subset_labelSeqOn _ hL) (h𝒳.commonSeqOn_Ω_subset_outerSeqOn _ hL hY)
    hε hεc hV₁ hZ₁ hV₂ hZ₂ hV' hZ'
  have hlog : Real.log C'.L ≤ δ / 2 * ((27 * C'.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := ((div_le_iff₀' (by positivity)).1 hϱ₂).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hRM : 2 * C'.L ≤ 27 * C'.L ^ 𝔫.toBoundaryParams.eMc := by
    have h₁ : C'.L ≤ C'.L ^ 𝔫.toBoundaryParams.eMc := by
      refine le_trans ?_ hMc
      rw [mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by have := K.twentyOne_mul_le_R₂; have := C'.L_pos; omega) K.M₁_pos)
    omega
  have key := hmain hη hη' hAη hη₁ hη₂ hm₁ hm₂ hg (Y := Y) (fun i hi b hb ↦ ⟨(hrow i hi b hb).1, ?_⟩)
    (κ := fun x ↦ C'.L ^ 2 * β₁ * C'.spacing ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq.sc x) + β₂) (fun x _ ↦ by have := C'.spacing_pos ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq.sc x); positivity)
    (fun x _ i hi b hb ↦ (hrow i hi b hb).2.1.trans (DomainSeq.spacing_le_mul_exp_siteDist _ hRM (by positivity) hlog hβ₁ hβ₂ x hi (mem_inter.1 hb).1))
  · rw [hW₁, hW₂] at key
    refine ⟨_, _, key.mono subset_rfl fun x _ ↦ ?_⟩
    have ha := C'.spacing_pos ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq.sc x)
    rw [mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [mul_add, ← mul_assoc]
    gcongr
    exact le_mul_of_one_le_left hβ₂ (one_le_pow₀ hL₁)
  · rw [hW₁, hW₂]
    exact (hrow i hi b hb).2.2

end CoreLean.WilsonLoop

end
