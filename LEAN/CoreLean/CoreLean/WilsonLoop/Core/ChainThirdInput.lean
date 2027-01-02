module

public import CoreLean.WilsonLoop.Core.CutLayerAverages
public import CoreLean.WilsonLoop.Core.PlainChainAtCentre
public import CoreLean.WilsonLoop.Core.PlainEvaluation

/-!
# The third link of a chain as an input of the comparison with the plain chain

Core, `def:chain-pair`(v), `lem:chain-far`, "The domain of the third link": the comparison of the third links reads the averages of the third field on the layers of the sequence localised to the domain without the interiors of the components. There they are near those of the base, if the data of the link are.

* `MinimiserConstants.IsMinimalOrbit.exists_plainInput_cut`: **the third link as an input of the comparison**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The cells of a bond in the cut domain** (Core, the proof of `lem:chain-far`): the two cells of a bond of a scale `i ≤ n` whose ends lie in the domain without the interiors of the components lie in this domain. -/
theorem Label.bondCells_subset_plainCut {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (Site C.size)} (hY : (C.cells n ℓ.ord_le).IsUnion Y) {i : ℕ} (hi : i ≤ C.k) (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ C.bondsWithin i hi (ℓ.plainCut 𝒳 Y)) : C.bondCells hi b ⊆ ℓ.plainCut 𝒳 Y := by
  have hu : (C.cells i hi).IsUnion (ℓ.plainCut 𝒳 Y) :=
    (Label.plainCut_isUnion (g := C.cells n ℓ.ord_le) (by rw [C.pi_side]; exact Dvd.intro_left C.M rfl) hY).of_dvd (g := C.cells i hi) (Nat.pow_dvd_pow C.L hin)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  intro z hz
  rcases Scales.mem_bondCells.1 hz with h | h
  · exact hu _ h₁ (CubeGrid.mem_sites.2 (h.trans (CubeGrid.cubeOf_centre (g := C.cells i hi) b.2).symm))
  · exact hu _ h₂ (CubeGrid.mem_sites.2 (h.trans (CubeGrid.cubeOf_centre (g := C.cells i hi) (b.2 + unit _ b.1)).symm))

/-- **The third link as an input of the comparison with the plain chain** (Core, `def:chain-pair`(v), `lem:chain-far`, "The domain of the third link"): there are `c > 0` and `A ≥ 1`, which depend on the numbers of the minimisers only. Let `Z` be a centre at the sequence localised to `Y₁` whose data are regular with the constant `ε`. On the domain without the interiors of the components let the base `U` agree with a field `U'` which has plaquettes of at most `t` in the units of the label and trivial transports along the chains of the points, and let the data of `Z` be within `δ` of the averages of `U` on the bonds of the localised sequence in this domain. Then the averages of the field of `Z` are moves of those of `U` of the size `A(B₃ε + t + δ)` on the layers of the sequence localised to this domain. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_plainInput_cut (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ ⦃C : CubeSystem⦄ ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄ (_ : ℓ.AreSmallOld P.toOperationParams 𝒳) (_ : 28 ≤ C.L) ⦃J : ℓ.ChainDomains⦄ ⦃Y' : Finset (Site C.size)⦄,
      ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 J.Y₁ ((C.pi n ℓ.ord_le).unionSites J.Y₂) ((C.pi n ℓ.ord_le).unionSites J.Y₃) Y' → (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion J.Y₁) →
      letI 𝔟 := 𝔫.toBoundaryParams
      letI D := ℓ.labelSeqOn 𝔟 J.Y₁
      letI W := J.Y₁ ∩ ℓ.linkSupport
      letI W₁ := ℓ.plainCut 𝒳 J.Y₁ ∩ ℓ.linkSupport
      ∀ ⦃ε η t δ : ℝ⦄ ⦃U U' : GField G C.size⦄ ⦃Z : MinimiserCentre G C.toScales⦄ ⦃V : ComplexData N C.toScales⦄,
      0 ≤ ε → ε ≤ K.a₁v → 0 ≤ t → 0 ≤ δ → K.B₃ * ε + t + δ ≤ c →
      IsRegularData 𝔟.hr D W Z.data ε → D.IsCentreAt 𝔟.hr 𝔟.hG W K.a₀v K.a₁v Kd ε Z.data Z →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (D.layerBonds i hi ∩ C.bondsWithin i hi W) (Z.data.toComplex i) η (V i)) →
      SupportField.restrict W₁ U' = SupportField.restrict W₁ U → ℓ.toDomainSeq.PlaqDevLE W₁ t U' → (∀ x ∈ W₁, ∀ m < D.toDomSeq.sc x, (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG).chainStep 𝔟.hr U' m x = 1) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi, b ∈ C.bondsWithin i hi W₁ → bondDeviation (Z.data i) (Data.averages 𝔟.hr U i) b ≤ ENNReal.ofReal δ) →
      D.IsPlainInput (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 J.Y₁)) 𝔟.hr 𝔟.hG W W₁ K.a₀v K.a₁v Kd ε η (A * (K.B₃ * ε + t + δ)) U Z V 1 := by
  obtain ⟨c, A, hc, hA, H⟩ := Label.exists_isMoveOn_averages_plainCut (N := N) (G := G) hr hG L
  refine ⟨c, A, hc, hA, ?_⟩
  intro eMc hMc C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL J Y' hdom hY₁ ε η t δ U U' Z V hε hεa ht hδ hsum hreg hcen hmove hUU hU hax hdev
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hBε : 0 ≤ K.B₃ * ε := mul_nonneg K.B₃_pos.le hε
  have hα : 0 ≤ K.B₃ * ε + t := add_nonneg hBε ht
  -- the supports
  obtain ⟨S, hS⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  obtain ⟨-, -, S₁, hS₁⟩ := h𝔟.plainOperationSupports h𝒳 hL J hY₁.choose_spec
  have HW : (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁).MinimiserHyp 𝔫.cubeTest.hr S.sites 𝔫.cubeTest.hG K.a₀v K.a₁v K.B₃ := hK.minimiserHyp (h𝔫.fits le_rfl (by norm_num) _) S
  have HW₁ : (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.plainCut 𝒳 J.Y₁)).MinimiserHyp 𝔫.cubeTest.hr S₁.sites 𝔫.cubeTest.hG K.a₀v K.a₁v K.B₃ := hK.minimiserHyp (h𝔫.fits le_rfl (by norm_num) _) S₁
  rw [hS] at HW
  rw [hS₁] at HW₁
  have Hu := HW.toMinimiserUniquenessHyp
  have hWW : ℓ.plainCut 𝒳 J.Y₁ ∩ ℓ.linkSupport ⊆ J.Y₁ ∩ ℓ.linkSupport := inter_subset_inter_right sdiff_subset
  have hYu : (C.cells n ℓ.ord_le).IsUnion J.Y₁ := by
    rcases hdom.first with h | h
    · exact h.1.of_dvd (g := C.cells n ℓ.ord_le) (C.cells_side_dvd_pi _)
    · exact h.1.of_dvd (g := C.cells n ℓ.ord_le) (Nat.pow_dvd_pow C.L (Nat.le_add_left n (C.eM - 1)))
  have hT : ℓ.Ω 1 ⊆ ℓ.linkSupport := by
    obtain ⟨S', hS'⟩ := h𝔟.exists_support_toDomainSeq_eq_linkSupport ℓ
    exact S'.Ω_one_subset.trans hS'.subset
  -- the continuation of the minimal configuration in the axial gauge
  obtain ⟨F, hF⟩ : ∃ F : GField G C.size, F = (axialMinimiser 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁) (J.Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.hG (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) K.a₀v K.a₁v Z.data).extend Z.data.background := ⟨_, rfl⟩
  have hFr : SupportField.restrict (J.Y₁ ∩ ℓ.linkSupport) F = axialMinimiser 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁) (J.Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.hG (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) K.a₀v K.a₁v Z.data := by
    rw [hF, SupportField.restrict_extend]
  have hFreg : SupportField.restrict (J.Y₁ ∩ ℓ.linkSupport) F ∈ regularFields (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁) (J.Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.hG (K.B₃ * ε + t) := by
    rw [hFr]
    exact regularFields_mono (le_add_of_nonneg_right ht) (Hu.axialMinimiser_mem_regularFields (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) hε hεa hreg)
  have hFax : ∀ x : Site C.size, ∀ m < (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁).toDomSeq.sc x, (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr F m x = 1 := by
    rw [hF]
    exact Hu.isAxialGaugeOn_axialMinimiser (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) (hreg.mono hεa)
  have hFdata (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁).layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi (J.Y₁ ∩ ℓ.linkSupport)) : fieldAverage C.toScales 𝔫.cubeTest.hr i hi F b.1 b.2 = Z.data i b.1 b.2 := by
    obtain ⟨k₁, k₂⟩ := Scales.mem_bondsWithin.1 hbW
    rw [hF]
    exact (Hu.isMinimal_axialMinimiser (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) (hreg.mono hεa)).1.2 i hi b hb k₁ k₂
  -- the cells of a bond of the localised sequence in the cut domain
  have hcells (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁).layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi (ℓ.plainCut 𝒳 J.Y₁ ∩ ℓ.linkSupport)) : C.bondCells hi b ⊆ ℓ.plainCut 𝒳 J.Y₁ ∩ ℓ.linkSupport := by
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
    obtain ⟨k₁, k₂⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hWW hbW)
    exact subset_inter (Label.bondCells_subset_plainCut hYu hi hin (Scales.bondsWithin_mono inter_subset_left hbW)) ((HW.containsLayerBlocks i hi b hb k₁ k₂).trans inter_subset_right)
  have hlay (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁).layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi (ℓ.plainCut 𝒳 J.Y₁ ∩ ℓ.linkSupport)) :
      bondDeviation (fieldAverage C.toScales 𝔫.cubeTest.hr i hi F) (fieldAverage C.toScales 𝔫.cubeTest.hr i hi U') b ≤ ENNReal.ofReal δ := by
    have h := hdev i hi b hb hbW
    have e : fieldAverage C.toScales 𝔫.cubeTest.hr i hi U' b.1 b.2 = Data.averages 𝔫.cubeTest.hr U i b.1 b.2 := by
      rw [← Data.averages_apply_of_le _ _ hi]
      exact Data.averages_apply_congr_of_restrict_eq hUU hi (hcells i hi b hb hbW)
    rw [bondDeviation_eq_ofReal_norm_sub] at h ⊢
    rwa [hFdata i hi b hb (Scales.bondsWithin_mono hWW hbW), e]
  have hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.toBoundaryParams.eMc := C.toScales.mul_L_le_mul_pow (by norm_num) 𝔫.one_le_eMc
  have hmain := H rfl h𝒳 hL 𝔫.toBoundaryParams hRM hYu hdom.unionSites_subset hT HW₁.containsLayerBlocks hα hδ hsum (fun j hj p hp ↦ (hU j hj p hp).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hBε) (sq_nonneg _))) hFreg hax (fun x _ ↦ hFax x) hlay
  refine ⟨hreg, hcen, fun i hi b hb ↦ ?_, hmove⟩
  obtain ⟨hbl, hbW⟩ := Finset.mem_inter.1 hb
  have hbc : C.bondCells hi b ⊆ J.Y₁ ∩ ℓ.linkSupport := (HW₁.containsLayerBlocks i hi b hbl (Scales.mem_bondsWithin.1 hbW).1 (Scales.mem_bondsWithin.1 hbW).2).trans hWW
  have hUb : Data.averages 𝔫.cubeTest.hr U' i b.1 b.2 = Data.averages 𝔫.cubeTest.hr U i b.1 b.2 := Data.averages_apply_congr_of_restrict_eq hUU hi (HW₁.containsLayerBlocks i hi b hbl (Scales.mem_bondsWithin.1 hbW).1 (Scales.mem_bondsWithin.1 hbW).2)
  have hgauge : (Data.averages 𝔫.cubeTest.hr U).gauge ((ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.plainCut 𝒳 J.Y₁)).cellGauge 1) i b.1 b.2 = Data.averages 𝔫.cubeTest.hr U i b.1 b.2 := Data.gauge_apply_eq_self _ hi rfl rfl
  have hfield : C.complexAverages Z.field.toConfig i b.1 b.2 = C.complexAverages F.toConfig i b.1 b.2 := by
    have h : SupportField.restrict (J.Y₁ ∩ ℓ.linkSupport) Z.field = SupportField.restrict (J.Y₁ ∩ ℓ.linkSupport) F := hcen.restrict_field.trans hFr.symm
    rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
    exact Scales.complexAverage_congr fun d hd ↦ congrArg (fun g : G.carrier ↦ (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (congrFun h ⟨d, bondsIn_mono hbc hd⟩)
  obtain ⟨Q, hQ, hQn, hQe⟩ := hmain i hi b hb
  refine ⟨Q, hQ, hQn, ?_⟩
  rw [hfield, hQe]
  exact congrArg (fun g : G.carrier ↦ expU (Complex.I • Q) * (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hUb.trans hgauge.symm)

/-- **The third link as an input of the comparison, from the averages of its own field** (Core, `lem:chain-far`, "The domain of the third link"): as in `exists_plainInput_cut`, where the averages of the third field on the layers of its sequence are moves of those of the base of at most `ϑ`. They are the data of the link there, since the field is the minimal configuration with these data. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_plainInput_cut_of_averages (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ ⦃C : CubeSystem⦄ ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄ (_ : ℓ.AreSmallOld P.toOperationParams 𝒳) (_ : 28 ≤ C.L) ⦃J : ℓ.ChainDomains⦄ ⦃Y' : Finset (Site C.size)⦄,
      ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 J.Y₁ ((C.pi n ℓ.ord_le).unionSites J.Y₂) ((C.pi n ℓ.ord_le).unionSites J.Y₃) Y' → (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion J.Y₁) →
      letI 𝔟 := 𝔫.toBoundaryParams
      letI D := ℓ.labelSeqOn 𝔟 J.Y₁
      letI W := J.Y₁ ∩ ℓ.linkSupport
      letI W₁ := ℓ.plainCut 𝒳 J.Y₁ ∩ ℓ.linkSupport
      ∀ ⦃ε η t ϑ : ℝ⦄ ⦃U U' : GField G C.size⦄ ⦃Z : MinimiserCentre G C.toScales⦄ ⦃V : ComplexData N C.toScales⦄,
      0 ≤ ε → ε ≤ K.a₁v → 0 ≤ t → 0 ≤ ϑ → ϑ ≤ 1 → K.B₃ * ε + t + ϑ ≤ c →
      IsRegularData 𝔟.hr D W Z.data ε → D.IsCentreAt 𝔟.hr 𝔟.hG W K.a₀v K.a₁v Kd ε Z.data Z →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (D.layerBonds i hi ∩ C.bondsWithin i hi W) (Z.data.toComplex i) η (V i)) →
      SupportField.restrict W₁ U' = SupportField.restrict W₁ U → ℓ.toDomainSeq.PlaqDevLE W₁ t U' → (∀ x ∈ W₁, ∀ m < D.toDomSeq.sc x, (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG).chainStep 𝔟.hr U' m x = 1) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (D.layerBonds i hi ∩ C.bondsWithin i hi W) ((Data.averages 𝔟.hr U).toComplex i) ϑ (C.complexAverages Z.field.toConfig i)) →
      D.IsPlainInput (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 J.Y₁)) 𝔟.hr 𝔟.hG W W₁ K.a₀v K.a₁v Kd ε η (A * (K.B₃ * ε + t + ϑ)) U Z V 1 := by
  obtain ⟨c₁, A₁, hc₁, hA₁, H₁⟩ := hK.exists_plainInput_cut (Kd := Kd)
  obtain ⟨c₂, hc₂, H₂⟩ := exists_fieldAverage_extend_eq_complexAverage (N := N) (G := G) hr L
  have hA₀ : 0 < A₁ := one_pos.trans_le hA₁
  refine ⟨min (c₁ / 2) c₂, 2 * A₁, by positivity, by linarith only [hA₁], ?_⟩
  intro eMc hMc C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL J Y' hdom hY₁ ε η t ϑ U U' Z V hε hεa ht hϑ hϑ₁ hsum hreg hcen hmove hUU hU hax havg
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hBε : 0 ≤ K.B₃ * ε := mul_nonneg K.B₃_pos.le hε
  obtain ⟨hs₁, hs₂⟩ := le_min_iff.1 hsum
  obtain ⟨S, hS⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  have HW : (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁).MinimiserHyp 𝔫.cubeTest.hr S.sites 𝔫.cubeTest.hG K.a₀v K.a₁v K.B₃ := hK.minimiserHyp (h𝔫.fits le_rfl (by norm_num) _) S
  rw [hS] at HW
  have hmin : IsMinimal 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁) (J.Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.hG K.a₀v Z.data (SupportField.restrict (J.Y₁ ∩ ℓ.linkSupport) Z.field) :=
    hcen.restrict_field.symm ▸ HW.isMinimal_axialMinimiser (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) (hreg.mono hεa)
  have hreal : SupportField.restrict (J.Y₁ ∩ ℓ.linkSupport) Z.field ∈ regularFields (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁) (J.Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.hG (K.B₃ * ε) :=
    hcen.restrict_field.symm ▸ HW.axialMinimiser_mem_regularFields (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) hε hεa hreg
  have hdev (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁).layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi (ℓ.plainCut 𝒳 J.Y₁ ∩ ℓ.linkSupport)) : bondDeviation (Z.data i) (Data.averages 𝔫.cubeTest.hr U i) b ≤ ENNReal.ofReal (2 * ϑ) := by
    have hbW' : b ∈ C.bondsWithin i hi (J.Y₁ ∩ ℓ.linkSupport) := Scales.bondsWithin_mono (inter_subset_inter_right sdiff_subset) hbW
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbW'
    have hact : ((fieldAverage C.toScales 𝔫.cubeTest.hr i hi ((SupportField.restrict (J.Y₁ ∩ ℓ.linkSupport) Z.field).extend Z.data.background) b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) = C.complexAverage i hi Z.field.toConfig b.1 b.2 :=
      H₂ rfl (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁) HW.two_mul_L_le 𝔫.cubeTest.hG hBε (by linarith only [hs₂, ht, hϑ]) hreal rfl Z.data.background hi b (Scales.mem_bondsMeeting.2 ((ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁).mem_layerBonds.1 hb).1) (HW.containsLayerBlocks i hi b hb hx hy)
    rw [hmin.1.2 i hi b hb hx hy, ← Scales.complexAverages_of_le _ hi] at hact
    have hmv : G.IsMoveOn {b} (Data.averages 𝔫.cubeTest.hr U i).toConfig ϑ (Z.data i).toConfig := by
      intro b' hb'
      obtain rfl := Finset.mem_singleton.1 hb'
      obtain ⟨Q, hQ, hQn, hQe⟩ := havg i hi b' (Finset.mem_inter.2 ⟨hb, hbW'⟩)
      exact ⟨Q, hQ, hQn, hact.trans hQe⟩
    exact hmv.bondDeviation_le hϑ₁ (Finset.mem_singleton_self b)
  have hmain := H₁ hMc h𝔫 h𝒳 hL hdom hY₁ (U := U) (U' := U') (t := t) (δ := 2 * ϑ) hε hεa ht (by linarith only [hϑ]) (by linarith only [hs₁, hBε, ht]) hreg hcen hmove hUU hU hax hdev
  refine ⟨hmain.regular, hmain.centre, fun i hi ↦ (hmain.averages i hi).mono Finset.Subset.rfl ?_, hmain.move⟩
  have h : A₁ * (K.B₃ * ε + t + 2 * ϑ) ≤ A₁ * (2 * (K.B₃ * ε + t + ϑ)) := mul_le_mul_of_nonneg_left (by linarith only [hBε, ht]) hA₀.le
  linarith only [h, show 2 * A₁ * (K.B₃ * ε + t + ϑ) = A₁ * (2 * (K.B₃ * ε + t + ϑ)) by ring]

end CoreLean.WilsonLoop

end
