module

public import CoreLean.WilsonLoop.Core.OuterOperationSecond
public import CoreLean.WilsonLoop.Core.OperationUntreatedCosts
public import CoreLean.WilsonLoop.Core.ThirdLinkFamily

/-!
# The domains of the second and of the third link

Core, `def:chain-pair`(iv), (v), `lem:layer-separation`, `def:support`: the cells of the bonds of a link lie in its support, the parts of the supports outside the old regions are unions of blocks, and the cells of the bonds at which the third link reads the second configuration lie outside the old regions.

## Main statements

* `HistoryTests.MinimiserSetting.linkDomains`.
* `Label.TermPieceChain.outerStageDeep`: the domain of the third link is far from the complement of that of the second.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}

/-- **The domains of the second and of the third link at the numbers of the minimiser** (Core, `def:chain-pair`(iv), (v), `def:support`, `lem:layer-separation`). -/
theorem HistoryTests.MinimiserSetting.linkDomains {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {C' : CubeSystem} (hL : 28 ≤ C'.L) {𝔫 : StageNumbers C' G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C' n} {P : OperationParams} {𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {Y₁ Y₂ : Finset (Site C'.size)}
    (hY₁ : ∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) (hYu : (C'.cells n ℓ.ord_le).IsUnion Y₁) (hYX : ∀ X ∈ 𝒳, ((C'.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C'.pi n ℓ.ord_le).unionSites X ⊆ Y₁) (hY₂ : (C'.pi n ℓ.ord_le).IsUnion Y₂) :
    1 ≤ 𝔫.toBoundaryParams.eMc ∧
      -- the third link
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).ContainsLayerBlocks (Y₁ ∩ ℓ.linkSupport) ∧ ℓ.toDomainSeq.IsBlockUnion (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) ∧
      (∀ i (hi : i ≤ C'.k), ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C'.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport), b ∉ ℓ.toDomainSeq.layerBonds i hi → C'.bondCells hi b ⊆ (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) ∩ ℓ.toDomainSeq.Ω i) ∧
      -- the second link
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).ContainsLayerBlocks (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) ∧ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].IsBlockUnion (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) := by
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  obtain ⟨W₂, hW₂⟩ := h𝔟.exists_support_outerSeqOn_linkSupport h𝒳 hL (Y := Y₂) hY₂
  have hfit (D : DomainSeq C'.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) : K.Fits D := h𝔫.fits le_rfl (by norm_num) D
  have H₁ := (h𝔫.isMinimalOrbit.minimiserHyp (hfit _) W₁).containsLayerBlocks
  have H₂ := (h𝔫.isMinimalOrbit.minimiserHyp (hfit _) W₂).containsLayerBlocks
  rw [hW₁] at H₁
  rw [hW₂] at H₂
  have hLe : 2 * C'.L ≤ 27 * C'.L ^ C'.eM := C'.two_mul_L_le_mul_pow_eM
  refine ⟨?_, H₁, ?_, fun i hi b hb hb₀ ↦ ?_, H₂, ?_⟩
  · by_contra! h0
    have h₁ : 𝔫.cubeTest.eMc = 0 := Nat.lt_one_iff.1 h0
    have h₂ := hMc
    rw [h₁, pow_zero, mul_assoc] at h₂
    have h₃ : 28 * 2 ≤ C'.L * (K.R₂ * K.M₁) := Nat.mul_le_mul hL K.two_le_R₂_mul_M₁
    omega
  · exact (DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le hYu fun x _ ↦ DomainSeq.sc_le_of_notMem (D := ℓ.toDomainSeq) (Finset.eq_empty_iff_forall_notMem.1 (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) x)).inter
      ((h𝒳.isBlockUnion_chainNbhd (by norm_num)).compl.inter (DomainSeq.isBlockUnion_of_Ω_one_subset (ℓ.hasCollar_linkSupport hL).Ω_one_subset))
  · obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.1 hb
    have hcells := H₁ i hi b hb₁ (Scales.mem_bondsWithin.1 hb₂).1 (Scales.mem_bondsWithin.1 hb₂).2
    have hcY := hcells.trans Finset.inter_subset_left
    refine Finset.subset_inter (Finset.subset_inter hcY (Finset.subset_inter ((h𝒳.bondCells_subset_compl_chainNbhd_of_mem_layerBonds_labelSeqOn hL hYX hb₁ hb₀ hcY).trans (Finset.compl_subset_compl.2 (chainNbhd_mono (by norm_num)))) (hcells.trans Finset.inter_subset_right))) ?_
    obtain ⟨-, y, hy, hyΩ, -⟩ := DomainSeq.exists_end_mem_Ω_succ_of_notMem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb₁ hb₀
    refine DomainSeq.bondCells_subset_Ω_of_mem_bondsMeeting hLe hi (Nat.le_succ i) (Scales.mem_bondsMeeting.2 ?_)
    rcases hy with rfl | rfl
    exacts [.inl hyΩ, .inr hyΩ]
  · have hcol := h𝒳.hasCollar_chainOuterInterSupport (𝔟 := 𝔫.toBoundaryParams) (hL := hL) h𝔟
    have hc₂ : (C'.cells n ℓ.ord_le).IsUnion Y₂ := hY₂.of_dvd (Scales.grid_side_dvd _ _ (by omega))
    exact (DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le hc₂ fun x _ ↦ DomainSeq.sc_le_of_notMem (D := outerSeq[h𝒳, hL, 𝔫.toBoundaryParams]) (Finset.eq_empty_iff_forall_notMem.1 (h𝒳.chainOuterSeq_Ω_succ (hL := hL) (hM₁ := 𝔫.toBoundaryParams.M₁_le) (heMc := 𝔫.toBoundaryParams.eMc_add_two_le)) x)).inter
      (DomainSeq.isBlockUnion_of_Ω_one_subset hcol.Ω_one_subset)

/-- **The domain of the third link is far from the complement of that of the second** (Core, `def:term-pieces`(i)): `Y₁` is the enlargement of the base of the pieces by one cube of the side `L^{e_M - 1 + n}`, and `Y₂` contains its enlargement by one cube of `π_n`. So a site of `Y₁` has a distance of more than `6M_cL^n + 3L^n` from
the complement of `Y₂`. -/
theorem Label.TermPieceChain.outerStageDeep {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳} {D : ℓ.ChainDomains} (hs : A.IsPieceStage D) {x : Site C.size}
    (hx : x ∈ (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites (Cubes.pieceBase (fun X : 𝒳 ↦ X.val) A.D))) :
    ∀ w ∉ (C.pi n ℓ.ord_le).unionSites D.Y₂, 6 * (C.L ^ A.𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < Blocks.dinf x w := by
  have hsub : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites (Cubes.pieceBase (fun X : 𝒳 ↦ X.val) A.D)) ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₂ := by
    obtain ⟨σ, k, rfl⟩ : ∃ σ k, D = A.pieceStages σ k := hs
    rw [CubeGrid.enlargeSites_unionSites, Cubes.enlargeIter_one]
    apply CubeGrid.unionSites_mono (g := C.pi n ℓ.ord_le)
    simp only [pieceStages]
    split
    · exact Cubes.enlarge_pieceDomain_subset (X := fun X : 𝒳 ↦ X.val) (D := A.D) (σ := σ) 0
    · exact subset_univ _
  obtain ⟨y, hy, hxy⟩ := CubeGrid.exists_dinf_le_of_mem_enlargeSites hx
  rw [Scales.grid_side] at hxy
  intro w hw
  by_contra! hd
  refine hw (hsub ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨y, hy, ?_⟩)))
  rw [Blocks.dinf_comm] at hd
  refine ((Blocks.dinf_triangle w x y).trans (Nat.add_le_add hd hxy)).trans ?_
  have heM : A.𝔫.toBoundaryParams.eMc + 2 ≤ C.eM := A.𝔫.toBoundaryParams.eMc_add_two_le
  obtain ⟨d, hdM⟩ : ∃ d, C.eM = d + 2 := ⟨C.eM - 2, by omega⟩
  have hside : (C.pi n ℓ.ord_le).side * 1 = C.L ^ C.eM * C.L ^ n := by rw [mul_one, CubeSystem.pi_side]; rfl
  rw [hside, hdM, show d + 2 - 1 + n = (d + 1) + n by omega, pow_add C.L (d + 1) n]
  have h₁ : C.L ^ A.𝔫.toBoundaryParams.eMc ≤ C.L ^ d := Nat.pow_le_pow_right C.L_pos (by omega)
  have h₂ : 1 ≤ C.L ^ d := Nat.one_le_pow _ _ C.L_pos
  have h₃ : 28 * C.L ^ d ≤ C.L ^ (d + 1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ A.hL
  have h₄ : 28 * C.L ^ (d + 1) ≤ C.L ^ (d + 2) := by rw [pow_succ C.L (d + 1), mul_comm]; exact Nat.mul_le_mul_left _ A.hL
  refine le_of_eq_of_le ?_ (Nat.mul_le_mul_right (C.L ^ n) (show 6 * C.L ^ A.𝔫.toBoundaryParams.eMc + 3 + 2 * C.L ^ (d + 1) ≤ C.L ^ (d + 2) by omega))
  ring

end CoreLean.WilsonLoop

end
