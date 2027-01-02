module

public import CoreLean.WilsonLoop.Core.ChainDataOverField
public import CoreLean.WilsonLoop.Core.ChainSecondCentre
public import CoreLean.WilsonLoop.Core.PlainOperationChart
public import CoreLean.WilsonLoop.Core.WilsonTailAtRealPair

/-!
# The centre of a chain over a gauge field

The last sentence of `def:chain-pair` of the Core, for a chain over any regular gauge field: regular data of the three links, whose configurations are the minimal configurations of these data, are a centre of the chain in the sense of `Label.AreSmallOld.IsChainCentre`.

## Main statements

* `Label.IsChainDomains.notMem_componentInterior_of_mem_bondCells`: the blocks of an outer bond of the third link do not meet the sets `X^{∼-2}`.
* `Label.AreSmallOld.exists_isChainCentre_of_isCentreAt`: three regular centres over a regular gauge field are a centre of the chain.

## References

* Core, `def:chain-pair`, `lem:third-exists`, `lem:average-domain`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Label

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] in
/-- **The blocks of an outer bond of the third link keep away from the components** (Core, the proof of `lem:third-exists`, "The function `B̂₁`"): let `b` be a bond of a layer of the sequence of the label localised to `Y₁`, and not a bond of the same layer of the sequence of the label. If its blocks lie in `Y₁`, they do not meet the
sets `X^{∼-2}`: an end of `b` is within `2a_i` of every point of the blocks, and it is not in the minimal domain of `Y₁` of the order `i + 1`, which contains `X^{∼-1}` for every component which meets `Y₁`. -/
theorem IsChainDomains.notMem_componentInterior_of_mem_bondCells {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {𝔟 : BoundaryParams C G} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y₁ Y₂ Y₃ Y : Finset (Site C.size)} (hD : ℓ.IsChainDomains 𝔟 𝒳 Y₁ Y₂ Y₃ Y) (hL : 28 ≤ C.L)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi) (hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi) (hbY : C.bondCells hi b ⊆ Y₁) {z : Site C.size} (hz : z ∈ C.bondCells hi b) : ∀ X ∈ 𝒳, z ∉ ℓ.componentInterior X 2 := by
  intro X hX hzX
  obtain ⟨hor, h₁, h₂⟩ := ((ℓ.labelSeqOn 𝔟 Y₁).mem_layerBonds).1 hb
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ := hD.unionSites_subset X hX ⟨z, mem_inter.2 ⟨componentInterior_subset _ hzX, hbY hz⟩⟩
  -- the points of the blocks lie in the minimal domains of `Y₁`
  have hmin {y : Site C.size} (hy : y ∈ C.bondCells hi b) {m : ℕ} (hm : m ≤ n) : y ∈ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ Y₁ m := by
    have hd₁ : Blocks.dinf z y ≤ 2 * C.L ^ i := Scales.dinf_le_two_mul_of_mem_bondCells hz hy
    have hd₂ : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin
    have hd₃ : 2 * C.L ^ n ≤ C.M * C.R n * C.L ^ n := C.two_mul_pow_le_M_mul_R_mul_pow n n
    have hyX : y ∈ ℓ.componentInterior X 1 := mem_componentInterior_of_dinf_le (d := 1) hzX (by omega)
    exact minimalDomain_mono hXY m (componentInterior_subset_minimalDomain hL 𝔟.M₁_le 𝔟.eMc_add_two_le hm hyX)
  have hnot {y : Site C.size} (hy : y ∈ C.bondCells hi b) (hyΩ : y ∉ (ℓ.labelSeqOn 𝔟 Y₁).Ω (i + 1)) : y ∉ ℓ.Ω (i + 1) := fun h ↦ by
    rcases Nat.lt_or_ge n (i + 1) with hlt | hle
    · rw [ℓ.Ω_of_lt _ hlt] at h
      exact notMem_empty y h
    · refine hyΩ ?_
      rw [labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hle]
      exact mem_inter.2 ⟨h, hmin hy hle⟩
  exact hbℓ ((ℓ.toDomainSeq.mem_layerBonds).2 ⟨hor.imp (fun h ↦ DomainSeq.localisedSeq_Ω_subset i h) (fun h ↦ DomainSeq.localisedSeq_Ω_subset i h),
    hnot (C.centre_mem_bondCells_left hi b) h₁, hnot (C.centre_mem_bondCells_right hi b) h₂⟩)

/-- **Three regular centres over a regular gauge field are a centre of the chain** (Core, the last sentence of `def:chain-pair`, with `thm:background-field`, `thm:support`, and `lem:average-domain`(ii)). There is `c > 0`, which depends on `G`, `r_G`, and `L` only, with the following property. Let the gauge field of `Z` be regular with a constant
`α ≤ c` on `Y₃ ∩ (W' ∪ 𝒵)`, and let the data of the three links be regular with a constant `ε`, `B₃ε ≤ c` and `C'_dε ≤ a^v_1`, and the configurations be the minimal configurations of these data, with the radius `C_dε` and the bound `B₆`. Then `Z` is a centre of the chain on the support `W'`. -/
theorem AreSmallOld.exists_isChainCentre_of_isCentreAt {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {K : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}, 𝔟.IsOfMinimiser K → K.IsMinimalOrbit 𝔟.hr 𝔟.hG → HasSupportMovedMinimiser K 𝔟.hr 𝔟.hG Kd →
      ∀ (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {D : ℓ.ChainDomains}, ℓ.IsChainDomains 𝔟 𝒳 D.Y₁ ((C.pi n ℓ.ord_le).unionSites D.Y₂) ((C.pi n ℓ.ord_le).unionSites D.Y₃) ((C.pi n ℓ.ord_le).unionSites D.Y) →
      ∀ {Z : ℓ.ChainCentre G} {α ε : ℝ}, 0 ≤ α → α ≤ c → 0 ≤ ε → K.B₃ * ε ≤ c → Kd.Cd' * ε ≤ 𝔟.a₁v →
      restrict ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) Z.base ∈ regularFields (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)) ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔟.hG α →
      IsRegularData 𝔟.hr (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)) ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (h𝒳.firstLink 𝔟 hL Z).data ε →
      (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)).IsCentreAt 𝔟.hr 𝔟.hG ((C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔟.a₀v 𝔟.a₁v Kd ε (h𝒳.firstLink 𝔟 hL Z).data (h𝒳.firstLink 𝔟 hL Z) →
      IsRegularData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)) ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔟 hL Z).data ε →
      (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)).IsCentreAt 𝔟.hr 𝔟.hG ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) 𝔟.a₀v 𝔟.a₁v Kd ε (h𝒳.secondLink 𝔟 hL Z).data (h𝒳.secondLink 𝔟 hL Z) →
      IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 D.Y₁) (D.Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 D.Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔟 D.Y₁).IsCentreAt 𝔟.hr 𝔟.hG (D.Y₁ ∩ ℓ.linkSupport) 𝔟.a₀v 𝔟.a₁v Kd ε (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 D.Y₁ Z).data (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 D.Y₁ Z) →
      h𝒳.IsChainCentre 𝔟 hL ℓ.linkSupport D.Y₁ ((C.pi n ℓ.ord_le).unionSites D.Y₂) ((C.pi n ℓ.ord_le).unionSites D.Y₃) Z := by
  obtain ⟨c₁, hc₁, H₁⟩ := DomainSeq.exists_averagesAgree_of_mem_regularFields (G := G) hr L
  obtain ⟨c₂, hc₂, H₂⟩ := exists_fieldAverage_extend_eq_complexAverage (G := G) hr L
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro C hCL n ℓ P 𝒳 𝔟 h𝔟r K Kd h𝔟 hK hS h𝒳 hL D hD Z α ε hα hαc hε hεc hεa hU hd₃ hZ₃ hd₂ hZ₂ hd₁ hZ₁
  subst h𝔟r
  have hα₁ : 0 ≤ K.B₃ * ε := mul_nonneg K.B₃_nonneg hε
  have hεa' : ε ≤ 𝔟.a₁v := Kd.le_of_Cd'_mul_le hε hεa
  have hM₁ : 0 < 𝔟.M₁ := h𝔟.M₁_eq.symm ▸ K.M₁_pos
  have he₁ : K.eM₁ ≤ 𝔟.eMc + 1 := h𝔟.eM₁_le_eMc.trans (Nat.le_succ _)
  -- the supports of the three links
  obtain ⟨Wl, hWl⟩ := h𝔟.exists_support_toDomainSeq_eq_linkSupport ℓ
  obtain ⟨W₃, hW₃⟩ : ∃ W : (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₃)).Support K.eM₁ h𝔟.eM₁_le K.R₂, W.sites = (C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) :=
    ⟨(h𝒳.chainNewUnionSupport hL h𝔟.eM₁_le_eM (h𝔟.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) Wl).localisedInter (𝔟.isUnion_grid_of_isUnion_pi hD.isUnion₃) he₁ hM₁ h𝔟.R₂_mul_M₁_le,
      congrArg (fun A ↦ (C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (A ∪ ℓ.treatedRegion 𝒳)) hWl⟩
  obtain ⟨W₂, hW₂⟩ : ∃ W : (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)).Support K.eM₁ h𝔟.eM₁_le K.R₂, W.sites = (C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) :=
    ⟨(h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le hM₁ h𝔟.eM₁_le_eM h𝔟.R₂_mul_M₁_le Wl).localisedInter (𝔟.isUnion_grid_of_isUnion_pi hD.isUnion₂) he₁ hM₁ h𝔟.R₂_mul_M₁_le,
      congrArg (fun A ↦ (C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ A)) hWl⟩
  have hY₁ : (C.grid (𝔟.eMc + 1) (by have := 𝔟.eMc_add_one_add_le ℓ.ord_le; omega)).IsUnion D.Y₁ := hD.toHasChainCollars.isUnion₁.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  obtain ⟨W₁, hW₁⟩ : ∃ W : (ℓ.labelSeqOn 𝔟 D.Y₁).Support K.eM₁ h𝔟.eM₁_le K.R₂, W.sites = D.Y₁ ∩ ℓ.linkSupport :=
    ⟨Wl.localisedInter hY₁ he₁ hM₁ h𝔟.R₂_mul_M₁_le, congrArg (D.Y₁ ∩ ·) hWl⟩
  -- a regular centre is a base, and its configuration is regular
  have base {D' : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} (W : D'.Support K.eM₁ h𝔟.eM₁_le K.R₂) {T : Finset (Site C.size)} (hT : W.sites = T) {Zl : MinimiserCentre G C.toScales} (hd : IsRegularData 𝔟.hr D' T Zl.data ε) (hc : D'.IsCentreAt 𝔟.hr 𝔟.hG T 𝔟.a₀v 𝔟.a₁v Kd ε Zl.data Zl) :
      D'.IsSupportBackgroundBase 𝔟.hG T 𝔟.a₀v Zl.data Zl.field Zl.radius Zl.bound ∧ restrict T Zl.field ∈ regularFields D' T 𝔟.hG (K.B₃ * ε) ∧ D'.ContainsLayerBlocks T ∧ 2 * C.L ≤ 27 * C.L ^ 𝔟.eMc := by
    subst hT
    have H : D'.MinimiserHyp 𝔟.hr W.sites 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ := h𝔟.minimiserHyp hK le_rfl D' W
    refine ⟨?_, hc.restrict_field.symm ▸ H.axialMinimiser_mem_regularFields (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) hε hεa' hd, H.hasCollar.containsLayerBlocks H.two_mul_L_le, H.two_mul_L_le⟩
    have hfit : K.Fits D' := K.fits_of_le (hL := rfl) (heMc := 𝔟.heMc) (hMc := h𝔟.R₂_mul_M₁_le) (hR := by norm_num) (hle := le_rfl) D'
    rw [h𝔟.a₀v_eq, h𝔟.a₁v_eq] at hc
    rw [h𝔟.a₀v_eq]
    exact (hc.isRegularCentre (W := W) hS hK hfit h𝔟.L_mul_R₂_mul_M₁_le le_rfl hε (hεa.trans_eq h𝔟.a₁v_eq) hd).isBase
  obtain ⟨hb₃, hr₃, hl₃, hRM⟩ := base W₃ hW₃ hd₃ hZ₃
  obtain ⟨hb₂, hr₂, hl₂, -⟩ := base W₂ hW₂ hd₂ hZ₂
  obtain ⟨hb₁, -, hl₁, -⟩ := base W₁ hW₁ hd₁ hZ₁
  -- the supports and the domains of the links are nested
  have hY₂₃ : (C.pi n ℓ.ord_le).unionSites D.Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₃ := hD.toHasChainCollars.subset₂₃
  have hY₁₃ : D.Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₃ := hD.toHasChainCollars.subset₁₂.trans hY₂₃
  have hT₂ : (C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) :=
    inter_subset_inter hY₂₃ (inter_subset_right.trans subset_union_left)
  have hT₁ : D.Y₁ ∩ ℓ.linkSupport ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) := inter_subset_inter hY₁₃ subset_union_left
  have near {D' D'' : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} (hΩ : ∀ i, D'.Ω i ⊆ D''.Ω i) {T T' : Finset (Site C.size)} (hl : D'.ContainsLayerBlocks T) (hTT : T ⊆ T') (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ D'.layerBonds i hi) (hbT : b ∈ C.bondsWithin i hi T) :
      b ∈ C.bondsMeeting i hi (D''.Ω i) ∧ C.bondCells hi b ⊆ T' :=
    ⟨Scales.bondsMeeting_mono (hΩ i) (Scales.mem_bondsMeeting.2 ((D'.mem_layerBonds).1 hb).1), (hl i hi b hb (Scales.mem_bondsWithin.1 hbT).1 (Scales.mem_bondsWithin.1 hbT).2).trans hTT⟩
  exact {
    base₃ := hb₃
    base₂ := hb₂
    base₁ := hb₁
    averages₃ := H₁ hCL _ hRM hα (hαc.trans (min_le_left _ _)) hU (near (fun _ ↦ Subset.rfl) hl₃ Subset.rfl)
    averages₂ := H₁ hCL _ hRM hα (hαc.trans (min_le_left _ _)) hU (near (h𝒳.outerSeqOn_Ω_subset_newSeqOn_Ω hY₂₃) hl₂ hT₂)
    averages₁ := H₁ hCL _ hRM hα (hαc.trans (min_le_left _ _)) hU (near (h𝒳.labelSeqOn_Ω_subset_newSeqOn hY₁₃) hl₁ hT₁)
    averages_field₃ := H₁ hCL _ hRM hα₁ (hεc.trans (min_le_left _ _)) hr₃ (near (h𝒳.outerSeqOn_Ω_subset_newSeqOn_Ω hY₂₃) hl₂ hT₂)
    averages_field₂ := fun i hi b hb hbT hbℓ ↦ by
      have hcells : C.bondCells hi b ⊆ D.Y₁ ∩ ℓ.linkSupport := hl₁ i hi b hb (Scales.mem_bondsWithin.1 hbT).1 (Scales.mem_bondsWithin.1 hbT).2
      have hoff {z : Site C.size} (hz : z ∈ C.bondCells hi b) : ∀ X ∈ 𝒳, z ∉ ℓ.componentInterior X 2 := hD.notMem_componentInterior_of_mem_bondCells hL hb hbℓ (hcells.trans inter_subset_left) hz
      have hbox {z : Site C.size} (hz : z ∈ C.bondCells hi b) : z ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := fun h ↦ by
        obtain ⟨X, hX, hxX⟩ := mem_treatedBoxRegion.1 h
        exact hoff hz X hX ((h𝒳 X hX).treatedBox_subset_componentInterior_two hxX)
      have hsub : C.bondCells hi b ⊆ (C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) := fun z hz ↦ by
        obtain ⟨hzY, hzW⟩ := mem_inter.1 (hcells hz)
        refine mem_inter.2 ⟨hD.toHasChainCollars.subset₁₂ hzY, mem_inter.2 ⟨mem_compl.2 fun h ↦ ?_, hzW⟩⟩
        obtain ⟨X, hX, hxX⟩ := h𝒳.exists_mem_componentInterior_two (chainNbhd_mono (by norm_num) h)
        exact hoff hz X hX hxX
      have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
      have hΩ {z : Site C.size} (hz : z ∈ C.bondCells hi b) (hzΩ : z ∈ (ℓ.labelSeqOn 𝔟 D.Y₁).Ω i) : z ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)).Ω i := by
        rw [outerSeqOn, DomainSeq.localisedSeq_Ω_of_le hin]
        refine mem_inter.2 ⟨(h𝒳.mem_chainOuterSeq_Ω_iff hL _ _ (hbox hz) i).2 ((h𝒳.mem_chainNewSeq_Ω_iff_of_notMem_componentInterior hL (hoff hz) i).2 (DomainSeq.localisedSeq_Ω_subset i hzΩ)), ?_⟩
        exact hD.toHasChainCollars.mem_minimalDomain (by omega) (mem_inter.1 (hcells hz)).1 (by rw [Blocks.dinf_self]; exact Nat.zero_le _) hin
      have hmeet : b ∈ C.bondsMeeting i hi ((h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)).Ω i) :=
        Scales.mem_bondsMeeting.2 ((((ℓ.labelSeqOn 𝔟 D.Y₁).mem_layerBonds).1 hb).1.imp (hΩ (C.centre_mem_bondCells_left hi b)) (hΩ (C.centre_mem_bondCells_right hi b)))
      have h := H₂ hCL (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites D.Y₂)) hRM 𝔟.hG (U := restrict ((C.pi n ℓ.ord_le).unionSites D.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) Z.field₂) hα₁ (hεc.trans (min_le_right _ _)) hr₂ rfl Z.field₂ hi b hmeet hsub
      rw [SupportField.extend_restrict] at h
      exact h.symm }

end CoreLean.WilsonLoop.Label

end
