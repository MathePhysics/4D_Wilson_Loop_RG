module

public import CoreLean.WilsonLoop.Core.ChainFirstConfig
public import CoreLean.WilsonLoop.Core.ChainThirdCentre
public import CoreLean.WilsonLoop.Core.LinkStepAverages
public import CoreLean.WilsonLoop.Core.MinimiserSplit
public import CoreLean.WilsonLoop.Core.PlainChainCentre
public import CoreLean.WilsonLoop.Core.StageRealAverages
public import CoreLean.WilsonLoop.Core.ThirdLinkSupport

/-!
# The plain chain over a reference field

The three links of the plain chain over a base `U`, which is a reference field in the axial gauge of the new sequence, have regular data, and the averages of their configurations on the layers of their sequences are close to those of `U`.

## Main statements

* `Label.AreSmallOld.bondCells_subset_newSeqOn_of_notMem`: the blocks of the outer bonds of the second link.
* `BoundaryParams.IsOfMinimiser.exists_plainChain_supports`: the supports of the three links, and their outer bonds.
* `MinimiserConstants.IsMinimalOrbit.exists_plainChain_centres`: the three links.

## References

* Core, `def:plain-chain`, `lem:chain-far`, "The domain of the third link", `def:chain-pair`(iii)–(v).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField Finset Label
open scoped ENNReal Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The blocks of the outer bonds of the second link lie well inside `Y₃`** (Core, `def:chain-pair`: `Y_2^∼ ⊂ Y_3`): they lie in the domain of their layer of the new sequence localised to `Y₃`. This is `RChoice.ChainHyp.bondCells_subset_newSeqOn_of_notMem_layerBonds` without the hypotheses on the data. -/
theorem Label.AreSmallOld.bondCells_subset_newSeqOn_of_notMem {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L}
    (h𝔟 : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) {Y₂ Y₃ : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y₂ ⊆ Y₃) {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL Y₂).layerBonds j hj)
    (hbY : (C.cells j hj).centre b.2 ∈ Y₂) (hbD : b ∉ outerSeq[h𝒳, hL, 𝔟].layerBonds j hj) : C.bondCells hj b ⊆ (h𝒳.newSeqOn 𝔟 hL Y₃).Ω j := by
  have HO := h𝔟.minimiserHyp_chainOuterSeq hK h𝒳 hL
  have hjn : j ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hbΩ : C.bondCells hj b ⊆ outerSeq[h𝒳, hL, 𝔟].Ω j := (DomainSeq.bondCells_subset_of_notMem_layerBonds HO.two_mul_L_le HO.hasCollar (AreSmallOld.chainOuterSeq_Ω_succ _ _) hb hbD).2
  intro x hx
  rw [AreSmallOld.newSeqOn, DomainSeq.localisedSeq_Ω_of_le hjn, mem_inter]
  refine ⟨h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le j (hbΩ hx),
    CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega) 𝔟.M₁_le 𝔟.eMc_add_two_le hY hbY ((C.dinf_centre_le_of_mem_bondCells hx (.inl rfl)).trans ?_) hjn⟩
  have h : C.L ^ j ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hjn
  omega

/-- **The supports of the three links of the plain chain, and their outer bonds** (Core, `def:chain-pair`(iii)–(v), `def:support`): the blocks of an outer bond of the second link lie in the support of the first and in the domain of their layer of its sequence, and those of an outer bond of the third link in the support and the domain of the second. -/
theorem BoundaryParams.IsOfMinimiser.exists_plainChain_supports {C : CubeSystem} {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h𝔟 : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {ξ : ℓ.RChoice} (h𝒳 : ℓ.AreSmallOld P ξ.treated) (hL : 28 ≤ C.L) {Y : ℓ.ChainDomains} {Y' : Finset (Site C.size)}
    (hdom : ℓ.IsChainDomains 𝔟 ξ.treated Y.Y₁ ((C.pi n ℓ.ord_le).unionSites Y.Y₂) ((C.pi n ℓ.ord_le).unionSites Y.Y₃) Y') (hY₁ : ∃ hg, (C.grid (𝔟.eMc + 1) hg).IsUnion Y.Y₁) :
    ∃ (W₃ : (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).Support K.eM₁ h𝔟.eM₁_le K.R₂) (W₂ : (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₂)).Support K.eM₁ h𝔟.eM₁_le K.R₂) (W₁ : (ℓ.labelSeqOn 𝔟 Y.Y₁).Support K.eM₁ h𝔟.eM₁_le K.R₂),
      W₃.sites = (C.pi n ℓ.ord_le).unionSites Y.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion ξ.treated) ∧ W₂.sites = (C.pi n ℓ.ord_le).unionSites Y.Y₂ ∩ (ℓ.chainOuterRegion P ξ.treated ∩ ℓ.linkSupport) ∧ W₁.sites = Y.Y₁ ∩ ℓ.linkSupport ∧
      (∀ j (hj : j ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₂)).layerBonds j hj, b ∈ C.bondsWithin j hj W₂.sites → b ∉ outerSeq[h𝒳, hL, 𝔟].layerBonds j hj → C.bondCells hj b ⊆ W₃.sites ∧ C.bondCells hj b ⊆ (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).Ω j) ∧
      ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.labelSeqOn 𝔟 Y.Y₁).layerBonds j hj, b ∈ C.bondsWithin j hj W₁.sites → b ∉ ℓ.toDomainSeq.layerBonds j hj → C.bondCells hj b ⊆ W₂.sites ∧ C.bondCells hj b ⊆ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₂)).Ω j := by
  have hY₂₃ : (C.pi n ℓ.ord_le).unionSites Y.Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y.Y₃ := (CubeGrid.subset_enlargeSites _ 1 _).trans hdom.second
  have hY₁₂ : Y.Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites Y.Y₂ := hdom.subset₁₂
  obtain ⟨W₃, hW₃⟩ : ∃ W : (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).Support K.eM₁ h𝔟.eM₁_le K.R₂, W.sites = (C.pi n ℓ.ord_le).unionSites Y.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion ξ.treated) := by
    obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_linkSupport ℓ
    exact ⟨(h𝒳.chainNewUnionSupport hL h𝔟.eM₁_le_eM (h𝔟.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) W).localisedInter (𝔟.isUnion_grid_of_isUnion_pi hdom.isUnion₃)
      (h𝔟.eM₁_le_eMc.trans (Nat.le_succ _)) (h𝔟.M₁_eq.symm ▸ K.M₁_pos) h𝔟.R₂_mul_M₁_le, congrArg (fun W ↦ (C.pi n ℓ.ord_le).unionSites Y.Y₃ ∩ (W ∪ ℓ.treatedRegion ξ.treated)) hW⟩
  obtain ⟨W₂, hW₂⟩ := h𝔟.exists_support_outerSeqOn_linkSupport h𝒳 hL hdom.isUnion₂
  obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hY₁.choose_spec
  have hcells₂ := (h𝔟.minimiserHyp_outerSeqOn_linkSupport hK h𝒳 hL hdom.isUnion₂).containsLayerBlocks
  have hcells₁ := (h𝔟.minimiserHyp hK le_rfl _ W₁).containsLayerBlocks
  rw [← hW₂] at hcells₂
  refine ⟨W₃, W₂, W₁, hW₃, hW₂, hW₁, fun j hj b hb hbW hbD ↦ ?_, fun j hj b hb hbW hbD ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
    have hbY : (C.cells j hj).centre b.2 ∈ (C.pi n ℓ.ord_le).unionSites Y.Y₂ := by rw [hW₂] at h₁; exact (Finset.mem_inter.1 h₁).1
    refine ⟨(hcells₂ j hj b hb h₁ h₂).trans ?_, h𝒳.bondCells_subset_newSeqOn_of_notMem hL h𝔟 hK hdom.second hb hbY hbD⟩
    rw [hW₂, hW₃]
    exact inter_subset_inter hY₂₃ (inter_subset_right.trans subset_union_left)
  · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
    have hbc : C.bondCells hj b ⊆ Y.Y₁ ∩ ℓ.linkSupport := by rw [← hW₁]; exact hcells₁ j hj b hb h₁ h₂
    obtain ⟨k₁, k₂⟩ := hdom.toHasChainCollars.bondCells_subset_outerSeqOn (hρ := h𝒳) (hL := hL) hY₁₂ hdom.unionSites_subset hb hbD (hbc.trans inter_subset_left)
    refine ⟨?_, k₂⟩
    rw [hW₂]
    exact fun x hx ↦ Finset.mem_inter.2 ⟨(Finset.mem_inter.1 (k₁ hx)).1, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 (Finset.mem_inter.1 (k₁ hx)).2).1, (Finset.mem_inter.1 (hbc hx)).2⟩⟩

/-- **The plain chain over a reference field** (Core, `def:plain-chain`, and the proof of `lem:chain-far`, "The domain of the third link"): for every `ϑ > 0` there is `t₀ > 0`, depending on the numbers of the minimisers and on `ϑ` only, with the following property. Let the base `U` of `Z` be a reference field of the first link with a constant of at most `t₀`, in the axial gauge of the new sequence. Then the data of the three links of the plain chain over `U` are regular with the constant `ϑ`, and the averages of their configurations on the layers of their sequences are moves of those of `U` by at most `ϑ`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_plainChain_centres {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ ⦃C : CubeSystem⦄ ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : OperationParams⦄ ⦃ξ : ℓ.RChoice⦄ (h𝒳 : ℓ.AreSmallOld P ξ.treated) (hL : 28 ≤ C.L) ⦃Y : ℓ.ChainDomains⦄ ⦃Y' : Finset (Site C.size)⦄,
      ℓ.IsChainDomains 𝔫.toBoundaryParams ξ.treated Y.Y₁ ((C.pi n ℓ.ord_le).unionSites Y.Y₂) ((C.pi n ℓ.ord_le).unionSites Y.Y₃) Y' → (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y.Y₁) →
      ∀ (Kd' : BackgroundFieldNumbers) (ε : ℝ) ⦃Z : ℓ.ChainCentre G⦄ ⦃t : ℝ⦄, t ≤ t₀ → 0 ≤ t →
      IsReferenceField (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)) 𝔫.cubeTest.hG t (restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).X Z.base) →
      (∀ x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).X, ∀ m < (h𝒳.chainNewSeq hL).toDomSeq.sc x,
        (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr ((restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).X Z.base).extend 1) m x = 1) →
      letI 𝔟 := 𝔫.toBoundaryParams
      letI Zp := h𝒳.plainChainCentre hL 𝔟 Kd' ε Y Z
      letI W₃ := (C.pi n ℓ.ord_le).unionSites Y.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion ξ.treated)
      letI W₂ := (C.pi n ℓ.ord_le).unionSites Y.Y₂ ∩ (ℓ.chainOuterRegion P ξ.treated ∩ ℓ.linkSupport)
      letI W₁ := Y.Y₁ ∩ ℓ.linkSupport
      (IsRegularData 𝔟.hr (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)) W₃ ((h𝒳.chainNewSeq hL).plainCentre 𝔟.hr Zp.base Zp.base Zp.field₃ Zp.radius Zp.bound).data ϑ ∧
        ∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).layerBonds i hi ∩ C.bondsWithin i hi W₃) ((Data.averages 𝔟.hr Zp.base).toComplex i) ϑ (C.complexAverages Zp.field₃.toConfig i)) ∧
      (IsRegularData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₂)) W₂ (outerSeq[h𝒳, hL, 𝔟].plainCentre 𝔟.hr Zp.base Zp.field₃ Zp.field₂ Zp.radius Zp.bound).data ϑ ∧
        ∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y.Y₂)).layerBonds i hi ∩ C.bondsWithin i hi W₂) ((Data.averages 𝔟.hr Zp.base).toComplex i) ϑ (C.complexAverages Zp.field₂.toConfig i)) ∧
      IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 Y.Y₁) W₁ (ℓ.toDomainSeq.plainCentre 𝔟.hr Zp.base Zp.field₂ Zp.field₁ Zp.radius Zp.bound).data ϑ ∧
        ∀ i (hi : i ≤ C.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔟 Y.Y₁).layerBonds i hi ∩ C.bondsWithin i hi W₁) ((Data.averages 𝔟.hr Zp.base).toComplex i) ϑ (C.complexAverages Zp.field₁.toConfig i) := by
  obtain ⟨c, A, hc, hA, H⟩ := hK.exists_linkStep_averages hS
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = A * (1 + A * (1 + A)) := ⟨_, rfl⟩
  have hq₀ : 0 < q := by rw [hq]; positivity
  refine ⟨min c ϑ / q, div_pos (lt_min hc hϑ) hq₀, ?_⟩
  intro eMc hMc C 𝔫 h𝔫 n ℓ P ξ h𝒳 hL Y Y' hdom hY₁ Kd' ε Z t ht ht₀ href haxg
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hmT : 2 ≤ C.mT := by
    have h₁ := 𝔫.toBoundaryParams.eMc_add_two_le
    have h₂ := C.eM_le_mT
    omega
  obtain ⟨X, hX⟩ : ∃ X : Finset (Site C.size), X = (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y.Y₃) ∩ ℓ.chainNewSupport ξ.treated := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : GField G C.size, U = (restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).X Z.base).extend 1 := ⟨_, rfl⟩
  have hUp : (h𝒳.chainNewSeq hL).PlaqDevLE X t U := by rw [hU, hX]; exact href.mem_regularFields.1
  have hUax : ∀ x ∈ X, ∀ m < (h𝒳.chainNewSeq hL).toDomSeq.sc x, (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr U m x = 1 := by rw [hU, hX]; exact haxg
  have hUZ : restrict X U = restrict X Z.base := by rw [hU, hX]; exact restrict_extend _ _
  -- the numbers
  have hqt : q * t ≤ min c ϑ := by rw [mul_comm]; exact (le_div_iff₀ hq₀).1 ht
  have hAt : 0 ≤ A * t := mul_nonneg hA₀.le ht₀
  have hAt₁ : t ≤ A * t := le_mul_of_one_le_left ht₀ hA
  have hAAt : 0 ≤ A * (t + A * t) := mul_nonneg hA₀.le (add_nonneg ht₀ hAt)
  have hAAt₁ : A * t ≤ A * (t + A * t) := mul_le_mul_of_nonneg_left (by linarith only [hAt]) hA₀.le
  have hqe : q * t = A * (t + A * (t + A * t)) := by rw [hq]; ring
  have hq₃ : t + A * (t + A * t) ≤ q * t := by rw [hqe]; exact le_mul_of_one_le_left (add_nonneg ht₀ hAAt) hA
  have hq₂ : A * (t + A * t) ≤ q * t := by linarith only [hq₃, ht₀]
  have hqc : q * t ≤ c := hqt.trans (min_le_left _ _)
  have hqϑ : q * t ≤ ϑ := hqt.trans (min_le_right _ _)
  -- one link
  have key (D : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27) (W : D.Support K.eM₁ h𝔟.eM₁_le K.R₂) (hWX : W.sites ⊆ X) (hΩ : ∀ j, D.Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j) {δ : ℝ} (hδ : 0 ≤ δ) (hδc : t + δ ≤ c)
      {V' : Data G C.toScales} {V : GField G C.size} (hdev : V'.DeviationOnLayersLe D W.sites (Data.averages 𝔫.cubeTest.hr Z.base) δ)
      (hV : restrict W.sites V = axialMinimiser 𝔫.cubeTest.hr D W.sites 𝔫.cubeTest.hG (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v V') :
      (∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi, b ∈ C.bondsWithin i hi W.sites → C.bondCells hi b ⊆ W.sites) ∧ IsRegularData 𝔫.cubeTest.hr D W.sites V' (A * (t + δ)) ∧
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (D.layerBonds i hi ∩ C.bondsWithin i hi W.sites) ((Data.averages 𝔫.cubeTest.hr Z.base).toComplex i) (A * (t + δ)) (C.complexAverages V.toConfig i)) ∧
      ∀ {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}, C.bondCells hj b ⊆ W.sites → b ∈ C.bondsWithin j hj (D.Ω j) → bondDeviation (Data.averages 𝔫.cubeTest.hr V j) (Data.averages 𝔫.cubeTest.hr Z.base j) b ≤ ENNReal.ofReal (A * (t + δ)) := by
    have hfit : K.Fits D := h𝔫.fits le_rfl (by norm_num) _
    have HD := (hK.minimiserHyp hfit W).toMinimiserUniquenessHyp
    have hcells (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ D.layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi W.sites) : C.bondCells hi b ⊆ W.sites :=
      HD.containsLayerBlocks i hi b hb (Scales.mem_bondsWithin.1 hbW).1 (Scales.mem_bondsWithin.1 hbW).2
    have heq (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : C.bondCells hi b ⊆ W.sites) : Data.averages 𝔫.cubeTest.hr U i b.1 b.2 = Data.averages 𝔫.cubeTest.hr Z.base i b.1 b.2 :=
      Data.averages_apply_congr_of_restrict_eq hUZ hi (hb.trans hWX)
    have hsc (x : Site C.size) : D.toDomSeq.sc x ≤ (h𝒳.chainNewSeq hL).toDomSeq.sc x :=
      ((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x _).1 ((h𝒳.chainNewSeq hL).mem_toDomSeq_Ω.2 (hΩ _ (D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x _).2 le_rfl))))
    have hdev' : V'.DeviationOnLayersLe D W.sites (Data.averages 𝔫.cubeTest.hr U) δ := fun i hi b hb h₁ h₂ ↦ by
      have h := hdev i hi b hb h₁ h₂
      rw [bondDeviation_eq_ofReal_norm_sub] at h ⊢
      rwa [heq i hi b (hcells i hi b hb (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩))]
    rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hV
    obtain ⟨h₁, -, h₂, h₃⟩ := H hmT (D := D) hfit hMc le_rfl W (U := U) (α := t) (δ := δ) ht₀ hδ hδc (hUp.mono hΩ hWX le_rfl) (fun x hx m hm ↦ hUax x (hWX hx) m (hm.trans_le (hsc x))) hdev' hV
    refine ⟨hcells, h₁, fun i hi b hb ↦ ?_, fun {j hj b} hbW hbΩ ↦ ?_⟩
    · obtain ⟨B, hB, hBn, e⟩ := h₂ i hi b hb
      have e' : (Data.averages 𝔫.cubeTest.hr U).toComplex i b.1 b.2 = (Data.averages 𝔫.cubeTest.hr Z.base).toComplex i b.1 b.2 := congrArg (fun g : G.carrier ↦ (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (heq i hi b (hcells i hi b (Finset.mem_inter.1 hb).1 (Finset.mem_inter.1 hb).2))
      exact ⟨B, hB, hBn, by rw [e, e']⟩
    · have h := h₃ hbW hbΩ
      rw [bondDeviation_eq_ofReal_norm_sub] at h ⊢
      rwa [heq j hj b hbW] at h
  -- the supports
  have hY₂₃ : (C.pi n ℓ.ord_le).unionSites Y.Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y.Y₃ := (CubeGrid.subset_enlargeSites _ 1 _).trans hdom.second
  have hY₁₂ : Y.Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites Y.Y₂ := hdom.subset₁₂
  obtain ⟨W₃, W₂, W₁, hW₃, hW₂, hW₁, hout₂, hout₁⟩ := h𝔟.exists_plainChain_supports hK h𝒳 hL hdom hY₁
  have hwithin {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)} {Ω : Finset (Site C.size)} (h : C.bondCells hj b ⊆ Ω) : b ∈ C.bondsWithin j hj Ω :=
    Scales.mem_bondsWithin.2 ⟨h (C.centre_mem_bondCells_left hj b), h (C.centre_mem_bondCells_right hj b)⟩
  have hX₃ : W₃.sites ⊆ X := by
    rw [hW₃, hX]
    exact inter_subset_inter (CubeGrid.subset_enlargeSites _ 1 _) (union_subset_union_left ℓ.linkSupport_subset_supportPlus)
  have hX₂₃ : W₂.sites ⊆ W₃.sites := by
    rw [hW₂, hW₃]
    exact inter_subset_inter hY₂₃ (inter_subset_right.trans subset_union_left)
  have hX₁₃ : W₁.sites ⊆ W₃.sites := by
    rw [hW₁, hW₃]
    exact inter_subset_inter (hY₁₂.trans hY₂₃) subset_union_left
  have hΩ₃ (j : ℕ) : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j := DomainSeq.localisedSeq_Ω_subset j
  -- the first link
  have v₃ := (h𝒳.isCentreAt_plainFirst hL 𝔫.toBoundaryParams Kd' ε Y Z).restrict_field
  have v₂ := (h𝒳.isCentreAt_plainSecond hL 𝔫.toBoundaryParams Kd' ε Y Z).restrict_field
  have v₁ := (h𝒳.isCentreAt_plainThird hL 𝔫.toBoundaryParams Kd' ε Y Z).restrict_field
  rw [← hW₃] at v₃ ⊢
  rw [← hW₂] at v₂ ⊢
  rw [← hW₁] at v₁ ⊢
  obtain ⟨-, d₃, m₃, b₃⟩ := key _ W₃ hX₃ hΩ₃ (δ := 0) le_rfl (by linarith only [hq₃, hqc, hAAt]) (DomainSeq.realLinkData_deviationOnLayersLe (D := h𝒳.chainNewSeq hL) (F := Z.base) (U := Z.base) (fun _ _ _ _ _ _ ↦ rfl) fun j hj b _ _ _ ↦ by
    rw [bondDeviation_eq_ofReal_norm_sub, sub_self, norm_zero]) v₃
  rw [add_zero] at d₃ m₃
  have b₃' {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)} (h : C.bondCells hj b ⊆ W₃.sites) (h' : b ∈ C.bondsWithin j hj ((h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y.Y₃)).Ω j)) := b₃ h h'
  simp only [add_zero] at b₃'
  -- the second link
  obtain ⟨-, d₂, m₂, b₂⟩ := key _ W₂ (hX₂₃.trans hX₃) (fun j ↦ (AreSmallOld.outerSeqOn_Ω_subset_newSeqOn_Ω hY₂₃ j).trans (hΩ₃ j)) (δ := A * t) hAt (by linarith only [hq₃, hqc, hAAt₁])
    (DomainSeq.realLinkData_deviationOnLayersLe (D := outerSeq[h𝒳, hL, 𝔫.toBoundaryParams]) (F := Z.base) (fun _ _ _ _ _ _ ↦ rfl) fun j hj b hb hbW hbD ↦ b₃' (hout₂ j hj b hb hbW hbD).1 (hwithin (hout₂ j hj b hb hbW hbD).2)) v₂
  -- the third link
  obtain ⟨-, d₁, m₁, -⟩ := key _ W₁ (hX₁₃.trans hX₃) (fun j ↦ (h𝒳.labelSeqOn_Ω_subset_newSeqOn (hL := hL) (hY₁₂.trans hY₂₃) j).trans (hΩ₃ j)) (δ := A * (t + A * t)) hAAt (hq₃.trans hqc)
    (DomainSeq.realLinkData_deviationOnLayersLe (D := ℓ.toDomainSeq) (F := Z.base) (fun _ _ _ _ _ _ ↦ rfl) fun j hj b hb hbW hbD ↦ b₂ (hout₁ j hj b hb hbW hbD).1 (hwithin (hout₁ j hj b hb hbW hbD).2)) v₁
  rw [← hqe] at d₁ m₁
  have e₃ : A * t ≤ ϑ := hAAt₁.trans (hq₂.trans hqϑ)
  have e₂ : A * (t + A * t) ≤ ϑ := hq₂.trans hqϑ
  exact ⟨⟨d₃.mono e₃, fun i hi ↦ (m₃ i hi).mono subset_rfl e₃⟩, ⟨d₂.mono e₂, fun i hi ↦ (m₂ i hi).mono subset_rfl e₂⟩, d₁.mono hqϑ, fun i hi ↦ (m₁ i hi).mono subset_rfl hqϑ⟩

end CoreLean.WilsonLoop

end
