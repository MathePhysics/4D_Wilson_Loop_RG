module

public import CoreLean.WilsonLoop.Core.BodyDataSecondArgument
public import CoreLean.WilsonLoop.Core.ChainThirdInput
public import CoreLean.WilsonLoop.Core.LinkCentreAverages
public import CoreLean.WilsonLoop.Core.PlainOuterBonds

/-!
# The second and the third link of a chain as inputs of the comparison with the plain chain

Core, `def:chain-pair`(iv), (v), `lem:chain-far`, "The domain of the third link": the averages of the second field are near those of the base outside the boxes, and with them the data of the third link on the domain without the interiors of the components.

* `MinimiserConstants.IsMinimalOrbit.exists_chainInputs_outer`: **the second and the third link as inputs of the comparison**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **The second and the third link as inputs of the comparison with the plain chain** (Core, `def:chain-pair`(iv), (v), `lem:chain-far`, "The domain of the third link"): there are `c > 0` and `A ≥ 1`, which depend on the numbers of the minimisers only. Let the base agree on the domain of the first link with a field `U'` which has plaquettes of at most `t` and trivial transports along the chains of the points of the new sequence. Let the second link be the centre of a link over the base with the number `ϑ_f` and a transformation `h₂` whose values at the centres of the cells are `1` outside the boxes, and let the data of the two links be regular with the constant `ε`. Then the averages of the second field are moves of those of the base of the size `6ϑ_f` in the gauge of the boxes, and those of the third field are moves of them of the size `A(B₃ε + t + ϑ_f)` on the domain without the interiors of the components. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_chainInputs_outer (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ ⦃C : CubeSystem⦄ ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃ξ : ℓ.RChoice⦄ (h𝒳 : ℓ.AreSmallOld P.toOperationParams ξ.treated) (hL : 28 ≤ C.L) ⦃J : ℓ.ChainDomains⦄ ⦃Y' : Finset (Site C.size)⦄,
      ℓ.IsChainDomains 𝔫.toBoundaryParams ξ.treated J.Y₁ ((C.pi n ℓ.ord_le).unionSites J.Y₂) ((C.pi n ℓ.ord_le).unionSites J.Y₃) Y' → (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion J.Y₁) →
      letI 𝔟 := 𝔫.toBoundaryParams
      letI Y₃ := (C.pi n ℓ.ord_le).unionSites J.Y₃
      letI Y₂ := (C.pi n ℓ.ord_le).unionSites J.Y₂
      letI D₂ := h𝒳.outerSeqOn 𝔟 hL Y₂
      letI D := ℓ.labelSeqOn 𝔟 J.Y₁
      letI X₃ := (h𝒳.firstSetting 𝔟 hL Y₃).X
      letI W₂ := Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams ξ.treated ∩ ℓ.linkSupport)
      letI W := J.Y₁ ∩ ℓ.linkSupport
      letI W₁ := ℓ.plainCut ξ.treated J.Y₁ ∩ ℓ.linkSupport
      ∀ ⦃ε η ϑf t : ℝ⦄ ⦃ν : FlowNumbers⦄ ⦃Z : ℓ.ChainCentre G⦄ ⦃U' : GField G C.size⦄ ⦃V₂ V₁ : ComplexData N C.toScales⦄ ⦃h₂ : Site C.size → G.carrier⦄,
      0 ≤ ε → ε ≤ K.a₁v → 0 ≤ ϑf → ϑf ≤ 1 / 64 → 0 ≤ t → K.B₃ * ε + t + ϑf ≤ c →
      -- the base
      SupportField.restrict X₃ U' = SupportField.restrict X₃ Z.base → (h𝒳.chainNewSeq hL).PlaqDevLE X₃ t U' →
      (∀ x ∈ X₃, ∀ m < (h𝒳.chainNewSeq hL).toDomSeq.sc x, (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG).chainStep 𝔟.hr U' m x = 1) →
      -- the second link
      (h𝒳.secondSetting 𝔟 hL Y₂).IsLinkCentre 𝔟.hr 𝔟.hG ν ϑf (SupportField.restrict (h𝒳.secondSetting 𝔟 hL Y₂).X Z.base) (fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h𝒳.secondLink 𝔟 hL Z) →
      (∀ x ∈ Y₂ \ ℓ.treatedBoxRegion P.toOperationParams ξ.treated, D₂.cellGauge (fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) x = 1) →
      IsRegularData 𝔟.hr D₂ W₂ (h𝒳.secondLink 𝔟 hL Z).data ε → D₂.IsCentreAt 𝔟.hr 𝔟.hG W₂ K.a₀v K.a₁v Kd ε (h𝒳.secondLink 𝔟 hL Z).data (h𝒳.secondLink 𝔟 hL Z) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (D₂.layerBonds i hi ∩ C.bondsWithin i hi W₂) ((h𝒳.secondLink 𝔟 hL Z).data.toComplex i) η (V₂ i)) →
      -- the third link
      IsRegularData 𝔟.hr D W (ℓ.thirdLink P.toOperationParams ξ.treated 𝔟 J.Y₁ Z).data ε → D.IsCentreAt 𝔟.hr 𝔟.hG W K.a₀v K.a₁v Kd ε (ℓ.thirdLink P.toOperationParams ξ.treated 𝔟 J.Y₁ Z).data (ℓ.thirdLink P.toOperationParams ξ.treated 𝔟 J.Y₁ Z) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (D.layerBonds i hi ∩ C.bondsWithin i hi W) ((ℓ.thirdLink P.toOperationParams ξ.treated 𝔟 J.Y₁ Z).data.toComplex i) η (V₁ i)) →
      D₂.IsPlainInput D₂ 𝔟.hr 𝔟.hG W₂ W₂ K.a₀v K.a₁v Kd ε η (6 * ϑf) Z.base (h𝒳.secondLink 𝔟 hL Z) V₂ h₂ ∧
        D.IsPlainInput (ℓ.labelSeqOn 𝔟 (ℓ.plainCut ξ.treated J.Y₁)) 𝔟.hr 𝔟.hG W W₁ K.a₀v K.a₁v Kd ε η (A * (K.B₃ * ε + t + ϑf)) Z.base (ℓ.thirdLink P.toOperationParams ξ.treated 𝔟 J.Y₁ Z) V₁ 1 := by
  obtain ⟨c₂, hc₂, H₂⟩ := hK.exists_plainInput (Kd := Kd)
  obtain ⟨c₃, A₃, hc₃, hA₃, H₃⟩ := hK.exists_plainInput_cut (Kd := Kd)
  obtain ⟨c₄, A₄, hc₄, hA₄, H₄⟩ := hK.exists_linkCentre_bondDeviation hS
  have hA₄₀ : 0 < A₄ := one_pos.trans_le hA₄
  have hA₃₀ : 0 < A₃ := one_pos.trans_le hA₃
  refine ⟨min c₂ (min c₄ (c₃ / (1 + A₄))), A₃ * (1 + A₄), by positivity, one_le_mul_of_one_le_of_one_le hA₃ (by linarith only [hA₄₀]), ?_⟩
  intro eMc hMc C 𝔫 h𝔫 n ℓ P ξ h𝒳 hL J Y' hdom hY₁ ε η ϑf t ν Z U' V₂ V₁ h₂ hε hεa hϑ hϑ₁ ht hsum hUU hU hax hlink hone hreg₂ hcen₂ hmove₂ hreg₁ hcen₁ hmove₁
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hBε : 0 ≤ K.B₃ * ε := mul_nonneg K.B₃_pos.le hε
  simp only [le_min_iff] at hsum
  obtain ⟨hs₂, hs₄, hs₃⟩ := hsum
  have hs₃' : K.B₃ * ε + t + A₄ * (t + ϑf) ≤ (1 + A₄) * (K.B₃ * ε + t + ϑf) := by
    linarith only [hϑ, mul_nonneg hA₄₀.le hBε, show (1 + A₄) * (K.B₃ * ε + t + ϑf) = K.B₃ * ε + t + ϑf + A₄ * (K.B₃ * ε) + A₄ * (t + ϑf) by ring]
  have hs₃'' : (1 + A₄) * (K.B₃ * ε + t + ϑf) ≤ c₃ := (le_div_iff₀' (by linarith only [hA₄₀])).1 hs₃
  have hδ : 0 ≤ A₄ * (t + ϑf) := mul_nonneg hA₄₀.le (add_nonneg ht hϑ)
  -- the supports
  have hY₂₃ : (C.pi n ℓ.ord_le).unionSites J.Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites J.Y₃ := (CubeGrid.subset_enlargeSites _ 1 _).trans hdom.second
  have hY₁₂ : J.Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites J.Y₂ := hdom.subset₁₂
  obtain ⟨S₃, S₂, S₁, hS₃, hS₂, hS₁, -, hout₁⟩ := h𝔟.exists_plainChain_supports hK h𝒳 hL hdom hY₁
  have hX₃ : (C.pi n ℓ.ord_le).unionSites J.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion ξ.treated) ⊆ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).X :=
    inter_subset_inter (CubeGrid.subset_enlargeSites _ 1 _) (union_subset_union_left ℓ.linkSupport_subset_supportPlus)
  have hW₂X : (C.pi n ℓ.ord_le).unionSites J.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams ξ.treated ∩ ℓ.linkSupport) ⊆ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).X :=
    (inter_subset_inter hY₂₃ (inter_subset_right.trans subset_union_left)).trans hX₃
  have hW₁X : ℓ.plainCut ξ.treated J.Y₁ ∩ ℓ.linkSupport ⊆ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).X :=
    (inter_subset_inter (sdiff_subset.trans (hY₁₂.trans hY₂₃)) subset_union_left).trans hX₃
  have hW₂Y : S₂.sites ⊆ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)).Y := by
    intro x hx
    rw [hS₂] at hx
    obtain ⟨k₁, k₂⟩ := Finset.mem_inter.1 hx
    obtain ⟨k₃, k₄⟩ := Finset.mem_inter.1 k₂
    exact Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨k₁, Finset.mem_compl.1 k₃⟩, k₄⟩
  -- the sequences
  have hΩ₃ (j : ℕ) : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j := DomainSeq.localisedSeq_Ω_subset j
  have hΩ₂ (j : ℕ) : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)).Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j := (AreSmallOld.outerSeqOn_Ω_subset_newSeqOn_Ω hY₂₃ j).trans (hΩ₃ j)
  have hΩ₁ (j : ℕ) : (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁).Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j := (h𝒳.labelSeqOn_Ω_subset_newSeqOn (hL := hL) (hY₁₂.trans hY₂₃) j).trans (hΩ₃ j)
  have hΩ (j : ℕ) : ℓ.toDomainSeq.Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j := fun x hx ↦ by
    rw [AreSmallOld.chainNewSeq_Ω]
    exact chainOldΩ_subset_chainNewΩ j (h𝒳.Ω_subset_chainOldΩ j hx)
  have hsc {e R : ℕ} {he : e ≤ C.mT} (D' : DomainSeq C.toScales e he R) (h : ∀ j, D'.Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j) (x : Site C.size) : D'.toDomSeq.sc x ≤ (h𝒳.chainNewSeq hL).toDomSeq.sc x :=
    ((h𝒳.chainNewSeq hL).toDomSeq.mem_iff x _).1 ((h𝒳.chainNewSeq hL).mem_toDomSeq_Ω.2 (h _ (D'.mem_toDomSeq_Ω.1 ((D'.toDomSeq.mem_iff x _).2 le_rfl))))
  have hbase {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hbc : C.bondCells hi b ⊆ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)).X) : Data.averages 𝔫.cubeTest.hr U' i b.1 b.2 = Data.averages 𝔫.cubeTest.hr Z.base i b.1 b.2 :=
    Data.averages_apply_congr_of_restrict_eq hUU hi hbc
  have hres {X X' : Finset (Site C.size)} (h : X' ⊆ X) (e : SupportField.restrict X U' = SupportField.restrict X Z.base) : SupportField.restrict X' U' = SupportField.restrict X' Z.base :=
    funext fun d ↦ show U' d.1.1 d.1.2 = Z.base d.1.1 d.1.2 from congrFun e ⟨d.1, bondsIn_mono h d.2⟩
  have hlink' : (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)).X U') (fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) := by
    have h : SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)).X U' = SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)).X Z.base :=
      hres (AreSmallOld.secondSetting_X_subset_firstSetting_X (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hdom.second) hUU
    rw [h]
    exact hlink
  have hfit : K.Fits (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)).D' := h𝔫.fits le_rfl (by norm_num) _
  rw [← hS₂] at hreg₂ hcen₂ hmove₂ hW₂X ⊢
  refine ⟨H₂ (𝔖 := h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)) hfit S₂ hW₂Y hε hεa (by linarith only [hs₂, ht, hϑ]) hϑ hϑ₁ hlink hreg₂ hcen₂ hmove₂, ?_⟩
  have hYu : (C.cells n ℓ.ord_le).IsUnion J.Y₁ := by
    rcases hdom.first with h | h
    · exact h.1.of_dvd (g := C.cells n ℓ.ord_le) (C.cells_side_dvd_pi _)
    · exact h.1.of_dvd (g := C.cells n ℓ.ord_le) (Nat.pow_dvd_pow C.L (Nat.le_add_left n (C.eM - 1)))
  -- the data of the third link on the cut domain
  have hdev (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁).layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi (ℓ.plainCut ξ.treated J.Y₁ ∩ ℓ.linkSupport)) :
      bondDeviation ((ℓ.thirdLink P.toOperationParams ξ.treated 𝔫.toBoundaryParams J.Y₁ Z).data i) (Data.averages 𝔫.cubeTest.hr Z.base i) b ≤ ENNReal.ofReal (A₄ * (t + ϑf)) := by
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
    have hbc : C.bondCells hi b ⊆ ℓ.plainCut ξ.treated J.Y₁ := Label.bondCells_subset_plainCut hYu hi hin (Scales.bondsWithin_mono inter_subset_left hbW)
    rw [bondDeviation_eq_ofReal_norm_sub]
    by_cases hbD : b ∈ ℓ.toDomainSeq.layerBonds i hi
    · have hnot {y : Site C.size} (hy : y ∈ ℓ.plainCut ξ.treated J.Y₁) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.componentsIn ξ.treated J.Y₁) : y ∉ ℓ.componentInterior X := fun h ↦
        (Finset.mem_sdiff.1 hy).2 (Finset.mem_biUnion.2 ⟨X, (mem_componentsIn.1 hX).1, componentInterior_subset_unionSites_shrink X h⟩)
      have hoff {y : Site C.size} (hy : y ∈ ℓ.plainCut ξ.treated J.Y₁) : y ∉ ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn ξ.treated J.Y₁) 1 := by
        intro h
        obtain ⟨X, hX, hyX⟩ := mem_chainNbhd.1 h
        have hXs := h𝒳 X (mem_componentsIn.1 hX).1
        exact hnot hy hX (hXs.oldNbhd_subset_componentInterior le_rfl hXs.oldOrder_lt (by decide) hyX)
      obtain ⟨k₁, k₂⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono inter_subset_left hbW)
      have e : (ℓ.thirdLink P.toOperationParams ξ.treated 𝔫.toBoundaryParams J.Y₁ Z).data i b.1 b.2 = Data.averages 𝔫.cubeTest.hr Z.base i b.1 b.2 :=
        (Data.piecewise_apply_of_mem hi hbD).trans (gluedLabelData_of_notMem (fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hoff k₁) (hoff k₂)) fun X hX h ↦ hnot k₁ hX (Scales.mem_bondsWithin.1 h).1)
      rw [e, sub_self, norm_zero]
      exact ENNReal.ofReal_le_ofReal hδ
    · obtain ⟨k₁, k₂⟩ := hout₁ i hi b hb (by rw [hS₁]; exact Scales.bondsWithin_mono (inter_subset_inter_right sdiff_subset) hbW) hbD
      have e : (ℓ.thirdLink P.toOperationParams ξ.treated 𝔫.toBoundaryParams J.Y₁ Z).data i b.1 b.2 = Data.averages 𝔫.cubeTest.hr Z.field₂ i b.1 b.2 := Data.piecewise_apply_of_notMem hi hbD
      have hgauge (x : Site C.size) (hx : x ∈ C.bondCells hi b) : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)).cellGauge h₂ x = 1 := by
        have hxΛ : x ∉ ℓ.treatedBoxRegion P.toOperationParams ξ.treated := fun h ↦ by
          obtain ⟨X, hX, hxX⟩ := Finset.mem_biUnion.1 h
          exact (Finset.mem_sdiff.1 (hbc hx)).2 (Finset.mem_biUnion.2 ⟨X, hX, h𝒳.treatedBox_subset_unionSites_shrink hX Finset.Subset.rfl hxX⟩)
        exact Subtype.ext (hone x (Finset.mem_sdiff.2 ⟨hY₁₂ (Finset.mem_sdiff.1 (hbc hx)).1, hxΛ⟩))
      have h := H₄ (S := C.toScales) C.two_le_mT (𝔖 := h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)) hfit hMc le_rfl S₂ hW₂Y (U := U') (α := t) (ϑf := ϑf) (ε := ε) (Z := h𝒳.secondLink 𝔫.toBoundaryParams hL Z) (h₀ := h₂) ht hϑ (by linarith only [hs₄, hBε]) hεa (hU.mono hΩ₂ hW₂X le_rfl)
        (fun x hx m hm ↦ hax x (hW₂X hx) m (hm.trans_le (hsc _ hΩ₂ x))) hlink' hreg₂ hcen₂ (b := b) k₁ (Scales.mem_bondsWithin.2 ⟨k₂ (C.centre_mem_bondCells_left hi b), k₂ (C.centre_mem_bondCells_right hi b)⟩) hgauge
      rw [bondDeviation_eq_ofReal_norm_sub, hbase (k₁.trans hW₂X)] at h
      rw [e]
      exact h
  have hmain := H₃ hMc h𝔫 h𝒳 hL hdom hY₁ (U := Z.base) (U' := U') (t := t) (δ := A₄ * (t + ϑf)) hε hεa ht hδ (hs₃'.trans hs₃'') hreg₁ hcen₁ hmove₁ (hres hW₁X hUU) (hU.mono hΩ hW₁X le_rfl)
    (fun x hx m hm ↦ hax x (hW₁X hx) m (hm.trans_le (hsc _ hΩ₁ x))) hdev
  refine ⟨hmain.regular, hmain.centre, fun i hi ↦ (hmain.averages i hi).mono Finset.Subset.rfl ?_, hmain.move⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs₃' hA₃₀.le

end CoreLean.WilsonLoop

end
