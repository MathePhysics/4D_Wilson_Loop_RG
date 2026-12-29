module

public import CoreLean.WilsonLoop.Core.GluedFieldRegular
public import CoreLean.WilsonLoop.Core.GluedSidesNear

/-!
# The averages of the glued field in a component

Core, `lem:third-link-identity`, `prop:chain-regular`, `eq:third-constraint`. The gauge field of the
third pair at a real pair is the glued field: the minimal configuration `U₂` of the inner problem on
`𝒲₂`, the one of the outer problem outside `𝒲₂`, and `1` on the bonds across the surface
(`Label.AreSmallOld.chainGluedField`). In a component `X` of small old region its averages on the
layers of the label are nearly those of the last stage `U^{(d)}_{n,X}`, from which the data of the
label are made. The constraint field of the third field measures the distance between the two.

## Main results

* `Label.AreSmallOld.IsGluedNear`: the two sides of the glued field are near the last stage; the
  trivial fields are an example, `Label.AreSmallOld.isGluedNear_one`.
* `Label.AreSmallOld.IsGluedNear.averages_eq_one`: the averages of the glued field are `1` on the
  layers of the cut sequence in the collar.
* `Label.AreSmallOld.exists_bondDeviation_averages_chainGluedField_le`: the averages of the last
  stage and of the glued field are within `A(1 + B₆)(B₃ a + α₀ + δ)`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  [CompactSpace G.carrier] [NeZero N] {𝔫 : StageNumbers C G}
  {D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27} {Y : Finset (Site C.size)}
  {W V F V₂ : Data G C.toScales} {a δ α₀ B₃ : ℝ} {E F₂ : GField G C.size}

/-- **The averages of a minimal configuration near the last stage are `1` on the layers of the cut
sequence in the collar** (Core, `lem:chain-sequences`(iii)): there its data are `1`. -/
theorem IsLastStageNear.averages_eq_one (h : h𝒳.IsLastStageNear hX hL 𝔫 D Y W V a δ)
    (H : D.MinimiserUniquenessHyp 𝔫.cubeTest.hr Y 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (ha : a ≤ 𝔫.cubeTest.a₁v) {𝔱 : TransportRule G C.toScales}
    (hE : restrict Y E = axialMinimiser 𝔫.cubeTest.hr D Y 𝔫.cubeTest.hG 𝔱 𝔫.cubeTest.a₀v
      𝔫.cubeTest.a₁v V) {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds j hj) (hbY : b ∈ C.bondsWithin j hj Y)
    (hbc : b ∈ C.bondsWithin j hj (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X)) :
    Data.averages 𝔫.cubeTest.hr E j b.1 b.2 = 1 := by
  obtain ⟨hY₁, hY₂⟩ := Scales.mem_bondsWithin.1 hbY
  obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbc
  obtain ⟨hb₀, hb₁, hb₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
  have hbD : b ∈ D.layerBonds j hj := (DomainSeq.mem_layerBonds _).2
    ⟨hb₀.imp (h.mem_Ω j _ (mem_inter.1 hc₁).2 hY₁) (h.mem_Ω j _ (mem_inter.1 hc₂).2 hY₂),
      fun hx ↦ hb₁ (h.subset_Ω _ hx), fun hx ↦ hb₂ (h.subset_Ω _ hx)⟩
  have hreg := h.isRegularData.mono ha
  rw [Data.averages_apply_congr_of_restrict_eq (hE.trans (restrict_extend V.background _).symm) hj
    (H.containsLayerBlocks j hj b hbD hY₁ hY₂), Data.averages_apply_of_le _ _ hj]
  exact ((H.isMinimal_axialMinimiser 𝔱 hreg).1.2 j hj b hbD hY₁ hY₂).trans
    (h.eq_one j hj b hbD hbY hbc)

variable (hX hL 𝔫) in
/-- **The two sides of the glued field near the last stage** of the component `X` (Core,
`eq:chain-link-data`, `eq:outer-problem`): the inner problem with the data `F`, and the outer
problem on `𝖻_X^{∼k} ∩ 𝒴 ∩ W⁺` with the data `V₂`, are near the data `W` of the last stage, regular
with `a` and within `δ`, and `F₂` is the minimal configuration of the outer problem. -/
structure IsGluedNear (k : ℕ) (W F V₂ : Data G C.toScales) (F₂ : GField G C.size) (a δ : ℝ) :
    Prop where
  /-- The inner problem is near the last stage. -/
  inner : h𝒳.IsLastStageNear hX hL 𝔫 (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁
    𝔫.toBoundaryParams.eMc_le_eM) (ℓ.chainInnerSites P 𝒳) W (ℓ.chainInnerData P 𝒳 F) a δ
  /-- The outer problem is near the last stage. -/
  outer : h𝒳.IsLastStageNear hX hL 𝔫 (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k))
    (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) W V₂ a δ
  /-- `F₂` is the minimal configuration of the outer problem. -/
  restrict_eq : restrict (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) F₂ =
    axialMinimiser 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k))
      (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.hG
        (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v
          𝔫.cubeTest.a₁v V₂

/-- **The trivial fields** satisfy the hypotheses on the two sides of the glued field, with the
constants `0`. -/
theorem isGluedNear_one {k : ℕ} (hk : k ≤ 3)
    (H : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k)).MinimiserUniquenessHyp
      𝔫.cubeTest.hr (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.hG
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃) : h𝒳.IsGluedNear hX hL 𝔫 k 1 1 1 1 0 0 := by
  have hstage : (h𝒳 X hX).stageLocalData hL 𝔫 P.depth 1 = 1 := by
    have h : cubeData C 𝔫.cubeTest.hr n ℓ.ord_le ((1 : Data G C.toScales) n) = 1 :=
      cubeData_one C 𝔫.cubeTest.hr n ℓ.ord_le
    rw [IsSmallOld.stageLocalData, h, Data.piecewise_self]
  have hcut : ℓ.chainCutData P 𝒳 (1 : Data G C.toScales) 1 = 1 := by
    simp [chainCutData]
  have hinner : ℓ.chainInnerData P 𝒳 (1 : Data G C.toScales) = 1 := by
    simp [chainInnerData]
  have hbox : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      bondDeviation ((1 : Data G C.toScales) i) (ℓ.chainCutData P 𝒳 1 1 i) b ≤
        ENNReal.ofReal 0 := fun i hi b _ ↦ by
    rw [hcut]
    simp
  have hs : IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth 1) 0 := by
    rw [hstage]
    exact isRegularData_one _ _ _
  refine ⟨h𝒳.isLastStageNear_chainInnerSeq hX hL 𝔫 hs ?_ hbox fun _ _ _ _ _ ↦ rfl,
    h𝒳.isLastStageNear_outerSeqOn hX hL 𝔫 hk hs (isRegularData_one _ _ _) hbox
      fun i _ b _ _ ↦ by rw [hcut], ?_⟩
  · rw [hinner]
    exact isRegularData_one _ _ _
  · exact (axialMinimiser_one H.two_mul_L_le H.containsLayerBlocks H.containsΩOneBonds
      H.minimalOrbit H.a₀v_nonneg H.a₁v_nonneg (TransportRule.mean_transportsOne _ _)).symm

omit [NeZero N] in
/-- On `𝒲₂` the glued field is the inner field `𝖢₂`. -/
theorem restrict_chainNbhd_chainGluedField :
    restrict (ℓ.chainNbhd P 𝒳 2) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) =
      restrict (ℓ.chainNbhd P 𝒳 2) (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F) :=
  funext fun b ↦ h𝒳.chainGluedField_of_notMem hL fun h ↦ mem_compl.1 (mem_bondsIn.1 h).1
    (mem_bondsIn.1 b.2).1

omit [NeZero N] in
/-- On `𝒲₂ ∩ W⁺` the glued field is the minimal configuration of the inner problem. -/
theorem restrict_chainInnerSites_chainGluedField :
    restrict (ℓ.chainInnerSites P 𝒳) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) =
      h𝒳.chainInnerMinimiser 𝔫.toBoundaryParams hL F := by
  funext b
  exact (h𝒳.chainGluedField_of_notMem hL fun h ↦ mem_compl.1 (mem_bondsIn.1 h).1
    (mem_inter.1 (mem_bondsIn.1 b.2).1).1).trans (SupportField.extend_of_mem _ _ b.2)

omit [NeZero N] in
/-- On a bond with its blocks in `𝒲₂` the averages of the glued field are those of the inner
field. -/
theorem averages_chainGluedField_of_subset_chainNbhd {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : C.bondCells hi b ⊆ ℓ.chainNbhd P 𝒳 2) :
    Data.averages 𝔫.cubeTest.hr (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i b.1 b.2 =
      Data.averages 𝔫.cubeTest.hr (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F) i b.1 b.2 :=
  Data.averages_apply_congr_of_restrict_eq h𝒳.restrict_chainNbhd_chainGluedField hi hb

omit [NeZero N] in
/-- On a bond with its blocks outside `𝒲₂` the averages of the glued field are those of the outer
field `F₂`. -/
theorem averages_chainGluedField_of_subset_chainOuterRegion {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : C.bondCells hi b ⊆ ℓ.chainOuterRegion P 𝒳) :
    Data.averages 𝔫.cubeTest.hr (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i b.1 b.2 =
      Data.averages 𝔫.cubeTest.hr F₂ i b.1 b.2 :=
  Data.averages_apply_congr_of_restrict_eq
    (funext fun b ↦ h𝒳.chainGluedField_of_mem hL b.2) hi hb

/-- **The averages of the glued field are `1` on the layers of the cut sequence in the collar**
(Core, `lem:chain-sequences`(iii)): on either side of `∂𝒲₂` the data are `1`
(`IsLastStageNear.averages_eq_one`), and the bonds across the surface are bonds of `T^{(0)}`, where
the glued field is `1`. -/
theorem IsGluedNear.averages_eq_one {k : ℕ} (hk : k ≤ 3)
    (h : h𝒳.IsGluedNear hX hL 𝔫 k W F V₂ F₂ a δ)
    (H₁ : (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁ 𝔫.toBoundaryParams.eMc_le_eM).MinimiserUniquenessHyp
      𝔫.cubeTest.hr (ℓ.chainInnerSites P 𝒳) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (H₂ : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k)).MinimiserUniquenessHyp
      𝔫.cubeTest.hr (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.hG
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃) (hM₁ : 0 < 𝔫.cubeTest.M₁) (heMc : 1 ≤ 𝔫.cubeTest.eMc)
    (ha : a ≤ 𝔫.cubeTest.a₁v) {j : ℕ} {hj : j ≤ C.k} (hjh : j ≤ P.oldOrder n)
    {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds j hj)
    (hbc : b ∈ C.bondsWithin j hj (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X)) :
    Data.averages 𝔫.cubeTest.hr (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) j b.1 b.2 = 1 := by
  obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbc
  have hX₁ := (mem_inter.1 hc₁).2
  have hX₂ := (mem_inter.1 hc₂).2
  have hplus := (h𝒳.chainCollar_inter_unionSites_subset_componentSupport hX).trans
    (ℓ.componentSupport_subset_supportPlus X)
  have hU : (C.cells j hj).IsUnion (ℓ.chainNbhd P 𝒳 2) :=
    h𝒳.isUnion_chainNbhd_of_le (e := j) (by omega) _ 2
  by_cases hiff : (C.cells j hj).centre b.2 ∈ ℓ.chainNbhd P 𝒳 2 ↔
      (C.cells j hj).centre (b.2 + unit _ b.1) ∈ ℓ.chainNbhd P 𝒳 2
  · by_cases h₁ : (C.cells j hj).centre b.2 ∈ ℓ.chainNbhd P 𝒳 2
    · rw [h𝒳.averages_chainGluedField_of_subset_chainNbhd hj
        (C.bondCells_subset hj hU h₁ (hiff.1 h₁))]
      refine h.inner.averages_eq_one h𝒳 H₁ ha (𝔱 := 𝔫.𝔱) ?_ hb
        (Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨h₁, hplus hc₁⟩, mem_inter.2 ⟨hiff.1 h₁, hplus hc₂⟩⟩)
          hbc
      exact (restrict_extend _ _).trans (congrFun (H₁.measurableAxialMinimiser_eq 𝔫.𝔱) _)
    · have h₂ := mt hiff.2 h₁
      rw [h𝒳.averages_chainGluedField_of_subset_chainOuterRegion hj
        (C.bondCells_subset hj hU.compl (mem_compl.2 h₁) (mem_compl.2 h₂))]
      exact h.outer.averages_eq_one h𝒳 H₂ ha h.restrict_eq hb
        (Scales.mem_bondsWithin.2
          ⟨h𝒳.unionSites_sdiff_chainNbhd_subset hX hk (mem_sdiff.2 ⟨hX₁, h₁⟩),
            h𝒳.unionSites_sdiff_chainNbhd_subset hX hk (mem_sdiff.2 ⟨hX₂, h₂⟩)⟩) hbc
  -- a bond across the surface is one of `T^{(0)}`
  obtain rfl : j = 0 := by
    by_contra hj₀
    have hbd := (C.cells j hj).dinf_centre_add_unit_le b.2 b.1
    rcases ((DomainSeq.mem_layerBonds _).1 hb).1 with hx | hx
    · exact hiff (h𝒳.mem_chainNbhd_two_iff_of_dinf_le hL hM₁ heMc 𝔫.eMc_add_two_le
        (Nat.pos_of_ne_zero hj₀) hx (by rw [Blocks.dinf_comm]; exact hbd))
    · exact hiff (h𝒳.mem_chainNbhd_two_iff_of_dinf_le hL hM₁ heMc 𝔫.eMc_add_two_le
        (Nat.pos_of_ne_zero hj₀) hx hbd).symm
  rw [Data.averages_apply_of_le _ _ hj, C.fieldAverage_zero_apply _ hj C.cellNum_zero]
  obtain ⟨μ, z⟩ := b
  have hz : (z.cast C.cellNum_zero).cast C.cellNum_zero.symm = z := Site.cast_cast_symm ..
  have e₁ : (C.cells 0 hj).centre z = z.cast C.cellNum_zero :=
    (congrArg (C.cells 0 hj).centre hz).symm.trans (C.centre_cells_zero_cast _)
  have e₂ : (C.cells 0 hj).centre (z + unit _ μ) = z.cast C.cellNum_zero + unit _ μ :=
    (congrArg (fun y ↦ (C.cells 0 hj).centre (y + unit _ μ)) hz).symm.trans
      (C.centre_cells_zero_cast_add_unit _ μ)
  rw [e₁, e₂] at hiff
  rw [h𝒳.chainGluedField_of_notMem hL (b := (μ, z.cast C.cellNum_zero)) fun h ↦ ?_]
  · exact h𝒳.chainInnerField_of_notMem hL fun h ↦ hiff (iff_of_true (mem_bondsIn.1 h).1
      (mem_bondsIn.1 h).2)
  · exact hiff (iff_of_false (mem_compl.1 (mem_bondsIn.1 h).1) (mem_compl.1 (mem_bondsIn.1 h).2))

/-- **The averages of the glued field next to `∂𝒲₂` are near `1`** (Core, `prop:chain-regular`):
if the glued field is regular with `α₀` on `𝖻_X^{∼k} ∩ W⁺`, then on a bond of the collar in `X` of a
scale `i ≤ h` with no end in `Ω''_{i+1}` its average is within `A α₀` of `1`, since it is `1` on the
layers of the cut sequence and its plaquettes are small in between
(`exists_norm_averages_sub_one_le_of_layerBonds`). `A` depends on `r_G` only. -/
theorem exists_bondDeviation_averages_chainGluedField_one_le {r : ℝ} (hr : G.IsLogRadius r) :
    ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧ ∀ {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {k : ℕ}, k ≤ 3 →
      ∀ {W F V₂ : Data G C.toScales} {F₂ : GField G C.size} {a α₀ δ : ℝ}, a ≤ K.a₁v → 0 ≤ α₀ →
      α₀ ≤ c → h𝒳.IsGluedNear hX hL 𝔫 k W F V₂ F₂ a δ →
      restrict (ℓ.bodyDomain X k ∩ ℓ.supportPlus) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) ∈
        regularFields ((h𝒳.chainOldSeq hL).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
          (ℓ.bodyDomain X k) 𝔫.cubeTest.heMc 𝔫.toBoundaryParams.eMc_le_eM le_rfl n ℓ.ord_le)
            (ℓ.bodyDomain X k ∩ ℓ.supportPlus) 𝔫.cubeTest.hG α₀ →
      ∀ {i : ℕ} {hi : i ≤ C.k}, i ≤ P.oldOrder n →
      ∀ b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X),
        b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1)) →
        bondDeviation (Data.averages 𝔫.cubeTest.hr
          (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i) 1 b ≤ ENNReal.ofReal (A * α₀) := by
  obtain ⟨A, c, hA, hc, H⟩ := exists_norm_averages_sub_one_le_of_layerBonds hr
  refine ⟨A, c, hA, hc, ?_⟩
  intro hG L K eMc C 𝔫 hS hMc n ℓ P 𝒳 h𝒳 X hX hL k hk W F V₂ F₂ a α₀ δ ha hα₀ hαc hN hreg i
    hi hih b hb hbΩ
  have hh : P.oldOrder n ≤ C.k := (P.oldOrder_le n).trans ℓ.ord_le
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨hS.cubeTest_eq, hMc⟩
  have H₁ := (h𝔟.minimiserHyp_chainInnerSeq h𝒳 hL hS.isMinimalOrbit).toMinimiserUniquenessHyp
  have H₂ := (h𝔟.minimiserHyp_outerSeqOn hS.isMinimalOrbit h𝒳 hL
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := k))).toMinimiserUniquenessHyp
  have he : 1 ≤ 𝔫.cubeTest.eMc := by
    by_contra! h
    have h₁ : 0 < K.R₂ * K.M₁ := Nat.mul_pos K.R₂_pos K.M₁_pos
    rw [Nat.lt_one_iff.1 h, pow_zero, mul_assoc] at hMc
    have := Nat.le_mul_of_pos_right C.L h₁
    omega
  have hY : (C.cells (P.oldOrder n) hh).IsUnion
      (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) :=
    (h𝒳.isUnion_chainCollar (e := P.oldOrder n) (by omega) _).inter
      ((CubeGrid.isUnion_unionSites X).of_dvd
        ((Scales.cells_side_dvd_cells hh ℓ.ord_le (h𝒳 X hX).oldOrder_lt.le).trans
          (C.cells_side_dvd_pi ℓ.ord_le)))
  have hsub : ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X ⊆
      (ℓ.bodyDomain X k ∩ ℓ.supportPlus) ∩
      ((h𝒳.chainOldSeq hL).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ (ℓ.bodyDomain X k)
        𝔫.cubeTest.heMc 𝔫.toBoundaryParams.eMc_le_eM le_rfl n ℓ.ord_le).Ω (P.oldOrder n) :=
    fun x hx ↦ by
      obtain ⟨hxc, hxX⟩ := mem_inter.1 hx
      exact mem_inter.2 ⟨mem_inter.2 ⟨unionSites_subset_bodyDomain hxX,
        ℓ.componentSupport_subset_supportPlus X
          (h𝒳.chainCollar_inter_unionSites_subset_componentSupport hX hx)⟩, mem_inter.2
        ⟨h𝒳.chainCollar_subset_chainOldΩ hxc, (minimalΩ_of_le (P.oldOrder_le n)).ge
          (unionSites_subset_minimalDomain_bodyDomain hL 𝔫.toBoundaryParams (P.oldOrder_le n) hxX)⟩⟩
  have hB : 0 ≤ A * α₀ := mul_nonneg (by linarith) hα₀
  refine (bondDeviation_le_ofReal_iff hB).2 ?_
  have key := H cutSeq[h𝒳, hL, 𝔫.toBoundaryParams] hh hY
    (U := h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) hα₀ hαc (fun x ν ρ hx ↦ ?_)
    (fun j hj hjh c hc hcY ↦ hN.averages_eq_one h𝒳 hk H₁ H₂
      (hS.cubeTest_M₁_pos) he (hS.a₁v_eq ▸ ha) hjh hc hcY)
    i hi hih b hb fun h ↦ hbΩ (Scales.bondsMeeting_mono (chainCutΩ_subset_chainOldΩ _) h)
  · have hL₁ : (((C.L : ℝ) ^ 2)⁻¹) ^ (P.oldOrder n - i) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
    simpa using key.trans (mul_le_of_le_one_right hB hL₁)
  · simpa only [extend_restrict] using plaqDev_extend_le_of_mem_regularFields _ 𝔫.cubeTest.hG hα₀
      hreg (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) hh (hx.trans hsub)

/-- **The last stage of a component and the glued field have nearly the same averages** on the
layers of the label in `X^{∼-1} ∩ W⁺` (Core, `lem:third-link-identity`, `prop:chain-regular`, used
in the proof of `eq:third-constraint`): within `A(1 + B₆)(B₃ a + α₀ + δ)`, for the glued field of
two problems near the last stage (`IsGluedNear`), regular with `α₀` on `𝖻_X^{∼k} ∩ W⁺`, `k ≤ 3`.
Inside `𝒲₂` and outside it this is the comparison of two minimal configurations
(`exists_bondDeviation_averages_le_of_isLastStageNear`); next to `∂𝒲₂` both averages are near `1`.
`A` and `c` depend on `G`, `r_G` and `L` only. -/
theorem exists_bondDeviation_averages_chainGluedField_le {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.B₃ * K.a₁v ≤ c → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {k : ℕ}, k ≤ 3 →
      ∀ {W F V₂ : Data G C.toScales} {F₂ : GField G C.size} {a α₀ δ : ℝ}, 0 ≤ a → 0 ≤ α₀ →
      α₀ ≤ c → 0 ≤ δ → Kd.Cd' * (A * ((1 + Kd.B₆) * (K.B₃ * a + δ))) ≤ K.a₁v →
      h𝒳.IsGluedNear hX hL 𝔫 k W F V₂ F₂ a δ →
      restrict (ℓ.bodyDomain X k ∩ ℓ.supportPlus) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) ∈
        regularFields ((h𝒳.chainOldSeq hL).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
          (ℓ.bodyDomain X k) 𝔫.cubeTest.heMc 𝔫.toBoundaryParams.eMc_le_eM le_rfl n ℓ.ord_le)
            (ℓ.bodyDomain X k ∩ ℓ.supportPlus) 𝔫.cubeTest.hG α₀ →
      ∀ {U : GField G C.size},
      restrict (ℓ.componentSupport X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      ∀ {i : ℕ} (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsWithin i hi ℓ.supportPlus →
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr
          (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i) b ≤
            ENNReal.ofReal (A * ((1 + Kd.B₆) * (K.B₃ * a + α₀ + δ))) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, H₁⟩ :=
    exists_bondDeviation_averages_stageMinimiser_one_le_of_data hr hG L
  obtain ⟨A₃, c₃, hA₃, hc₃, H₃⟩ := exists_bondDeviation_averages_chainGluedField_one_le hr
  obtain ⟨c₂, A₂, hc₂, hA₂, H₂⟩ := exists_bondDeviation_averages_le_of_isLastStageNear hr hG L
  refine ⟨min (min c₁ c₂) c₃, C₁ + A₃ + A₂, by positivity, by linarith, ?_⟩
  intro K Kd eMc C 𝔫 hS h𝔱 hKd hMc hBa n ℓ P 𝒳 h𝒳 X hX hL k hk W F V₂ F₂ a α₀ δ ha hα₀ hαc hδ hε hN
    hreg U hU i hi b hb hbI hbP
  simp only [le_min_iff] at hBa hαc
  obtain ⟨⟨hBc₁, hBc₂⟩, -⟩ := hBa
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨hS.cubeTest_eq, hMc⟩
  have hB₆ := Kd.B₆_nonneg
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hCd' : 0 ≤ Kd.Cd' := by nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  -- the numbers
  obtain ⟨T, hT⟩ : ∃ T, T = (1 + Kd.B₆) * (K.B₃ * a + δ) := ⟨_, rfl⟩
  have hBαδ : K.B₃ * a + δ ≤ T := hT ▸ le_mul_of_one_le_left (by positivity) (by linarith)
  have hT₀ : 0 ≤ T := by linarith
  have hT' : T ≤ (1 + Kd.B₆) * (K.B₃ * a + α₀ + δ) :=
    hT ▸ mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hα₀' : α₀ ≤ (1 + Kd.B₆) * (K.B₃ * a + α₀ + δ) :=
    (by linarith : α₀ ≤ K.B₃ * a + α₀ + δ).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  rw [← hT] at hε
  have haK : a ≤ K.a₁v := by
    have h₁ := Kd.le_of_Cd'_mul_le (by positivity) hε
    have h₂ : T ≤ (C₁ + A₃ + A₂) * T := le_mul_of_one_le_left hT₀ (by linarith)
    have h₃ := le_mul_of_one_le_left ha K.one_le_B₃
    linarith
  have hBaK : K.B₃ * a ≤ K.B₃ * K.a₁v := mul_le_mul_of_nonneg_left haK K.B₃_nonneg
  have hε' : Kd.Cd' * (A₂ * ((1 + Kd.B₆) * (K.B₃ * a + δ))) ≤ K.a₁v := by
    rw [← hT]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hT₀) hCd').trans hε
  have hAT : A₂ * ((1 + Kd.B₆) * (K.B₃ * a + δ)) ≤
      (C₁ + A₃ + A₂) * ((1 + Kd.B₆) * (K.B₃ * a + α₀ + δ)) := by
    rw [← hT]
    exact mul_le_mul (by linarith) hT' hT₀ (by linarith)
  have hbX := Scales.bondsWithin_mono (componentInterior_subset X) hbI
  have hcellsX := bondCells_subset_unionSites_of_mem_layerBonds hb hbX
  have hcellsP := ℓ.containsLayerBlocks_supportPlus i hi b hb (Scales.mem_bondsWithin.1 hbP).1
    (Scales.mem_bondsWithin.1 hbP).2
  have hcellsS : C.bondCells hi b ⊆ ℓ.componentSupport X := subset_inter hcellsX hcellsP
  -- next to the surface both averages are near `1`
  have hnear (hih : i ≤ P.oldOrder n) (hbY : b ∈ C.bondsWithin i hi
      (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X))
      (hbn : b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1))) :
      bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr
        (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i) b ≤
          ENNReal.ofReal ((C₁ + A₃ + A₂) * ((1 + Kd.B₆) * (K.B₃ * a + α₀ + δ))) := by
    have h₁ := H₁ hS h𝔱 ha haK (hBaK.trans hBc₁) hδ hN.inner.isRegularData_stage
      hN.inner.bondDeviation_one_le hU (hi := hi) hih b hbY
    have h₃ := H₃ hS hMc hk haK hα₀ hαc.2 hN hreg (hi := hi) hih b hbY hbn
    rw [bondDeviation_comm] at h₃
    refine (bondDeviation_le_add _ 1 _ b).trans ((add_le_add h₁ h₃).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hT₁ : C₁ * (K.B₃ * a) + δ ≤ C₁ * T := by nlinarith
    have h₄ := mul_le_mul_of_nonneg_left hT' (by linarith : 0 ≤ C₁)
    have h₅ := mul_le_mul_of_nonneg_left hα₀' (by linarith : 0 ≤ A₃)
    have h₆ : 0 ≤ A₂ * ((1 + Kd.B₆) * (K.B₃ * a + α₀ + δ)) := by positivity
    linarith
  obtain hbc | ⟨hih, hbY, hbn⟩ := h𝒳.mem_bondsMeeting_cutSeqOn_or_mem_chainCollar hL 𝔫 hb hbI
  swap
  · exact hnear hih hbY hbn
  -- an end in the domain of the cut sequence is one in that of the side on which the bond lies
  have hside {D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27}
      {Y : Finset (Site C.size)} {V : Data G C.toScales}
      (hD : h𝒳.IsLastStageNear hX hL 𝔫 D Y W V a δ) (hY : C.bondCells hi b ⊆ Y) :
      b ∈ C.bondsMeeting i hi ((D.localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
        ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.heMc le_rfl le_rfl n ℓ.ord_le).Ω i) := by
    obtain ⟨hX₁, hX₂⟩ := Scales.mem_bondsWithin.1 hbX
    refine Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hbc).imp (fun h ↦ ?_) fun h ↦ ?_)
    · exact mem_inter.2 ⟨hD.mem_Ω i _ hX₁ (hY (C.centre_mem_bondCells_left hi b))
        (mem_inter.1 h).1, (mem_inter.1 h).2⟩
    · exact mem_inter.2 ⟨hD.mem_Ω i _ hX₂ (hY (C.centre_mem_bondCells_right hi b))
        (mem_inter.1 h).1, (mem_inter.1 h).2⟩
  obtain hbW | hbY | ⟨hih, hbY, hbn⟩ :=
    h𝒳.bondCells_subset_or_mem_chainCollar hL hX 𝔫.eMc_add_two_le hb hbX
  · -- inside `𝒲₂`
    have hbW' : C.bondCells hi b ⊆ ℓ.chainInnerSites P 𝒳 := subset_inter hbW hcellsP
    rw [bondDeviation_congr rfl (h𝒳.averages_chainGluedField_of_subset_chainNbhd hi hbW)]
    obtain ⟨S, hS₂⟩ := h𝒳.exists_support_chainInnerSeq hL h𝔟
    have HU := (h𝔟.minimiserHyp_chainInnerSeq h𝒳 hL hS.isMinimalOrbit).toMinimiserUniquenessHyp
    refine (H₂ hS h𝔱 hKd hMc hBc₂ S ha hδ hε' (hS₂.symm ▸ hN.inner) hU
      (F := h𝒳.chainInnerField 𝔫.toBoundaryParams hL F) ?_ (hS₂.symm ▸ subset_inter hcellsS hbW')
        (hside hN.inner hbW')).trans (ENNReal.ofReal_le_ofReal hAT)
    rw [hS₂, ← h𝔱.transport_eq]
    exact (restrict_extend _ _).trans (congrFun (HU.measurableAxialMinimiser_eq 𝔫.𝔱) _)
  · -- outside `𝒲₂`
    rw [bondDeviation_congr rfl (h𝒳.averages_chainGluedField_of_subset_chainOuterRegion hi hbY)]
    obtain ⟨S, hS₂⟩ := h𝔟.exists_support_outerSeqOn h𝒳 hL
      (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := k))
    have hbS : C.bondCells hi b ⊆
        ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) := fun x hx ↦
      h𝒳.unionSites_sdiff_chainNbhd_subset hX hk (mem_sdiff.2 ⟨hcellsX hx, mem_compl.1 (hbY hx)⟩)
    exact (H₂ hS h𝔱 hKd hMc hBc₂ S ha hδ hε' (hS₂.symm ▸ hN.outer) hU
      (hS₂.symm ▸ hN.restrict_eq) (hS₂.symm ▸ subset_inter hcellsS hbS)
        (hside hN.outer hbS)).trans (ENNReal.ofReal_le_ofReal hAT)
  · exact hnear hih hbY hbn

end CoreLean.WilsonLoop.Label.AreSmallOld
