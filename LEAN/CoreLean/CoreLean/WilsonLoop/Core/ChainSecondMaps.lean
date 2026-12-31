module

public import CoreLean.WilsonLoop.Core.ChainFirstConfig
public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ChainSecondNorm
public import CoreLean.WilsonLoop.Core.FieldAverageLocality

/-!
# The two lemmata for the second link of the chain

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:second-configuration`: `lem:collar-flow` and
`lem:chain-link` hold in the setting of the second link, which is a refinement of the old sequence
(`lem:second-sequence`), at the numbers of the tests; the reference field is in the axial gauge of
the old sequence, since it is in that of the new one, whose domains contain those of the old
sequence; and `thm:minimiser` holds for the sequences localised to a domain of `𝐃_n`.

## Main statements

* `TransportRule.chainStep_congr`: the steps of the chains of the sites of a union of blocks read
  the field there.
* `Label.AreSmallOld.IsFirstCentre.chainStep_secondSetting_eq_one`: the axial gauge.
* `MinimiserConstants.IsCollarFlowConstants.hasCollarFlow_secondSetting`,
  `MinimiserConstants.IsChainLinkConstants.hasChainLink_secondSetting`: the two lemmata.
* `MinimiserConstants.IsMinimalOrbit.minimiserHyp_firstSetting`, `minimiserHyp_secondSetting`:
  `thm:minimiser` in the settings of the two links.

## References

* Core, `prop:second-configuration`, `lem:second-sequence`, `lem:collar-flow`, `lem:chain-link`,
  `def:axial-gauge`, `def:transports`, `thm:minimiser`, `thm:support`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- **The steps of the chains are local** (Core, `def:transports`, `def:axial-gauge`): the step of
the order `m` of the chain of a site `x` of a union `T` of blocks of the order `m + 1` reads the
field on the bonds with both ends in `T`. -/
theorem TransportRule.chainStep_congr {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    {S : Scales} (𝔱 : TransportRule G S) (hr : G.IsLogRadius r) {F F' : GField G S.size}
    {T : Finset (Site S.size)} {m : ℕ} (hm : m + 1 ≤ S.k) (hT : (S.cells (m + 1) hm).IsUnion T)
    (hF : ∀ μ x, x ∈ T → x + unit _ μ ∈ T → F μ x = F' μ x) {x : Site S.size} (hx : x ∈ T) :
    𝔱.chainStep hr F m x = 𝔱.chainStep hr F' m x := by
  have hdvd := S.cells_side_dvd_cells (by omega) hm m.le_succ
  have hblock {w : Site (S.cellNum m)} (hw : parent (S.cells m (by omega)) (S.cells (m + 1) hm) w =
      parent (S.cells m (by omega)) (S.cells (m + 1) hm) ((S.cells m (by omega)).cubeOf x)) :
      (S.cells m (by omega)).centre w ∈ T := by
    refine hT _ hx (mem_sites.2 ?_)
    rw [cubeOf_centre_eq_parent hdvd w, hw, parent_cubeOf hdvd]
  rw [chainStep_of_lt _ _ hm, chainStep_of_lt _ _ hm]
  exact 𝔱.transport_congr m hm _ _ _ ((Scales.eqOnBlock_iff hm).2 fun μ w hw hw' ↦
    fieldAverage_apply_congr S hr hm hT hF m.le_succ μ w (hblock hw) (hblock hw'))

namespace Label.AreSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- **The reference field is in the axial gauge of the old sequence on `Y₂^∼`** (Core,
`prop:second-configuration`), if it is in the axial gauge of the new sequence on `Y₃^∼`. -/
theorem IsFirstCentre.chainStep_secondSetting_eq_one
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {s t : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {Zr : MinimiserCentre G C.toScales} (hZ : h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t)
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) :
    ∀ x ∈ (𝔖₂).X, ∀ m < (𝔖₂).D.toDomSeq.sc x,
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
        ((SupportField.restrict (𝔖₂).X Z.base).extend 1) m x = 1 := by
  intro x hx m hm
  have hsc := ((𝔖₂).D.toDomSeq.mem_iff x (m + 1)).2 hm
  have hmn : m + 1 ≤ n := not_lt.1 fun h ↦
    absurd ((chainOldΩ_of_gt h).subset hsc) (notMem_empty _)
  have hX : (𝔖₂).X ⊆ (𝔖₃).X := secondSetting_X_subset_firstSetting_X hY₂
  -- the block of `x` in the layer `m + 1` lies in the region of the second link
  have hside : (C.cells (m + 1) (hmn.trans ℓ.ord_le)).side = C.L ^ (m + 1) := Scales.cells_side (m + 1) (hmn.trans ℓ.ord_le)
  have hT : (C.cells (m + 1) (hmn.trans ℓ.ord_le)).sites
      ((C.cells (m + 1) (hmn.trans ℓ.ord_le)).cubeOf x) ⊆ (𝔖₂).X := fun y hy ↦ by
    have hd : Blocks.dinf y x ≤ C.L ^ 0 * C.L ^ (m + 1) := by
      have h := CubeGrid.dinf_le_side_sub_one_of_mem_sites hy (CubeGrid.mem_sites_cubeOf x)
      rw [hside] at h
      rw [pow_zero, one_mul]
      exact h.trans (Nat.sub_le _ _)
    have hyW : y ∈ ℓ.linkSupport := mem_linkSupport_of_mem_Ω (h𝒳.chainOldSeq hL) (by norm_num)
      h𝒳.chainOldΩ_one.subset (e' := 0) (by have := C.eM₂_add_two_le; omega) (Nat.succ_pos m)
        (hmn.trans ℓ.ord_le) hsc hd
    exact mem_inter.2 ⟨((isUnion_enlargeSites _ 1 _).of_dvd ((C.cells_side_dvd_cells _ ℓ.ord_le
      hmn).trans (C.cells_side_dvd_pi ℓ.ord_le))) x (mem_inter.1 hx).1 hy,
        mem_union_left _ (ℓ.linkSupport_subset_supportPlus hyW)⟩
  rw [← hZ.chainStep_eq_one x (hX hx) m
    (((𝔖₃).D.toDomSeq.mem_iff x (m + 1)).1 (chainOldΩ_subset_chainNewΩ (m + 1) hsc))]
  refine TransportRule.chainStep_congr _ _ (hmn.trans ℓ.ord_le)
    (T := (C.cells (m + 1) (hmn.trans ℓ.ord_le)).sites
      ((C.cells (m + 1) (hmn.trans ℓ.ord_le)).cubeOf x)) (CubeGrid.isUnion_sites _)
        (fun μ y hy hy' ↦ ?_) (CubeGrid.mem_sites_cubeOf x)
  replace hy := hT hy
  replace hy' := hT hy'
  have h₂ := SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X Z.base 1 (μ, y)
    (mem_bondsIn.2 ⟨hy, hy'⟩)
  have h₃ := SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₃).X Z.base 1 (μ, y)
    (mem_bondsIn.2 ⟨hX hy, hX hy'⟩)
  exact Subtype.ext (h₂.trans h₃.symm)

end Label.AreSmallOld

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {ν : FlowNumbers}
  {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ}
  {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}

/-- `lem:collar-flow` (Core) for the refinement of the old sequence on `Y₂ ∖ 𝒲₂`, at the numbers of
the tests. -/
theorem IsCollarFlowConstants.hasCollarFlow_secondSetting
    (h : K.IsCollarFlowConstants hr hG eMc ν ϑ Cfl cg Cβ)
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc)
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Y₂.Nonempty) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂) :
    (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).HasCollarFlow
      𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑ Cfl cg Cβ := by
  have H (𝔟 : BoundaryParams C G) := Label.AreSmallOld.isHoleRefinement_secondSetting (h𝒳 := h𝒳)
    (hL := hL) (𝔟 := 𝔟) h1 hn hYc hY
  obtain rfl := h𝔫.L_eq
  have he₁ := K.eM₁_le_of_mul_le hMc
  refine 𝔫.toBoundaryParams_induction (p := fun 𝔟 ↦ (h𝒳.secondSetting 𝔟 hL
    ((C.pi n ℓ.ord_le).unionSites Y₂)).HasCollarFlow 𝔟.hr 𝔟.hG ν ϑ Cfl cg Cβ) h𝔫 fun hmT _ h₁ _ ↦ ?_
  exact h.refinement rfl _ (by omega) le_rfl n ℓ.ord_le (by omega) C.eM _ h₁ _
    (Label.AreSmallOld.isRefinement_secondSetting h1 hn hYc hY)
    ⟨_, Label.AreSmallOld.isSupport_outerSetting (H _) K.M₁_pos (by omega) hMc⟩

/-- `lem:chain-link` (Core) for the refinement of the old sequence on `Y₂ ∖ 𝒲₂`, at the numbers of
the tests. -/
theorem IsChainLinkConstants.hasChainLink_secondSetting
    (h : K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl)
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc)
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Y₂.Nonempty) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂) :
    (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).HasChainLink
      𝔫.cubeTest.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ
        Cl := by
  have hside := 𝔫.toBoundaryParams.twelve_mul_le_pi_side hL ℓ.ord_le
  rw [CubeSystem.pi_side] at hside
  have hside := Nat.le_of_mul_le_mul_right hside (pow_pos C.L_pos n)
  rw [show 𝔫.toBoundaryParams.eMc = eMc from h𝔫.eMc_eq] at hside
  have H (𝔟 : BoundaryParams C G) := Label.AreSmallOld.isHoleRefinement_secondSetting (h𝒳 := h𝒳)
    (hL := hL) (𝔟 := 𝔟) h1 hn hYc hY
  obtain rfl := h𝔫.L_eq
  have he₁ := K.eM₁_le_of_mul_le hMc
  refine 𝔫.toBoundaryParams_induction (p := fun 𝔟 ↦ (h𝒳.secondSetting 𝔟 hL
    ((C.pi n ℓ.ord_le).unionSites Y₂)).HasChainLink 𝔟.M₁ n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔟.hr
      𝔟.hG ν ϑcol ϑf ϑ Cl) h𝔫 fun hmT _ h₁ _ ↦ ?_
  exact h.hole rfl _ (by omega) le_rfl n ℓ.ord_le (by omega) C.eM _ h₁ hside _ _ _ (H _)
    ⟨_, Label.AreSmallOld.isSupport_outerSetting (H _) K.M₁_pos (by omega) hMc⟩

/-- **The hypotheses of `thm:minimiser` hold for the new sequence localised to a domain `Y₃` of
`𝐃_n`, on the part `Y₃ ∩ (W' ∪ 𝒵)`** (Core, `thm:minimiser`, the remark after
`def:localised-sequence`), at the numbers of the tests. -/
theorem IsMinimalOrbit.minimiserHyp_firstSetting (hK : K.IsMinimalOrbit hr hG)
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc)
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (Y : Finset (C.pi n ℓ.ord_le).Idx) :
    (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.MinimiserHyp
      𝔫.cubeTest.hr
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y
          𝔫.cubeTest.hG K.a₀v K.a₁v K.B₃ := by
  obtain rfl := h𝔫.L_eq
  have he₁ := K.eM₁_le_of_mul_le hMc
  refine 𝔫.toBoundaryParams_induction (p := fun 𝔟 ↦ (h𝒳.firstSetting 𝔟 hL
    ((C.pi n ℓ.ord_le).unionSites Y)).D'.MinimiserHyp 𝔟.hr (h𝒳.firstSetting 𝔟 hL
      ((C.pi n ℓ.ord_le).unionSites Y)).Y 𝔟.hG K.a₀v K.a₁v K.B₃) h𝔫 fun hmT 𝔱 h₁ h₂ ↦ ?_
  exact hK.minimiserHyp (K.fits_of_le rfl hmT hMc (by norm_num) le_rfl _)
    (Label.AreSmallOld.isSupport_firstSetting (h𝒳 := h𝒳) (hL := hL) (Y := Y)
      (𝔟 := ⟨K.cubeTestParams hr hG C eMc hmT, 𝔱, h₁, h₂⟩) K.M₁_pos (by omega) hMc).toSupport

/-- **The hypotheses of `thm:minimiser` hold for the refinement of the old sequence on `Y₂ ∖ 𝒲₂`**
(Core, `lem:second-sequence`), at the numbers of the tests. -/
theorem IsMinimalOrbit.minimiserHyp_secondSetting (hK : K.IsMinimalOrbit hr hG)
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc)
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Y₂.Nonempty) (hY : Cubes.IsUnionOfComponents 𝒳 Y₂) :
    (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.MinimiserHyp
      𝔫.cubeTest.hr
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y
          𝔫.cubeTest.hG K.a₀v K.a₁v K.B₃ := by
  have H (𝔟 : BoundaryParams C G) := Label.AreSmallOld.isHoleRefinement_secondSetting (h𝒳 := h𝒳)
    (hL := hL) (𝔟 := 𝔟) h1 hn hYc hY
  obtain rfl := h𝔫.L_eq
  have he₁ := K.eM₁_le_of_mul_le hMc
  refine 𝔫.toBoundaryParams_induction (p := fun 𝔟 ↦ (h𝒳.secondSetting 𝔟 hL
    ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.MinimiserHyp 𝔟.hr (h𝒳.secondSetting 𝔟 hL
      ((C.pi n ℓ.ord_le).unionSites Y₂)).Y 𝔟.hG K.a₀v K.a₁v K.B₃) h𝔫 fun hmT 𝔱 h₁ h₂ ↦ ?_
  exact hK.minimiserHyp (K.fits_of_le rfl hmT hMc (by norm_num) le_rfl _)
    (Label.AreSmallOld.isSupport_outerSetting (H ⟨K.cubeTestParams hr hG C eMc hmT, 𝔱, h₁, h₂⟩)
      K.M₁_pos (by omega) hMc).toSupport

end MinimiserConstants

end CoreLean.WilsonLoop
