module

public import CoreLean.WilsonLoop.Core.AwayFromOldPlaquettes
public import CoreLean.WilsonLoop.Core.CubeTestPlaquettes
public import CoreLean.WilsonLoop.Core.SmallPlaquetteTestCube
/-!
# The last stage near the old region

The proof of `prop:last-tests` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "Near the old
region") compares the configuration `U''` of the last stage of a small and old component `X` with
the configuration `U_{h,1/2}` of the test `χ_{h,1/2}`, on the support `Y_h = W_h^{∼3}` of the
sequence `{Ω^h_i}`.  The data `D_h` of the second are those of the first on the bonds with an end in
`W_h^{∼1}` and `1` elsewhere, where the data of the last stage are near `1`.  So the two are in the
setting of `lem:two-minimisers`(ii), and in `W_h^{∼2} \ W_h^{∼1}` the plaquettes of `U''` are close
to those of `U_{h,1/2}`, which the test bounds.  This is `eq:last-tests-near`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.LastStageNear`: what the comparison uses of the data of the
  last stage and of the data in the gauge of the box.

## Main statements

In the namespace `CoreLean.WilsonLoop.Label.IsSmallOld.LastStageNear`:

* `isCritical_boxHalfMinimiser`, `isCritical_restrict_lastStage`: the two configurations on `Y_h`.
* `exists_eqOnLayers_expMul`: the averages of `U''` against the data `D_h`.
* `exists_isTwoMinimisersSetting`: the setting of `lem:two-minimisers`(ii).
* `abs_plaqDev_sub_le`: the comparison of the plaquettes.
* `plaqDev_le`, `plaqDev_le_three_quarters`: **`eq:last-tests-near`**.

## Implementation notes

* **The bound `ϖ`** of the data of the last stage on the bonds of `T^{(h)}` between `W_h^{∼1}` and
  `W_h^{∼3}` (`eq:layer-h-field`) is a hypothesis.  For data which are `e^{iB'}` times the averages
  of `U^♮_0` on `𝐁_0` it is `δ + ϑ` (`LastStageReference.lastStageNear`).
* **The constant of the data** is a number `a` for the last stage, the Core's `2 a_⋆`, and a number
  `a'` for `D_h`, the Core's `a_⋆`.
* **The smallness conditions** are those away from the old region
  (`MinimiserConstants.IsLastStageSmall`), at `δ = 2ϖ` and `ϑ = 0`.  So `2ϖ` stands in the place of
  the Core's `ϖ` in the bound of the data on the boundary bonds.
* `lem:two-minimisers`(ii) is the hypothesis `MinimiserConstants.TwoMinimisersComparison`.

## References

* Core, `prop:last-tests`, `eq:last-tests-near`, `eq:layer-h-field`, `lem:last-tests-supports`,
  `lem:two-minimisers`(ii), `cor:axial-straight`, `def:box-fluctuation`(v).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-! ### The bonds and the plaquettes near the old region -/

section Geometry

variable (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

include hX in
/-- `W_h^{∼3} ⊂ X`. -/
theorem oldNbhd_oldOrder_three_subset_unionSites :
    ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ (C.pi n ℓ.ord_le).unionSites X :=
  hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num)

/-- **The common bonds of the layers of `{Ω^h_i}` and `{Ω^X_i}` with no end in `W_h^{∼1}`** (Core,
the proof of `prop:last-tests`, "Near the old region"): a bond of a layer `i` of `{Ω^X_i}` with both
ends in `W_h^{∼3}` and none in `W_h^{∼1}` is one of `T^{(h)}`. -/
theorem eq_oldOrder_of_mem_layerBonds_stageLocalSeq {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi
      (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1)) : i = P.oldOrder n := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
  have hΩ := hX.oldNbhd_sdiff_subset_stageLocalSeq_depth_Ω hL 𝔫
  obtain ⟨h, h', h''⟩ := (DomainSeq.mem_layerBonds _).1 hb
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (not_lt.1 fun hlt ↦ ?_)
  · rcases h with h | h
    · exact (mem_sdiff.1 (hΩ h₁)).2 (DomainSeq.Ω_anti _ hlt h)
    · exact (mem_sdiff.1 (hΩ h₂)).2 (DomainSeq.Ω_anti _ hlt h)
  · exact h' (DomainSeq.Ω_anti _ hlt (mem_sdiff.1 (hΩ h₁)).1)

omit hX hL in
/-- **The boundary bonds of `{Ω^h_i}` have no end in `W_h^{∼1}`**: their blocks lie in
`W_h^{∼3} \ W_h^{∼2}`. -/
theorem notMem_bondsMeeting_of_isBoundaryBond_boxHalfRim {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.boxHalfRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b) :
    b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb.mem_bondsWithin
  have h {x : Site C.size} (hx : x ∈ ℓ.boxHalfRim P.toOperationParams X 𝔫.cubeTest.eMc) :
      x ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := fun hx₁ ↦
    (mem_sdiff.1 (mem_inter.1 hx).1).2 (oldNbhd_mono (by norm_num) hx₁)
  exact fun hm ↦ (Scales.mem_bondsMeeting.1 hm).elim (h h₁) (h h₂)

/-- **The centres of the blocks of the points of `W_h^{∼k}`** for the sequence `{Ω^h_i}` lie in
`W_h^{∼k}`, which is a union of blocks of `T^{(h)}`.  For the points of the layers of `W_h` see also
`Label.IsSmallOld.bc_boxHalfSeq_mem_oldNbhd`. -/
theorem bc_boxHalfSeq_mem {k : ℕ} {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) k) :
    SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq x ∈ ℓ.oldNbhd X (P.oldOrder n) k :=
  (DomainSeq.bc_toDomSeq_mem_iff ((P.oldOrder_le n).trans ℓ.ord_le)
    (isUnion_cells_oldNbhd_oldOrder P.toOperationParams k) (DomainSeq.sc_le_of_notMem (by
      rw [boxHalfSeq_Ω_succ_oldOrder]; exact notMem_empty _))).2 hx

include hX hL in
/-- **The distance of a point of `W_h^{∼2}` from the boundary bonds** (Core,
`lem:last-tests-supports`(iii)): at least `½ M R_h` from the centre of its block to the ends. -/
theorem le_siteDist_bc_boxHalfSeq {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 2)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.boxHalfRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b) {y : Site (C.cellNum i)}
    (hy : y ∈ bondEnds b) :
    (C.M * C.R (P.oldOrder n) : ℝ) / 2 ≤ (ℓ.boxHalfSeq P X 𝔫).siteDist
      (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq x) ((C.cells i hi).centre y) := by
  refine hX.le_siteDist_boxHalfSeq hL 𝔫 (bc_boxHalfSeq_mem 𝔫 hx) ?_
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb.mem_bondsWithin
  rcases mem_bondEnds.1 hy with rfl | rfl
  exacts [h₁, h₂]

include hX hL in
/-- **`W_h^{∼2} \ W_h^{∼1}` lies in the layer `h` of `{Ω^h_i}`** (Core,
`lem:last-tests-supports`(iv)). -/
theorem oldNbhd_two_sdiff_subset_boxHalfSeq_Ω :
    ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1 ⊆
      (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n) := fun x hx ↦
  (hX.mem_boxHalfSeq_Ω_iff_mem_reducedΩ hL 𝔫 le_rfl (mem_sdiff.1 hx).1).2
    (hX.stageLocalSeq_depth_Ω_subset_reducedΩ hL 𝔫 _ (mem_sdiff.1
      (hX.oldNbhd_sdiff_subset_stageLocalSeq_depth_Ω hL 𝔫
        (sdiff_subset_sdiff (oldNbhd_mono (by norm_num)) Subset.rfl hx))).1)

end Geometry

/-! ### The data of the two configurations -/

section Near

variable [CompactSpace G.carrier]
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The data of the last stage and the data `D_h` near the old region** (Core, the proof of
`prop:last-tests`, "Near the old region"), for the data `W = 𝖵^{(N)}_X` of the last stage and the
data `V = V^{(N)}` in the gauge of the box, from which `D_h` is formed.  The data `W` are regular
with the constant `a` and `D_h` with the constant `a'`; `W` and `V` agree on the bonds with an end
in `W_h^{∼1}`; and `W` is within `ϖ` of `1` on the bonds of `T^{(h)}` with their blocks in
`W_h^{∼3} \ W_h^{∼1}` (`eq:layer-h-field`). -/
structure LastStageNear (a a' ϖ : ℝ) (V W : Data G C.toScales) : Prop where
  a_nonneg : 0 ≤ a
  /-- The data of the last stage are regular with the constant `a`. -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
    ((C.pi n ℓ.ord_le).unionSites X) W a
  a'_nonneg : 0 ≤ a'
  /-- The data `D_h` are regular with the constant `a'`. -/
  isRegularData_boxHalfData : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫)
    (ℓ.oldNbhd X (P.oldOrder n) 3) (ℓ.boxHalfData P X V) a'
  /-- The data on the bonds with an end in `W_h^{∼1}`. -/
  eq_of_mem : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
    b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → W i b.1 b.2 = V i b.1 b.2
  ϖ_nonneg : 0 ≤ ϖ
  /-- `eq:layer-h-field`. -/
  norm_data_sub_one_le : ∀ (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n))),
    C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
      ‖((W (P.oldOrder n) b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϖ

variable {hX hL 𝔫} {α a δ ϑ : ℝ}
  {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {V W : Data G C.toScales}
  {U₀ F : GField G C.size}

/-- **`eq:layer-h-field` from the reference field `U^♮_0`** (Core, the proof of `prop:last-tests`):
for data in the setting of `LastStageReference` the number `ϖ` is `δ + ϑ`. -/
theorem LastStageReference.lastStageNear [NeZero N]
    (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) {a' : ℝ} (ha' : 0 ≤ a')
    (hD : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X V) a')
    (hV : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → W i b.1 b.2 = V i b.1 b.2) :
    hX.LastStageNear hL 𝔫 a a' (δ + ϑ) V W where
  a_nonneg := h.a_nonneg
  isRegularData := h.isRegularData
  a'_nonneg := ha'
  isRegularData_boxHalfData := hD
  eq_of_mem := hV
  ϖ_nonneg := add_nonneg h.δ_nonneg h.ϑ_nonneg
  norm_data_sub_one_le _ _ hb := h.norm_data_sub_one_le hb

/-- **The bound of the test `χ_{h,1/2}`** (Core, the proofs of `prop:last-tests`, "Near the old
region", and of `prop:wilson-local-complex`, Step 0): `f_{h,1/2} ≤ ½ (1 + κ_s) ε_h` where
`χ̄(2 f_{h,1/2}/ε_h)` does not vanish. -/
theorem _root_.CoreLean.WilsonLoop.Label.boxHalfTest_le_half_of_softChi_ne_zero (hκ₀ : 0 < 𝔫.κs)
    {εh : ℝ} (hε₀ : 0 < εh) (hε : 𝔫.ε (P.oldOrder n) = ENNReal.ofReal εh)
    (h : softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 V / 𝔫.ε (P.oldOrder n)) ≠ 0) :
    ℓ.boxHalfTest P X 𝔫 V ≤ ENNReal.ofReal ((1 + 𝔫.κs) / 2 * εh) := by
  rw [hε, softChi_div_ne_zero_iff hκ₀ (ENNReal.ofReal_pos.2 hε₀).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hκ₀.le,
    ← ENNReal.ofReal_mul (by positivity)] at h
  have h₂ : 2 * ℓ.boxHalfTest P X 𝔫 V ≤ 2 * ENNReal.ofReal ((1 + 𝔫.κs) / 2 * εh) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    exact h.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h₂

/-- **The bound of the test `χ_{h,1/2}` for `κ_s ≤ ¼`** (Core, the proof of `prop:last-tests`,
"Near the old region"): `f_{h,1/2} ≤ ½ (1 + κ_s) ε_h ≤ ⅝ ε_h`. -/
theorem _root_.CoreLean.WilsonLoop.Label.boxHalfTest_le_of_softChi_ne_zero (hκ₀ : 0 < 𝔫.κs)
    (hκ : 𝔫.κs ≤ 1 / 4) {εh : ℝ} (hε₀ : 0 < εh) (hε : 𝔫.ε (P.oldOrder n) = ENNReal.ofReal εh)
    (h : softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 V / 𝔫.ε (P.oldOrder n)) ≠ 0) :
    ℓ.boxHalfTest P X 𝔫 V ≤ ENNReal.ofReal (5 / 8 * εh) :=
  (Label.boxHalfTest_le_half_of_softChi_ne_zero hκ₀ hε₀ hε h).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hε₀.le))

namespace LastStageNear

variable [NeZero N] {a' ϖ r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}
  {Q : LocalisedBackgroundConstants} {Cs cs α' : ℝ}

/-! ### (a) The two configurations on `Y_h` -/

/-- **`U_{h,1/2}` is critical on `Y_h` for the data `D_h`, and lies in `𝔘_{Y_h}(B₃ a')`** (Core, the
proof of `prop:last-tests`, "Near the old region"; `thm:minimiser`(i)). -/
theorem isCritical_boxHalfMinimiser (h : hX.LastStageNear hL 𝔫 a a' ϖ V W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (ha' : a' ≤ K.a₁v) :
    IsCritical 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3) 𝔫.cubeTest.hG
        𝔫.cubeTest.a₀v (ℓ.boxHalfData P X V) (ℓ.boxHalfMinimiser P X 𝔫 V) ∧
      ℓ.boxHalfMinimiser P X 𝔫 V ∈ regularFields (ℓ.boxHalfSeq P X 𝔫)
        (ℓ.oldNbhd X (P.oldOrder n) 3) 𝔫.cubeTest.hG (K.B₃ * a') := by
  have H := hS.minimiserHyp hS.eMc_eq.ge _ (hS.boxHalfSupport hX)
  rw [HistoryTests.MinimiserSetting.boxHalfSupport_sites] at H
  have ha₁ := ha'.trans hS.a₁v_eq.ge
  have hreg := h.isRegularData_boxHalfData.mono ha₁
  rw [boxHalfMinimiser, H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq]
  exact ⟨H.minimalOrbit.isCritical_of_isMinimal H.a₁v_nonneg le_rfl hreg
    (H.isMinimal_axialMinimiser 𝔫.𝔱 hreg),
    H.axialMinimiser_mem_regularFields 𝔫.𝔱 h.a'_nonneg ha₁ h.isRegularData_boxHalfData⟩

/-- **`U''` is critical on `Y_h` for its averages, and lies in `𝔘_{Y_h}(B₃ a)`** (Core, the proof of
`prop:last-tests`, "Near the old region"; `prop:comparison`(i), `eq:operation-class`). -/
theorem isCritical_restrict_lastStage (h : hX.LastStageNear hL 𝔫 a a' ϖ V W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (ha : a ≤ K.a₁v)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    IsCritical 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3) 𝔫.cubeTest.hG
        𝔫.cubeTest.a₀v (Data.averages 𝔫.cubeTest.hr F) (SupportField.restrict _ F) ∧
      SupportField.restrict (ℓ.oldNbhd X (P.oldOrder n) 3) F ∈ regularFields (ℓ.boxHalfSeq P X 𝔫)
        (ℓ.oldNbhd X (P.oldOrder n) 3) 𝔫.cubeTest.hG (K.B₃ * a) := by
  have H := hS.minimiserHyp_stageLocalSeq hX hL P.depth
  have H' := hS.minimiserHyp hS.eMc_eq.ge _ (hS.boxHalfSupport hX)
  have hΩ := hX.boxHalfSeq_Ω_subset hL 𝔫
  have hW := hX.oldNbhd_oldOrder_three_subset_unionSites
  exact ⟨IsCritical.restrict_averages_of_Ω_subset hΩ H.two_mul_L_le H'.two_mul_L_le H.hasCollar
      H'.hasCollar hW (hF ▸ (isCritical_localMinimiser hS ha h.isRegularData).1),
    DomainSeq.regularFields_subset_of_Ω_subset _ _ hΩ _ _ _ (restrict_mem_regularFields_of_subset hW
      (hF ▸ (localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL h.a_nonneg ha
        h.isRegularData).1))⟩

/-! ### (b) The averages of `U''` against the data `D_h` -/

/-- **The averages of `U''` off the boundary bonds** (Core, the proof of `prop:last-tests`, "Near
the old region"): on a bond of a layer of `{Ω^h_i}` in `Y_h` which is not a boundary bond, the
averages of `U''` are the data of the last stage.  These are the data `D_h` if the bond has an end
in `W_h^{∼1}`; otherwise the bond is one of `T^{(h)}`, where `D_h` is `1` and the data are within
`ϖ` of `1`. -/
theorem bondDeviation_averages_le_of_not_isBoundaryBond (h : hX.LastStageNear hL 𝔫 a a' ϖ V W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (ha : a ≤ K.a₁v)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3))
    (hbS : ¬ C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.boxHalfRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b) :
    bondDeviation (Data.averages 𝔫.cubeTest.hr F i) (ℓ.boxHalfData P X V i) b ≤
      ENNReal.ofReal ϖ := by
  have hl := (hX.mem_layerBonds_or_isBoundaryBond_boxHalfSeq hL 𝔫 hb hbY).resolve_right hbS
  have hbX : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi := mem_inter.2
    ⟨hl, Scales.bondsWithin_mono hX.oldNbhd_oldOrder_three_subset_unionSites hbY⟩
  have e := averages_lastStage_eq hS h.a_nonneg ha h.isRegularData hF hbX
  by_cases hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
  · rw [bondDeviation_congr (e.trans (h.eq_of_mem i hi b hbX hbW))
      (boxHalfData_of_mem hi hbW), bondDeviation_self]
    exact zero_le
  · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
    have hbW' := not_or.1 (mt Scales.mem_bondsMeeting.2 hbW)
    have hbA : b ∈ C.bondsWithin i hi
        (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1) :=
      Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨h₁, hbW'.1⟩, mem_sdiff.2 ⟨h₂, hbW'.2⟩⟩
    obtain rfl := hX.eq_oldOrder_of_mem_layerBonds_stageLocalSeq hL 𝔫 hl hbA
    rw [bondDeviation_congr (W' := 1) e (boxHalfData_of_notMem hi hbW)]
    have hu := (isUnion_cells_oldNbhd_oldOrder (ℓ := ℓ) (X := X) P.toOperationParams 3).sdiff
      (isUnion_cells_oldNbhd_oldOrder (ℓ := ℓ) (X := X) P.toOperationParams 1)
    exact (bondDeviation_le_ofReal_iff_norm_sub_le (W := 1) h.ϖ_nonneg).2
      (h.norm_data_sub_one_le hi b (C.bondCells_subset hi hu
        (Scales.mem_bondsWithin.1 hbA).1 (Scales.mem_bondsWithin.1 hbA).2))

/-- **The averages of `U''` on the boundary bonds** (Core, the proof of `prop:last-tests`, "Near the
old region"): there `D_h` is `1`, and the averages of `U''` are within `C_s B₃ a + ϖ` of `1`, by
`cor:axial-straight` and `eq:layer-h-field`. -/
theorem bondDeviation_averages_le_of_isBoundaryBond (h : hX.LastStageNear hL 𝔫 a a' ϖ V W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v) (hacs : K.B₃ * a ≤ cs)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.boxHalfRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b) :
    bondDeviation (Data.averages 𝔫.cubeTest.hr F i) (ℓ.boxHalfData P X V i) b ≤
      ENNReal.ofReal (Cs * (K.B₃ * a) + ϖ) := by
  rw [bondDeviation_congr (W' := 1) rfl
    (boxHalfData_of_notMem hi (notMem_bondsMeeting_of_isBoundaryBond_boxHalfRim 𝔫 hb))]
  exact bondDeviation_averages_one_le hS h𝔱 hs h.a_nonneg ha h.isRegularData hacs hF h.ϖ_nonneg
    (h.norm_data_sub_one_le _) (hb.mono (inter_subset_left.trans
      (sdiff_subset_sdiff Subset.rfl (oldNbhd_mono (by norm_num)))))

/-- **The function `B`** (Core, the proof of `prop:last-tests`, "Near the old region"): the averages
of `U''` are `e^{iB}` times the data `D_h` on the layers of `{Ω^h_i}` in `Y_h`, with
`‖B‖ ≤ 2 (C_s B₃ a + ϖ)`, and `‖B‖ ≤ 2ϖ` off the boundary bonds. -/
theorem exists_eqOnLayers_expMul (h : hX.LastStageNear hL 𝔫 a a' ϖ V W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v) (hacs : K.B₃ * a ≤ cs)
    (hΔ : Cs * (K.B₃ * a) + ϖ ≤ r)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    ∃ B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace hG,
      (Data.averages 𝔫.cubeTest.hr F).EqOnLayers (ℓ.boxHalfSeq P X 𝔫)
        (ℓ.oldNbhd X (P.oldOrder n) 3) (Data.expMul hG B (ℓ.boxHalfData P X V)) ∧
      (∀ i b, ‖LieSpace.val (B i b)‖ ≤ 2 * (Cs * (K.B₃ * a) + ϖ)) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi,
        ¬ C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
          (ℓ.boxHalfRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b →
            ‖LieSpace.val (B i b)‖ ≤ 2 * ϖ := by
  have hϖ := h.ϖ_nonneg
  have hCs : 0 ≤ Cs * (K.B₃ * a) :=
    mul_nonneg (zero_le_one.trans hs.one_le) (mul_nonneg K.B₃_nonneg h.a_nonneg)
  have hΔ₀ : 0 ≤ Cs * (K.B₃ * a) + ϖ := add_nonneg hCs hϖ
  have hπ := Real.pi_le_four
  have hdev : (Data.averages 𝔫.cubeTest.hr F).DeviationOnLayersLe (ℓ.boxHalfSeq P X 𝔫)
      (ℓ.oldNbhd X (P.oldOrder n) 3) (ℓ.boxHalfData P X V) (Cs * (K.B₃ * a) + ϖ) := by
    intro i hi b hb h₁ h₂
    by_cases hbS : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
        (ℓ.boxHalfRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b
    · exact h.bondDeviation_averages_le_of_isBoundaryBond hS h𝔱 hs ha hacs hF hbS
    · exact (h.bondDeviation_averages_le_of_not_isBoundaryBond hS ha hF hb
        (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩) hbS).trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨B, hEq, hB, hBd, hB₀⟩ := hdev.exists_eqOnLayers_expMul_bondDeviation hr hG hΔ₀ hΔ
  refine ⟨B, hEq, fun i b ↦ (hB i b).trans (by nlinarith), fun i hi b hb hbS ↦ ?_⟩
  by_cases hbY : b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3)
  · have := ENNReal.toReal_le_of_le_ofReal hϖ
      (h.bondDeviation_averages_le_of_not_isBoundaryBond hS ha hF hb hbY hbS)
    refine (hBd i b).trans ((mul_le_mul_of_nonneg_left this (by positivity)).trans ?_)
    nlinarith
  · rw [hB₀ i hi b fun h' ↦ hbY (Scales.mem_bondsWithin.2 h'), map_zero, norm_zero]
    positivity

/-! ### (c) The comparison -/

/-- **`U_{h,1/2}` and `U''` on `Y_h` are a pair of `lem:two-minimisers`(ii), and in `𝔘_{Y_h}(α')`**
(Core, the proof of `prop:last-tests`, "Near the old region"), for the data `D_h` and the averages
of `U''` and the function `B` of `exists_eqOnLayers_expMul`: `b₁ = 2ϖ`, and
`b₂ = 2 (C_s B₃ a + 2ϖ)` on the boundary bonds.  The smallness conditions are those away from the
old region (`MinimiserConstants.IsLastStageSmall`) at `δ = 2ϖ` and `ϑ = 0`. -/
theorem exists_isTwoMinimisersSetting (h : hX.LastStageNear hL 𝔫 a a' ϖ V W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hs : IsAxialStraightConstants hr hG Cs cs) (ha' : a' ≤ K.a₁v)
    (hsm : K.IsLastStageSmall Kd Q eMc Cs cs α' (K.B₃ * a') a (2 * ϖ) 0)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    ∃ B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace hG,
      K.IsTwoMinimisersSetting hr hG eMc Kd (hS.boxHalfSupport hX)
        (ℓ.boxHalfData P X V) (Data.averages 𝔫.cubeTest.hr F)
        (ℓ.boxHalfMinimiser P X 𝔫 V) (SupportField.restrict _ F) B
        (fun i ↦ {b | ∃ hi : i ≤ C.k, C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
          (ℓ.boxHalfRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b})
        (2 * ϖ) (2 * (Cs * (K.B₃ * a) + 2 * ϖ)) ∧
      ℓ.boxHalfMinimiser P X 𝔫 V ∈
        regularFields (ℓ.boxHalfSeq P X 𝔫) (hS.boxHalfSupport hX).sites hG α' ∧
      SupportField.restrict _ F ∈
        regularFields (ℓ.boxHalfSeq P X 𝔫) (hS.boxHalfSupport hX).sites hG α' := by
  have hϖ := h.ϖ_nonneg
  have hcl := hsm.isOperationClass
  have hdev := hsm.deviation_le
  obtain ⟨B, hEq, hB, hB'⟩ := h.exists_eqOnLayers_expMul hS h𝔱 hs hsm.a_le hsm.B₃_mul_le_cs
    (by linarith) hF
  obtain ⟨hU₁, hm₁⟩ := h.isCritical_boxHalfMinimiser hS ha'
  obtain ⟨hU₂, hm₂⟩ := h.isCritical_restrict_lastStage hS hsm.a_le hF
  rw [hS.a₀v_eq] at hU₁ hU₂
  have hΔ₀ := (norm_nonneg _).trans (hB 0 (0, 0))
  -- `a' ≤ B₃ a' ≤ α' ≤ 2 L² α' ≤ ε_⋆`
  have haε : a' ≤ K.εStar Kd eMc := by
    have h₁ := le_mul_of_one_le_left h.a'_nonneg K.one_le_B₃
    have h₂ := hcl.le_εStar
    have h₃ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by
      exact_mod_cast hS.L_eq ▸ (by omega : 1 ≤ C.L))
    have h₄ := le_mul_of_one_le_left hcl.nonneg h₃
    linarith [hsm.α_le, hcl.nonneg]
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  exact ⟨B,
    { fits := hS.fits hS.eMc_eq.ge (by norm_num) _
      eMc_le := hS.eMc_eq.ge
      twentySeven_le := le_rfl
      isCritical_left := hU₁
      isCritical_right := hU₂
      isRegularData := h.isRegularData_boxHalfData.mono haε
      b₁_nonneg := by positivity
      b₂_nonneg := by linarith
      eqOnLayers := hEq
      norm_le_of_notMem := fun i hi b hb hbS ↦ hB' i hi b hb fun h ↦ hbS ⟨hi, h⟩
      norm_le_of_mem := fun i _ b _ _ ↦ (hB i b).trans (by linarith) },
    regularFields_mono hsm.α_le hm₁, regularFields_mono hsm.B₃_mul_le hm₂⟩

/-- **The plaquettes of `U''` and `U_{h,1/2}` near the old region** (Core, `eq:last-tests-near`
without the bounds of the test and of the exponential): for a plaquette `p` of
`W_h^{∼2} \ W_h^{∼1}`,

`| |U''(∂p) - 1| - |U_{h,1/2}(∂p) - 1| | ≤
  10 C_c (2ϖ + 2 e^{-¼ δ₂ M R_h} (C_s B₃ a + 2ϖ)) (a₀/a_h)²`. -/
theorem abs_plaqDev_sub_le (h : hX.LastStageNear hL 𝔫 a a' ϖ V W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (ha' : a' ≤ K.a₁v) (hsm : K.IsLastStageSmall Kd Q eMc Cs cs α' (K.B₃ * a') a (2 * ϖ) 0)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W)
    {p : Site C.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1))
    (E : GField G C.size) :
    |(plaqDev F p : ℝ) - plaqDev ((ℓ.boxHalfMinimiser P X 𝔫 V).extend E) p| ≤
      10 * Q.Cc * (2 * ϖ + Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
        (2 * (Cs * (K.B₃ * a) + 2 * ϖ))) * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2 := by
  obtain ⟨B, hB, h₁, h₂⟩ := h.exists_isTwoMinimisersSetting hS h𝔱 hs ha' hsm hF
  obtain ⟨hp', hpA⟩ := mem_plaquettesIn.1 hp
  have hp₂ := hpA.trans sdiff_subset
  have key := hK.abs_plaqDev_sub_le hB (by linarith [hsm.room]) hsm.isOperationClass h₁ h₂ (p := p)
    (j := P.oldOrder n) (d := C.M * C.R (P.oldOrder n) / 2)
    (mem_plaquettesIn.2 ⟨hp', hp₂.trans (oldNbhd_mono (by norm_num))⟩)
    (fun z hz ↦ ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.mem_iff z _).1
      ((DomainSeq.mem_toDomSeq_Ω _).2 (hX.oldNbhd_two_sdiff_subset_boxHalfSeq_Ω hL 𝔫 (hpA hz))))
    (fun z hz i hi b _ ⟨_, hb⟩ y hy ↦ hX.le_siteDist_bc_boxHalfSeq hL 𝔫 (hp₂ hz) hb hy) E F
  rw [SupportField.extend_restrict, abs_sub_comm] at key
  refine key.trans_eq ?_
  ring_nf

/-- **The plaquettes of `U''` near the old region** (Core, `eq:last-tests-near`, the first
inequality): if the plaquette value of `U_{h,1/2}` in `W_h^{∼2} \ W_h^{∼1}` is at most `β`, then for
a plaquette `p` there

`|U''(∂p) - 1| ≤ (β + 10 C_c (2ϖ + 2 e^{-¼ δ₂ M R_h} (C_s B₃ a + 2ϖ))) (a₀/a_h)²`. -/
theorem plaqDev_le (h : hX.LastStageNear hL 𝔫 a a' ϖ V W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (ha' : a' ≤ K.a₁v) (hsm : K.IsLastStageSmall Kd Q eMc Cs cs α' (K.B₃ * a') a (2 * ϖ) 0)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) {β : ℝ} (hβ : 0 ≤ β)
    (htest : ℓ.boxHalfTest P X 𝔫 V ≤ ENNReal.ofReal β) {p : Site C.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1)) :
    (plaqDev F p : ℝ) ≤
      (β + 10 * Q.Cc * (2 * ϖ + Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
        (2 * (Cs * (K.B₃ * a) + 2 * ϖ)))) * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2 := by
  have key := (abs_sub_le_iff.1 (h.abs_plaqDev_sub_le hS h𝔱 hK hs ha' hsm hF hp F)).1
  have hreg : ℓ.IsBoxHalfRegular P X 𝔫 V := by
    by_contra hn
    rw [boxHalfTest_of_not_isBoxHalfRegular hn, top_le_iff] at htest
    exact ENNReal.ofReal_ne_top htest
  rw [boxHalfTest_of_isBoxHalfRegular hreg] at htest
  have h₀ := C.plaqDev_extend_le_of_plaqTestValue_le (P.oldOrder n)
    (sdiff_subset.trans (oldNbhd_mono (by norm_num))) hβ htest F (x := p.1) (ν := p.2.1)
    (ρ := p.2.2) (mem_plaquettesIn.1 hp).2
  linarith

/-- **`eq:last-tests-near`** (Core, the proof of `prop:last-tests`, "Near the old region"): where
the test `χ_{h,1/2} = χ̄(2 f_{h,1/2}/ε_h)` does not vanish, with `κ_s ≤ ¼`, and the error is at most
`⅛ ε_h`, `|U''(∂p) - 1| ≤ ¾ ε_h (a₀/a_h)²` for the plaquettes `p` of `W_h^{∼2} \ W_h^{∼1}`. -/
theorem plaqDev_le_three_quarters (h : hX.LastStageNear hL 𝔫 a a' ϖ V W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q) (hs : IsAxialStraightConstants hr hG Cs cs)
    (ha' : a' ≤ K.a₁v) (hsm : K.IsLastStageSmall Kd Q eMc Cs cs α' (K.B₃ * a') a (2 * ϖ) 0)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) (hκ₀ : 0 < 𝔫.κs)
    (hκ : 𝔫.κs ≤ 1 / 4) {εh : ℝ} (hε₀ : 0 < εh) (hε : 𝔫.ε (P.oldOrder n) = ENNReal.ofReal εh)
    (htest : softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 V / 𝔫.ε (P.oldOrder n)) ≠ 0)
    (herr : 10 * Q.Cc * (2 * ϖ + Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
      (2 * (Cs * (K.B₃ * a) + 2 * ϖ))) ≤ εh / 8) {p : Site C.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 2 \ ℓ.oldNbhd X (P.oldOrder n) 1)) :
    (plaqDev F p : ℝ) ≤ 3 / 4 * εh * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2 := by
  refine (h.plaqDev_le hS h𝔱 hK hs ha' hsm hF (β := 5 / 8 * εh) (by positivity) ?_ hp).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  exact boxHalfTest_le_of_softChi_ne_zero hκ₀ hκ hε₀ hε htest

end LastStageNear

end Near

end Label.IsSmallOld

end CoreLean.WilsonLoop
