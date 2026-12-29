module

public import CoreLean.WilsonLoop.Core.BoxAverages
public import CoreLean.WilsonLoop.Core.CubeComparison
public import CoreLean.WilsonLoop.Core.DomainPlaquettes
public import CoreLean.WilsonLoop.Core.LabelDataLastStage
public import CoreLean.WilsonLoop.Core.LabelDataRegular
public import CoreLean.WilsonLoop.Core.LastTestsSupports
public import CoreLean.WilsonLoop.Core.TwoAverages

/-!
# The configuration of the last stage away from the old region

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:last-tests`, "Away from the
old region") compares the configuration `U''` of the last stage of a small and old component `X`
with the transform `U^♮_0 = (U^r_0)^{u₀}` of the background of the box, on the support
`Y = X \ W_h^{∼1}` of the sequence `{Ω^Y_i}` of `eq:hole-sequence`: both are minimal there for their
averages, which are regular data, and the averages of `U''` are `e^{iB_Y}` times those of `U^♮_0`.
Here `B_Y` is the field `B'` on `𝐁_0`, small on the boundary bonds near `W_h^{∼1}`, and `0`
elsewhere.  So the two are in the setting of `lem:two-minimisers`(ii).

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.LastStageFields`: the reference field `U^♮_0` for the data
  of the last stage; `CoreLean.WilsonLoop.Label.IsSmallOld.LastStageReference`: the same with
  regular data, which the comparison uses.
* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting.boxHoleSupport`: `Y` as a support for the
  numbers of `thm:minimiser`.

## Main statements

In the namespace `CoreLean.WilsonLoop.Label.IsSmallOld`:

* `isCritical_localMinimiser`: for regular data, the local minimal configuration of every stage is
  critical on `X`, in the axial gauge; that of the last stage is `U''`.

There, for `U''` with regular data alone:

* `averages_lastStage_eq`: its averages on the bonds of its layers.
* `bondDeviation_averages_one_le`: its averages on the boundary bonds near the old region, by
  `cor:axial-straight`.
* `isCritical_restrict_lastStage`, `isRegularData_averages_lastStage`: `U''` on `Y`.

In the namespace `CoreLean.WilsonLoop.Label.IsSmallOld.LastStageReference`:

* `isCritical_restrict`, `isRegularData_averages`: `U^♮_0` on `Y`.
* `averages_lastStage_eq_expChart_mul`, `bondDeviation_averages_le_of_isBoundaryBond`: the averages
  of `U''` against those of `U^♮_0`, on the common bonds of the two sequences and on the boundary
  bonds.
* `exists_isTwoMinimisersSetting`: the setting of `lem:two-minimisers`(ii).

## Implementation notes

* The field `B'` is arbitrary, with `‖B'‖_∞ ≤ δ` on `𝐁_0`.  At `B' = 0` the two configurations
  differ through the boundary bonds only (Core, the proof of `prop:wilson-terms`).
* The structure `LastStageReference` separates the comparison from the construction of the box: it
  is what the Core knows of `U^♮_0` from `prop:box-general` and `prop:box-pair`(iv), and of the data
  `𝖵^{(N)}_X` from `def:label-data`(i) and `lem:label-data-real`.
* The two configurations are given on `X`.  Their averages on the bonds of `Y` do not depend on the
  continuation to the torus, which is arbitrary in the statements.

## References

* Core, `prop:last-tests` ("Away from the old region"), `eq:hole-sequence`,
  `lem:last-tests-supports`, `lem:two-minimisers`, `cor:axial-straight`, `def:label-data`,
  `lem:label-data-real`, `def:box-fluctuation`, `prop:box-pair`, `prop:wilson-terms`.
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

/-! ### `Y` as a support in the setting of `thm:minimiser` -/

/-- **`Y = X \ W_h^{∼1}` as a support of the sequence `{Ω^Y_i}`** (Core,
`lem:last-tests-supports`(i)): in the setting of `thm:minimiser` for the tests, for the numbers
`M₁`, `R₂` of `K` (`Label.IsSmallOld.boxHoleSupport`). -/
def HistoryTests.MinimiserSetting.boxHoleSupport [CompactSpace G.carrier] [NeZero N]
    {C : CubeSystem} {𝔫 : StageNumbers C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) : (hX.boxHoleSeq hL 𝔫).Support K.eM₁ hS.eM₁_le K.R₂ :=
  have h : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by
    rw [hS.eMc_eq]
    exact hS.L_eq ▸ hS.R₂_mul_M₁_le
  hX.boxHoleSupport hL 𝔫 hS.cubeTest_M₁_pos
    (((Nat.pow_le_pow_iff_right C.one_lt_L).1 ((Nat.le_mul_of_pos_left _ K.R₂_pos).trans h)).trans
      ((Nat.le_add_right _ 2).trans 𝔫.eMc_add_two_le)) h

@[simp]
theorem HistoryTests.MinimiserSetting.boxHoleSupport_sites [CompactSpace G.carrier] [NeZero N]
    {C : CubeSystem} {𝔫 : StageNumbers C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) : (hS.boxHoleSupport hX hL).sites =
      (C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ :=
  rfl

/-- A factor `L^{-d}` may be dropped from a bound (Core, the number `ϑ L^{-N}` of
`eq:reference-averages`). -/
theorem Scales.mul_inv_pow_mul_le (S : Scales) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (d : ℕ) :
    x * ((S.L : ℝ) ^ d)⁻¹ * y ≤ x * y :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hx
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast S.L_pos)))) hy

namespace Label.IsSmallOld

/-- `W_h^{∼3} ⊂ Λ_X`. -/
theorem oldNbhd_oldOrder_three_subset_treatedBox {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) :
    ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ ℓ.treatedBox P X :=
  (hX.oldNbhd_subset_oldNbhd le_rfl hX.isActive.oldOrder_lt_baseOrder
    (by have := hX.isActive.baseOrder_add_one_lt; omega) (by norm_num)).trans
      (oldNbhd_mono (Nat.zero_le 4))

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-! ### The bonds between `W_h^{∼1}` and `W_h^{∼3}` -/

section Geometry

/-- **`W_h^{∼3} \ W_h^{∼1} ⊂ Ω^X_h \ Ω^X_{h+1}`** (Core, the proof of
`lem:last-tests-supports`(ii)): there the layer of the sequence of the last stage is `h`. -/
theorem oldNbhd_sdiff_subset_stageLocalSeq_depth_Ω :
    ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 ⊆
      (hX.stageLocalSeq hL 𝔫 P.depth).Ω (P.oldOrder n) \
        (hX.stageLocalSeq hL 𝔫 P.depth).Ω (P.oldOrder n + 1) := by
  intro x hx
  obtain ⟨hx₃, hx₁⟩ := mem_sdiff.1 hx
  refine mem_sdiff.2 ⟨(hX.mem_stageLocalSeq_depth_Ω_iff hL 𝔫 le_rfl hx₃).2 ?_,
    disjoint_left.1 (hX.disjoint_oldNbhd_stageLocalSeq_depth_Ω hL 𝔫) hx₃⟩
  by_contra h
  exact hx₁ (oldNbhd_mono (Nat.zero_le 1) (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
    ⟨hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) hx₃, h⟩)))

/-- **The bonds of `T^{(h)}` between `W_h^{∼1}` and `W_h^{∼3}` are bonds of the layer `h` and of
`𝐁_0`** (Core, the proof of `prop:last-tests`, "Near the old region", "Away from the old
region"). -/
theorem mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff {hh : P.oldOrder n ≤ C.k}
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n))}
    (hb : b ∈ C.bondsWithin (P.oldOrder n) hh
      (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1)) :
    b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds (P.oldOrder n) hh ∧
      b ∈ hX.boxBonds hL (P.oldOrder n) hh := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  have hΩ := hX.oldNbhd_sdiff_subset_stageLocalSeq_depth_Ω hL 𝔫
  have hΛ := hX.oldNbhd_oldOrder_three_subset_treatedBox
  have hl : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds (P.oldOrder n) hh :=
    (DomainSeq.mem_layerBonds _).2
      ⟨.inl (mem_sdiff.1 (hΩ h₁)).1, (mem_sdiff.1 (hΩ h₁)).2, (mem_sdiff.1 (hΩ h₂)).2⟩
  refine ⟨hl, (hX.mem_boxBonds hL).2 ⟨hX.mem_layerBonds_stageSeq_of_mem_treatedBox hL 𝔫 hl
    (Scales.mem_bondsMeeting.2 (.inl (hΛ (mem_sdiff.1 h₁).1))),
    Scales.mem_bondsMeeting.2 (.inl (mem_sdiff.2 ⟨hΛ (mem_sdiff.1 h₁).1, (mem_sdiff.1 h₁).2⟩)),
    fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (mem_sdiff.1 h₁).2 (mem_sdiff.1 h₂).2⟩⟩

end Geometry

/-! ### The configuration of the last stage -/

section LastStage

variable [CompactSpace G.carrier] [NeZero N] {hX hL 𝔫} {a : ℝ} {W : Data G C.toScales}
  {F : GField G C.size} {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {Cs cs : ℝ}

/-- The local minimal configuration of a stage is critical on `X` for its data, and in the axial
gauge (Core, `thm:minimiser`, `lem:label-data-real`); for the last stage it is `U''`. -/
theorem isCritical_localMinimiser {m : ℕ} (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (ha : a ≤ K.a₁v) (hW : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
      (ℓ.componentSupport X) W a) :
    IsCritical 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v W (hX.localMinimiser hL 𝔫 m W) ∧
      (hX.stageLocalSeq hL 𝔫 m).IsAxialGaugeOn (ℓ.componentSupport X) 𝔫.𝔱
        𝔫.cubeTest.hr W (hX.localMinimiser hL 𝔫 m W) := by
  have H := hS.minimiserHyp_stageLocalSeq hX hL m
  have hreg := hW.mono (ha.trans hS.a₁v_eq.ge)
  rw [localMinimiser, H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq]
  exact ⟨H.minimalOrbit.isCritical_of_isMinimal H.a₁v_nonneg le_rfl hreg
    (H.isMinimal_axialMinimiser 𝔫.𝔱 hreg), H.isAxialGaugeOn_axialMinimiser 𝔫.𝔱 hreg⟩

/-- The averages of a continuation of `U''` are the data of the last stage, on the bonds of its
layers in `X ∩ W⁺`. -/
theorem averages_lastStage_eq (hS : 𝔫.MinimiserSetting K hr hG eMc) (ha₀ : 0 ≤ a)
    (ha : a ≤ K.a₁v) (hW : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) W a)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi)
    (hbP : b ∈ C.bondsWithin i hi ℓ.supportPlus) :
    Data.averages 𝔫.cubeTest.hr F i b.1 b.2 = W i b.1 b.2 := by
  obtain ⟨hl, hbX⟩ := mem_inter.1 hb
  obtain ⟨h₁, h₂⟩ := mem_bondsWithin_componentSupport.1 ⟨hbX, hbP⟩
  have H := hS.minimiserHyp_stageLocalSeq hX hL P.depth
  have := H.containsLayerBlocks.averages_extend_eqOnLayers (hr := 𝔫.cubeTest.hr) Subset.rfl
    (SupportField.restrict (ℓ.componentSupport X) F) F W.background
  refine Eq.trans ?_ ((this.layer i hi b hl h₁ h₂).trans ?_)
  · rw [SupportField.extend_restrict]
  · rw [hF, Data.averages_apply_of_le _ _ hi]
    exact (localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha₀ ha hW).2 i hi b
      hl h₁ h₂

/-- **`cor:axial-straight` for `U''` between `W_h^{∼1}` and `W_h^{∼3}`** (Core, the proof of
`prop:last-tests`, "Near the old region", "Away from the old region"): on a union `Y` of blocks of
points of `T^{(h)}` there, the averages of `U''` of a scale `i ≤ h` differ from those of the
straight extension of the data of the layer `h` by at most `C_s B₃ a`. -/
theorem bondDeviation_straightExt_averages_le (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs) (ha₀ : 0 ≤ a)
    (ha : a ≤ K.a₁v) (hW : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) W a) (hacs : K.B₃ * a ≤ cs)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W)
    {hh : P.oldOrder n ≤ C.k} {Y : Finset (Site C.size)}
    (hY : (C.cells (P.oldOrder n) hh).IsUnion Y)
    (hYA : Y ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1) {i : ℕ}
    (hih : i ≤ P.oldOrder n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i (hih.trans hh) Y) :
    bondDeviation (fieldAverage C.toScales 𝔫.cubeTest.hr i (hih.trans hh)
        (straightExt C.toScales (P.oldOrder n) hh (W (P.oldOrder n))))
      (Data.averages 𝔫.cubeTest.hr F i) b ≤ ENNReal.ofReal (Cs * (K.B₃ * a)) := by
  have hax := (isCritical_localMinimiser hS ha hW).2
  have hU := localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha₀ ha hW
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha₀
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have ht : TransportRule.ofRetained C.toScales hr hG .mean = 𝔫.𝔱 := by
    rw [TransportRule.ofRetained_mean]
    exact h𝔱.symm
  have hYX : Y ⊆ ℓ.componentSupport X := fun x hx ↦
    hX.mem_componentSupport_of_notMem_oldNbhd (hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt
      (by norm_num) (mem_sdiff.1 (hYA hx)).1) (mem_sdiff.1 (hYA hx)).2
  have hYΩ := hYA.trans (hX.oldNbhd_sdiff_subset_stageLocalSeq_depth_Ω hL 𝔫)
  -- the averages of `F` are those of the continuation by the data
  have hcells : C.bondCells (hih.trans hh) b ⊆ Y :=
    C.bondCells_subset _ (hY.of_dvd (Scales.cells_side_dvd_cells _ hh hih))
      (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1 hb).2
  have hFe : Data.averages 𝔫.cubeTest.hr F i b.1 b.2 =
      fieldAverage C.toScales 𝔫.cubeTest.hr i (hih.trans hh)
        ((hX.localMinimiser hL 𝔫 P.depth W).extend W.background) b.1 b.2 := by
    rw [Data.averages_apply_of_le _ _ (hih.trans hh)]
    refine fieldAverage_apply_congr_of_bondCells _ _ _ b fun μ x hx hx' ↦ ?_
    have hm : (μ, x) ∈ bondsIn (ℓ.componentSupport X) :=
      mem_bondsIn.2 ⟨hYX (hcells hx), hYX (hcells hx')⟩
    rw [SupportField.extend_of_mem _ _ hm, ← hF]
    rfl
  rw [bondDeviation_congr rfl hFe, ← add_zero (Cs * _)]
  refine hs.bondDeviation_straightExt_le .mean hY hα hacs (fun x μ ρ hx ↦ ?_)
    (fun x hx k hk ↦ ?_) le_rfl (fun e he ↦ ?_) hih hb
  · exact plaqDev_extend_le_of_mem_regularFields _ 𝔫.cubeTest.hG hα hU.1 _ hh
      (hx.trans (subset_inter hYX (hYΩ.trans sdiff_subset)))
  · rw [ht]
    exact hax x k (hk.trans_eq (DomainSeq.mem_sdiff_iff_eq_sc _ |>.1 (hYΩ hx)))
  · obtain ⟨he₁, he₂⟩ := Scales.mem_bondsWithin.1 he
    have hl := (hX.mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff hL 𝔫
      (Scales.bondsWithin_mono hYA he)).1
    rw [bondDeviation_congr rfl (hU.2 _ hh e hl (hYX he₁) (hYX he₂)), bondDeviation_self]
    exact zero_le

/-- **The averages of `U''` on the boundary bonds are near `1`** (Core, the proof of
`prop:last-tests`, "Near the old region", "Away from the old region"): if the data of the layer `h`
are within `ϖ` of `1` between `W_h^{∼1}` and `W_h^{∼3}`, then at a bond of a scale `i < h` with both
ends in the blocks `B^h(c')` of a bond `c'` of `T^{(h)}` there the averages of `U''` are within
`C_s B₃ a + ϖ` of `1`, by `cor:axial-straight`. -/
theorem bondDeviation_averages_one_le (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs) (ha₀ : 0 ≤ a)
    (ha : a ≤ K.a₁v) (hW : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) W a) (hacs : K.B₃ * a ≤ cs)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    (hWϖ : ∀ b : Fin 4 × Site (C.cellNum (P.oldOrder n)),
      C.bondCells ((P.oldOrder_le n).trans ℓ.ord_le) b ⊆
        ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
      ‖((W (P.oldOrder n) b.1 b.2 : GLN) : Mat) - 1‖ ≤ ϖ) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1) hi b) :
    bondDeviation (Data.averages 𝔫.cubeTest.hr F i) 1 b ≤
      ENNReal.ofReal (Cs * (K.B₃ * a) + ϖ) := by
  obtain ⟨hih, c, hcA, hbc⟩ := hb
  have hY := C.isUnion_bondCells ((P.oldOrder_le n).trans ℓ.ord_le) c
  have h₁ := bondDeviation_straightExt_averages_le hS h𝔱 hs ha₀ ha hW hacs hF hY hcA hih.le hbc
  rw [bondDeviation_comm] at h₁
  have h₂ := (bondDeviation_le_ofReal_iff_norm_sub_le (W := 1) hϖ).2
    (norm_fieldAverage_straightExt_sub_one_le 𝔫.cubeTest.hr _ hY hϖ (fun e he ↦
      hWϖ e ((C.bondCells_subset _ hY (Scales.mem_bondsWithin.1 he).1
        (Scales.mem_bondsWithin.1 he).2).trans hcA)) hih.le hbc)
  refine (bondDeviation_le_add _ _ _ b).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg (zero_le_one.trans hs.one_le)
    (mul_nonneg K.B₃_nonneg ha₀)) hϖ]

/-- **`U''` is critical on `Y` for its averages** (Core, the proof of `prop:last-tests`, "Away from
the old region"; `prop:comparison`(i)). -/
theorem isCritical_restrict_lastStage (hS : 𝔫.MinimiserSetting K hr hG eMc) (ha : a ≤ K.a₁v)
    (hW : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) W a)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    IsCritical 𝔫.cubeTest.hr (hX.boxHoleSeq hL 𝔫)
      ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ) 𝔫.cubeTest.hG
      𝔫.cubeTest.a₀v (Data.averages 𝔫.cubeTest.hr F) (SupportField.restrict _ F) :=
  have H := hS.minimiserHyp_stageLocalSeq hX hL P.depth
  have H' := hS.minimiserHyp hS.eMc_eq.ge _ (hS.boxHoleSupport hX hL)
  IsCritical.restrict_averages_of_Ω_subset (hX.boxHoleSeq_Ω_subset hL 𝔫) H.two_mul_L_le
    H'.two_mul_L_le H.hasCollar H'.hasCollar (hX.inter_compl_oldNbhd_subset_componentSupport 1)
    (hF ▸ (isCritical_localMinimiser hS ha hW).1)

/-- **The averages of `U''` are regular on `Y`** with the constant `2 L² B₃ a` (Core, the proof of
`prop:last-tests`, "Away from the old region"; `lem:two-minimisers`(i)). -/
theorem isRegularData_averages_lastStage (hS : 𝔫.MinimiserSetting K hr hG eMc) (ha₀ : 0 ≤ a)
    (ha : a ≤ K.a₁v) (hW : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) W a)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W)
    (hα : (C.L : ℝ) ^ 2 * (K.B₃ * a) ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L) :
    IsRegularData 𝔫.cubeTest.hr (hX.boxHoleSeq hL 𝔫)
      ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)
      (Data.averages 𝔫.cubeTest.hr F) (2 * ((C.L : ℝ) ^ 2 * (K.B₃ * a))) := by
  have H' := hS.minimiserHyp hS.eMc_eq.ge _ (hS.boxHoleSupport hX hL)
  have hU := (localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha₀ ha hW).1
  rw [← hF] at hU
  have hα₀ := mul_nonneg K.B₃_nonneg ha₀
  exact (DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields hα₀ hU).isRegularData_averages
    𝔫.cubeTest.hr H'.two_mul_L_le (hX.boxHoleSeq_Ω_subset hL 𝔫)
      (hX.inter_compl_oldNbhd_subset_componentSupport 1)
    H'.hasCollar hα₀ hα

/-- `U'' ∈ 𝔘_Y(B₃ a)` for the sequence `{Ω^Y_i}` (Core, `eq:operation-class`). -/
theorem restrict_lastStage_mem_regularFields (hS : 𝔫.MinimiserSetting K hr hG eMc) (ha₀ : 0 ≤ a)
    (ha : a ≤ K.a₁v) (hW : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) W a)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    SupportField.restrict
        ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ) F ∈
      regularFields (hX.boxHoleSeq hL 𝔫) _ 𝔫.cubeTest.hG (K.B₃ * a) :=
  DomainSeq.regularFields_subset_of_Ω_subset _ _ (hX.boxHoleSeq_Ω_subset hL 𝔫) _ _ _
    (restrict_mem_regularFields_of_subset (hX.inter_compl_oldNbhd_subset_componentSupport 1)
      (hF ▸ (localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha₀ ha hW).1))

end LastStage

/-! ### The field `B'` on `𝐁_0` as a function on all bonds -/

section LieField

variable (hG : G.LieInput) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)

open scoped Classical in
/-- **The field `B'` on `𝐁_0`, continued by `0`** (Core, the proof of `prop:last-tests`, "Away from
the old region"), with values in `𝔤`: the exponent of the data of the last stage against the
averages of `U^♮_0`, on the bonds with no end in `W_h^{∼1}`. -/
def boxLieField (i : ℕ) (b : Fin 4 × Site (C.cellNum i)) : LieSpace hG :=
  if h : (∃ hi, b ∈ hX.boxBonds hL i hi) ∧ B' i b ∈ G.lie then LieSpace.mk (B' i b) h.2 else 0

variable {hG B'} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

@[simp]
theorem val_boxLieField (hb : b ∈ hX.boxBonds hL i hi) (hB : B' i b ∈ G.lie) :
    LieSpace.val (hX.boxLieField hL hG B' i b) = B' i b := by
  rw [boxLieField, dite_eq_left ⟨⟨hi, hb⟩, hB⟩, LieSpace.val_mk]

@[simp]
theorem boxLieField_of_notMem (hb : b ∉ hX.boxBonds hL i hi) :
    hX.boxLieField hL hG B' i b = 0 :=
  dite_eq_right fun h ↦ hb h.1.2

@[simp]
theorem boxLieField_zero : hX.boxLieField hL hG (fun _ _ ↦ 0) = 0 := by
  funext i b
  rw [boxLieField]
  split_ifs
  · rfl
  · rfl

theorem norm_val_boxLieField_le {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ δ) (i : ℕ)
    (b : Fin 4 × Site (C.cellNum i)) : ‖LieSpace.val (hX.boxLieField hL hG B' i b)‖ ≤ δ := by
  rw [boxLieField]
  split_ifs with h
  · obtain ⟨⟨hi, hb⟩, -⟩ := h
    exact (hB i hi b hb).2
  · rwa [map_zero, norm_zero]

end LieField

/-! ### The reference field -/

section Reference

variable [CompactSpace G.carrier]

/-- **A reference field for the data of the last stage** (Core, the proof of `prop:last-tests`,
"Away from the old region"), for the data `W = 𝖵^{(N)}_X` of the last stage and the field `B'`; the
Core's `U^♮_0 = (U^r_0)^{u₀}`, on the torus by any continuation.  It is critical on `X` for its
averages and the minimal sequence of `X`, and lies in `𝔘_X(α)`; the data `W` are `e^{iB'}` times the
averages of `U^♮_0` on `𝐁_0`, `‖B'‖_∞ ≤ δ`, and are these averages on the other bonds in `X` with no
end in `W_h^{∼1}`; and the averages of `U^♮_0` of the scales `i ≤ h` are within `ϑ` of `1` in
`W_h^{∼3}`.  That the data `W` are regular is not assumed: it follows from these properties and the
data near the old region (`Core/LastStageRegular.lean`). -/
structure LastStageFields (α δ ϑ : ℝ)
    (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ) (W : Data G C.toScales)
    (U₀ : GField G C.size) : Prop where
  /-- `U^♮_0` is critical on `X` for its averages. -/
  isCritical : IsCritical 𝔫.cubeTest.hr
    (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
    ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v
    (Data.averages 𝔫.cubeTest.hr U₀) (SupportField.restrict _ U₀)
  α_nonneg : 0 ≤ α
  /-- `U^♮_0 ∈ 𝔘_X(α)`. -/
  mem_regularFields : SupportField.restrict _ U₀ ∈ regularFields
    (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
    ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG α
  δ_nonneg : 0 ≤ δ
  /-- `B'` has values in `𝔤`, and `‖B'‖_∞ ≤ δ`. -/
  box : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ δ
  /-- The data on `𝐁_0`. -/
  eq_expU_mul : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
    b ∈ hX.boxBonds hL i hi →
    (W i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      expU (Complex.I • B' i b) * Data.averages 𝔫.cubeTest.hr U₀ i b.1 b.2
  /-- The data on the other bonds with no end in `W_h^{∼1}`. -/
  eq_averages : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
    b ∉ hX.boxBonds hL i hi → b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
    W i b.1 b.2 = Data.averages 𝔫.cubeTest.hr U₀ i b.1 b.2
  ϑ_nonneg : 0 ≤ ϑ
  /-- The averages of `U^♮_0` in `W_h^{∼3}`. -/
  norm_averages_sub_one_le : ∀ i (hi : i ≤ C.k), i ≤ P.oldOrder n →
    ∀ b : Fin 4 × Site (C.cellNum i), C.bondCells hi b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 →
    ‖((Data.averages 𝔫.cubeTest.hr U₀ i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϑ

/-- **A reference field for the configuration of the last stage** (Core, the proof of
`prop:last-tests`, "Away from the old region"): the properties of `LastStageFields`, and the data
`W` are regular with the constant `a`, so that the configuration of the last stage is defined. -/
structure LastStageReference (α a δ ϑ : ℝ)
    (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ) (W : Data G C.toScales)
    (U₀ : GField G C.size) : Prop extends hX.LastStageFields hL 𝔫 α δ ϑ B' W U₀ where
  a_nonneg : 0 ≤ a
  /-- The data of the last stage are regular with the constant `a`. -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
    (ℓ.componentSupport X) W a

omit [CompactSpace G.carrier] in
/-- The domains of the last sequence lie in those of the minimal sequence of `X` (Core,
`def:label-data`(i)). -/
theorem stageLocalSeq_depth_Ω_subset_freeSeq_Ω (i : ℕ) :
    (hX.stageLocalSeq hL 𝔫 P.depth).Ω i ⊆
      (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω i := by
  rcases le_or_gt i n with hi | hi
  · exact (hX.stageLocalSeq_depth_Ω_subset hL 𝔫 hi).trans_eq
      (by rw [CubeTestParams.freeSeq, minimalSeq_Ω, minimalΩ_of_le hi])
  · rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_lt hi]
    exact empty_subset _

omit [CompactSpace G.carrier] in
/-- The domains of `{Ω^Y_i}` lie in those of the minimal sequence of `X` (Core,
`lem:last-tests-supports`(i)). -/
theorem boxHoleSeq_Ω_subset_freeSeq_Ω (i : ℕ) :
    (hX.boxHoleSeq hL 𝔫).Ω i ⊆
      (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω i :=
  (hX.boxHoleSeq_Ω_subset hL 𝔫 i).trans (hX.stageLocalSeq_depth_Ω_subset_freeSeq_Ω hL 𝔫 i)

namespace LastStageFields

variable {hX hL 𝔫} {α δ ϑ : ℝ}
  {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {W : Data G C.toScales}
  {U₀ : GField G C.size}

/-- **The averages of `U^♮_0` are regular** with the constant `2 L² α` (Core, the proof of
`prop:last-tests`; `lem:two-minimisers`(i)), for a sequence whose domains lie in those of the
minimal sequence of `X`, on a subset of `X` with the collar of the sequence. -/
theorem isRegularData_averages_of_Ω_subset [NeZero N]
    (h : hX.LastStageFields hL 𝔫 α δ ϑ B' W U₀) {e R : ℕ} {he : e ≤ C.mT}
    {D : DomainSeq C.toScales e he R} (hRM : 2 * C.L ≤ R * C.L ^ e) {Y : Finset (Site C.size)}
    (hY : D.HasCollar Y) (hYX : Y ⊆ (C.pi n ℓ.ord_le).unionSites X)
    (hD : ∀ i, D.Ω i ⊆ (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω i)
    (hα : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L) :
    IsRegularData 𝔫.cubeTest.hr D Y (Data.averages 𝔫.cubeTest.hr U₀)
      (2 * ((C.L : ℝ) ^ 2 * α)) :=
  (DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields h.α_nonneg h.mem_regularFields)
    |>.isRegularData_averages 𝔫.cubeTest.hr hRM hD hYX hY h.α_nonneg hα

/-- The data on `𝐁_0` are `e^{iB'}` times the averages of `U^♮_0`, with `B'` as a function on all
bonds (`boxLieField`). -/
theorem data_eq_expChart_mul (h : hX.LastStageFields hL 𝔫 α δ ϑ B' W U₀) (hG : G.LieInput)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi) (hbB : b ∈ hX.boxBonds hL i hi) :
    W i b.1 b.2 = LieSpace.expChart (hX.boxLieField hL hG B' i b) *
      Data.averages 𝔫.cubeTest.hr U₀ i b.1 b.2 := by
  refine Subtype.ext ((h.eq_expU_mul i hi b hb hbB).trans ?_)
  rw [Subgroup.coe_mul, LieSpace.coe_expChart, hX.val_boxLieField hL hbB (h.box i hi b hbB).1]

/-- The data on `𝐁_0` are within `δ` of the averages of `U^♮_0`. -/
theorem bondDeviation_data_le (h : hX.LastStageFields hL 𝔫 α δ ϑ B' W U₀)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi) (hbB : b ∈ hX.boxBonds hL i hi) :
    bondDeviation (W i) (Data.averages 𝔫.cubeTest.hr U₀ i) b ≤ ENNReal.ofReal δ := by
  have e := h.data_eq_expChart_mul 𝔫.cubeTest.hG hb hbB
  rw [← one_smul ℝ (hX.boxLieField hL _ B' i b)] at e
  refine (bondDeviation_le_of_apply_eq_expChart_mul e).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_one, one_mul]
  exact hX.norm_val_boxLieField_le hL h.δ_nonneg h.box i b

/-- **The data of the layer `h` between `W_h^{∼1}` and `W_h^{∼3}` are near `1`** (Core,
`eq:layer-h-field`): the bonds lie in `𝐁_0`, where the data are `e^{iB'}` times the averages of
`U^♮_0`. -/
theorem norm_data_sub_one_le (h : hX.LastStageFields hL 𝔫 α δ ϑ B' W U₀)
    {hh : P.oldOrder n ≤ C.k} {b : Fin 4 × Site (C.cellNum (P.oldOrder n))}
    (hb : C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1) :
    ‖((W (P.oldOrder n) b.1 b.2 : GLN) : Mat) - 1‖ ≤ δ + ϑ := by
  have hbA := Scales.mem_bondsWithin.2 ⟨hb (C.centre_mem_bondCells_left hh b),
    hb (C.centre_mem_bondCells_right hh b)⟩
  obtain ⟨hl, hbB⟩ := hX.mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff hL 𝔫 hbA
  have h₁ := h.bondDeviation_data_le (mem_inter.2 ⟨hl, Scales.bondsWithin_mono (sdiff_subset.trans
    (hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num))) hbA⟩) hbB
  have h₂ : bondDeviation (Data.averages 𝔫.cubeTest.hr U₀ (P.oldOrder n)) 1 b ≤
      ENNReal.ofReal ϑ :=
    (bondDeviation_le_ofReal_iff_norm_sub_le h.ϑ_nonneg).2
      (h.norm_averages_sub_one_le _ hh le_rfl b (hb.trans sdiff_subset))
  have h₃ := (bondDeviation_le_add _ _ _ b).trans (add_le_add h₁ h₂)
  rw [← ENNReal.ofReal_add h.δ_nonneg h.ϑ_nonneg] at h₃
  exact (bondDeviation_le_ofReal_iff_norm_sub_le (V := W (P.oldOrder n)) (W := 1)
    (add_nonneg h.δ_nonneg h.ϑ_nonneg)).1 h₃

/-- The number `ϑ` may be larger. -/
theorem mono_ϑ (h : hX.LastStageFields hL 𝔫 α δ ϑ B' W U₀) {ϑ' : ℝ} (hϑ : ϑ ≤ ϑ') :
    hX.LastStageFields hL 𝔫 α δ ϑ' B' W U₀ :=
  { h with
    ϑ_nonneg := h.ϑ_nonneg.trans hϑ
    norm_averages_sub_one_le := fun i hi hih b hb ↦
      (h.norm_averages_sub_one_le i hi hih b hb).trans hϑ }

end LastStageFields

namespace LastStageReference

variable [NeZero N] {hX hL 𝔫} {α a δ ϑ : ℝ}
  {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {W : Data G C.toScales}
  {U₀ F : GField G C.size} {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {Cs cs : ℝ}

/-! #### (a) The two configurations are critical on `Y` -/

omit [NeZero N] in
/-- The number `ϑ` may be larger. -/
theorem mono_ϑ (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) {ϑ' : ℝ} (hϑ : ϑ ≤ ϑ') :
    hX.LastStageReference hL 𝔫 α a δ ϑ' B' W U₀ :=
  { h with toLastStageFields := h.toLastStageFields.mono_ϑ hϑ }

/-- **`U^♮_0` is critical on `Y` for its averages** (Core, the proof of `prop:last-tests`, "Away
from the old region"; `prop:comparison`(i)). -/
theorem isCritical_restrict (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) :
    IsCritical 𝔫.cubeTest.hr (hX.boxHoleSeq hL 𝔫)
      ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ) 𝔫.cubeTest.hG
      𝔫.cubeTest.a₀v (Data.averages 𝔫.cubeTest.hr U₀) (SupportField.restrict _ U₀) :=
  have H := hS.minimiserHyp_freeSeq ℓ.ord_le (CubeGrid.isUnion_unionSites X)
  have H' := hS.minimiserHyp hS.eMc_eq.ge _ (hS.boxHoleSupport hX hL)
  h.isCritical.restrict_averages_of_Ω_subset (hX.boxHoleSeq_Ω_subset_freeSeq_Ω hL 𝔫)
    H.two_mul_L_le H'.two_mul_L_le H.hasCollar H'.hasCollar inter_subset_left

/-! #### (b) Their averages are regular on `Y` -/

/-- **The averages of `U^♮_0` are regular on `Y`** with the constant `2 L² α` (Core, the proof of
`prop:last-tests`, "Away from the old region"; `lem:two-minimisers`(i)). -/
theorem isRegularData_averages (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀)
    (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (hα : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L) :
    IsRegularData 𝔫.cubeTest.hr (hX.boxHoleSeq hL 𝔫)
      ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)
      (Data.averages 𝔫.cubeTest.hr U₀) (2 * ((C.L : ℝ) ^ 2 * α)) := by
  have H' := hS.minimiserHyp hS.eMc_eq.ge _ (hS.boxHoleSupport hX hL)
  exact h.isRegularData_averages_of_Ω_subset H'.two_mul_L_le H'.hasCollar inter_subset_left
    (hX.boxHoleSeq_Ω_subset_freeSeq_Ω hL 𝔫) hα

/-! #### (c) The averages of `U''` against those of `U^♮_0` -/

/-- **The averages of `U''` on the bonds of its layers with no end in `W_h^{∼1}`** (Core, the proof
of `prop:last-tests`, "Away from the old region"; `def:label-data`(i)): they are `e^{iB'}` times
those of `U^♮_0`, where `B'` is continued by `0` off `𝐁_0`. -/
theorem averages_lastStage_eq_expChart_mul
    (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (ha : a ≤ K.a₁v) (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi)
    (hbW : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    Data.averages 𝔫.cubeTest.hr F i b.1 b.2 = LieSpace.expChart (hX.boxLieField hL hG B' i b) *
      Data.averages 𝔫.cubeTest.hr U₀ i b.1 b.2 := by
  rw [averages_lastStage_eq hS h.a_nonneg ha h.isRegularData hF hb
    (hX.mem_bondsWithin_supportPlus_of_notMem_oldNbhd (mem_inter.1 hb).2 hbW)]
  by_cases hbB : b ∈ hX.boxBonds hL i hi
  · exact h.data_eq_expChart_mul hG hb hbB
  · rw [hX.boxLieField_of_notMem hL hbB, LieSpace.expChart_zero, one_mul]
    exact h.eq_averages i hi b hb hbB hbW

/-- **The averages of `U''` on the boundary bonds** (Core, the proof of `prop:last-tests`, "Away
from the old region"): at a bond of a scale `i < h` with both ends in the blocks `B^h(c')` of a bond
`c'` of `T^{(h)}` between `W_h^{∼1}` and `W_h^{∼3}`, the averages of `U''` and of `U^♮_0` differ by
at most `C_s B₃ a + δ + 2ϑ`.  By `cor:axial-straight` the former is within `C_s B₃ a` of the average
of the straight extension of the data of the layer `h`, which are within `δ + ϑ` of `1`
(`norm_data_sub_one_le`). -/
theorem bondDeviation_averages_le_of_isBoundaryBond
    (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v)
    (hacs : K.B₃ * a ≤ cs)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1) hi b) :
    bondDeviation (Data.averages 𝔫.cubeTest.hr F i) (Data.averages 𝔫.cubeTest.hr U₀ i) b ≤
      ENNReal.ofReal (Cs * (K.B₃ * a) + δ + 2 * ϑ) := by
  have hδϑ := add_nonneg h.δ_nonneg h.ϑ_nonneg
  have h₁ := bondDeviation_averages_one_le hS h𝔱 hs h.a_nonneg ha h.isRegularData hacs hF hδϑ
    (fun _ ↦ h.norm_data_sub_one_le) hb
  obtain ⟨hih, c, hcA, hbc⟩ := hb
  have hY := C.isUnion_bondCells ((P.oldOrder_le n).trans ℓ.ord_le) c
  have h₃ : bondDeviation 1 (Data.averages 𝔫.cubeTest.hr U₀ i) b ≤ ENNReal.ofReal ϑ := by
    rw [bondDeviation_comm]
    exact (bondDeviation_le_ofReal_iff_norm_sub_le (W := 1) h.ϑ_nonneg).2
      (h.norm_averages_sub_one_le i hi hih.le b ((C.bondCells_subset hi
        (hY.of_dvd (Scales.cells_side_dvd_cells hi _ hih.le)) (Scales.mem_bondsWithin.1 hbc).1
          (Scales.mem_bondsWithin.1 hbc).2).trans
          (hcA.trans sdiff_subset)))
  have hCs : 0 ≤ Cs * (K.B₃ * a) :=
    mul_nonneg (zero_le_one.trans hs.one_le) (mul_nonneg K.B₃_nonneg h.a_nonneg)
  refine (bondDeviation_le_add _ 1 _ b).trans ((add_le_add h₁ h₃).trans_eq ?_)
  rw [← ENNReal.ofReal_add (add_nonneg hCs hδϑ) h.ϑ_nonneg]
  congr 1
  ring

omit [CompactSpace G.carrier] [NeZero N] in
/-- The two cases of a bond of a layer of `{Ω^Y_i}` with both ends in `Y`: a boundary bond near
`W_h^{∼1}`, or a bond of a layer of the sequence of the last stage in `X`, with no end in
`W_h^{∼1}` (`mem_layerBonds_or_isBoundaryBond_boxHoleSeq`). -/
theorem _root_.CoreLean.WilsonLoop.Label.IsSmallOld.mem_stageDataBonds_of_not_isBoundaryBond
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.boxHoleSeq hL 𝔫).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi
      ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ))
    (hbS : ¬ C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b) :
    b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi ∧
      b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
  refine ⟨mem_inter.2 ⟨(hX.mem_layerBonds_or_isBoundaryBond_boxHoleSeq hL 𝔫 hb hbY).resolve_right
    hbS, Scales.bondsWithin_mono inter_subset_left hbY⟩, fun h ↦ ?_⟩
  exact (Scales.mem_bondsMeeting.1 h).elim (mem_compl.1 (mem_inter.1 h₁).2)
    (mem_compl.1 (mem_inter.1 h₂).2)

/-- **The averages of `U''` are near those of `U^♮_0`** on the layers of `{Ω^Y_i}` in `Y` (Core, the
proof of `prop:last-tests`, "Away from the old region"): within `C_s B₃ a + δ + 2ϑ`. -/
theorem deviationOnLayersLe_averages
    (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v)
    (hacs : K.B₃ * a ≤ cs)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    (Data.averages 𝔫.cubeTest.hr F).DeviationOnLayersLe (hX.boxHoleSeq hL 𝔫)
      ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)
      (Data.averages 𝔫.cubeTest.hr U₀) (Cs * (K.B₃ * a) + δ + 2 * ϑ) := by
  have hδ := h.δ_nonneg
  have hϑ := h.ϑ_nonneg
  have hCs : 0 ≤ Cs * (K.B₃ * a) :=
    mul_nonneg (zero_le_one.trans hs.one_le) (mul_nonneg K.B₃_nonneg h.a_nonneg)
  intro i hi b hb h₁ h₂
  by_cases hbS : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b
  · exact h.bondDeviation_averages_le_of_isBoundaryBond hS h𝔱 hs ha hacs hF
      (hbS.mono (inter_subset_left.trans
        (sdiff_subset_sdiff (oldNbhd_mono (by norm_num)) Subset.rfl)))
  · obtain ⟨hbX, hbW⟩ := hX.mem_stageDataBonds_of_not_isBoundaryBond hL 𝔫 hb
      (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩) hbS
    have e := h.averages_lastStage_eq_expChart_mul hS ha hF hbX hbW
    rw [← one_smul ℝ (hX.boxLieField hL hG B' i b)] at e
    refine (bondDeviation_le_of_apply_eq_expChart_mul e).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_one, one_mul]
    exact (hX.norm_val_boxLieField_le hL hδ h.box i b).trans (by linarith)

/-- **The function `B_Y`** (Core, the proof of `prop:last-tests`, "Away from the old region"): the
averages of `U''` are `e^{iB_Y}` times those of `U^♮_0` on the layers of `{Ω^Y_i}` in `Y`, where
`B_Y` is `B'` on `𝐁_0` and `0` elsewhere, off the boundary bonds with their blocks in the part
`boxHoleRim` of `W_h^{∼2} \ W_h^{∼1}`, and `‖B_Y‖ ≤ 2 (C_s B₃ a + δ + 2ϑ)`. -/
theorem exists_eqOnLayers_expMul
    (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v)
    (hacs : K.B₃ * a ≤ cs) (hΔ : Cs * (K.B₃ * a) + δ + 2 * ϑ ≤ r)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    ∃ B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace hG,
      (Data.averages 𝔫.cubeTest.hr F).EqOnLayers (hX.boxHoleSeq hL 𝔫)
        ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ)
        (Data.expMul hG B (Data.averages 𝔫.cubeTest.hr U₀)) ∧
      (∀ i b, ‖LieSpace.val (B i b)‖ ≤ 2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ)) ∧
      ∀ i (hi : i ≤ C.k) b, ¬ C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
        (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b →
          B i b = hX.boxLieField hL hG B' i b := by
  classical
  have hδ := h.δ_nonneg
  have hϑ := h.ϑ_nonneg
  have hCs : 0 ≤ Cs * (K.B₃ * a) :=
    mul_nonneg (zero_le_one.trans hs.one_le) (mul_nonneg K.B₃_nonneg h.a_nonneg)
  have hπ := Real.pi_le_four
  have hΔ₀ : 0 ≤ Cs * (K.B₃ * a) + δ + 2 * ϑ := by positivity
  obtain ⟨B₁, hEq, hB₁, -, -⟩ := (h.deviationOnLayersLe_averages hS h𝔱 hs ha hacs
    hF).exists_eqOnLayers_expMul_bondDeviation hr hG hΔ₀ hΔ
  refine ⟨fun i b ↦ if ∃ hi, C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
      (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b then B₁ i b
        else hX.boxLieField hL hG B' i b, ⟨fun i hi b hb h₁ h₂ ↦ ?_⟩, fun i b ↦ ?_,
    fun i hi b hb ↦ ite_eq_right fun h ↦ hb h.2⟩
  · by_cases hbS : C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
        (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b
    · rw [hEq.layer i hi b hb h₁ h₂, Data.expMul_apply, Data.expMul_apply,
        ite_eq_left ⟨hi, hbS⟩]
    · obtain ⟨hbX, hbW⟩ := hX.mem_stageDataBonds_of_not_isBoundaryBond hL 𝔫 hb
        (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩) hbS
      rw [Data.expMul_apply, ite_eq_right fun h ↦ hbS h.2]
      exact h.averages_lastStage_eq_expChart_mul hS ha hF hbX hbW
  · dsimp only
    split_ifs
    · exact (hB₁ i b).trans (by nlinarith)
    · exact (hX.norm_val_boxLieField_le hL hδ h.box i b).trans (by linarith)

/-- **`U^♮_0` and `U''` on `Y` are a pair of `lem:two-minimisers`(ii)** (Core, the proof of
`prop:last-tests`, "Away from the old region"), for their averages and the function `B_Y`
(`exists_eqOnLayers_expMul`): `‖B_Y‖ ≤ δ` off the set `S₂` of the boundary bonds, where it is `B'`
on `𝐁_0` and `0` elsewhere, and `‖B_Y‖ ≤ 2 (C_s B₃ a + δ + 2ϑ)` on `S₂`.

At `B' = 0` the function `B_Y` vanishes off `S₂` (`boxLieField_zero`), as in the Core's proof of
`prop:wilson-terms`. -/
theorem exists_isTwoMinimisersSetting
    (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v)
    (hacs : K.B₃ * a ≤ cs) (hα : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hαε : 2 * ((C.L : ℝ) ^ 2 * α) ≤ K.εStar Kd eMc) (hΔ : Cs * (K.B₃ * a) + δ + 2 * ϑ ≤ r)
    (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    ∃ B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace hG,
      K.IsTwoMinimisersSetting hr hG eMc Kd (hS.boxHoleSupport hX hL)
        (Data.averages 𝔫.cubeTest.hr U₀) (Data.averages 𝔫.cubeTest.hr F)
        (SupportField.restrict _ U₀) (SupportField.restrict _ F) B
        (fun i ↦ {b | ∃ hi : i ≤ C.k, C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
          (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b})
        δ (2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ)) ∧
      ∀ i (hi : i ≤ C.k) b, ¬ C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
        (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b →
          B i b = hX.boxLieField hL hG B' i b := by
  obtain ⟨B, hEq, hB, hB'⟩ := h.exists_eqOnLayers_expMul hS h𝔱 hs ha hacs hΔ hF
  have hU₀ := h.isCritical_restrict hS
  have hU := isCritical_restrict_lastStage hS ha h.isRegularData hF
  have hreg := (h.isRegularData_averages hS hα).mono hαε
  rw [hS.a₀v_eq] at hU₀ hU
  have hΔ₀ := (norm_nonneg _).trans (hB 0 (0, 0))
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  exact ⟨B,
    { fits := hS.fits hS.eMc_eq.ge (by norm_num) _
      eMc_le := hS.eMc_eq.ge
      twentySeven_le := le_rfl
      isCritical_left := hU₀
      isCritical_right := hU
      isRegularData := hreg
      b₁_nonneg := h.δ_nonneg
      b₂_nonneg := hΔ₀
      eqOnLayers := hEq
      norm_le_of_notMem := fun i hi b _ hbS ↦ by
        rw [hB' i hi b fun h ↦ hbS ⟨hi, h⟩]
        exact hX.norm_val_boxLieField_le hL h.δ_nonneg h.box i b
      norm_le_of_mem := fun _ _ b _ _ ↦ hB _ b }, hB'⟩

end LastStageReference

end Reference

end Label.IsSmallOld

end CoreLean.WilsonLoop
