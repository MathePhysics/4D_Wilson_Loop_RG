module

public import CoreLean.WilsonLoop.Core.BoxFactorCovariance
public import CoreLean.WilsonLoop.Core.LabelGaugeCut
public import CoreLean.WilsonLoop.Core.StageAverageGauge
public import CoreLean.WilsonLoop.Core.StageOuterVariables
public import CoreLean.WilsonLoop.Core.StepRegionsTreated

/-!
# The products of the operation `𝐑` are gauge invariant — `lem:stage-invariance`, `lem:r-integrals`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`) puts
into a term the factor `Π^Θ_X` of every treated component, of either class, and `1 - P_X` of every
untreated small and old one.  This file proves that these products are invariant under the gauge
transformations of the fine lattice which act on the new term.

* `P_X` is invariant under the group `𝒢(ℓ)` of a separated label (`Label.gaugeGroup`), and only the
  condition (a) of this group is used, not that `w = 1` near the relic regions.  Its elements are
  constant on the cells of `T^{(j+1)}` where the step `j + 1` could fix the gauge, and in the
  domain `D_j` of a stage this fails in `W_j^{∼5}` only
  (`IsSmallOld.oldNbhd_sdiff_subset_gaugeRegion`), where the average over `𝒢_j` absorbs the
  transformation (`IsSmallOld.stageGaugeAverage_gauge`).
* `Π^Θ_X` is not invariant under `𝒢(ℓ)`, since the gauge fixings `𝗀_j` see the transformations in
  `W_j^{∼5}`.  But only the group of the new label acts on the new term, and its elements are
  constant on the cells of the treated components (`Separated.gaugeGroup_rLabel_apply_centre`).

The outer variables enter by their norms only, which the adjoint action of a gauge transformation
keeps (`Scales.norm_adLatticeForms_apply`).

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.oldNbhd_sdiff_subset_gaugeRegion`:
  `W_j^{∼8} \ W_j^{∼5} ⊆ 𝕋 \ Z'^{∼5}_j`, and `.stageDomain_inter_gaugeRegion`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.operationProduct_gauge`: the products of the operation under
  a gauge transformation which keeps the functions of the stages.
* `CoreLean.WilsonLoop.Label.IsSmallOld.operationAverageProduct_gauge`: `P_X` under `𝒢(ℓ)`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.operationGaugeProduct_gauge_of_rLabel`: `Π^Θ_X` of a
  treated component under the group of the new label.

## References

* Core `def:r-operation`, `lem:r-decomposition`, `lem:r-integrals`, `lem:stage-invariance`,
  `lem:preparatory-geometry`(i), (iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### The domains of the stages and the gauge fixings of the steps -/

namespace Label.IsSmallOld

section Geometry

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- **`W_j^{∼8} \ W_j^{∼5}` lies in the region where the step `j + 1` could fix the gauge** (Core,
`lem:preparatory-geometry`(i), "the cubes of `𝗋_{j+1}` in `W_j^{∼10}` which lie outside `D_2` are
those of `W_j^{∼5}`"), for a separated label.  A cube of `Z'^{∼5}_j` in `W_j^{∼8}` but not in
`W_j^{∼5}` is within `5` of a cube of `Z'_j` which meets a cube of `Z_j` outside `X`; on the way
there is a cube of `W_j^{∼9} \ W_j^{∼8}`, which lies in `X ∩ Ω_{j+1}` and in `Z'^{∼5}_j`. -/
theorem oldNbhd_sdiff_subset_gaugeRegion (h : ℓ.Separated) {j : ℕ} (hhj : P.oldOrder n ≤ j)
    (hj : j < n) : ℓ.oldNbhd X j 8 \ ℓ.oldNbhd X j 5 ⊆ ℓ.gaugeRegion j (hj.trans_le ℓ.ord_le) := by
  intro x hx
  obtain ⟨hx8, hx5⟩ := mem_sdiff.1 hx
  rw [mem_oldNbhd_iff hj] at hx8 hx5
  rw [mem_gaugeRegion, ZpAt, mem_enlargeIter_iff_of_notMem_layer (meet_mono inter_subset_left)
    (fun q hq hq8 ↦ hX.mem_oldCubes_of_mem_meet hhj hj inter_subset_left hq hq8)
    (fun c hc hc' ↦ ?_) hx8]
  · exact hx5
  · -- a cube of `W_j^{∼9} \ W_j^{∼8}` lies in `X ∩ Ω_{j+1}`
    have hcΩ := (mem_inter.1 (hX.sites_subset_inter_Ω hhj hj (enlargeIter_mono_left
      (show 9 ≤ 10 by norm_num) _ (by rwa [enlargeIter_succ])) hc' (centre_mem_sites c))).2
    have := mem_gaugeRegion.1 (h.Ω_succ_subset_gaugeRegion hj hcΩ)
    rwa [cubeOf_centre] at this

/-- **The points of `D_j` which can be gauge-fixed by the step `j + 1` are those outside
`W_j^{∼5}`** (Core, `lem:preparatory-geometry`(iii)). -/
theorem stageDomain_inter_gaugeRegion (h : ℓ.Separated) {j : ℕ} (hhj : P.oldOrder n ≤ j)
    (hj : j < n) :
    ℓ.stageDomain P X j ∩ ℓ.gaugeRegion j (hj.trans_le ℓ.ord_le) =
      ℓ.stageDomain P X j \ ℓ.oldNbhd X j 5 := by
  ext x
  rw [mem_inter, mem_sdiff]
  refine and_congr_right fun hx ↦ ⟨fun hr h5 ↦
    hX.notMem_gaugeRegion_of_mem_oldNbhd hhj le_rfl hj h5 hr, fun h5 ↦
      hX.oldNbhd_sdiff_subset_gaugeRegion h hhj hj
        (mem_sdiff.2 ⟨hX.stageDomain_subset_oldNbhd j hx, h5⟩)⟩

end Geometry

end Label.IsSmallOld

namespace Label.IsSmallOld

/-! ### The products of the operation -/

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}
  [CompactSpace G.carrier] [NeZero N] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
  {ρ : ℝ} {L : ℕ} {K : MinimiserConstants G ρ L} {hr : G.IsLogRadius ρ} {hG : G.LieInput} {eMc : ℕ}
  (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) {w : Site C.size → G.carrier}
  {A A' : (j : ℕ) → Form1 N (C.cellNum j)}
include hS

/-- **The products of the operation under a gauge transformation `w` of the fine lattice** (Core,
`def:r-operation`(i), `lem:stage-invariance`(iii)), constant on the cells of the points of `T^{(n)}`
in `X ∩ Ω_n`, in the setting of `thm:minimiser` for the tests: a product is invariant if its
functions `F_m` of the stages are and depend on the norms of the outer variables only; the outer
variables may be replaced by others of the same norms. -/
theorem operationProduct_gauge
    (hw : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ ℓ.Ω n →
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x)
    {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}
    (hF : ∀ m hm W B, F m hm (W.gauge w) B = F m hm W B) (hFn : ∀ m hm W, DependsOnNorms (F m hm W))
    (hA : ∀ j μ y, ‖A' j μ y‖ = ‖A j μ y‖) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) :
    hX.operationProduct hL 𝔫 F R s (V.gauge w) A' = hX.operationProduct hL 𝔫 F R s V A := by
  have H := hS.stagesMinimal hX hL
  have hV (m : ℕ) : ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge w) m =
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m).gauge w := stageData_gauge V w m
  unfold operationProduct
  refine congrArg₂ _ (congrArg₂ _ (cascadeFunction_gauge (H 0) hw V)
    (prod_congr rfl fun m _ ↦ congrArg₂ _ ?_ ?_)) ?_
  · rw [hV]
    exact stageFactor_gauge (H (m + 1)) _ hw _
  · rw [hV]
    exact (hF _ _ _ _).trans ((hFn _ _ _).eq (hA _))
  · rw [hV]
    exact hX.boxFactor_gauge_of_minimiserSetting hL hS R s _ w

/-- **`P_X` is invariant under the gauge transformations of a separated label** (Core,
`def:r-operation`(i), `lem:r-decomposition`), so also the factor `1 - P_X` of an untreated small
and old component.  Of the two conditions of `Label.gaugeGroup` only (a) is asked: `w` is constant
on the blocks of the points where a step could fix the gauge. -/
theorem operationAverageProduct_gauge (h : ℓ.Separated)
    (hw : ∀ (j : ℕ) (hj : j < n), ∀ x ∈ ℓ.gaugeRegion j (hj.trans_le ℓ.ord_le),
      w ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre
        ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).cubeOf x)) = w x)
    (hA : ∀ j μ y, ‖A' j μ y‖ = ‖A j μ y‖) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) :
    hX.operationAverageProduct hL 𝔫 R s (V.gauge w) A' =
      hX.operationAverageProduct hL 𝔫 R s V A := by
  have hwn : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ ℓ.Ω n →
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x := fun x _ hx ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_le _ |>.trans_lt hX.oldOrder_lt)
    exact hw _ (Nat.lt_succ_self _) x (h.Ω_succ_subset_gaugeRegion (Nat.lt_succ_self _) hx)
  refine hX.operationProduct_gauge hL hS hwn (fun m hm W B ↦ ?_)
    (hX.dependsOnNorms_stageGaugeAverage hL 𝔫) hA R s V
  refine stageGaugeAverage_gauge (hS.stagesMinimal hX hL (m + 1)) hm hwn (fun x hx hx5 ↦ ?_) W B
  have hj := hm.trans_le ℓ.ord_le
  have hx' := hX.oldNbhd_sdiff_subset_gaugeRegion h (Nat.le_add_right _ _) hm
    (mem_sdiff.2 ⟨hX.stageDomain_subset_oldNbhd _ hx, hx5⟩)
  have hc := (((isUnion_gaugeRegion (ℓ := ℓ) _ hj).of_dvd
    (Scales.cells_side_dvd_cells hj.le hj (Nat.le_succ _))).mem_iff_centre x).1 hx'
  have h1 := hw _ hm _ hc
  rw [Scales.cubeOf_centre_cubeOf hj.le hj (Nat.le_succ _)] at h1
  exact h1

/-- **`Π^Θ_X` is invariant under the gauge transformations which are constant on the cells of
`X`** (Core, `def:r-operation`(i), `lem:stage-invariance`(iii)) of the scales `1, …, n`. -/
theorem operationGaugeProduct_gauge
    (hw : ∀ j (hj : j < n), ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      w ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre
        ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).cubeOf x)) = w x)
    (hA : ∀ j μ y, ‖A' j μ y‖ = ‖A j μ y‖) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) :
    hX.operationGaugeProduct hL 𝔫 R s (V.gauge w) A' =
      hX.operationGaugeProduct hL 𝔫 R s V A := by
  have hwn : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ ℓ.Ω n →
      w ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = w x := fun x hxX _ ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_le _ |>.trans_lt hX.oldOrder_lt)
    exact hw _ (Nat.lt_succ_self _) x hxX
  refine hX.operationProduct_gauge hL hS hwn (fun m hm W B ↦ ?_)
    (hX.dependsOnNorms_stageWeight hL 𝔫) hA R s V
  refine stageWeight_gauge (hS.stagesMinimal hX hL (m + 1)) hm hwn (fun x hx ↦ ?_) W B
  have hj := hm.trans_le ℓ.ord_le
  have hxX := hX.oldNbhd_subset_unionSites (Nat.le_add_right _ _) hm (by norm_num)
    (hX.stageDomain_subset_oldNbhd _ hx)
  have hdvd := (Scales.cells_side_dvd_cells hj.le ℓ.ord_le hm.le).trans (C.cells_side_dvd_pi _)
  have hc := (((CubeGrid.isUnion_unionSites _).of_dvd hdvd).mem_iff_centre x).1 hxX
  have h1 := hw _ hm _ hc
  rw [Scales.cubeOf_centre_cubeOf hj.le hj (Nat.le_succ _)] at h1
  exact h1

/-- **`Π^Θ_X` of a treated component is invariant under the gauge transformations of the new
label** (Core, `def:r-operation`(iv), `lem:r-integrals`), for a separated old label. -/
theorem operationGaugeProduct_gauge_of_rLabel (h : ℓ.Separated) (σ : ℓ.RChoice)
    {hLR : 27 < C.L * C.R n} (hσ : X ∈ σ.treated) (hw : w ∈ (ℓ.rLabel σ hLR).gaugeGroup G)
    (hA : ∀ j μ y, ‖A' j μ y‖ = ‖A j μ y‖) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) :
    hX.operationGaugeProduct hL 𝔫 R s (V.gauge w) A' =
      hX.operationGaugeProduct hL 𝔫 R s V A :=
  hX.operationGaugeProduct_gauge hL hS (fun _ hj _ hx ↦
    h.gaugeGroup_rLabel_apply_centre σ hw hj (σ.mem_region.2 ⟨X, hσ, hx⟩)) hA R s V

end Label.IsSmallOld

end WilsonLoop

end CoreLean
