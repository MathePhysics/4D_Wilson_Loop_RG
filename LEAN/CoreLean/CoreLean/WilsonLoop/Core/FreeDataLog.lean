module

public import CoreLean.RetainedBackgroundFieldStatement
public import CoreLean.WilsonLoop.Core.CubeTestPlaquettes
public import CoreLean.WilsonLoop.Core.FreeDataRegion
public import CoreLean.WilsonLoop.Core.FreeMinimiserRegular
public import CoreLean.WilsonLoop.Core.LayerForest
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.SmallPlaquetteTestCube
public import CoreLean.WilsonLoop.Core.SupportBridge
public import CoreLean.WilsonLoop.GaugeGroup.ExpUnitary
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Logarithms of the free data in the tree gauge

## Main statements

* `CubeSystem.IsFreeDataRegion.exists_pointsIn_support_eq_box_le` counts sites of the
  outer box on the last lattice.
* `CubeSystem.IsFreeDataRegion.isRegularData_freeSeq` proves regularity of the data.
* `CubeSystem.IsFreeDataRegion.norm_freeData_sub_one_le` and
  `CubeSystem.IsFreeDataRegion.exists_freeData_log` give the bounds 300 and 500.

## Implementation notes

The tree is on the points of the support `Z`. The data are read only on retained
rows of this support. The logarithm is extended by zero to every other row.

## References

Core, `prop:free-data`, `lem:free-hessian` (the base), `lem:box-gauges`(i),
`def:support`(ii), `lem:logarithm`(ii)–(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open BlockFormDirichlet SequenceIndex RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {V : GField G (C.cellNum n)} {ε : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace CubeSystem.IsFreeDataRegion

/-- The outer box in `prop:free-data` has at most `100 M R_n` points on each side
on the lattice of order `n` (Core `lem:free-hessian`). -/
theorem exists_pointsIn_support_eq_box_le (h : C.IsFreeDataRegion n hn Z Λ) :
    ∃ (x : Site (C.cellNum n)) (v : Fin 4 → ℕ), (∀ μ, v μ < C.cellNum n) ∧
      (∀ μ, v μ ≤ 100 * C.M * C.R n) ∧ (C.cells n hn).pointsIn Z = Cubes.box x v := by
  have hd := (C.cells_side_dvd_pi hn).trans (C.pi_side_dvd_r hn)
  have hZ := h.isUnion.of_dvd hd
  obtain ⟨x, v, hv, hx⟩ := (hZ.isBox_pointsIn h.isBox).exists_eq_box_of_forall_ne
    (hZ.inShortBox_pointsIn h.inShortBox).exists_forall_ne
  refine ⟨x, v, hv, fun μ ↦ ?_, hx⟩
  obtain ⟨_, c, hc⟩ := h.inCube
  obtain ⟨a, ha⟩ := CubeGrid.exists_refine_box_eq hd c (fun _ ↦ 100)
  have hs := CubeGrid.pointsIn_mono (c := C.cells n hn) hc
  rw [hx, CubeGrid.pointsIn_unionSites hd, ha] at hs
  have hne := hZ.pointsIn_nonempty (h.nonempty.mono h.subset)
  rw [hx] at hne
  have hcard := card_le_card (Cubes.arc_subset_of_box_subset hne hs μ)
  rw [Cubes.card_arc, Cubes.card_arc, min_eq_left (hv μ).le, C.r_side hn,
    Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos n)] at hcard
  exact (hcard.trans (min_le_left _ _)).trans_eq (by ring)

/-- The margin between `Λ` and the complement of `Z` in Core `prop:free-data` puts a
plaquette based in `Λ` inside `Z`. In particular its plaquette bound is nonnegative. -/
theorem plaqSmallOn_nonneg (h : C.IsFreeDataRegion n hn Z Λ)
    (hV : C.PlaqSmallOn n hn Z ε V) : 0 ≤ ε := by
  obtain ⟨y, hy⟩ := (h.isUnion_box.of_dvd (C.cells_side_dvd_pi hn)).pointsIn_nonempty h.nonempty
  have h01 : (0 : Fin 4) < 1 := by norm_num
  refine (plaqDev V (y, 0, 1)).coe_nonneg.trans
    (Scales.plaqSmallOn_iff.mp hV (y, 0, 1) h01 fun x hx ↦ ?_)
  have hM : 0 < C.M := pow_pos C.L_pos _
  exact h.distGE.symm.mem_of_dinf_le (Nat.mul_pos hM (pow_pos C.L_pos n))
    (CubeGrid.mem_pointsIn.mp hy)
    ((DomainSeq.dinf_le_of_mem_plaqCornerSites h01.ne hx
      (DomainSeq.centre_mem_plaqCornerSites hn y 0 1).1).trans (Nat.le_mul_of_pos_left _ hM))

end CubeSystem.IsFreeDataRegion

variable [CompactSpace G.carrier]

/-- On a bond in a union of cells, a straight average is the identity or a value
on a bond in that union (Core `def:cube-minimiser`, `lem:free-hessian`). -/
theorem norm_cubeData_sub_one_le {r d : ℝ} (hr : G.IsLogRadius r) (hd : 0 ≤ d)
    (hZ : (C.cells n hn).IsUnion Z)
    (hV : ∀ b ∈ bondsIn ((C.cells n hn).pointsIn Z), ‖((V b.1 b.2 : Matˣ) : Mat) - 1‖ ≤ d)
    {j : ℕ} (hj : j ≤ n) (b : Fin 4 × Site (C.cellNum j))
    (hx : (C.cells j (hj.trans hn)).centre b.2 ∈ Z)
    (hy : (C.cells j (hj.trans hn)).centre (b.2 + unit _ b.1) ∈ Z) :
    ‖((cubeData C hr n hn V j b.1 b.2 : Matˣ) : Mat) - 1‖ ≤ d := by
  let g := C.cellsOn hj hn
  have hm (x) (hx : (C.cells j (hj.trans hn)).centre x ∈ Z) :
      g.cubeOf x ∈ (C.cells n hn).pointsIn Z := by
    rw [Scales.cubeOf_cellsOn_eq_cubeOf_centre hj hn x]
    exact CubeGrid.mem_pointsIn.mpr (hZ _ hx (CubeGrid.centre_mem_sites _))
  rw [cubeData_eq_gridExt C hr hn V hj]
  by_cases he : g.cubeOf b.2 = g.cubeOf (b.2 + unit _ b.1)
  · rw [gridExt_of_eq g V he]
    simpa using hd
  rw [gridExt_of_ne g V he]
  exact hV (b.1, g.cubeOf b.2) (mem_bondsIn.mpr
    ⟨hm _ hx, (g.cubeOf_add_unit b.2 b.1 |>.resolve_left (Ne.symm he)) ▸ hm _ hy⟩)

namespace CubeSystem.IsFreeDataRegion

variable (h : C.IsFreeDataRegion n hn Z Λ) (P : CubeTestParams C G)

include h

/-- The data at the free minimiser are regular with the plaquette constant of
`V` (Core `lem:free-hessian`, the base). No tree gauge is needed. -/
theorem isRegularData_freeSeq (hV : C.PlaqSmallOn n hn Z ε V) :
    IsRegularData P.hr (P.freeSeq n hn Z) Z (cubeData C P.hr n hn V) ε :=
  P.isRegularData_cubeData_freeSeq hV (h.plaqSmallOn_nonneg hV)
    (h.isUnion.of_dvd ((C.cells_side_dvd_pi hn).trans (C.pi_side_dvd_r hn)))

local notation "D" => P.freeSeq n hn Z

/-- **The data in the tree gauge** (Core `lem:free-hessian`, `lem:box-gauges`(i)).
Every support row is within `300 √N M R_n ε` of the identity. -/
theorem norm_freeData_sub_one_le (hV : C.PlaqSmallOn n hn Z ε V)
    (ht : ∀ b ∈ axialTree ((C.cells n hn).pointsIn Z), V b.1 b.2 = 1)
    (c : LBond (D).toSeqDom) (hc : c ∈ retainedLayerBonds (D).toSeqDom
      ((D).toSeqDom.ef '' ((D).toSeqDom.ef ⁻¹' C.toTorus Z))) :
    ‖((cubeData C P.hr n hn V).toLayer D c : Mat) - 1‖ ≤
      300 * Real.sqrt N * C.M * C.R n * ε := by
  have hε := h.plaqSmallOn_nonneg hV
  have hZ := h.isUnion.of_dvd ((C.cells_side_dvd_pi hn).trans (C.pi_side_dvd_r hn))
  obtain ⟨⟨j, b, hj⟩, rfl⟩ := (D).layerBondEquiv.surjective c
  rw [(D).ef_preimage_toTorus, DomainSeq.layerBondEquiv_apply,
    DomainSeq.toLBond_mem_retainedLayerBonds_iff] at hc
  rw [DomainSeq.layerBondEquiv_apply, Data.toLayer_toLBond]
  have hjn : j.val ≤ n := by
    rcases ((D).mem_layerBonds.mp hj).1 with h₁ | h₂
    · exact DomainSeq.le_of_mem_Ω (P.freeSeq_Ω_succ n hn Z) h₁
    · exact DomainSeq.le_of_mem_Ω (P.freeSeq_Ω_succ n hn Z) h₂
  refine norm_cubeData_sub_one_le P.hr (by positivity) hZ (V := V) ?_ hjn b hc.1 hc.2
  obtain ⟨x, v, hv, hvM, he⟩ := h.exists_pointsIn_support_eq_box_le
  unfold Scales.PlaqSmallOn at hV
  rw [he] at hV ht ⊢
  intro b hb
  refine (GField.norm_sub_one_le_of_eq_one_on_axialTree hv hvM hε hV ht hb).trans_eq ?_
  push_cast
  ring

/-- **The real logarithm of the data** (Core `lem:free-hessian`,
`lem:logarithm`(ii)–(iii)). Use the logarithm radius in `eq:free-hessian-smallness`
and extend the logarithm by zero off the support rows. -/
theorem exists_freeData_log (hV : C.PlaqSmallOn n hn Z ε V)
    (ht : ∀ b ∈ axialTree ((C.cells n hn).pointsIn Z), V b.1 b.2 = 1)
    (hr : 500 * Real.sqrt N * C.M * C.R n * ε ≤ P.r) :
    ∃ B : LBond (D).toSeqDom → Mat, (∀ c, B c ∈ G.lie) ∧
      ‖B‖ ≤ 500 * Real.sqrt N * C.M * C.R n * ε ∧
      ∀ c ∈ retainedLayerBonds (D).toSeqDom ((D).toSeqDom.ef '' ((D).toSeqDom.ef ⁻¹' C.toTorus Z)),
        retainedBackgroundMovedData 1 B c = (cubeData C P.hr n hn V).toLayer D c := by
  classical
  have hε := h.plaqSmallOn_nonneg hV
  let Y := cubeData C P.hr n hn V
  let E := retainedLayerBonds (D).toSeqDom ((D).toSeqDom.ef '' ((D).toSeqDom.ef ⁻¹' C.toTorus Z))
  let d := Real.sqrt N * C.M * C.R n * ε
  have hd : 0 ≤ d := by unfold d; positivity
  have h500 : 500 * Real.sqrt N * C.M * C.R n * ε = 500 * d := by unfold d; ring
  rw [h500] at hr ⊢
  have hb (c) (hc : c ∈ E) : ‖(Y.toLayer D c : Mat) - 1‖ ≤ 300 * d :=
    (h.norm_freeData_sub_one_le P hV ht c hc).trans_eq (by unfold d; ring)
  let B := E.indicator (fun c ↦ (1 / Complex.I : ℂ) • LogM (Y.toLayer D c : Mat))
  have hs (c) (hc : c ∈ E) := (hb c hc).trans (show 300 * d ≤ P.r by linarith)
  refine ⟨B, fun c ↦ ?_, (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 500 * d)).mpr
    (fun c ↦ ?_), fun c hc ↦ ?_⟩
  · by_cases hc : c ∈ E
    · rw [show B c = _ from Set.indicator_of_mem hc _]
      exact P.hr.smul_logM_mem_lie (Y.toLayer_mem D c) (hs c hc)
    rw [show B c = 0 from Set.indicator_of_notMem hc _]
    exact G.zero_mem_lie
  · by_cases hc : c ∈ E
    · rw [show B c = _ from Set.indicator_of_mem hc _]
      refine (P.hr.norm_smul_logM_le (Y.toLayer_mem D c) (hs c hc)).trans ?_
      exact (mul_le_mul_of_nonneg_left (hb c hc) (by positivity : 0 ≤ Real.pi / 2)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hd])
    rw [show B c = 0 from Set.indicator_of_notMem hc _, norm_zero]
    positivity
  · rw [retainedBackgroundMovedData, show B c = _ from Set.indicator_of_mem hc _,
      expU_I_smul_logM ((hs c hc).trans_lt P.hr.lt_one), Pi.one_apply, mul_one]

end CubeSystem.IsFreeDataRegion

end CoreLean.WilsonLoop
