module

public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.FreeDataLog

/-!
# Variations of the free data as rows of the data on the layers

The data of the minimal sequence of `Z` of the order `n` are the averages `M^j(Q^{s*}_n V)` of the
straight extension of one field `V` on `T^{(n)}` (`cubeData`). On the layer `j ≤ n` such an average
is `V` at the bonds between two cells of `T^{(n)}` and `1` at the bonds inside a cell. So a
variation `e^{iB}V` of the field, `B` on the bonds of `T^{(n)}`, is the variation of the data by the
rows `B̂` which are `B` at the bonds between two cells and `0` inside a cell. This is how Core
`lem:data-action`, which is about variations of the data, applies to `prop:free-data`.

## Main definitions

* `DomainSeq.straightRows D n hn`: the rows `B̂` of `B`, a complex linear map.

## Main statements

* `DomainSeq.norm_straightRows_le`: `‖B̂‖ ≤ ‖B‖` for the supremum norms.
* `retainedBackgroundMovedData_straightRows`: the data of `e^{iB}V` are those of `V` moved by `B̂`.
* `DomainSeq.straightRows_eq_zero_of_ne`: a field on one bond of the layer `n` has one row.
* `DomainSeq.straightRows_val_eq_layerRows`: for `B` with values in `𝔤` on the bonds which meet
  `Ω_n`, the rows are those of `B` on the layer `n` (`DomainSeq.layerRows`).

## References

Core, `prop:free-data` ("The function"), `lem:data-action`, `def:cube-minimiser`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks RetainedVariational SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
  (n : ℕ) (hn : n ≤ S.k)

/-- The cell of `T^{(n)}` in which the first end of a bond of the layers lies. -/
def lbondCell (c : LBond D.toSeqDom) : Site (S.cellNum n) :=
  (S.cells n hn).cubeOf ((S.cells c.scale c.2.1).centre (D.lbondSite c))

/-- A bond of the layers lies between two cells of `T^{(n)}`. -/
def IsCrossing (c : LBond D.toSeqDom) : Prop :=
  D.lbondCell n hn c ≠
    (S.cells n hn).cubeOf ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2))

open Classical in
/-- **The rows `B̂` of a field `B` on the bonds of `T^{(n)}`** (Core `prop:free-data`, "The
function"): the value of `B` at the bonds of the layers between two cells of `T^{(n)}`, and `0` at
the bonds inside a cell. -/
def straightRows : (Fin 4 × Site (S.cellNum n) → Mat) →L[ℂ] (LBond D.toSeqDom → Mat) :=
  .pi fun c ↦ if D.IsCrossing n hn c then .proj (c.1.2.2, D.lbondCell n hn c) else 0

variable {D n hn} {B : Fin 4 × Site (S.cellNum n) → Matrix (Fin N) (Fin N) ℂ}
  {c : LBond D.toSeqDom}

theorem straightRows_of_isCrossing (h : D.IsCrossing n hn c) :
    D.straightRows n hn B c = B (c.1.2.2, D.lbondCell n hn c) := by
  simp [straightRows, h]

theorem straightRows_of_not_isCrossing (h : ¬D.IsCrossing n hn c) :
    D.straightRows n hn B c = 0 := by
  simp [straightRows, h]

/-- `B̂` takes its values in every set which contains `0` and the values of `B`. -/
theorem straightRows_mem {s : Set Mat} (h0 : 0 ∈ s) (hB : ∀ b, B b ∈ s) (c : LBond D.toSeqDom) :
    D.straightRows n hn B c ∈ s := by
  by_cases h : D.IsCrossing n hn c
  · rw [straightRows_of_isCrossing h]
    exact hB _
  · rwa [straightRows_of_not_isCrossing h]

variable (D n hn B) in
/-- `‖B̂‖ ≤ ‖B‖` for the supremum norms. -/
theorem norm_straightRows_le : ‖D.straightRows n hn B‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c ↦ by
    by_cases h : D.IsCrossing n hn c
    · rw [straightRows_of_isCrossing h]
      exact norm_le_pi_norm B _
    · rw [straightRows_of_not_isCrossing h, norm_zero]
      exact norm_nonneg _

/-- The bonds of the layer `n` lie between two cells of `T^{(n)}`, and their cell is their first
end. -/
theorem lbondCell_toLBond {b : Fin 4 × Site (S.cellNum n)} (hb : b ∈ D.layerBonds n hn) :
    D.lbondCell n hn (D.toLBond hn b hb) = b.2 ∧ D.IsCrossing n hn (D.toLBond hn b hb) := by
  have hc (y : Site (S.cellNum n)) : (S.cells n hn).cubeOf ((S.cells n hn).centre y) = y :=
    CubeGrid.cubeOf_centre (g := S.cells n hn) y
  have hs : D.lbondCell n hn (D.toLBond hn b hb) = b.2 := by
    rw [lbondCell, lbondSite_toLBond]
    exact hc _
  refine ⟨hs, ?_⟩
  rw [IsCrossing, hs, lbondSite_toLBond]
  exact fun h ↦ add_unit_ne (S.two_le_cellNum _) b.2 b.1 (h.trans (hc _)).symm

/-- On the layer `n` the rows are the field. -/
theorem straightRows_toLBond (B : Fin 4 × Site (S.cellNum n) → Mat)
    {b : Fin 4 × Site (S.cellNum n)} (hb : b ∈ D.layerBonds n hn) :
    D.straightRows n hn B (D.toLBond hn b hb) = B b := by
  rw [straightRows_of_isCrossing (lbondCell_toLBond hb).2, (lbondCell_toLBond hb).1]
  rfl

/-- A bond of the layer `j ≤ n` lies between two cells of `T^{(n)}` if its ends lie in different
cubes of the grid of the straight extensions to `T^{(j)}` (`Scales.cellsOn`). -/
theorem isCrossing_iff (hcn : c.scale ≤ n) :
    D.IsCrossing n hn c ↔ (S.cellsOn hcn hn).cubeOf (D.lbondSite c) ≠
      (S.cellsOn hcn hn).cubeOf (D.lbondSite c + unit _ c.1.2.2) :=
  not_congr ⟨fun h ↦ (S.cubeOf_cellsOn_eq_cubeOf_centre hcn hn _).trans (h.trans (S.cubeOf_cellsOn_eq_cubeOf_centre hcn hn _).symm),
    fun h ↦ (S.cubeOf_cellsOn_eq_cubeOf_centre hcn hn _).symm.trans (h.trans (S.cubeOf_cellsOn_eq_cubeOf_centre hcn hn _))⟩

/-- The second end of a bond between two cells lies in the next cell. -/
theorem IsCrossing.cubeOf_add_unit (h : D.IsCrossing n hn c) (hcn : c.scale ≤ n) :
    (S.cells n hn).cubeOf ((S.cells c.scale c.2.1).centre (D.lbondSite c + unit _ c.1.2.2)) =
      D.lbondCell n hn c + unit _ c.1.2.2 := by
  have h₁ := (S.cellsOn hcn hn).cubeOf_add_unit (D.lbondSite c) c.1.2.2
  rw [Scales.cubeOf_cellsOn_eq_cubeOf_centre, Scales.cubeOf_cellsOn_eq_cubeOf_centre] at h₁
  exact h₁.resolve_left (Ne.symm h)

/-- **A field on the bonds which meet `Ω_n` has no rows on the lower layers**: a bond of the layer
`j < n` has no end in `Ω_{j+1} ⊇ Ω_n`, which is a union of cells of `T^{(n)}`. -/
theorem straightRows_eq_zero_of_scale_lt (hB : ∀ b ∉ S.bondsMeeting n hn (D.Ω n), B b = 0)
    (hc : c.scale < n) : D.straightRows n hn B c = 0 := by
  by_cases h : D.IsCrossing n hn c
  · rw [straightRows_of_isCrossing h]
    refine hB _ fun hb ↦ ?_
    have hl := (D.mem_layerBonds.1 (D.mem_layerBonds_lbondSite c)).2
    have hU := D.isUnion_cells hn
    rcases Scales.mem_bondsMeeting.1 hb with h₁ | h₁
    · exact hl.1 (D.Ω_anti hc ((hU.mem_iff_centre _).2 h₁))
    · refine hl.2 (D.Ω_anti hc ((hU.mem_iff_centre _).2 ?_))
      rwa [h.cubeOf_add_unit hc.le]
  · exact straightRows_of_not_isCrossing h

/-- The scales of the bonds of the layers of a sequence with `Ω_{n+1} = ∅` are at most `n`. -/
theorem scale_le_of_Ω_succ (hΩ : D.Ω (n + 1) = ∅) (c : LBond D.toSeqDom) : c.scale ≤ n :=
  (D.mem_layerBonds.1 (D.mem_layerBonds_lbondSite c)).1.elim (le_of_mem_Ω hΩ) (le_of_mem_Ω hΩ)

/-- **A field on one bond of the layer `n` has one row**, for a sequence which ends at the order
`n`. -/
theorem straightRows_eq_zero_of_ne (hΩ : D.Ω (n + 1) = ∅) {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∈ D.layerBonds n hn) (hB : ∀ b' ≠ b, B b' = 0) (hc : c ≠ D.toLBond hn b hb) :
    D.straightRows n hn B c = 0 := by
  rcases (D.scale_le_of_Ω_succ hΩ c).lt_or_eq with hd | hd
  · exact straightRows_eq_zero_of_scale_lt (fun b' hb' ↦ hB b' fun e ↦
      hb' (e ▸ Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1)) hd
  · obtain ⟨⟨j, b', hb'⟩, rfl⟩ := D.layerBondEquiv.surjective c
    obtain rfl : j.val = n := hd
    refine (straightRows_toLBond B hb').trans (hB b' ?_)
    rintro rfl
    exact hc rfl

/-- The norm of the rows of a field on one bond of the layer `n`. -/
theorem norm_straightRows_of_forall_ne {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∈ D.layerBonds n hn) (hB : ∀ b' ≠ b, B b' = 0) :
    ‖D.straightRows n hn B‖ = ‖B b‖ := by
  refine le_antisymm ((D.norm_straightRows_le n hn B).trans
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b' ↦ ?_)) ?_
  · obtain rfl | h := eq_or_ne b' b
    · exact le_rfl
    · rw [hB b' h, norm_zero]
      exact norm_nonneg _
  · rw [← straightRows_toLBond B hb]
    exact norm_le_pi_norm _ _

/-- **The rows of a field of `𝔤` on the bonds which meet `Ω_n`** are its rows on the layer `n`
(`layerRows`). -/
theorem straightRows_val_eq_layerRows {hG : G.LieInput} (hΩ : D.Ω (n + 1) = ∅)
    {δ : Fin 4 × Site (S.cellNum n) → LieSpace hG}
    (hδ : ∀ b ∉ S.bondsMeeting n hn (D.Ω n), δ b = 0) :
    D.straightRows n hn (fun b ↦ LieSpace.val (δ b)) = D.layerRows hG n δ := by
  funext c
  rw [layerRows_apply, lieRows_apply]
  rcases (D.scale_le_of_Ω_succ hΩ c).lt_or_eq with hc | hc
  · rw [straightRows_eq_zero_of_scale_lt (fun b hb ↦ by rw [hδ b hb, map_zero]) hc,
      Pi.single_eq_of_ne hc.ne, Pi.zero_apply, map_zero]
  · obtain ⟨⟨j, b, hb⟩, rfl⟩ := D.layerBondEquiv.surjective c
    obtain rfl : j.val = n := hc
    rw [layerBondEquiv_apply, straightRows_toLBond, ← lieRows_apply, lieRows_toLBond,
      Pi.single_eq_same]

end DomainSeq

/-! ### The data of `e^{iB}V` -/

section Data

variable [CompactSpace G.carrier] {C : CubeSystem} {r : ℝ} (hr : G.IsLogRadius r) {e : ℕ}
  {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R} {n : ℕ} {hn : n ≤ C.k}

/-- The datum of `V` at a bond between two cells of `T^{(n)}` is the value of `V` there. -/
theorem toLayer_cubeData_of_isCrossing (V : GField G (C.cellNum n)) {c : LBond D.toSeqDom}
    (hc : c.scale ≤ n) (h : D.IsCrossing n hn c) :
    (cubeData C hr n hn V).toLayer D c = V c.1.2.2 (D.lbondCell n hn c) :=
  congrArg Subtype.val (((congrFun (congrFun (cubeData_eq_gridExt C hr hn V hc) _) _).trans
    (gridExt_of_ne _ _ ((DomainSeq.isCrossing_iff hc).1 h))).trans
      (congrArg (V _) (Scales.cubeOf_cellsOn_eq_cubeOf_centre hc hn _)))

/-- The datum of `V` at a bond inside a cell of `T^{(n)}` is `1`. -/
theorem toLayer_cubeData_of_not_isCrossing (V : GField G (C.cellNum n)) {c : LBond D.toSeqDom}
    (hc : c.scale ≤ n) (h : ¬D.IsCrossing n hn c) : (cubeData C hr n hn V).toLayer D c = 1 :=
  congrArg Subtype.val ((congrFun (congrFun (cubeData_eq_gridExt C hr hn V hc) _) _).trans
    (gridExt_of_eq _ _ (not_ne_iff.1 fun h' ↦ h ((DomainSeq.isCrossing_iff hc).2 h'))))

/-- **The data of `e^{iB}V` are the data of `V` moved by the rows of `B`** (Core `prop:free-data`,
"The function"; `lem:data-action`: `V_{B̂}(c) = e^{iB̂(c)}V₀(c)`). -/
theorem retainedBackgroundMovedData_straightRows (hΩ : D.Ω (n + 1) = ∅)
    {V V' : GField G (C.cellNum n)} {B : Fin 4 × Site (C.cellNum n) → Mat}
    (h : ∀ b, (V' b.1 b.2 : Matˣ) = expU (Complex.I • B b) * V b.1 b.2) :
    retainedBackgroundMovedData ((cubeData C hr n hn V).toLayer D) (D.straightRows n hn B) =
      (cubeData C hr n hn V').toLayer D := by
  funext c
  have hc := D.scale_le_of_Ω_succ hΩ c
  rw [retainedBackgroundMovedData]
  by_cases hx : D.IsCrossing n hn c
  · rw [toLayer_cubeData_of_isCrossing hr _ hc hx, toLayer_cubeData_of_isCrossing hr _ hc hx,
      DomainSeq.straightRows_of_isCrossing hx]
    exact (h (_, _)).symm
  · rw [toLayer_cubeData_of_not_isCrossing hr _ hc hx,
      toLayer_cubeData_of_not_isCrossing hr _ hc hx, DomainSeq.straightRows_of_not_isCrossing hx]
    simp

end Data

end CoreLean.WilsonLoop
