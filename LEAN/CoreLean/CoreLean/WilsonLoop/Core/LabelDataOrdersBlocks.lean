module

public import CoreLean.WilsonLoop.Core.BoundaryBonds
public import CoreLean.WilsonLoop.Core.JacobianLevelTerm
public import CoreLean.WilsonLoop.Core.LabelDataReal

/-!
# The blocks of a stage in the far part of a component

## Main statements

* `Label.IsSmallOld.mem_oldFarSites_of_dinf_le`: the points of `X` within `2 a_{j+1}` of `D_j` lie
  in `𝖷_⋆`.
* `Label.IsSmallOld.stageDomain_subset_oldFarSites` puts the gauge blocks in `𝖷_⋆`.
* `Label.IsSmallOld.bondCells_subset_oldFarSites_of_mem_stageCoarseBonds` includes the
  neighbouring block even when only one end of the coarse bond lies in `D_j`.

## References

Core `lem:label-data-real`(ii), the induction step for (i), and `cor:label-data-orders`(iii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks Cubes

/-- A point of `D_j`, `h ≤ j`, lies outside `Z''_{j+1}` (Core, `def:successive-sequences`). -/
theorem Label.notMem_reducedRegion_succ_of_mem_stageDomain {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {j : ℕ}
    (hj : P.oldOrder n ≤ j) {x : Site C.size} (hx : x ∈ ℓ.stageDomain P X j) :
    x ∉ ℓ.reducedRegion P X (j + 1) :=
  (Label.mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_succ_of_le hj) (mem_inter.1 hx).1).1
    (mem_sdiff.1 (mem_inter.1 hx).2).1

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)

include hX

/-- The first excluded region `Z''_{h+1}` is `W_h^{∼3}`. Thus a point outside it is more
than one side of `𝗋_{h+1}` away from `W_h^{∼2}` (Core, `def:reduced-regions`). -/
theorem lt_dinf_of_notMem_reducedRegion_succ_oldOrder {x y : Site C.size}
    (hx : x ∉ ℓ.reducedRegion P X (P.oldOrder n + 1)) (hy : y ∈ ℓ.oldNbhd X (P.oldOrder n) 2) :
    C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) < dinf x y := by
  rw [reducedRegion_of_le_baseOrder (Nat.lt_succ_self _) hX.isActive.oldOrder_lt_baseOrder
    hX.oldOrder_lt, Nat.succ_sub_one] at hx
  have h := distGE_oldNbhd hX.oldOrder_lt 2 1 y hy x (mem_compl.2 hx)
  rw [one_mul, dinf_comm] at h
  have := C.two_mul_pow_le_M_mul_R_mul_pow (P.oldOrder n + 1) (P.oldOrder n + 1)
  have := pow_pos C.L_pos (P.oldOrder n + 1)
  omega

/-- The points of `X` outside a reduced region `Z''_i`, `h < i`, belong to `𝖷_⋆` (Core,
`def:reduced-regions`, `lem:label-data-real`(ii)): it contains `Z''_{h+1} = W_h^{∼3}`. -/
theorem mem_oldFarSites_of_notMem_reducedRegion {i : ℕ} (hi : P.oldOrder n < i) {x : Site C.size}
    (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hx : x ∉ ℓ.reducedRegion P X i) :
    x ∈ ℓ.oldFarSites P X := by
  refine mem_oldFarSites.2 ⟨hxX, fun y hy ↦ ?_⟩
  have := hX.lt_dinf_of_notMem_reducedRegion_succ_oldOrder
    (fun h ↦ hx (hX.reducedRegion_mono (Nat.le_succ _) hi h)) hy
  omega

/-- Every point of `D_j` belongs to `𝖷_⋆` (Core, `lem:label-data-real`(ii)). -/
theorem stageDomain_subset_oldFarSites {j : ℕ} (hj : P.oldOrder n ≤ j) :
    ℓ.stageDomain P X j ⊆ ℓ.oldFarSites P X := fun _ hx ↦
  hX.mem_oldFarSites_of_notMem_reducedRegion (Nat.lt_succ_of_le hj) (mem_inter.1 hx).1
    (notMem_reducedRegion_succ_of_mem_stageDomain hj hx)

/-- **The points of `X` within `2 a_{j+1}` of `D_j` lie in `𝖷_⋆`**, `h ≤ j < n` (Core, the proof of
`lem:label-data-real`(i)).  `D_j` lies outside `Z''_{j+1}`.  At `j = h` this set is `W_h^{∼3}`, and
the distance uses part of the margin between the second and third enlargements.  For `j > h` the
separation of consecutive reduced regions puts these points outside `Z''_j`. -/
theorem mem_oldFarSites_of_dinf_le (hL : 28 ≤ C.L) {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n)
    {x w : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hw : w ∈ ℓ.stageDomain P X j) (hxw : dinf x w ≤ 2 * C.L ^ (j + 1)) :
    x ∈ ℓ.oldFarSites P X := by
  have ho := notMem_reducedRegion_succ_of_mem_stageDomain hj hw
  rcases hj.eq_or_lt with rfl | hj
  · refine mem_oldFarSites.2 ⟨hx, fun y hy ↦ ?_⟩
    have hs := hX.lt_dinf_of_notMem_reducedRegion_succ_oldOrder ho hy
    have ht := dinf_triangle w x y
    rw [dinf_comm x w] at hxw
    have hM := C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow (e := 1)
      (by have := C.eM₂_add_two_le; omega) (P.oldOrder n + 1) (P.oldOrder n + 1)
    rw [pow_one, mul_assoc] at hM
    have := Nat.mul_le_mul_right (C.L ^ (P.oldOrder n + 1)) hL
    omega
  · refine hX.mem_oldFarSites_of_notMem_reducedRegion hj hx fun h ↦ ?_
    have hd := hX.distGE_reducedRegion_succ hL hj hjn x h w (mem_compl.2 ho)
    have hle : dinf x w ≤ 27 * C.M * C.L ^ j + 1 := by
      rw [pow_succ'] at hxw
      exact hxw.trans (by nlinarith [Nat.mul_le_mul_right (C.L ^ j) C.L_le_M])
    omega

/-- Both blocks of a bond of `𝖼(D_j)` lie in `𝖷_⋆` (Core, `lem:label-data-real`, step for (i)):
one of them has its centre in `D_j`, and their points are within `2 a_{j+1}` of each other. -/
theorem bondCells_subset_oldFarSites_of_mem_stageCoarseBonds (hL : 28 ≤ C.L)
    {j : ℕ} (hj : P.oldOrder n ≤ j) {hjn : j < n} {c : Fin 4 × Site (C.cellNum (j + 1))}
    (hc : c ∈ ℓ.stageCoarseBonds P X j hjn) :
    C.bondCells (hjn.trans_le ℓ.ord_le) c ⊆ ℓ.oldFarSites P X := by
  have hk := hjn.trans_le ℓ.ord_le
  have hD := (mem_stageCoarseBonds.1 hc).1
  have hW := Scales.mem_bondsWithin.1 (hX.bondsMeeting_stageDomain_subset_bondsWithin hk le_rfl hD)
  have hu := (CubeGrid.isUnion_unionSites X).of_dvd
    ((Scales.cells_side_dvd_cells hk ℓ.ord_le hjn).trans (C.cells_side_dvd_pi ℓ.ord_le))
  obtain ⟨w, hw, hwD⟩ : ∃ w ∈ C.bondCells hk c, w ∈ ℓ.stageDomain P X j := by
    rcases Scales.mem_bondsMeeting.1 hD with h | h
    · exact ⟨_, C.centre_mem_bondCells_left hk c, h⟩
    · exact ⟨_, C.centre_mem_bondCells_right hk c, h⟩
  exact fun x hx ↦ hX.mem_oldFarSites_of_dinf_le hL hj hjn
    (C.bondCells_subset hk hu hW.1 hW.2 hx) hwD (Scales.dinf_le_two_mul_of_mem_bondCells hx hw)

end Label.IsSmallOld

end CoreLean.WilsonLoop
