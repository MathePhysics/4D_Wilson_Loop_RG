module

public import CoreLean.WilsonLoop.Core.LocalAverages

/-!
# The locality of the iterated average — `M^i(U)(c)` reads `U` on the cone of `c` only

By the locality of the average (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`,
`lem:average`(ii)), `M(U)(c)` reads `U` only on the bonds of the two blocks `B(c₋) ∪ B(c₊)` of
`c` (`CoreLean.Config.blockAverage_congr`); iterating, `M^i(U)(c)` reads `U` only on the bonds of
the *backward cone* of `c`.  This file states the iterated locality as an equality, with no
hypothesis on the branches of `eq:average` which the averages take: two fields which agree on the
bonds of the cone of `c` have the same `M^i` at `c`.  On the lattices of a run the cone of a bond
of `T^{(i)}` with both ends in a union `W` of cells of `T^{(j)}`, `i ≤ j`, consists of bonds with
both ends in `W`; in particular `M^i(U)(c)` reads `U` only on the two cells `B^i(c₋) ∪ B^i(c₊)`
(`CoreLean.WilsonLoop.Scales.bondCells`).

This is what makes the constraints `M^j(U)(c) = V(c)` of `𝔙_W(V)` (`def:regular-fields`(ii),
`def:support`(ii)) independent of the continuation of a field off `W`, on a set `W` which
contains the blocks of the bonds of the layers with both ends in it
(`CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.fieldsWithData_congr`,
`Core/ConstraintLocality.lean`).

## Main statements

* `CoreLean.WilsonLoop.fieldAverage_apply_congr`: for a union `W` of cells of `T^{(j)}` and
  `i ≤ j`, two fine fields which agree on the bonds with both ends in `W` have the same `M^i` at
  the bonds of `T^{(i)}` with both ends in `W`.
* `CoreLean.WilsonLoop.fieldAverage_apply_congr_of_bondCells`: `M^i(U)(c)` depends only on `U`
  on the bonds with both ends in the cells `B^i(c₋) ∪ B^i(c₊)` of `c`.

## Implementation notes

`CoreLean.WilsonLoop.fieldAverage_apply_congr` is proved in the terms of the Core, by induction on
the order, from `M^{i+1} = M ∘ M^i` (`CoreLean.WilsonLoop.fieldAverage_succ_eq_stepAverage`) and
the locality of one step (`CoreLean.WilsonLoop.stepAverage_apply_congr`), so it needs no
hypothesis on the branches of the average.  Upstream's iterated average has the same locality on
every union of backward cones (`CoreLean.MultiscaleAverages.Mpow_apply_congr_of_cone`,
`Core/LocalAverages.lean`).

## References

* Core, `def:average`, `eq:average`, `def:block-paths`, `lem:average`(ii), `def:regular-fields`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open WilsonLoop

variable {N : ℕ}


namespace WilsonLoop

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- **The locality of the iterated average on a union of cells** (Core, `def:average`,
`lem:average`(ii)): if `W` is a union of cells of `T^{(j)}` and two fields of the fine lattice
agree on the bonds with both ends in `W`, then for `i ≤ j` they have the same average `M^i` at
every bond of `T^{(i)}` with both ends in `W`.  No hypothesis on the branches of `eq:average`. -/
theorem fieldAverage_apply_congr {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {V V' : GField G S.size}
    (hV : ∀ μ x, x ∈ W → x + unit _ μ ∈ W → V μ x = V' μ x) {i : ℕ} (hij : i ≤ j) (μ : Fin 4)
    (y : Site (S.cellNum i)) (hy : (S.cells i (by omega)).centre y ∈ W)
    (hy' : (S.cells i (by omega)).centre (y + unit _ μ) ∈ W) :
    fieldAverage S hr i (by omega) V μ y = fieldAverage S hr i (by omega) V' μ y := by
  induction i generalizing μ with
  | zero =>
    -- `M^0` is the field, read on `T^{(0)} = Λ` along `cellNum 0 = size`
    have hc (z : Site (S.cellNum 0)) :
        (S.cells 0 (Nat.zero_le _)).centre z = z.cast S.cellNum_zero := by
      rw [S.centre_cells_zero, Site.cast_eq_natCast_val]
    have hy'' : (y + unit _ μ : Site (S.cellNum 0)).cast S.cellNum_zero ∈ W := by
      rw [← hc]; exact hy'
    rw [hc] at hy
    rw [Site.cast_add_unit] at hy''
    simp only [fieldAverage, averagePow_zero, id]
    exact hV μ _ hy hy''
  | succ i ih =>
    -- `M^{i+1} = M ∘ M^i`, and `M` at `c` reads `M^i` on the bonds of `T^{(i)}` in `W`
    rw [fieldAverage_succ_eq_stepAverage, fieldAverage_succ_eq_stepAverage]
    refine stepAverage_apply_congr hr hj hW hij hy hy' fun b hb ↦ ?_
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    rw [CubeGrid.mem_pointsIn] at hb₁ hb₂
    exact congrArg Subtype.val (ih (by omega) b.1 b.2 hb₁ hb₂)

/-- **`M^i(U)(c)` reads `U` on the cells of `c` only** (Core, `def:average`, `lem:average`(ii)):
two fields of the fine lattice which agree on the bonds with both ends in the cells
`B^i(c₋) ∪ B^i(c₊)` of a bond `c` of `T^{(i)}` (`Scales.bondCells`) have the same `M^i` at `c`. -/
theorem fieldAverage_apply_congr_of_bondCells {i : ℕ} (hi : i ≤ S.k)
    (b : Fin 4 × Site (S.cellNum i)) {V V' : GField G S.size}
    (hV : ∀ μ x, x ∈ S.bondCells hi b → x + unit _ μ ∈ S.bondCells hi b → V μ x = V' μ x) :
    fieldAverage S hr i hi V b.1 b.2 = fieldAverage S hr i hi V' b.1 b.2 :=
  fieldAverage_apply_congr S hr hi (S.isUnion_bondCells hi b) hV le_rfl b.1 b.2
    (S.centre_mem_bondCells_left hi b) (S.centre_mem_bondCells_right hi b)

end WilsonLoop

end CoreLean
