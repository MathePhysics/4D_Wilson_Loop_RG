module

public import CoreLean.WilsonLoop.Core.StraightAverages

/-!
# Cell grids on intermediate lattices

## Main statements

* `Scales.spacing_eq_pow_mul` gives the spacing of `T^{(j)}` in fine units.
* `Scales.cubeOf_cellsOn_eq_parent` identifies the block index with the parent cell.
* `Scales.cubeOf_cellsOn_eq_cubeOf_centre` and `Scales.pointsIn_unionSites_cells` identify the blocks of
  order `j - i` with the intersections of the cells of `T^{(j)}` with `T^{(i)}`.

## Implementation notes

`Scales.cellsOn` has side `L^(j-i)` in units of `a_i`. Its cube map agrees with that of
`CubeGrid.parentGrid` in `ParentGrid.lean`. Both give `CubeGrid.parent`, so
`CubeGrid.pointsIn_unionSites` computes the blocks by refinement.

## References

* Core, `def:lattices`(iii)–(iv), `eq:spacings`, `eq:block`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {S : Scales}

/-- `a_j = L^j a₀` in the units of `eq:spacings`. -/
theorem Scales.spacing_eq_pow_mul (j : ℕ) : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := by
  rw [← div_eq_iff (S.spacing_pos 0).ne', Scales.spacing_div_spacing,
    Nat.cast_zero, sub_zero, zpow_natCast]

/-- The index of the block of order `j - i` containing `y` is the parent of the cell of `y`
in the grid of side `L^j` (Core, `def:lattices`(iv), `eq:block`). -/
theorem Scales.cubeOf_cellsOn_eq_parent {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.k)
    (y : Site (S.cellNum i)) :
    (S.cellsOn hij hj).cubeOf y = CubeGrid.parent (S.cells i (hij.trans hj)) (S.cells j hj) y := by
  funext μ
  simp only [CubeGrid.cubeOf, CubeGrid.parent, Scales.cellsOn, CubeGrid.coarsen, CubeGrid.cast,
    Scales.cells_side, Nat.pow_div hij S.L_pos]
  rfl

/-- The block of order `j - i` containing a point of `T^{(i)}` has the same index as the
cell of `T^{(j)}` containing its centre on the fine lattice (Core, `def:lattices`(iv)). -/
theorem Scales.cubeOf_cellsOn_eq_cubeOf_centre {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.k) (y : Site (S.cellNum i)) :
    (S.cellsOn hij hj).cubeOf y =
      (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y) :=
  (Scales.cubeOf_cellsOn_eq_parent hij hj y).trans
    (CubeGrid.cubeOf_centre_eq_parent (Scales.grid_side_dvd _ _ hij) y).symm

/-- Reading a union of cells of `T^{(n)}` on `T^{(l)}` gives the union of the same cubes
of `cellsOn` (Core, `def:lattices`(iv)). -/
theorem Scales.pointsIn_unionSites_cells {n l : ℕ} (hl : l ≤ n) (hn : n ≤ S.k)
    (X : Finset (Site (S.cellNum n))) :
    (S.cells l (hl.trans hn)).pointsIn ((S.cells n hn).unionSites X) =
      (S.cellsOn hl hn).unionSites X := by
  refine (CubeGrid.pointsIn_unionSites (Scales.grid_side_dvd _ _ hl) X).trans ?_
  ext (z : Site (S.cellNum l))
  erw [CubeGrid.mem_refine, CubeGrid.mem_unionSites, Scales.cubeOf_cellsOn_eq_parent]
  rfl

/-- `a_j = L^j a₀` in the units of `eq:spacings`. -/
theorem Scales.spacing_eq_pow_mul (j : ℕ) : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := by
  rw [← div_eq_iff (S.spacing_pos 0).ne', Scales.spacing_div_spacing,
    Nat.cast_zero, sub_zero, zpow_natCast]

end CoreLean.WilsonLoop
