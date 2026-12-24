module

public import CoreLean.WilsonLoop.Core.MinimalSequence
public import CoreLean.WilsonLoop.Lattice
public import CoreLean.WilsonLoop.Lattice.ConfigCast

@[expose] public section

/-!
# The cubes of the grid `π_j` of the points of the lattice `T^{(j)}`

At the step `k` of [WL] (`sec:localisation-expansion`) the parameters of the localisation sit on
the cubes of the grid `π_k`, of side `M a_k`, while two fields live on two lattices: the field
`𝐇(s, B')` on the fine lattice, where a bond has the cube of `π_k` of its initial site, and the
field `B'` on the bonds `𝖻(Ω_{k+1})` of the lattice `T^{(k)}` of the step.  A point `y` of
`T^{(j)}` is the centre `L^j y` of its block `B^j(y)` of fine sites, the cell of `y`
(`Scales.cells`), and a bond of `T^{(j)}` has the cube of `π_j` of its initial point read as this
fine site.  The cells of scale `j` are nested in the cubes of `π_j`, so that this is also the cube
which contains the whole block of the initial point.

This file names this map, the cube map `Δ'` of the field `B'` in the locality of the field of the
localisation expansion (`LocalisationField.IsLocal`, `Core/LocalisationLocality.lean`), whose cube
map `Δ` of the fine bonds is `(C.pi j hj).cubeOf`.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.cellCube C j hj y`: the cube of `π_j` which contains the block
  `B^j(y)` of a point `y` of `T^{(j)}`, the parent of its cell.

## Main statements

* `CoreLean.WilsonLoop.Scales.centre_cells_eq_cast_scaleSite`: the centre of the cell of `y` is
  `L^j y` (`scaleSite`), read on the fine lattice through `L^j |T^{(j)}| = |T^{(0)}|`.
* `CoreLean.WilsonLoop.CubeSystem.cellCube_eq_cubeOf_centre`,
  `CoreLean.WilsonLoop.CubeSystem.cellCube_eq_cubeOf_cast_scaleSite`: `cellCube` is the cube of the
  fine site `L^j y`.
* `CoreLean.WilsonLoop.CubeSystem.cellCube_cubeOf`: a fine site lies in the cube of `π_j` of the
  point of `T^{(j)}` whose block contains it; the two cube maps agree.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:localisation-expansion`, property (b), and "The
  step from order zero" (the cube `Δ_b` of the initial site of a bond).
* Core (`BALABAN_CORE.tex`), `def:lattices`(iii), `def:localisation`(iv).
-/

namespace CoreLean.WilsonLoop

namespace Scales

variable (S : Scales) {j : ℕ}

/-- **The centre of the cell of a point `y` of `T^{(j)}` is `L^j y`**: the fine site `scaleSite`
of `y` by `L^j`, read on the fine lattice through `L^j · cellNum j = size`. -/
theorem centre_cells_eq_cast_scaleSite (hj : j ≤ S.k) (y : Site (S.cellNum j)) :
    (S.cells j hj).centre y =
      (scaleSite (S.L ^ j) y).cast (S.L_pow_mul_cellNum (by omega)) := by
  funext μ
  apply ZMod.val_injective
  rw [Site.val_cast_apply]
  simp only [CubeGrid.centre, blockCtr, scaleSite, ZMod.val_natCast, Scales.cells, Scales.grid]
  exact congrArg _ (S.L_pow_mul_cellNum (by omega)).symm

end Scales

namespace CubeSystem

variable (C : CubeSystem) {j : ℕ}

/-- **The cube of `π_j` of a point of `T^{(j)}`** ([WL] `sec:localisation-expansion`: the cube of
the initial site of a bond of `T^{(j)}`): the cube of the grid `π_j` which contains the block
`B^j(y)` of `y`, the parent of the cell of `y` (`Scales.cells`).  It is the cube of the fine
site `L^j y` (`cellCube_eq_cubeOf_cast_scaleSite`) and of every site of the block
(`cellCube_cubeOf`). -/
def cellCube (j : ℕ) (hj : j ≤ C.k) (y : Site (C.cellNum j)) : (C.pi j hj).Idx :=
  CubeGrid.parent (C.cells j hj) (C.pi j hj) y

variable {C}

/-- The unfolding lemma of `cellCube`: the parent in `π_j` of the cell `y` of the grid of the cells
of `T^{(j)}` (`CubeGrid.parent`), whose API (`CubeGrid.parent_cubeOf`, ...) then applies. -/
theorem cellCube_eq_parent (hj : j ≤ C.k) (y : Site (C.cellNum j)) :
    C.cellCube j hj y = CubeGrid.parent (C.cells j hj) (C.pi j hj) y :=
  rfl

/-- **The cube of a point of `T^{(j)}` is the cube of the centre of its block.** -/
theorem cellCube_eq_cubeOf_centre (hj : j ≤ C.k) (y : Site (C.cellNum j)) :
    C.cellCube j hj y = (C.pi j hj).cubeOf ((C.cells j hj).centre y) :=
  (CubeGrid.cubeOf_centre_eq_parent (C.cells_side_dvd_pi hj) y).symm

/-- **The cube of a point `y` of `T^{(j)}` is the cube of the fine site `L^j y`**, the image of
`y` under `scaleSite` read on the fine lattice. -/
theorem cellCube_eq_cubeOf_cast_scaleSite (hj : j ≤ C.k) (y : Site (C.cellNum j)) :
    C.cellCube j hj y =
      (C.pi j hj).cubeOf ((scaleSite (C.L ^ j) y).cast (C.L_pow_mul_cellNum (by omega))) := by
  rw [cellCube_eq_cubeOf_centre, Scales.centre_cells_eq_cast_scaleSite]

/-- **The two cube maps agree**: a fine site lies in the cube of `π_j` of the point of `T^{(j)}`
whose block contains it. -/
@[simp]
theorem cellCube_cubeOf (hj : j ≤ C.k) (x : Site C.size) :
    C.cellCube j hj ((C.cells j hj).cubeOf x) = (C.pi j hj).cubeOf x :=
  CubeGrid.parent_cubeOf (C.cells_side_dvd_pi hj) x

end CubeSystem

end CoreLean.WilsonLoop
