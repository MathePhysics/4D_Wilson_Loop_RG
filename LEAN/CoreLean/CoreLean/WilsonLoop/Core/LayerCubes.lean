module

public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Core.MinimalSequence
public import CoreLean.WilsonLoop.Core.WallGraph
public import CoreLean.WilsonLoop.Lattice
public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# The cubes of the points of the lattice `T^{(j)}` in a grid

At the step `k` of [WL] (`sec:localisation-expansion`) the parameters of the localisation sit on
the cubes of the grid `π_k`, of side `M a_k`, while two fields live on two lattices: the field
`𝐇(s, B')` on the fine lattice, where a bond has the cube of `π_k` of its initial site, and the
field `B'` on the bonds `𝖻(Ω_{k+1})` of the lattice `T^{(k)}` of the step.  A point `y` of
`T^{(j)}` is the centre `L^j y` of its block `B^j(y)` of fine sites, the cell of `y`
(`Scales.cells`), and a bond of `T^{(j)}` has the cube of `π_j` of its initial point read as this
fine site.  The cells of scale `j` are nested in the cubes of `π_j`, so that this is also the cube
which contains the whole block of the initial point.

This file names the map `S.pointCube j hj g` from the points of `T^{(j)}` to the cubes of a grid `g`
of the fine lattice, and its case `C.cellCube j hj` for the grid `π_j`.  The latter is the cube map
`Δ'` of the field `B'` in the locality of the field of the localisation expansion
(`LocalisationField.IsLocal`, `Core/LocalisationLocality.lean`), whose cube map `Δ` of the fine
bonds is `(C.pi j hj).cubeOf`.

## Main definitions

* `CoreLean.WilsonLoop.Scales.pointCube S j hj g y`: the cube of a grid `g` which contains the point
  `y` of `T^{(j)}`, the centre of its block.
* `CoreLean.WilsonLoop.CubeSystem.cellCube C j hj y`: the cube of `π_j` which contains the block
  `B^j(y)` of a point `y` of `T^{(j)}`.

## Main statements

* `CoreLean.WilsonLoop.Scales.centre_cells_eq_cast_scaleSite`: the centre of the cell of `y` is
  `L^j y` (`scaleSite`), read on the fine lattice through `L^j |T^{(j)}| = |T^{(0)}|`.
* `CoreLean.WilsonLoop.Scales.pointCube_eq_parent`: in a grid whose side is a multiple of that of
  the cells of `T^{(j)}`, the cube of a point is the parent of its cell, and it contains the whole
  block of the point (`CoreLean.WilsonLoop.Scales.pointCube_cubeOf`).
* `CoreLean.WilsonLoop.Scales.pointCube_eq_cubeOf_cast_scaleSite`: the cube of `y` is the cube of
  the fine site `L^j y`.
* `CoreLean.WilsonLoop.Scales.touch_pointCube_add_unit`: the cubes of two neighbouring points touch.
* `CoreLean.WilsonLoop.CubeSystem.cellCube_eq_parent`,
  `CoreLean.WilsonLoop.CubeSystem.cellCube_eq_cubeOf_centre`,
  `CoreLean.WilsonLoop.CubeSystem.cellCube_eq_cubeOf_cast_scaleSite`,
  `CoreLean.WilsonLoop.CubeSystem.cellCube_cubeOf`: the same for `cellCube`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:localisation-expansion`, property (b), and "The
  step from order zero" (the cube `Δ_b` of the initial site of a bond).
* Core (`BALABAN_CORE.tex`), `def:lattices`(ii)–(iv), `def:localisation`(iv),
  `def:step-regions`(vi).
-/

@[expose] public section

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

/-- **The cube of a grid `g` of the fine lattice which contains a point `y` of `T^{(j)}`** (Core,
`def:lattices`(ii)–(iv); `def:step-regions`(vi) for the ends of a bond), the centre `L^j y` of the
block `B^j(y)` (`Scales.cells`).  If the side of `g` is a multiple of that of the cells, it is the
parent of the cell of `y` (`pointCube_eq_parent`). -/
def pointCube (j : ℕ) (hj : j ≤ S.k) (g : CubeGrid S.size) (y : (S.cells j hj).Idx) : g.Idx :=
  g.cubeOf ((S.cells j hj).centre y)

variable {S} {g : CubeGrid S.size} {hj : j ≤ S.k}

/-- A point lies in its cube. -/
@[simp]
theorem centre_mem_sites_pointCube (y : (S.cells j hj).Idx) :
    (S.cells j hj).centre y ∈ g.sites (S.pointCube j hj g y) :=
  CubeGrid.mem_sites_cubeOf _

/-- **The cube of a point is the parent of its cell**, in a grid whose side is a multiple of that of
the cells. -/
theorem pointCube_eq_parent (hg : (S.cells j hj).side ∣ g.side) (y : (S.cells j hj).Idx) :
    S.pointCube j hj g y = CubeGrid.parent (S.cells j hj) g y :=
  CubeGrid.cubeOf_centre_eq_parent hg y

/-- **The cube of a point contains its block**: a fine site lies in the cube of the point of
`T^{(j)}` whose block contains it, in a grid whose side is a multiple of that of the cells. -/
theorem pointCube_cubeOf (hg : (S.cells j hj).side ∣ g.side) (x : Site S.size) :
    S.pointCube j hj g ((S.cells j hj).cubeOf x) = g.cubeOf x :=
  (pointCube_eq_parent hg _).trans (CubeGrid.parent_cubeOf hg x)

/-- **The cube of a point `y` of `T^{(j)}` is the cube of the fine site `L^j y`**, the image of `y`
under `scaleSite` read on the fine lattice. -/
theorem pointCube_eq_cubeOf_cast_scaleSite (y : Site (S.cellNum j)) :
    S.pointCube j hj g y =
      g.cubeOf ((scaleSite (S.L ^ j) y).cast (S.L_pow_mul_cellNum (by omega))) :=
  congrArg g.cubeOf (S.centre_cells_eq_cast_scaleSite hj y)

/-- **The cubes of two neighbouring points touch** (or are equal), in a grid whose side is a
multiple of that of the cells. -/
theorem touch_pointCube_add_unit (hg : (S.cells j hj).side ∣ g.side) (y : (S.cells j hj).Idx)
    (μ : Fin 4) :
    Cubes.Touch (S.pointCube j hj g y) (S.pointCube j hj g (y + unit (S.cells j hj).num μ)) := by
  rw [pointCube_eq_parent hg, pointCube_eq_parent hg]
  exact CubeGrid.Touch.parent hg (Cubes.touch_of_adj (wallGraph_adj_add_unit
    (add_unit_ne (S.two_le_cellNum j) y μ)))

end Scales

namespace CubeSystem

variable (C : CubeSystem) {j : ℕ}

/-- **The cube of `π_j` of a point of `T^{(j)}`** ([WL] `sec:localisation-expansion`: the cube of
the initial site of a bond of `T^{(j)}`): the cube of the grid `π_j` which contains the block
`B^j(y)` of `y`, the cube `Scales.pointCube` of the grid `π_j`.  It is the parent of the cell of `y`
(`cellCube_eq_parent`), the cube of the fine site `L^j y` (`cellCube_eq_cubeOf_cast_scaleSite`), and
the cube of every site of the block (`cellCube_cubeOf`). -/
def cellCube (j : ℕ) (hj : j ≤ C.k) (y : Site (C.cellNum j)) : (C.pi j hj).Idx :=
  C.pointCube j hj (C.pi j hj) y

variable {C}

/-- `cellCube` is the parent in `π_j` of the cell `y` of the grid of the cells of `T^{(j)}`
(`CubeGrid.parent`), whose API (`CubeGrid.parent_cubeOf`, ...) then applies. -/
theorem cellCube_eq_parent (hj : j ≤ C.k) (y : Site (C.cellNum j)) :
    C.cellCube j hj y = CubeGrid.parent (C.cells j hj) (C.pi j hj) y :=
  Scales.pointCube_eq_parent (C.cells_side_dvd_pi hj) y

/-- **The cube of a point of `T^{(j)}` is the cube of the centre of its block.** -/
theorem cellCube_eq_cubeOf_centre (hj : j ≤ C.k) (y : Site (C.cellNum j)) :
    C.cellCube j hj y = (C.pi j hj).cubeOf ((C.cells j hj).centre y) :=
  rfl

/-- **The cube of a point `y` of `T^{(j)}` is the cube of the fine site `L^j y`**, the image of
`y` under `scaleSite` read on the fine lattice. -/
theorem cellCube_eq_cubeOf_cast_scaleSite (hj : j ≤ C.k) (y : Site (C.cellNum j)) :
    C.cellCube j hj y =
      (C.pi j hj).cubeOf ((scaleSite (C.L ^ j) y).cast (C.L_pow_mul_cellNum (by omega))) :=
  Scales.pointCube_eq_cubeOf_cast_scaleSite y

/-- **The two cube maps agree**: a fine site lies in the cube of `π_j` of the point of `T^{(j)}`
whose block contains it. -/
@[simp]
theorem cellCube_cubeOf (hj : j ≤ C.k) (x : Site C.size) :
    C.cellCube j hj ((C.cells j hj).cubeOf x) = (C.pi j hj).cubeOf x :=
  Scales.pointCube_cubeOf (C.cells_side_dvd_pi hj) x

end CubeSystem

end CoreLean.WilsonLoop
