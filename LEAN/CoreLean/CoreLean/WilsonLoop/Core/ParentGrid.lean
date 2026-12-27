module

public import CoreLean.WilsonLoop.Core.Grid

/-!
# The grid of the parents, and the parents of neighbouring cubes

For grids `g`, `G` of the same torus with `g.side ∣ G.side`, the parent map
`CubeGrid.parent g G` of the cubes of `g` to those of `G` is the map `cubeOf` of a grid on the
torus of the indices of the cubes of `g`: arcs of `G.side / g.side` indices, `G.num` in each
direction (`CubeGrid.parentGrid`).  The properties of `cubeOf` are then properties of `parent`;
the one used here is that a step `e_μ` moves the parent by `0` or by `e_μ`.

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.parentGrid`: the grid of the parents.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.cubeOf_parentGrid`: its `cubeOf` is `parent g G`.
* `CoreLean.WilsonLoop.CubeGrid.parent_add_unit`: the parent of the neighbour `c + e_μ` of a cube
  is the parent of `c` or the next one in the direction `μ`.

## Implementation notes

* `Core/CellsOn.lean` builds the composite grid `Scales.cellsOn` in the same way, on the sites;
  both give `CubeGrid.parent`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **The grid of the parents** on the torus `ℤ / g.num ℤ` of the indices of the cubes of `g`, for
a grid `G` whose side is a multiple of that of `g`: arcs of `L = G.side / g.side` indices, `G.num`
in each direction.  Its map `cubeOf` is `parent g G` (`cubeOf_parentGrid`). -/
def parentGrid (h : g.side ∣ G.side) : CubeGrid g.num where
  side := G.side / g.side
  num := G.num
  odd_side := odd_div_side h
  side_mul_num := div_side_mul_num h

omit [NeZero n] in
/-- The cube of the grid of the parents which contains a cube of `g` is its parent. -/
@[simp]
theorem cubeOf_parentGrid (h : g.side ∣ G.side) (c : g.Idx) :
    (parentGrid h).cubeOf c = parent g G c :=
  rfl

/-- **The parent of the neighbour `c + e_μ` of a cube is the parent of `c` or the next one in the
direction `μ`** (the sibling of `cubeOf_add_unit`). -/
theorem parent_add_unit (h : g.side ∣ G.side) (c : g.Idx) (μ : Fin 4) :
    parent g G (c + unit g.num μ) = parent g G c ∨
      parent g G (c + unit g.num μ) = parent g G c + unit G.num μ :=
  (parentGrid h).cubeOf_add_unit c μ

end CubeGrid

end CoreLean.WilsonLoop
