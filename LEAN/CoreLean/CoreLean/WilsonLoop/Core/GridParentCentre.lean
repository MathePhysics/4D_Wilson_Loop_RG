module

public import CoreLean.WilsonLoop.Core.SiteSets

/-!
# The centres of the cubes of a grid and of their parents

The grids of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:grids`, `def:lattices`) are
nested: every cube of a grid `g` lies in one cube of a grid `g'` whose side is a multiple of that
of `g`, its parent (`CubeGrid.parent`).  The centre of a cube and the centre of its parent lie in
the same cube of every grid coarser than `g'`, and so in the same unions of cubes of `g'`: a
point of `T^{(i)}` lies in a union of blocks of points of `T^{(i+1)}` if and only if its point of
`T^{(i+1)}` does.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.cubeOf_centre_parent`: the cube of a grid `G` of the centre of the
  parent of a cube `c` is the cube of the centre of `c`.
* `CoreLean.WilsonLoop.CubeGrid.IsUnion.centre_mem_iff_centre_parent_mem`: the centre of a cube
  lies in a union of cubes of a coarser grid iff the centre of its parent does.

## Implementation notes

The home of these lemmas is next to `CubeGrid.cubeOf_centre_eq_parent` (`Core/Grid.lean`) and
`CubeGrid.IsUnion.mem_iff_centre` (`Core/SiteSets.lean`); they are here to spare the dependents of
those files a rebuild.

## References

* Core `def:grids` and the remark after it, `def:lattices`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g g' G : CubeGrid n}

/-- The cube of a grid `G` which contains the centre of the parent of a cube `c` contains the
centre of `c`, for grids `g`, `g'`, `G` each of whose sides divides the next: the cubes are nested
(Core, the remark after `def:grids`). -/
theorem cubeOf_centre_parent (h : g.side ∣ g'.side) (h' : g'.side ∣ G.side) (c : g.Idx) :
    G.cubeOf (g'.centre (parent g g' c)) = G.cubeOf (g.centre c) := by
  rw [← cubeOf_centre_eq_parent h c, ← parent_cubeOf h', cubeOf_centre, parent_cubeOf h']

/-- **The centre of a cube lies in a union of cubes of a coarser grid iff the centre of its parent
does.** -/
theorem IsUnion.centre_mem_iff_centre_parent_mem {Z : Finset (Site n)} (hZ : g'.IsUnion Z)
    (h : g.side ∣ g'.side) (c : g.Idx) :
    g.centre c ∈ Z ↔ g'.centre (parent g g' c) ∈ Z := by
  rw [hZ.mem_iff_centre, cubeOf_centre_eq_parent h]

end CubeGrid

end WilsonLoop

end CoreLean
