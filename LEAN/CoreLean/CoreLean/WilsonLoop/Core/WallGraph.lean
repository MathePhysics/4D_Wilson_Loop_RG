module

public import CoreLean.CubeCount
public import CoreLean.Lattice

@[expose] public section

/-!
# A cube and its neighbour in a direction share a wall

The graph of the walls of the cubes of a grid on the torus (`CoreLean.wallGraph (ZMod m)`, the
cubes indexed by their centres `Fin 4 → ZMod m`): the cube `c + e_μ`, the next cube after `c` in
the direction `μ`, shares a wall with `c` unless the two are equal (a torus of one cube in the
direction `μ`).  This is the adjacency used for the connectedness of a cube and its neighbour
(`CoreLean.WilsonLoop.Cubes.isConn_pair_add_unit`) and for the cubes which meet a fine bond
(`CoreLean.WilsonLoop.CubeGrid.wallGraph_adj_cubeOf_add_unit`).

## Main statements

* `CoreLean.wallGraph_adj_add_unit`: `c` and `c + e_μ` share a wall if they are distinct.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:localisation`(i) (cubes sharing
  a wall of dimension `d - 1`).
-/

namespace CoreLean

/-- **A cube and the next cube in a direction share a wall**, if they are distinct: the centres
`c` and `c + e_μ` differ by `1` in the coordinate `μ`. -/
theorem wallGraph_adj_add_unit {m : ℕ} {c : Fin 4 → ZMod m} {μ : Fin 4} (h : c + unit m μ ≠ c) :
    (wallGraph (ZMod m)).Adj c (c + unit m μ) :=
  ⟨h.symm, (μ, true), rfl⟩

end CoreLean
