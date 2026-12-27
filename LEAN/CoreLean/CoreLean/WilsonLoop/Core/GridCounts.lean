module

public import CoreLean.WilsonLoop.Core.SiteSets

/-!
# Counting the cubes and the lattice points of a union of cubes

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) and [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) measure the regions of a label by
the number of the cubes of a grid which they contain and by the number of the points of a lattice
`T^{(n)}` which they contain (`eq:history-quantities`, `eq:attached-weight`).  The grids are
nested, so that a cube of a coarse grid contains a fixed number of points of a finer lattice.  This
file records these counts for the grids of cubes `CoreLean.WilsonLoop.CubeGrid`.

## Main statements

* `CubeGrid.unionSites_nonempty`: a union of cubes is nonempty iff it has a cube.
* `CubeGrid.IsUnion.inner_nonempty`, `CubeGrid.IsUnion.inner_eq_empty_iff`: a union of cubes is
  nonempty iff it contains a cube.
* `CubeGrid.card_inner_mul_le_card_pointsIn`: every cube of a coarse grid contained in a set
  contributes `(G.side / c.side)⁴` points of the finer lattice; `CubeGrid.IsUnion.card_pointsIn`:
  equality for a union of cubes of the coarse grid.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace CubeGrid

variable {n : ℕ} [NeZero n]

/-- **A union of cubes is nonempty iff it has a cube.** -/
@[simp]
theorem unionSites_nonempty {g : CubeGrid n} {Y : Finset g.Idx} :
    (g.unionSites Y).Nonempty ↔ Y.Nonempty :=
  ⟨fun ⟨_, hx⟩ ↦ ⟨_, mem_unionSites.1 hx⟩, fun ⟨c, hc⟩ ↦
    ⟨g.centre c, mem_unionSites.2 (by rwa [cubeOf_centre])⟩⟩

/-- A nonempty union of cubes contains a cube. -/
theorem IsUnion.inner_nonempty {G : CubeGrid n} {X : Finset (Site n)} (hX : G.IsUnion X)
    (hne : X.Nonempty) : (G.inner X).Nonempty :=
  let ⟨x, hx⟩ := hne
  ⟨G.cubeOf x, mem_inner.2 (hX x hx)⟩

/-- A union of cubes is empty if and only if it contains no cube. -/
theorem IsUnion.inner_eq_empty_iff {G : CubeGrid n} {X : Finset (Site n)} (hX : G.IsUnion X) :
    G.inner X = ∅ ↔ X = ∅ := by
  rw [← not_iff_not]
  simp only [← ne_eq, ← nonempty_iff_ne_empty]
  exact ⟨fun h ↦ hX.unionSites_inner ▸ unionSites_nonempty.2 h, hX.inner_nonempty⟩

/-- **The cubes of a coarse grid in a set and the points of a fine lattice in it**: if the side of
`c` divides that of `G`, every cube of `G` contained in `X` contributes `(G.side / c.side)⁴`
points of the lattice of the cells of `c` in `X`. -/
theorem card_inner_mul_le_card_pointsIn {c G : CubeGrid n} (h : c.side ∣ G.side)
    (X : Finset (Site n)) : #(G.inner X) * (G.side / c.side) ^ 4 ≤ #(c.pointsIn X) := by
  rw [← card_pointsIn_unionSites h]
  exact card_le_card (pointsIn_mono (unionSites_inner_subset X))

/-- A union `X` of cubes of `G` contains `(G.side / c.side)⁴` points of the lattice of the cells of
`c` per cube, if the side of `c` divides that of `G`. -/
theorem IsUnion.card_pointsIn {c G : CubeGrid n} (h : c.side ∣ G.side) {X : Finset (Site n)}
    (hX : G.IsUnion X) : #(c.pointsIn X) = #(G.inner X) * (G.side / c.side) ^ 4 := by
  rw [← card_pointsIn_unionSites h, hX.unionSites_inner]

end CubeGrid

end WilsonLoop

end CoreLean
