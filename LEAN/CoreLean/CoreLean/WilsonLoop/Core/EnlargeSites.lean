module

public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood

/-!
# The enlargement `X^{∼k}` of a set of sites — `def:localisation`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:localisation`(ii)) writes `X^{∼k}` for the
union of a union `X` of cubes of a grid and of the cubes within `k` layers of it.  On sets of cubes
this is `Cubes.enlargeIter`.  This file defines it for a set of sites and a grid: the union of the
cubes within `k` layers of the cubes which meet the set.  It is the form needed for sets which are
not recorded as unions of cubes of the grid in which they are enlarged.

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.enlargeSites`: `X^{∼k}` for a set `X` of sites, with the cubes of a
  grid.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.enlargeSites_unionSites`: on a union of cubes of the grid it is the
  enlargement of the set of cubes.
* `CoreLean.WilsonLoop.CubeGrid.enlargeSites_unionSites_subset_iff`: `X^{∼k} ⊆ Y` iff the cubes of
  `X` lie in `Y^{∼-k}`.
* `CoreLean.WilsonLoop.CubeGrid.distGE_enlargeSites_compl`: `X` is at the distance of `k` sides of
  the cubes from the complement of `X^{∼k}`.

## References

* Core, `def:localisation`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

-- The home of the next two lemmas is next to `CubeGrid.meeting` (`Core/SiteNeighbourhood.lean`);
-- they are here to spare the many dependents of that file a rebuild.
variable {g} in
/-- The cubes which meet a union of cubes of the grid are the cubes of this union. -/
@[simp]
theorem meeting_unionSites (Y : Finset g.Idx) : g.meeting (g.unionSites Y) = Y := by
  ext c
  rw [mem_meeting_iff_exists_cubeOf_eq]
  exact ⟨fun ⟨x, hx, hxc⟩ ↦ hxc ▸ mem_unionSites.1 hx,
    fun hc ↦ ⟨g.centre c, mem_unionSites.2 (by rwa [cubeOf_centre]), cubeOf_centre c⟩⟩

variable {g} in
/-- The cubes which meet a union `X` of cubes of the grid are the cubes in `X`. -/
theorem IsUnion.meeting_eq_inner {X : Finset (Site n)} (h : g.IsUnion X) :
    g.meeting X = g.inner X := by
  conv_lhs => rw [← h.unionSites_inner, meeting_unionSites]

/-- **`X^{∼k}` for a set `X` of sites** (Core, `def:localisation`(ii)): the union of the cubes of
the grid within `k` layers of the cubes which meet `X`. -/
def enlargeSites (k : ℕ) (X : Finset (Site n)) : Finset (Site n) :=
  g.unionSites (Cubes.enlargeIter k (g.meeting X))

/-- On a union of cubes of the grid, `X^{∼k}` is the enlargement of the set of cubes. -/
@[simp]
theorem enlargeSites_unionSites (k : ℕ) (Y : Finset g.Idx) :
    g.enlargeSites k (g.unionSites Y) = g.unionSites (Cubes.enlargeIter k Y) := by
  rw [enlargeSites, meeting_unionSites]

variable {g} in
/-- `X^{∼k} ⊆ Y`, for unions of cubes, says that the cubes of `X` lie in `Y^{∼-k}`. -/
theorem enlargeSites_unionSites_subset_iff {k : ℕ} {X Y : Finset g.Idx} :
    g.enlargeSites k (g.unionSites X) ⊆ g.unionSites Y ↔ X ⊆ Cubes.shrink k Y := by
  rw [enlargeSites_unionSites, unionSites_subset_unionSites, Cubes.enlargeIter_subset_iff]

theorem subset_enlargeSites (k : ℕ) (X : Finset (Site n)) : X ⊆ g.enlargeSites k X :=
  (subset_unionSites_meeting X).trans (unionSites_mono (Cubes.subset_enlargeIter k _))

@[gcongr]
theorem enlargeSites_mono (k : ℕ) {X Y : Finset (Site n)} (h : X ⊆ Y) :
    g.enlargeSites k X ⊆ g.enlargeSites k Y :=
  unionSites_mono (Cubes.enlargeIter_mono (meeting_mono h) k)

@[gcongr]
theorem enlargeSites_mono_left {k l : ℕ} (hkl : k ≤ l) (X : Finset (Site n)) :
    g.enlargeSites k X ⊆ g.enlargeSites l X :=
  unionSites_mono (Cubes.enlargeIter_mono_left hkl _)

theorem isUnion_enlargeSites (k : ℕ) (X : Finset (Site n)) : g.IsUnion (g.enlargeSites k X) :=
  isUnion_unionSites _

/-- **`X` is at the distance `k s` from the complement of `X^{∼k}`**, `s` the side of the cubes
(`distGE_unionSites_enlargeIter`). -/
theorem distGE_enlargeSites_compl (k : ℕ) (X : Finset (Site n)) :
    DistGE (k * g.side) X (g.enlargeSites k X)ᶜ :=
  (g.distGE_unionSites_enlargeIter (g.meeting X) 0 k).mono le_rfl
    (subset_unionSites_meeting X) (by rw [zero_add, enlargeSites])

end CubeGrid

end WilsonLoop

end CoreLean
