module

public import CoreLean.WilsonLoop.Core.LinfDiam
public import CoreLean.WilsonLoop.Core.TouchConnected
import CoreLean.WilsonLoop.Core.ComponentSites

/-!
# Width of a touch-connected union of cubes

## Main statement

* `Cubes.IsTouchConn.dinfDiam_unionSites_add_one_le` bounds the diameter of the fine sites
  plus one by the sum of the side lengths. The extra unit counts the cell of a site.

## Implementation notes

The cube indices are at distance at most `#X - 1`, so sites in their cubes are strictly
less than `#X` sides apart. This also covers cubes which touch only at a corner.

## References

* [WL] `lem:coarse-cubes`, `lem:cube-set-sizes`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

/-- The width of a touch-connected union in fine units is at most the number of cubes
times their side length ([WL] `lem:coarse-cubes`, `lem:cube-set-sizes`(ii)). -/
theorem Cubes.IsTouchConn.dinfDiam_unionSites_add_one_le {n : ℕ} [NeZero n]
    {g : CubeGrid n} {X : Finset g.Idx} (hX : IsTouchConn X) :
    dinfDiam (g.unionSites X) + 1 ≤ #X * g.side := by
  have hcard := card_pos.2 hX.nonempty
  refine (Nat.le_sub_iff_add_le (Nat.mul_pos hcard g.side_pos)).1 (dinfDiam_le_iff.2 ?_)
  intro x hx y hy
  have hnear : Near (#X - 1) (g.cubeOf x) (g.cubeOf y) :=
    Nat.le_sub_one_of_lt (hX.dinf_lt_card (mem_unionSites.1 hx) (mem_unionSites.1 hy))
  have hdist := dinf_lt_of_near hnear
  rw [Nat.sub_add_cancel hcard] at hdist
  exact Nat.le_sub_one_of_lt hdist

end CoreLean.WilsonLoop
