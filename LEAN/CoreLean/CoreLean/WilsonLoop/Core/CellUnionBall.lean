module

public import CoreLean.CubeGeometry
public import CoreLean.LocalSeq

/-!
# Grid cells in a closed cube

The cutoff in [WL] `eq:local-sequence` is exact when the centre is a corner of the
grid and the radius is a positive integral multiple of the cell side.
-/

@[expose] public section

namespace CoreLean.WalkLocal

open Lattices

/-- A closed cube centred at a grid corner with integral radius is a union of grid cells
([WL] `eq:local-sequence`). -/
theorem cellUnion_ball_corner {p a : ℝ} (ha : 0 < a) {z : Tor p}
    (hz : ∀ ν, CubeGeometry.IsCornerC p a (z ν)) (R : ℕ) :
    cellUnion a (Metric.closedBall z ((R + 1) * a)) =
      Metric.closedBall z ((R + 1) * a) := by
  refine Set.Subset.antisymm (cellUnion_subset _ _) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  choose g hg hxg hgz using fun ν ↦ CubeGeometry.coord_cover ha (hz ν) R
    (t := x ν) ((coord_le (x - z) ν).trans hx)
  refine Set.mem_iUnion₂.mpr ⟨g, ⟨hg, ?_⟩, mem_cell.mpr
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hxg)⟩
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h : ‖g - z‖ ≤ (R + 1 / 2) * a := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hgz
  exact (norm_sub_le_norm_sub_add_norm_sub y g z).trans (by linarith [mem_cell.mp hy])

end CoreLean.WalkLocal
