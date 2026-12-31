module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance

/-!
# Distance between cubes from the distance between two sites

`CubeGrid.dinf_sub_one_le_of_mem_sites` passes a bound on the distance between
two sites to their cube indices. The two half widths account for the shift
by one in [WL] `eq:root-reduction` after `lem:cube-set-sizes`(ii).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open Blocks

/-- Moving two sites to their cube centres costs at most one cube width
([WL] `lem:cube-set-sizes`(ii) to `eq:root-reduction`). -/
theorem CubeGrid.dinf_sub_one_le_of_mem_sites {n : ℕ} [NeZero n] (g : CubeGrid n)
    {Δ Δ₀ : g.Idx} {x y : Site n} (hx : x ∈ g.sites Δ) (hy : y ∈ g.sites Δ₀)
    {R : ℝ} (h : (dinf x y : ℝ) ≤ R * g.side) :
    max ((dinf Δ Δ₀ : ℝ) - 1) 0 ≤ R := by
  have hside : 0 < (g.side : ℝ) := Nat.cast_pos.mpr g.side_pos
  have hx' := g.dinf_centre_cubeOf_le x
  have hy' := g.dinf_centre_cubeOf_le y
  rw [mem_sites.mp hx, dinf_comm] at hx'
  rw [mem_sites.mp hy] at hy'
  have hd : g.side * dinf Δ Δ₀ ≤ dinf x y + g.side := by
    rw [← g.dinf_centre_centre]
    have h₁ := dinf_triangle (g.centre Δ) x (g.centre Δ₀)
    have h₂ := dinf_triangle x y (g.centre Δ₀)
    omega
  have hd' : (g.side : ℝ) * dinf Δ Δ₀ ≤ dinf x y + (g.side : ℝ) := by exact_mod_cast hd
  apply (mul_le_mul_iff_left₀ hside).mp
  rw [max_mul_of_nonneg _ _ hside.le, zero_mul]
  exact max_le (by linarith) ((Nat.cast_nonneg _).trans h)

end CoreLean.WilsonLoop
