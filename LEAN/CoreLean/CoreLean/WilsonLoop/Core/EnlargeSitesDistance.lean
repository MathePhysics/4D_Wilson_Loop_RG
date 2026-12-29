module

public import CoreLean.WilsonLoop.Core.EnlargeSites
public import CoreLean.WilsonLoop.Core.MinimalSequence

/-!
# The enlargement `X^{∼k}` and the `ℓ^∞`-distance

The enlargement `X^{∼k}` of a set of sites with the cubes of a grid of side `s`
(`CubeGrid.enlargeSites`, Core `def:localisation`(ii)) lies within the distance `s - 1 + k s` of
`X`, and contains the sites within the distance `k s` of `X`.  This file proves both, and their
consequences: a set at a distance of at least `(k + 1) s` from `X` does not meet `X^{∼k}`; the
enlargement with a coarser grid of the same alignment is larger; the bonds of `T^{(j)}` with an end
in `X` have both ends in `X^{∼1}` for a grid whose cubes are not smaller than the cells of
`T^{(j)}`.

## Main statements

* `CubeGrid.enlargeSites_subset_siteNbhd`, `CubeGrid.siteNbhd_subset_enlargeSites`: the two
  bounds, with the closed neighbourhoods `siteNbhd`.
* `CubeGrid.disjoint_enlargeSites_of_distGE`: a set far from `X` does not meet `X^{∼k}`.
* `CubeGrid.enlargeSites_subset_of_dvd`: `X^{∼k} ⊆ X^{≈k}` for `k ≥ 1`, `≈` the enlargement with a
  coarser grid.
* `Scales.mem_bondsWithin_enlargeSites_of_mem_bondsMeeting`: the bonds with an end in `X` have
  both ends in `X^{∼1}`.

## References

* Core, `def:localisation`(ii).
-/

@[expose] public section

open Finset CoreLean.Blocks

namespace CoreLean

namespace WilsonLoop

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n) {k : ℕ} {X : Finset (Site n)} {x y : Site n}

/-- A site lies within the distance `(s - 1) / 2` of the centre of its cube. -/
theorem dinf_centre_cubeOf_le (x : Site n) : dinf x (g.centre (g.cubeOf x)) ≤ (g.side - 1) / 2 :=
  mem_siteBox.1 (g.sites_subset_siteBox _ (g.mem_sites_cubeOf x))

variable {g}

variable (g) in
/-- **`X^{∼k}` lies in the closed neighbourhood of `X` of the radius `s - 1 + k s`**, `s` the side
of the cubes. -/
theorem enlargeSites_subset_siteNbhd (k : ℕ) (X : Finset (Site n)) :
    g.enlargeSites k X ⊆ siteNbhd X (g.side - 1 + g.side * k) := fun x hx ↦ by
  rw [enlargeSites, mem_unionSites, Cubes.mem_enlargeIter] at hx
  obtain ⟨c, hc, hcx⟩ := hx
  obtain ⟨y, hy, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hc
  refine mem_siteNbhd.2 ⟨y, hy, ?_⟩
  have h₁ := near_cubeOf_iff_dinf_centre_le.1 hcx.symm
  have h₂ := g.dinf_centre_cubeOf_le y
  have h₃ := dinf_triangle x (g.centre (g.cubeOf y)) y
  rw [dinf_comm (g.centre _) y] at h₃
  obtain ⟨a, ha⟩ := g.odd_side
  omega

variable (g) in
/-- **The closed neighbourhood of `X` of the radius `k s` lies in `X^{∼k}`**, `s` the side of the
cubes. -/
theorem siteNbhd_subset_enlargeSites (k : ℕ) (X : Finset (Site n)) :
    siteNbhd X (g.side * k) ⊆ g.enlargeSites k X :=
  (siteNbhd_mono (subset_unionSites_meeting X) le_rfl).trans
    (g.siteNbhd_unionSites_subset_enlargeIter le_rfl)

/-- **A set at the distance `(k + 1) s` from `X` does not meet `X^{∼k}`**, `s` the side of the
cubes. -/
theorem disjoint_enlargeSites_of_distGE {D : ℕ} {A : Finset (Site n)} (h : DistGE D A X)
    (hD : (k + 1) * g.side ≤ D) : Disjoint A (g.enlargeSites k X) := by
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (g.enlargeSites_subset_siteNbhd k X hx')
  have := h x hx y hy
  have := g.side_pos
  have : (k + 1) * g.side = g.side * k + g.side := by ring
  omega

variable (g) in
/-- The enlargement of the empty set is empty. -/
@[simp]
theorem enlargeSites_empty (k : ℕ) : g.enlargeSites k ∅ = ∅ :=
  eq_empty_of_forall_notMem fun _ hx ↦ by
    obtain ⟨_, hy, -⟩ := mem_siteNbhd.1 (g.enlargeSites_subset_siteNbhd k ∅ hx)
    exact notMem_empty _ hy

omit [NeZero n] in
/-- Two grids of the same side are equal. -/
theorem eq_of_side_eq {G : CubeGrid n} (h : g.side = G.side) : g = G := by
  have hnum : g.num = G.num :=
    Nat.eq_of_mul_eq_mul_left g.side_pos (g.side_mul_num.trans (h ▸ G.side_mul_num).symm)
  cases g
  cases G
  simp_all

/-- **The enlargement with a coarser grid is larger**: `X^{∼k} ⊆ X^{≈k}` for `k ≥ 1`, `∼` and
`≈` the enlargements with grids of sides `s ∣ S`.  The ratio `S / s` is odd: either the grids are
equal, or `S ≥ 3 s`, and then the sites within `s - 1 + k s ≤ k S` of `X` lie in `X^{≈k}`. -/
theorem enlargeSites_subset_of_dvd {G : CubeGrid n} (h : g.side ∣ G.side) (hk : 1 ≤ k)
    (X : Finset (Site n)) : g.enlargeSites k X ⊆ G.enlargeSites k X := by
  obtain ⟨m, hm⟩ := h
  have hodd : Odd m := (Nat.odd_mul.1 (hm ▸ G.odd_side)).2
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · obtain rfl : m = 1 := by obtain ⟨t, rfl⟩ := hodd; omega
    rw [eq_of_side_eq (hm.trans (mul_one _)).symm]
  refine (g.enlargeSites_subset_siteNbhd k X).trans
    ((siteNbhd_mono Subset.rfl ?_).trans (G.siteNbhd_subset_enlargeSites k X))
  have hs : g.side ≤ g.side * k := Nat.le_mul_of_pos_right _ hk
  calc g.side - 1 + g.side * k ≤ g.side * 3 * k := by
        have : g.side * 3 * k = g.side * k + g.side * k + g.side * k := by ring
        omega
    _ ≤ G.side * k := by rw [hm]; gcongr

end CubeGrid

namespace Scales

variable {S : Scales} {j : ℕ} {hj : j ≤ S.k}

/-- **The bonds of `T^{(j)}` with an end in `X` have both ends in `X^{∼1}`**, the enlargement with
a grid whose cubes are not smaller than the cells of `T^{(j)}`: the two ends lie within the distance
`L^j` (`CubeGrid.dinf_centre_add_unit_le`). -/
theorem mem_bondsWithin_enlargeSites_of_mem_bondsMeeting {g : CubeGrid S.size}
    (hg : (S.cells j hj).side ≤ g.side) {X : Finset (Site S.size)}
    {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ S.bondsMeeting j hj X) :
    b ∈ S.bondsWithin j hj (g.enlargeSites 1 X) := by
  have hd := (S.cells j hj).dinf_centre_add_unit_le b.2 b.1
  rw [mem_bondsWithin]
  rcases mem_bondsMeeting.1 hb with h | h
  · exact ⟨g.subset_enlargeSites 1 X h, g.siteNbhd_subset_enlargeSites 1 X
      (mem_siteNbhd.2 ⟨_, h, by rw [dinf_comm, mul_one]; exact hd.trans hg⟩)⟩
  · exact ⟨g.siteNbhd_subset_enlargeSites 1 X
      (mem_siteNbhd.2 ⟨_, h, by rw [mul_one]; exact hd.trans hg⟩), g.subset_enlargeSites 1 X h⟩

end Scales

end WilsonLoop

end CoreLean
