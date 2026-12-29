module

public import CoreLean.WilsonLoop.Core.BoundarySupport

/-!
# The diameter of a domain about the centre of one of its cubes

The linear size `d(X)` of a connected union `X` of cubes of side `s` is the infimum of the lengths,
in units of `s`, of the connected sets of segments in `X` which meet every cube of `X` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:localisation`(iii)).  The centre of a cube has a
distance of at most `s / 2` from such a set, so the centres of two cubes of `X` have a distance of
at most `(d(X) + 1) s`, and every point of `X` lies within `(d(X) + 3 / 2) s` of the centre of every
cube of `X`: the domain lies in the cube of the side `(2 d(X) + 4) s` about this centre, which is
what the Core uses for the domains near a cell (the step "The near domains" of the proof of
`lem:cell-smooth`).  The bound `d(X) + 2` of `CubeGrid.cd_le_linSize`, for all points of the cubes
instead of the centres, does not give this cube.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.near_of_linSize_le`: two cubes of a connected union `X` with
  `d(X) ≤ D` are within `D + 1` layers of each other.
* `CoreLean.WilsonLoop.CubeGrid.unionSites_subset_siteBox_centre`: such a union lies in the cube of
  side `(2 D + 4) s` about the centre of each of its cubes.

## References

* Core, `def:localisation`(iii), `eq:cube-count`, the proof of `lem:cell-smooth`.
-/

@[expose] public section

open Finset

namespace CoreLean

/-- The points of an admissible family of segments are at a distance of at most its length from each
other: they lie on a closed curve of twice this length.  Upstream's `admissible_bounds` has the
bound for the points of the cubes, with `2 s` more. -/
theorem Admissible.dist_le {s : ℝ} {N : ℕ} [NeZero N] {X : Finset (Fin 4 → ZMod N)}
    {S : Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ))} (hS : Admissible s N X S) {x y : Torus s N}
    (hx : x ∈ ⋃ σ ∈ S, segSet s N σ) (hy : y ∈ ⋃ σ ∈ S, segSet s N σ) :
    dist x y ≤ ∑ σ ∈ S, ‖σ.2‖ := by
  have hne : S.Nonempty := by
    obtain ⟨σ, hσ, -⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨σ, hσ⟩
  simp only [segSet_eq] at hx hy
  obtain ⟨Γ, hΓ⟩ := exists_tour S (segCurve s N) hne (by simpa only [segSet_eq] using hS.2.2)
  have h : dist x y ≤ 2 * (∑ σ ∈ S, ‖σ.2‖) / 2 := hΓ.dist_le hx hy
  rwa [mul_div_cancel_left₀ _ two_ne_zero] at h

/-- **The centres of two cubes of a connected union have a distance of at most `s (d(X) + 1)`**. -/
theorem dist_centre_le_size {s : ℝ} (hs : 0 < s) {N : ℕ} [NeZero N] {X : Finset (Fin 4 → ZMod N)}
    (hX : ((wallGraph (ZMod N)).induce (X : Set (Fin 4 → ZMod N))).Connected)
    {c c' : Fin 4 → ZMod N} (hc : c ∈ X) (hc' : c' ∈ X) :
    dist (centre s N c) (centre s N c') ≤ s * (size s N X + 1) := by
  obtain ⟨S₀, h₀⟩ := exists_admissible hs hX
  have key : dist (centre s N c) (centre s N c') - s ≤
      sInf ((fun S ↦ ∑ σ ∈ S, eu σ.2) '' {S | Admissible s N X S}) := by
    refine le_csInf ⟨_, S₀, h₀, rfl⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨σ, hσ, x, hx, hxc⟩ := hS.2.1 c hc
    obtain ⟨σ', hσ', y, hy, hyc⟩ := hS.2.1 c' hc'
    have h1 := hS.dist_le (Set.mem_biUnion hσ hx) (Set.mem_biUnion hσ' hy)
    have h2 : ∑ σ ∈ S, ‖σ.2‖ ≤ ∑ σ ∈ S, eu σ.2 := sum_le_sum fun σ _ ↦ norm_le_eu _
    have h3 : dist x (centre s N c) ≤ s / 2 := hxc
    have h4 : dist y (centre s N c') ≤ s / 2 := hyc
    have h5 := dist_triangle4 (centre s N c) x y (centre s N c')
    rw [dist_comm (centre s N c) x] at h5
    linarith
  have h : (dist (centre s N c) (centre s N c') - s) / s ≤ size s N X := by
    rw [size, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left key (inv_nonneg.2 hs.le)
  rw [div_le_iff₀ hs] at h
  linarith

namespace WilsonLoop.CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {X : Finset g.Idx} {c c' : g.Idx} {D : ℕ}

/-- **Two cubes of a connected union `X` with `d(X) ≤ D` are within `D + 1` layers of each other.**
-/
theorem near_of_linSize_le (hX : Cubes.IsConn X) (hD : g.linSize X ≤ D) (hc : c ∈ X)
    (hc' : c' ∈ X) : Cubes.Near (D + 1) c c' := Cubes.near_iff.2 fun μ ↦ by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast g.side_pos
  have h := ((dist_centre_apply hs c c' μ).symm.trans_le
    (dist_le_pi_dist _ _ μ)).trans (dist_centre_le_size hs hX hc hc')
  rw [← linSize_eq_size g hX] at h
  have := (le_of_mul_le_mul_left h hs).trans (add_le_add_left hD 1)
  exact_mod_cast this

/-- **A domain lies in the cube of the side `(2 D + 4) s` about the centre of each of its cubes**,
if `d(X) ≤ D` (Core, the step "The near domains" of the proof of `lem:cell-smooth`). -/
theorem unionSites_subset_siteBox_centre (hX : Cubes.IsConn X) (hD : g.linSize X ≤ D)
    (hc : c ∈ X) : g.unionSites X ⊆ siteBox (g.centre c) ((D + 2) * g.side) := fun x hx ↦ by
  rw [mem_unionSites] at hx
  rw [mem_siteBox]
  have h := g.dinf_centre_le (x := x) (c := c) (r := D + 1)
    (Cubes.near_iff.1 (near_of_linSize_le hX hD hx hc))
  refine h.trans ?_
  calc (g.side - 1) / 2 + g.side * (D + 1) ≤ g.side + g.side * (D + 1) := by omega
    _ = (D + 2) * g.side := by ring

end WilsonLoop.CubeGrid

end CoreLean
