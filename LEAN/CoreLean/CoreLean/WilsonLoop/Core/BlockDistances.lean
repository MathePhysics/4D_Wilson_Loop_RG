module

public import CoreLean.WilsonLoop.Core.AxialLift
public import CoreLean.WilsonLoop.Core.CellCentreDistance

/-!
# Distances in the blocks of the average

The integer coordinates `AxialReference.rep` of a site about a centre bound its `ℓ^∞`-distance from
the centre.  So a site lies within `⌊L/2⌋` of the centre of its block, a bond of the block lattice
crossed by the boundary of a plaquette starts within `⌊L/2⌋ + 1` of the plaquette, and the box
`Δ(p')` of a plaquette `p'` of the block lattice lies within `3⌊L/2⌋ + 1` of its first corner.

## Main statements

* `CoreLean.WilsonLoop.dinf_le_of_rep_le`: the distance from bounds of the coordinates.
* `CoreLean.WilsonLoop.rep_le_of_mem_boxR_hiD`: the coordinates of a site of the box `Δ(p')`.
* `CoreLean.WilsonLoop.dinf_scaleSite_blockSite_le`: a site and the centre of its block.
* `CoreLean.WilsonLoop.IsCrossedBy.dinf_le`: a plaquette and the bonds which its boundary crosses.
* `CoreLean.WilsonLoop.dinf_le_of_mem_boxR`: the box `Δ(p')`.

## References

* Core, `def:average`, `def:block-paths`; Supplement, `lem:average-lift`, `lem:artefact-minimiser`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open AxialReference BlockHolonomies BlockPaths Blocks LatticePaths RegularAverages

variable {n : ℕ}

/-- **The distance from bounds of the coordinates**: a site `z` whose coordinates about `y`, which
are at least `-h`, are at most `d ≥ h`, lies within `d` of `y`. -/
theorem dinf_le_of_rep_le [NeZero n] {y z : Site n} {h d : ℕ} (hd : h ≤ d)
    (hz : ∀ σ, rep y h z σ ≤ d) : dinf z y ≤ d := by
  refine dinf_le_iff.2 fun σ ↦ ?_
  rw [← rep_cast y h z σ]
  refine (cd_intCast_le _).trans ?_
  have := (rep_range y h z σ).1
  have := hz σ
  omega

/-- **The coordinates of a site of the box `Δ(p')`** about its corner `y₀` are at most `3h + 1`, if
the period is at least `4h + 2`. -/
theorem rep_le_of_mem_boxR_hiD [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) {y₀ z : Site n} {μ ν : Fin 4}
    (hz : z ∈ boxR y₀ (loD h) (hiD h μ ν)) (σ : Fin 4) : rep y₀ h z σ ≤ 3 * h + 1 := by
  obtain ⟨m, hm, rfl⟩ := hz
  have hm' (σ : Fin 4) : -(h : ℤ) ≤ m σ ∧ m σ ≤ 3 * h + 1 := by
    have h₁ := hm σ
    simp only [loD, hiD] at h₁
    split_ifs at h₁ <;> omega
  rw [AxialReference.rep_ofs _ _ fun σ ↦ ⟨(hm' σ).1, (hm' σ).2.trans (by omega)⟩]
  exact (hm' σ).2

variable {L : ℕ} [NeZero (L * n)]

/-- A site lies within `⌊L/2⌋` of the centre of its block. -/
theorem dinf_scaleSite_blockSite_le [NeZero n] (hL : Odd L) (hn : 2 ≤ n) (z : Site (L * n)) :
    dinf z (scaleSite L (blockSite L n z)) ≤ L / 2 :=
  dinf_le_of_rep_le le_rfl fun σ ↦ (bm_blockSite hL hn z σ).2

/-- **The bonds crossed by the boundary of a plaquette are near it**: the block of the first end of
such a bond has its centre within `⌊L/2⌋ + 1` of the first corner. -/
theorem IsCrossedBy.dinf_le [NeZero n] (hL : Odd L) (hn : 2 ≤ n) {μ ν ρ : Fin 4} {x : Site (L * n)}
    {y : Site n} (h : IsCrossedBy L μ ν x ρ y) : dinf x (scaleSite L y) ≤ L / 2 + 1 := by
  obtain ⟨z, hz, rfl, -⟩ := h
  have h₁ : dinf x z ≤ 1 := by
    rcases hz with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩
    · simp
    · rw [dinf_comm]; exact dinf_add_unit _ _
    · simp
    · rw [dinf_comm]; exact dinf_add_unit _ _
  have h₂ := dinf_scaleSite_blockSite_le hL hn z
  have := dinf_triangle x z (scaleSite L (blockSite L n z))
  omega

variable {y : Site n}

/-- The coordinates of a site near the centre of a block, for a site of the box `Δ(p')`. -/
theorem rep_le_of_mem_boxR (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) {μ ν : Fin 4} {z : Site (L * n)}
    (hz : z ∈ boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν)) (σ : Fin 4) :
    AxialReference.rep (scaleSite L y) (L / 2) z σ ≤ 3 * (L / 2 : ℕ) + 1 :=
  rep_le_of_mem_boxR_hiD (by have := Nat.two_mul_div_two_add_one_of_odd hL; omega) hz σ

/-- The box `Δ(p')` of a plaquette `p' = p_{μν}(y)` lies within `3⌊L/2⌋ + 1` of `L y`. -/
theorem dinf_le_of_mem_boxR (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) {μ ν : Fin 4} {z : Site (L * n)}
    (hz : z ∈ boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν)) :
    dinf z (scaleSite L y) ≤ 3 * (L / 2) + 1 :=
  dinf_le_of_rep_le (h := L / 2) (d := 3 * (L / 2) + 1) (by omega) fun σ ↦ by
    exact_mod_cast rep_le_of_mem_boxR hL hn hz σ

end CoreLean.WilsonLoop
