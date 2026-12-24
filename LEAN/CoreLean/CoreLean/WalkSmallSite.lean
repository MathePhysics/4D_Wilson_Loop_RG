/-
`lem:walk-small` of BALABAN_CORE.tex, the sites: the cube of the grid in a cube of the walks which lies in `Ω_j` and is not
contained in `Ω_{j+1}` has its centre, a site of `T^{(0)}`, in `Ω_j` and outside `Ω_{j+1}`, because `Ω_{j+1}` is a union of
closed cells of the grid of the scale `j + 1` and no site lies on the boundary of such a cell (`fine_ne_half`).

* `site_of_walkCube`.
-/
module

public import CoreLean.WalkTheorem
public import CoreLean.WalkSmallWide

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge PartitionUnity

/-- The centre of a grid cell is a fine site. If the cell is not contained
in the next domain, its centre lies outside the next domain. -/
theorem site_of_walk_gridCell {S : SeqDom} {j : ℕ} {G : Tor (ellT S.L S.mT)}
    (hG : G ∈ Lat (ellT S.L S.mT) (sM S j)) (hGn : ¬ cell (sM S j) G ⊆ S.Ω (j + 1)) :
    ∃ x0 : Site (SequenceAverages.N0 S), S.ef x0 = G ∧ S.ef x0 ∉ S.Ω (j + 1) := by
  have hpos := sM_pos (S := S) j
  have hGG : G ∈ cell (sM S j) G := mem_cell.2 (by rw [sub_self, norm_zero]; exact (div_pos hpos two_pos).le)
  -- `G` is a site
  have hGT : G ∈ T S.L S.k S.mT 0 := by
    intro ν
    obtain ⟨r, hr⟩ := latC_sp S (hG ν)
    refine ⟨r * (S.L : ℤ) ^ (S.mM + j), ?_⟩
    rw [hr]; simp [sp]
  rw [← range_emb (N := SequenceAverages.N0 S) S.Lpos (SequenceAverages.N0_eq S)] at hGT
  obtain ⟨x0, hx0⟩ := hGT
  have hx0' : S.ef x0 = G := hx0
  refine ⟨x0, hx0', ?_⟩
  · rw [hx0']
    intro hG1
    apply hGn
    rcases Nat.lt_or_ge S.k (j + 1) with hk | hk
    · rw [S.Ω_top _ hk] at hG1; exact hG1.elim
    obtain ⟨C, hC, hΩ⟩ := S.cubes (j + 1) (by omega) hk
    rw [hΩ] at hG1
    obtain ⟨c'', hc'', hGc''⟩ := mem_iUnion₂.1 hG1
    have e : ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j + 1) = ((S.L ^ (S.mM + 1) : ℕ) : ℝ) * sp S.L S.k j := by
      simp only [sp]; push_cast; ring
    have hc''L : c'' ∈ Lat (ellT S.L S.mT) (((S.L ^ (S.mM + 1) : ℕ) : ℝ) * sp S.L S.k j) := by
      rw [← e]; exact hC hc''
    have hGc2 : S.ef x0 ∈ cell (((S.L ^ (S.mM + 1) : ℕ) : ℝ) * sp S.L S.k j) c'' := by
      rw [hx0', ← e]; exact hGc''
    have hsub := own_cell_subset S (m := S.mM) (d := 1) (n := j) (by have := S.mM_le; omega) x0 hc''L hGc2 hG
      (by rw [hx0']; exact hGG)
    intro z hz
    rw [hΩ]
    refine mem_iUnion₂.2 ⟨c'', hc'', ?_⟩
    rw [e]
    exact hsub hz

/-- **A site of a cube of the walks in `Ω_j \ Ω_{j+1}`**: the centre of its cube of the grid. -/
theorem site_of_walkCube {S : SeqDom} {j : ℕ} {c : Tor (ellT S.L S.mT)} (hW : IsWalkCube S j c) :
    ∃ x0 : Site (SequenceAverages.N0 S), dist (S.ef x0) c ≤ sM S j ∧
      S.ef x0 ∈ S.Ω j ∧ S.ef x0 ∉ S.Ω (j + 1) := by
  obtain ⟨G, hG, hGc, hGΩ, hGn⟩ := hW.cellb
  obtain ⟨x, hx, hxn⟩ := site_of_walk_gridCell hG hGn
  have hGG : G ∈ cell (sM S j) G := mem_cell.2 (by
    rw [sub_self, norm_zero]
    exact (div_pos (sM_pos (S := S) j) two_pos).le)
  exact ⟨x, hx ▸ Metric.mem_closedBall.1 (hGc hGG), hx ▸ hGΩ hGG, hxn⟩

end WalkLocal
end CoreLean

end
