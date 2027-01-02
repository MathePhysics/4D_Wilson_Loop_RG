module

public import CoreLean.WilsonLoop.Proof.CubeSystem
public import CoreLean.WilsonLoop.Proof.HistoryVolume
public import CoreLean.WilsonLoop.Proof.StoppedLayers
import CoreLean.WilsonLoop.Core.EnlargeCount
import CoreLean.WilsonLoop.Core.LabelGaugeGroup
import CoreLean.WilsonLoop.Core.RegionIndicatorComponents

/-!
# Boundary volumes at the stopping order

The last paragraph of the proof of Supplement `prop:two-run-stopping` counts the volumes
of the relics at their marks and the cubes of the twice-enlarged large-field regions.
Here we charge each whole relic region, which contains its marked cube.

## Main statements

* `Label.sum_pointCount_relics_le` counts each relic once at its own order.
* `Label.sum_card_enlarge_r_mul_le_historyVolume` bounds the volume of the inner cubes
  enlarged by any number of layers, with the full grid factor `(M Rᵢ)⁴`.
* `Label.ConfinedRelics.inner_r_Z` identifies the inner cubes of `Zⱼ` with the cubes
  meeting it at every order of the cube system.
* `StoppingTerms.ComponentHistory.boundary_volume_le` bounds the sum of the two costs
  by `626` times the recorded component volume.

## Implementation notes

At a fixed order the relic regions are disjoint. Their marked cubes need no separation
from the other boundary terms, whose volumes we sum independently. The cube count uses
only cubes contained in the region. For stopping terms, `StoppingTerms.confined` and
`Label.ConfinedRelics.isUnion_r_Z` ensure that these cubes cover the region at each
positive order of the run.

## References

* Supplement `prop:two-run-stopping`, `eq:stopped-density`.
* [WL] `eq:history-quantities`, `eq:constant-difference`.
-/

public section

open CoreLean Finset

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {n : ℕ}

/-- At order `j` the whole relic regions, which contain the marked cubes of Supplement
`prop:two-run-stopping`, have total point count at most that of the large-field region. -/
theorem Label.sum_pointCount_relicsAt_le (ℓ : Label C n) (j : ℕ) :
    ∑ r ∈ ℓ.relicsAt j, C.pointCount r.1 r.2 ≤ C.pointCount j (ℓ.Z j) := by
  have hd : (↑(ℓ.relicsAt j) : Set _).PairwiseDisjoint Prod.snd :=
    fun r hr s hs hrs ↦
      ℓ.relic_disjoint r (ℓ.relicsAt_subset j hr) s (ℓ.relicsAt_subset j hs) hrs
  calc
    _ = ∑ r ∈ ℓ.relicsAt j, C.pointCount j r.2 := by
      refine sum_congr rfl fun r hr ↦ ?_
      rw [(mem_relicsAt.1 hr).2]
    _ = C.pointCount j ((ℓ.relicsAt j).biUnion Prod.snd) :=
      (Scales.pointCount_biUnion j hd).symm
    _ ≤ _ := by
      refine Scales.pointCount_mono (biUnion_subset.mpr fun r hr ↦ ?_)
      obtain ⟨hr', rfl⟩ := mem_relicsAt.1 hr
      exact ℓ.relic_subset_Z hr'

/-- The sum of the relic volumes at their respective orders, with the factor `L⁴` of
[WL] `eq:history-quantities`, is bounded by the history volume visible on the label
(Supplement `prop:two-run-stopping`). -/
theorem Label.sum_pointCount_relics_le (ℓ : Label C n) :
    C.L ^ 4 * (∑ r ∈ ℓ.relics, C.pointCount r.1 r.2) ≤ ℓ.historyVolume univ := by
  have hscale : ∀ r ∈ ℓ.relics, r.1 ∈ range (n + 1) :=
    fun r hr ↦ mem_range.2 (Nat.lt_succ_of_le (ℓ.relic_scale r hr).2)
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hscale, mul_sum, historyVolume]
  refine sum_le_sum fun j _ ↦ ?_
  rw [inter_univ]
  exact Nat.mul_le_mul_left _ (ℓ.sum_pointCount_relicsAt_le j)

/-- At one order, enlarging the inner cubes of the grid of side `M Rⱼ` by `d` layers
costs at most `(2d + 1)⁴` times the point count of the original set. This applies to
arbitrary sets in the count of Supplement `prop:two-run-stopping`. -/
theorem CubeSystem.card_enlargeIter_inner_mul_le_pointCount {j : ℕ} (hj : j ≤ C.k)
    (Y : Finset (Site C.size)) (d : ℕ) :
    #(Cubes.enlargeIter d ((C.r j hj).inner Y)) * (C.M * C.R j) ^ 4 ≤
      (2 * d + 1) ^ 4 * C.pointCount j Y := by
  refine (Nat.mul_le_mul_right _ (Cubes.card_enlargeIter_le_two_mul_add_one d _)).trans ?_
  rw [mul_assoc, ← rCubeCount_of_le hj]
  exact Nat.mul_le_mul_left _ (C.rCubeCount_mul_le_pointCount j Y)

/-- The volume of the enlarged inner cubes summed over the positive orders of the label,
with the factor `L⁴` of [WL] `eq:history-quantities`. The enlargement in Supplement
`prop:two-run-stopping` has `d = 2`. -/
theorem Label.sum_card_enlarge_r_mul_le_historyVolume (ℓ : Label C n) (d : ℕ) :
    C.L ^ 4 * (∑ j : Fin n,
      #(Cubes.enlargeIter d ((C.r (j + 1) (ℓ.succ_le_k j)).inner (ℓ.Z (j + 1)))) *
        (C.M * C.R (j + 1)) ^ 4) ≤
      (2 * d + 1) ^ 4 * ℓ.historyVolume univ := by
  rw [ℓ.historyVolume_eq_sum_fin_succ, mul_sum, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [inter_univ, Nat.mul_left_comm ((2 * d + 1) ^ 4)]
  exact Nat.mul_le_mul_left _
    (CubeSystem.card_enlargeIter_inner_mul_le_pointCount (ℓ.succ_le_k j) _ d)

/-- At every order of a confined label's cube system, the inner cubes of `Zⱼ` form the
complement of the inner cubes of `Λⱼ`. Since `Zⱼ = Λⱼᶜ`, this complement consists of the
cubes meeting `Zⱼ`, as in `Label.enlargedZ` and Supplement `prop:two-run-stopping`. -/
theorem Label.ConfinedRelics.inner_r_Z {ℓ : Label C n} (h : ℓ.ConfinedRelics)
    {j : ℕ} (hj : j ≤ C.k) :
    (C.r j hj).inner (ℓ.Z j) = ((C.r j hj).inner (ℓ.Λ j))ᶜ := by
  refine CubeGrid.IsUnion.inner_compl ?_
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · rw [ℓ.Λ_zero]
    exact CubeGrid.isUnion_univ
  rcases le_or_gt j n with hjn | hjn
  · exact h.1 j hjn h1
  · rw [ℓ.Λ_of_lt j hjn]
    exact CubeGrid.isUnion_empty

/-- The volume count for the remaining boundary terms of Supplement `eq:stopped-density`.
The whole relic regions cost at most one copy of the total history volume of [WL]
`eq:history-quantities`. Enlarging the inner cubes of `Zᵢ` twice and weighting by `Rᵢ⁴`
costs at most `5⁴` copies. These are all the cubes meeting `Zᵢ` before enlargement, by
`StoppingTerms.confined` and `Label.ConfinedRelics.inner_r_Z`. There is no birth restriction. -/
theorem StoppingTerms.ComponentHistory.boundary_volume_le
    {W : ℂ} {L n : ℕ} {T : StoppingTerms W L n} (H : T.ComponentHistory)
    (k : T.expansion.Index) :
    ((∑ r ∈ (T.label k).relics, T.cubeSystem.pointCount r.1 r.2 : ℕ) : ℝ) +
      ((∑ j : Fin n, #(Cubes.enlargeIter 2
        ((T.cubeSystem.r (j + 1) ((T.label k).succ_le_k j)).inner ((T.label k).Z (j + 1)))) *
          T.cubeSystem.R (j + 1) ^ 4 : ℕ) : ℝ) ≤ 626 * H.totalVolume k := by
  have hL := pow_pos T.cubeSystem.L_pos 4
  rw [← Nat.cast_add]
  calc
    _ ≤ ((626 * (T.label k).historyVolume univ : ℕ) : ℝ) := by
      rw [Nat.cast_le, show (626 : ℕ) = 1 + 625 from rfl, add_mul, one_mul]
      refine add_le_add ?_ ?_
      · exact (Nat.le_mul_of_pos_left _ hL).trans (T.label k).sum_pointCount_relics_le
      · refine le_trans ?_ ((Nat.le_mul_of_pos_left _ hL).trans
          ((T.label k).sum_card_enlarge_r_mul_le_historyVolume 2))
        refine sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ ?_
        exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ T.cubeSystem.M_pos) 4
    _ = 626 * ((T.label k).historyVolume univ : ℝ) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.historyVolume_le_totalVolume k) (by norm_num)

end CoreLean.WilsonLoop
