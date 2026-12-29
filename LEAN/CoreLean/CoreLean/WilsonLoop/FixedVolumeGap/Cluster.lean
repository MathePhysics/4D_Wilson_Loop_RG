module

public import CoreLean.WilsonLoop.FixedVolumeGap.Cochain
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsIn
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.IntermediateValue

/-!
# Clusters of a finite set of sites of the periodic lattice

The clusters of a finite set `M` of sites at the scale `s` are the connected components of `M`
for the graph which joins two sites at `ℓ^∞`-distance at most `s` (`TorusSite.withinGraph`): two
sites of `M` lie in one cluster iff a chain of sites of `M`, each within `s` of the next, joins
them.  This is the clustering of the marked plaquettes in the proof of [FV] §4 `lem:correction`
(upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:248: "a graph on the marks with edges of
length at most `s` has components of size at most `k`").

Two sites of `M` within `s` of each other lie in one cluster (`TorusSite.part_clusters_eq`); a
cluster with `m` sites has diameter at most `(m - 1) s`
(`TorusSite.isWithin_of_mem_part_clusters`); and if no box of radius `R ≥ (k - 1) s` contains `k`
sites of `M`, every cluster has fewer than `k` sites (`TorusSite.card_part_clusters_lt`).

## Main definitions

* `CoreLean.WilsonLoop.TorusSite.withinGraph s`: the graph joining distinct sites within `s`.
* `CoreLean.WilsonLoop.TorusSite.clusters s M`: the partition of `M` into its clusters at the
  scale `s`, `SimpleGraph.componentsIn` of `withinGraph s`.

## Main statements

* `CoreLean.WilsonLoop.TorusSite.part_clusters_eq`: sites of `M` within `s` of each other are in
  one cluster.
* `CoreLean.WilsonLoop.TorusSite.isWithin_of_mem_part_clusters`: the diameter of a cluster.
* `CoreLean.WilsonLoop.TorusSite.card_part_clusters_lt`: the clusters of a sparse set are small.

## Implementation notes

The bounds on a cluster `C ∋ a` come from the discrete intermediate value theorem
(`SimpleGraph.le_add_card_of_preconnected_induce`,
`SimpleGraph.min_le_card_filter_le_of_preconnected_induce`) applied to the distance from `a` in
units of `s`, `⌈supDist a x / s⌉`, which increases by at most one along each edge.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace TorusSite

variable {d : ℕ} {n : Fin d → ℕ} {s : ℕ}

/-- **The graph of the sites within `s`**: two distinct sites are adjacent when their
`ℓ^∞`-distance on the periodic lattice is at most `s`. -/
def withinGraph (s : ℕ) : SimpleGraph (TorusSite n) where
  Adj x y := x ≠ y ∧ IsWithin s x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem withinGraph_adj {x y : TorusSite n} :
    (withinGraph s).Adj x y ↔ x ≠ y ∧ IsWithin s x y :=
  Iff.rfl

theorem withinGraph_mono {s s' : ℕ} (h : s ≤ s') : withinGraph (n := n) s ≤ withinGraph s' :=
  fun _ _ hxy ↦ ⟨hxy.1, hxy.2.mono h⟩

/-- At the scale `0` no two distinct sites are adjacent. -/
@[simp]
theorem withinGraph_zero : withinGraph (n := n) 0 = ⊥ := by
  ext x y
  simp only [withinGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
  exact fun hxy h ↦ hxy (eq_of_isWithin_zero h)

/-- **The clusters of a finite set `M` of sites at the scale `s`**: the partition of `M` into the
classes of chains of sites of `M`, each within `s` of the next.  The cluster of `a ∈ M` is
`(clusters s M).part a`. -/
def clusters (s : ℕ) (M : Finset (TorusSite n)) : Finpartition M :=
  (withinGraph s).componentsIn M

variable {M : Finset (TorusSite n)} {a b : TorusSite n}

theorem mem_part_clusters :
    b ∈ (clusters s M).part a ↔ a ∈ M ∧ b ∈ M ∧ (withinGraph s).ReachableIn M a b :=
  SimpleGraph.mem_part_componentsIn

/-- **Sites of `M` within `s` of each other lie in one cluster.** -/
theorem part_clusters_eq (ha : a ∈ M) (hb : b ∈ M) (h : IsWithin s a b) :
    (clusters s M).part a = (clusters s M).part b := by
  refine ((clusters s M).part_eq_of_mem ((clusters s M).part_mem.2 ha) ?_).symm
  refine mem_part_clusters.2 ⟨ha, hb, ?_⟩
  obtain rfl | hab := eq_or_ne a b
  · rfl
  · exact SimpleGraph.Adj.reachableIn ⟨hab, h⟩ ha hb

/-- At the scale `0` the clusters are single sites. -/
theorem part_clusters_zero_subset : (clusters 0 M).part a ⊆ {a} := fun b hb ↦ by
  obtain ⟨-, -, h⟩ := mem_part_clusters.1 hb
  rw [withinGraph_zero] at h
  induction h with
  | refl => exact mem_singleton_self a
  | tail _ h => exact absurd h.1 (by simp)

/-- The distance from `a` in units of `s`, `⌈supDist a x / s⌉`, increases by at most one along
each edge of `withinGraph s`. -/
private theorem ceilDist_adj_le (hs : 0 < s) {x y : TorusSite n} (h : (withinGraph s).Adj x y) :
    (supDist a y + s - 1) / s ≤ (supDist a x + s - 1) / s + 1 := by
  have h₁ : supDist a y ≤ supDist a x + s :=
    (supDist_triangle a x y).trans (Nat.add_le_add_left (isWithin_iff_supDist_le.1 h.2) _)
  rw [← Nat.add_div_right _ hs]
  exact Nat.div_le_div_right (by omega)

private theorem supDist_le_of_ceilDist_le (hs : 0 < s) {x : TorusSite n} {j : ℕ}
    (h : (supDist a x + s - 1) / s ≤ j) : supDist a x ≤ j * s := by
  have := (Nat.div_lt_iff_lt_mul hs).1 (Nat.lt_succ_of_le h)
  rw [Nat.succ_mul] at this
  omega

private theorem ceilDist_self (a : TorusSite n) : (supDist a a + s - 1) / s = 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · exact Nat.div_eq_of_lt (by simp; omega)

private theorem preconnected_part_clusters (ha : a ∈ M) :
    ((withinGraph s).induce ((clusters s M).part a : Set (TorusSite n))).Preconnected :=
  (SimpleGraph.connected_induce_of_mem_parts ((clusters s M).part_mem.2 ha)).preconnected

/-- **The diameter of a cluster**: a cluster with `m` sites has diameter at most `(m - 1) s`. -/
theorem isWithin_of_mem_part_clusters (hb : b ∈ (clusters s M).part a) :
    IsWithin ((#((clusters s M).part a) - 1) * s) a b := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [mem_singleton.1 (part_clusters_zero_subset hb)]
    exact isWithin_refl _ _
  have ha := (mem_part_clusters.1 hb).1
  have h := SimpleGraph.le_add_card_of_preconnected_induce
    (f := fun x ↦ (supDist a x + s - 1) / s) (preconnected_part_clusters ha)
    (fun _ _ _ _ ↦ ceilDist_adj_le hs) ((clusters s M).mem_part ha) hb
  rw [ceilDist_self] at h
  exact isWithin_iff_supDist_le.2 (supDist_le_of_ceilDist_le hs (by omega))

/-- **The clusters of a sparse set are small**: if no box of radius `R` contains `k` sites of `M`
and `(k - 1) s ≤ R`, every cluster of `M` at the scale `s` has fewer than `k` sites. -/
theorem card_part_clusters_lt {R k : ℕ} (hM : ∀ y, #{x ∈ M | IsWithin R x y} < k)
    (hR : (k - 1) * s ≤ R) (a : TorusSite n) : #((clusters s M).part a) < k := by
  have hk : 0 < k := (Nat.zero_le _).trans_lt (hM a)
  by_cases ha : a ∈ M
  swap
  · rwa [(clusters s M).part_eq_empty.2 ha, card_empty]
  have hsub : #{b ∈ (clusters s M).part a | IsWithin R b a} < k :=
    (card_le_card fun b hb ↦ by
      obtain ⟨hb, hba⟩ := mem_filter.1 hb
      exact mem_filter.2 ⟨(mem_part_clusters.1 hb).2.1, hba⟩).trans_lt (hM a)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine lt_of_le_of_lt (card_le_card fun b hb ↦ mem_filter.2 ⟨hb, ?_⟩) hsub
    rw [mem_singleton.1 (part_clusters_zero_subset hb)]
    exact isWithin_refl _ _
  have h := SimpleGraph.min_le_card_filter_le_of_preconnected_induce
    (f := fun x ↦ (supDist a x + s - 1) / s) (preconnected_part_clusters ha)
    (fun _ _ _ _ ↦ ceilDist_adj_le hs) ((clusters s M).mem_part ha) (k - 1)
  simp only [ceilDist_self, zero_add, Nat.sub_add_cancel hk] at h
  have hlt : #{b ∈ (clusters s M).part a | (supDist a b + s - 1) / s ≤ k - 1} < k :=
    (card_le_card fun b hb ↦ by
      obtain ⟨hb, hbj⟩ := mem_filter.1 hb
      exact mem_filter.2 ⟨hb,
        (isWithin_iff_supDist_le.2 ((supDist_le_of_ceilDist_le hs hbj).trans hR)).symm⟩).trans_lt
      hsub
  exact (min_lt_iff.1 (h.trans_lt hlt)).resolve_left (lt_irrefl k)

end TorusSite

end WilsonLoop

end CoreLean
