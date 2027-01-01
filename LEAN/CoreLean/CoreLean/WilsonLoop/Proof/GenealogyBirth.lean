module

public import CoreLean.WilsonLoop.Proof.TermGenealogy

/-!
# Birth and history volume by descent

## Main definitions

`TermGenealogy.ancestor` follows the term indices of Core `prop:summed-factors` backwards.
`TermGenealogy.descentRegions` takes the last region of each ancestor, in this run's orders.

## Main statements

* `TermGenealogy.dominates_descentRegions` compares the final label with this history.
* `TermGenealogy.historyVolume_descentRegions` identifies its volume with the sum by descent.
* `TermGenealogy.birthScale_descentRegions_succ` takes the minimum at a merger.

## Implementation notes and references

In [WL] `lem:matched-decomposition`, a second-class relic continues the history even if the
operation erases earlier regions from the label. Ancestor indices still visit those regions.
First-class components have already been summed out of these terms (Core `prop:summed-factors`).
The partition into predecessors gives both [WL] `eq:history-quantities` and the birth rule of
Supplement `S-def:matched-terms`(iii).
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop.TermGenealogy

variable {C : CubeSystem} (𝒯 : TermGenealogy C) {n : ℕ}

/-- The term of order `j` from which `i` is formed (Core `prop:summed-factors`). -/
def ancestor (i : 𝒯.After n) (j : ℕ) (hj : j ≤ n) : 𝒯.After j :=
  Nat.leRecOn (motive := fun m ↦ 𝒯.After m → 𝒯.After j) hj
    (fun f a ↦ f (𝒯.stepParent (𝒯.opParent a))) id i

@[simp]
theorem ancestor_self (i : 𝒯.After n) : 𝒯.ancestor i n le_rfl = i := by
  rw [ancestor, Nat.leRecOn_self]
  rfl

theorem ancestor_succ (i : 𝒯.After (n + 1)) {j : ℕ} (hj : j ≤ n) :
    𝒯.ancestor i j (hj.trans n.le_succ) = 𝒯.ancestor (𝒯.stepParent (𝒯.opParent i)) j hj := by
  rw [ancestor, Nat.leRecOn_succ hj]
  rfl

/-- The regions of the ancestors in [WL] `lem:matched-decomposition`. A step enlarges the last
region and the operation preserves it, whether or not it leaves earlier regions in the label. -/
def descentRegions (i : 𝒯.After n) : RegionHistory C n where
  ord_le := (𝒯.label i).ord_le
  Z j := if hj : j ≤ n then (𝒯.label (𝒯.ancestor i j hj)).Z j else univ
  Z_zero := by simp [Label.Z_zero]
  Z_mono := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    by_cases hj : j + 1 ≤ n
    · rw [dite_eq_left (Nat.le_of_succ_le hj), dite_eq_left hj]
      induction n, hj using Nat.le_induction with
      | base =>
        rw [𝒯.ancestor_self, 𝒯.ancestor_succ i le_rfl, 𝒯.ancestor_self, 𝒯.label_Z_last]
        exact 𝒯.label_Z_subset_freshLabel _
      | succ m hm ih =>
        rw [𝒯.ancestor_succ i (Nat.le_of_succ_le hm), 𝒯.ancestor_succ i hm]
        exact ih _
    · rw [dite_eq_right hj]
      exact subset_univ _
  Z_of_lt j hj := dite_eq_right (not_le.mpr hj)
  isUnion_Z j hj := by
    rw [dite_eq_left hj]
    exact (𝒯.label _).isUnion_Z le_rfl

theorem descentRegions_Z (i : 𝒯.After n) {j : ℕ} (hj : j ≤ n) :
    (𝒯.descentRegions i).Z j = (𝒯.label (𝒯.ancestor i j hj)).Z j :=
  dite_eq_left hj

@[simp]
theorem descentRegions_Z_last (i : 𝒯.After n) :
    (𝒯.descentRegions i).Z n = (𝒯.label i).Z n := by
  rw [𝒯.descentRegions_Z i le_rfl, 𝒯.ancestor_self]

theorem descentRegions_Z_succ (i : 𝒯.After (n + 1)) {j : ℕ} (hj : j ≤ n) :
    (𝒯.descentRegions i).Z j = (𝒯.descentRegions (𝒯.stepParent (𝒯.opParent i))).Z j := by
  rw [𝒯.descentRegions_Z i (hj.trans n.le_succ), 𝒯.ancestor_succ i hj, 𝒯.descentRegions_Z _ hj]

/-- A relic may erase earlier regions only from the label ([WL] `lem:matched-decomposition`). -/
theorem dominates_descentRegions (i : 𝒯.After n) :
    (𝒯.label i).toRegionHistory.Dominates (𝒯.descentRegions i) := by
  intro j
  rw [Label.toRegionHistory_Z]
  rcases le_or_gt j n with hj | hj
  · induction n, hj using Nat.le_induction with
    | base => rw [𝒯.descentRegions_Z_last]
    | succ m hm ih =>
      rw [𝒯.descentRegions_Z_succ i hm]
      exact (𝒯.label_Z_subset i j).trans ((𝒯.freshLabel_Z _ j hm).subset.trans (ih _))
  · rw [(𝒯.descentRegions i).Z_of_lt j hj]
    exact subset_univ _

/-- The history volume along the ancestors counts each predecessor once, including through
relics of the second class ([WL] `eq:history-quantities`). -/
theorem historyVolume_descentRegions (i : 𝒯.After n)
    {X : Finset (C.pi n (𝒯.label i).ord_le).Idx} (hX : X ∈ (𝒯.label i).largeComponents) :
    (𝒯.descentRegions i).historyVolume ((C.pi n (𝒯.label i).ord_le).unionSites X) =
      𝒯.historyVolume i X := by
  induction n with
  | zero => simp [Label.largeComponents_eq_empty_of_Z_eq_empty (Label.Z_zero _)] at hX
  | succ n ih =>
    have hF := (𝒯.largeComponents_label i).subset hX
    set p := 𝒯.stepParent (𝒯.opParent i)
    set S := (C.pi (n + 1) (𝒯.label i).ord_le).unionSites X
    have hsum : ∑ j ∈ range (n + 1), C.L ^ 4 * C.pointCount j ((𝒯.descentRegions i).Z j ∩ S) =
        (𝒯.descentRegions p).historyVolume S := by
      exact sum_congr rfl fun j hj ↦ by
        rw [𝒯.descentRegions_Z_succ i (Nat.lt_succ_iff.1 (mem_range.1 hj))]
    rw [RegionHistory.historyVolume, sum_range_succ, hsum, 𝒯.descentRegions_Z_last,
      inter_eq_right.2 (Label.unionSites_subset_Z_of_mem_largeComponents hX),
      𝒯.historyVolume_eq_sum_oldIn _ hF _ (𝒯.descentRegions_Z_last p), 𝒯.historyVolume_succ,
      freshHistoryVolume]
    exact congrArg (· + _) (sum_congr rfl fun Z hZ ↦ ih p (Label.mem_componentsIn.1 hZ).1)

/-- The volume read from the label is at most the history volume of [WL] `eq:history-quantities`. -/
theorem historyVolume_label_le_historyVolume (i : 𝒯.After n) :
    ∀ X ∈ (𝒯.label i).largeComponents, (𝒯.label i).historyVolume
      ((C.pi n (𝒯.label i).ord_le).unionSites X) ≤ 𝒯.historyVolume i X := by
  intro X hX
  rw [← 𝒯.historyVolume_descentRegions i hX]
  exact RegionHistory.historyVolume_le_of_dominates (𝒯.dominates_descentRegions i) _

/-- Every component is born by its own order ([WL] `lem:matched-decomposition`). -/
theorem birthScale_descentRegions_le (i : 𝒯.After n)
    {X : Finset (C.pi n (𝒯.label i).ord_le).Idx} (hX : X ∈ (𝒯.label i).largeComponents) :
    (𝒯.descentRegions i).birthScale ((C.pi n (𝒯.label i).ord_le).unionSites X) ≤ n := by
  apply RegionHistory.birthScale_le
  rw [𝒯.descentRegions_Z_last,
    inter_eq_right.2 (Label.unionSites_subset_Z_of_mem_largeComponents hX)]
  exact CubeGrid.unionSites_nonempty.2 (Label.nonempty_of_mem_largeComponents hX)

/-- Birth by descent (Supplement `S-def:matched-terms`(iii)). At a merger take the minimum of
the predecessor births, or the current order if there is no predecessor. The parent map follows
second-class relics and the first class has no surviving component (Core `prop:summed-factors`). -/
theorem birthScale_descentRegions_succ (i : 𝒯.After (n + 1))
    {X : Finset (C.pi (n + 1) (𝒯.label i).ord_le).Idx} (hX : X ∈ (𝒯.label i).largeComponents) :
    (𝒯.descentRegions i).birthScale ((C.pi (n + 1) (𝒯.label i).ord_le).unionSites X) =
      if h : (𝒯.oldIn (𝒯.opParent i) X).Nonempty then
        (𝒯.oldIn (𝒯.opParent i) X).inf' h fun Z ↦
          (𝒯.descentRegions (𝒯.stepParent (𝒯.opParent i))).birthScale
            ((C.pi n (𝒯.label (𝒯.stepParent (𝒯.opParent i))).ord_le).unionSites Z)
      else n + 1 := by
  set p := 𝒯.stepParent (𝒯.opParent i)
  set S := (C.pi (n + 1) (𝒯.label i).ord_le).unionSites X
  refine eq_of_forall_ge_iff fun j ↦ ?_
  rcases le_or_gt j n with hj | hj
  · have hsub : (𝒯.descentRegions p).Z j ⊆ (𝒯.label p).Z n :=
      ((𝒯.descentRegions p).Z_mono hj).trans (𝒯.descentRegions_Z_last p).subset
    have hne : S.Nonempty :=
      CubeGrid.unionSites_nonempty.2 (Label.nonempty_of_mem_largeComponents hX)
    rw [← RegionHistory.nonempty_inter_Z_iff hne, 𝒯.descentRegions_Z_succ i hj,
      ← inter_eq_left.2 hsub, inter_right_comm, inter_assoc,
      𝒯.inter_Z_eq_biUnion_oldIn _ ((𝒯.largeComponents_label i).subset hX),
      inter_biUnion, biUnion_nonempty]
    split_ifs with h
    · rw [inf'_le_iff]
      refine exists_congr fun Z ↦ and_congr_right fun hZ ↦ ?_
      exact RegionHistory.nonempty_inter_Z_iff (CubeGrid.unionSites_nonempty.2
        (Label.nonempty_of_mem_largeComponents (Label.mem_componentsIn.1 hZ).1))
    · exact iff_of_false (fun ⟨Z, hZ, _⟩ ↦ h ⟨Z, hZ⟩) (not_le.mpr (Nat.lt_succ_of_le hj))
  · refine iff_of_true ((𝒯.birthScale_descentRegions_le i hX).trans hj) ?_
    split_ifs with h
    · obtain ⟨Z, hZ⟩ := h
      exact (inf'_le _ hZ).trans
        ((𝒯.birthScale_descentRegions_le p (Label.mem_componentsIn.1 hZ).1).trans hj.le)
    · exact hj

end CoreLean.WilsonLoop.TermGenealogy
