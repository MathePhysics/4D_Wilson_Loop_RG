module

public import CoreLean.WilsonLoop.Core.AssignedTermLocal

/-!
# Independence of the assignment from distant components

Core, `cor:assigned-terms`(ii). The minimisation takes place over all inner cubes.
A minimal choice can nevertheless use only inner sets next to an outer cube.
Comparison in both directions gives equality of the two minima and of all their
minimisers, even when there are no admissible choices.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ} [NeZero m] {κ κ' : Type*} [Fintype κ] [Fintype κ']
  {X J : κ → Finset (Fin 4 → ZMod m)} {X' J' : κ' → Finset (Fin 4 → ZMod m)}
  {P S Y U T : Finset (Fin 4 → ZMod m)} {R : ℕ} {σ : ℕ → Finset (Fin 4 → ZMod m)}

/-- Every component within one coarse layer of the assigned domain has the
same set of cubes and the same sources in the second choice. -/
def AssignedMatches (R : ℕ) (Y : Finset (Fin 4 → ZMod m))
    (X J : κ → Finset (Fin 4 → ZMod m)) (X' J' : κ' → Finset (Fin 4 → ZMod m)) : Prop :=
  ∀ k, (enlargeIter R (X k) ∩ Y).Nonempty → ∃ l, X' l = X k ∧ J' l = J k

variable (hg : PieceGeometry X J P S R) (hg' : PieceGeometry X' J' P S R)
  (hR : 22 ≤ R) (h : AssignedMatches R Y X J X' J') (h' : AssignedMatches R Y X' J' X J)

include hg hR h in
private theorem assigned_transfer_join (hU : U ⊆ Y) (ht : IsMinimalJoin X J U T) :
    T ⊆ innerCubes X' ∧
    U ⊆ (wallGraph (ZMod m)).touchingPart (U ∪ T) (besideSources J') := by
  have transfer (k : κ) {c} (hc : c ∈ U ∪ T) (hk : c ∈ enlargeIter 3 (X k)) :
      ∃ l, X' l = X k ∧ J' l = J k := by
    apply h k
    rcases mem_union.1 hc with hu | ht'
    · exact ⟨c, mem_inter.2 ⟨enlargeIter_mono_left (by omega) _ hk, hU hu⟩⟩
    obtain ⟨d, hd⟩ := ht.inter_enlarge_nonempty hg.disjoint ht' hk
    obtain ⟨x, hx, hxd⟩ := mem_enlargeIter.1 (mem_inter.1 hd).1
    obtain ⟨y, hy, hyd⟩ := mem_enlarge.1 (mem_inter.1 hd).2
    exact ⟨y, mem_inter.2 ⟨mem_enlargeIter.2
      ⟨x, hx, (hxd.trans hyd.symm).mono (by omega)⟩, hU hy⟩⟩
  constructor
  · intro c hc
    obtain ⟨k, hk⟩ := mem_innerCubes.1 (ht.subset hc)
    obtain ⟨l, hl, _⟩ := transfer k (mem_union_right _ hc) hk
    exact mem_innerCubes.2 ⟨l, hl.symm ▸ hk⟩
  · intro c hc
    obtain ⟨hc', hm⟩ := SimpleGraph.mem_touchingPart.1 (ht.joins hc)
    obtain ⟨d, hd, hd'⟩ := not_disjoint_iff.1 hm
    obtain ⟨k, e, he, hde⟩ := mem_besideSources.1 hd'
    have hk : d ∈ enlargeIter 3 (X k) := by
      by_contra hn
      apply hg.gap k e he d hn
      rcases hde with rfl | hde
      · exact near_refl _ _
      exact (touch_of_adj hde).symm.mono (by omega)
    obtain ⟨l, _, hl⟩ := transfer k (SimpleGraph.mem_part_componentsIn.1 hd).2.1 hk
    exact SimpleGraph.mem_touchingPart.2 ⟨hc', not_disjoint_iff.2
      ⟨d, hd, mem_besideSources.2 ⟨l, e, hl.symm ▸ he, hde⟩⟩⟩

include hg hg' hR h h' in
theorem assigned_minimalJoin (hU : U ⊆ Y) (ht : IsMinimalJoin X J U T) :
    IsMinimalJoin X' J' U T := by
  obtain ⟨hn, hj⟩ := assigned_transfer_join hg hR h hU ht
  refine ⟨hn, hj, le_antisymm ?_ (ParamExp.joinNumber_le hn hj)⟩
  obtain ⟨T', hn', hj', he⟩ := ParamExp.exists_card_eq_joinNumber hn hj
  obtain ⟨hn'', hj''⟩ := assigned_transfer_join hg' hR h' hU
    (show IsMinimalJoin X' J' U T' from ⟨hn', hj', he⟩)
  rw [ht.card_eq, ← he]
  exact ParamExp.joinNumber_le hn'' hj''

include hg hR h in
/-- The last domain detects every component used at an earlier stage. -/
theorem assigned_pieceDomain_subset (hp : P ⊆ Y) (hs : ∀ i < 3, σ i ⊆ Y) :
    (∀ i ≤ 3, pieceDomain X (P ∪ S) σ i ⊆ pieceDomain X' (P ∪ S) σ i) ∧
      indexDomain X (P ∪ S) σ 3 ⊆ indexDomain X' (P ∪ S) σ 3 := by
  have hm (k : κ) (hk : (X k ∩ pieceDomain X (P ∪ S) σ 3).Nonempty) :
      ∃ l, X' l = X k := by
    obtain ⟨c, hc, y, hy, hcy⟩ := hg.exists_near_component le_rfl hk
    have hy' : y ∈ Y := hy.elim (fun hh ↦ hp hh) fun ⟨i, hi, hh⟩ ↦ hs i hi hh
    obtain ⟨l, hl, _⟩ := h k ⟨y, mem_inter.2 ⟨mem_enlargeIter.2
      ⟨c, hc, hcy.mono (by omega)⟩, hy'⟩⟩
    exact ⟨l, hl⟩
  have hd : ∀ i ≤ 3, pieceDomain X (P ∪ S) σ i ⊆ pieceDomain X' (P ∪ S) σ i := by
    intro i
    induction i with
    | zero =>
      intro _ c hc
      rcases mem_pieceBase.1 hc with he | ⟨k, hk, hck⟩
      · exact subset_pieceBase he
      have hx : (X k ∩ pieceDomain X (P ∪ S) σ 3).Nonempty := by
        refine ⟨c, mem_inter.2 ⟨hck, pieceDomain_mono (Nat.zero_le 3) ?_⟩⟩
        exact hc
      obtain ⟨l, hl⟩ := hm k hx
      exact mem_pieceBase.2 (.inr ⟨l, by rw [hl]; exact hk, by rw [hl]; exact hck⟩)
    | succ i ih =>
      intro hi
      have hb := enlarge_mono (union_subset_union (ih (by omega)) (show σ i ⊆ σ i from subset_rfl))
      refine union_subset_union hb ?_
      intro c hc
      obtain ⟨k, hk, hck⟩ := mem_meetingUnion.1 hc
      have hx := nonempty_inter_pieceDomain_succ (X := X) (D := P ∪ S) (σ := σ)
        (k := k) (i := i) hk
      obtain ⟨l, hl⟩ := hm k (hx.mono (inter_subset_inter subset_rfl (pieceDomain_mono hi)))
      exact mem_meetingUnion.2 ⟨l, by rw [hl]; exact hk.mono (inter_subset_inter subset_rfl hb),
        by rw [hl]; exact hck⟩
  refine ⟨hd, ?_⟩
  intro c hc
  rw [mem_indexDomain] at hc ⊢
  rcases hc with h₁ | h₂ | ⟨k, hk, hck⟩
  · exact .inl h₁
  · exact .inr (.inl h₂)
  obtain ⟨l, hl⟩ := hm k hk
  exact .inr (.inr ⟨l, by rw [hl]; exact hk.mono (inter_subset_inter subset_rfl (hd 3 le_rfl)),
    by rw [hl]; exact hck⟩)

include hg hg' hR h h' in
/-- **The share is unchanged by the other components** (Core, `cor:assigned-terms`(ii)).
Only the components whose one-layer neighbourhoods meet `Y` must correspond. -/
theorem assignedShare_congr :
    assignedShare X J P S σ R Y = assignedShare X' J' P S σ R Y := by
  by_cases hx : P ⊆ Y ∧ ∀ i < 3, σ i ⊆ Y
  · have he := Subset.antisymm (assigned_pieceDomain_subset hg hR h hx.1 hx.2).2
      (assigned_pieceDomain_subset hg' hR h' hx.1 hx.2).2
    have hu : assignedJoins (innerCubes X) (besideSources J) σ =
        assignedJoins (innerCubes X') (besideSources J') σ := by
      ext T
      rw [mem_assignedJoins, mem_assignedJoins]
      exact ⟨fun ht i hi ↦ assigned_minimalJoin hg hg' hR h h' (hx.2 i hi) (ht i hi),
        fun ht i hi ↦ assigned_minimalJoin hg' hg hR h' h (hx.2 i hi) (ht i hi)⟩
    unfold assignedShare assignedPiece
    rw [he, hu]
  · have hz : assignedShare X J P S σ R Y = 0 :=
      not_ne_iff.mp fun hn ↦ hx (subset_of_assignedPiece_ne_zero hn)
    rw [hz]
    exact (not_ne_iff.mp fun hn ↦ hx (subset_of_assignedPiece_ne_zero hn)).symm

end CoreLean.WilsonLoop.Cubes


namespace CoreLean.WilsonLoop.StepFrame

open Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {t t' : FormedTerm C G n}
  {ρ : t.1.label.RChoice} {ρ' : t'.1.label.RChoice}
  {P S Y : Finset (C.pi n t.1.label.ord_le).Idx}
  {σ : ℕ → Finset (C.pi n t.1.label.ord_le).Idx}

/-- The sources are determined by the components as sets of cubes. -/
theorem assignedMatches_of_nearTreated (he : nearTreated ρ Y ⊆ nearTreated ρ' Y) :
    AssignedMatches (C.R n) Y (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated)
      (fun X : ρ'.treated ↦ X.val) (t'.1.label.pieceSources ρ'.treated) := by
  intro X hx
  obtain ⟨z, hz⟩ := (unionSites_nonempty (g := C.pi n t.1.label.ord_le)).2 hx
  obtain ⟨ha, hb⟩ := mem_inter.1 (mem_unionSites.1 hz)
  have hm : X.val ∈ nearTreated ρ Y := mem_filter.2
    ⟨X.property, not_disjoint_iff.2 ⟨z, mem_unionSites.2 hb,
      assigned_componentNbhd X.val (mem_unionSites.2 ha)⟩⟩
  exact ⟨⟨X.val, (mem_filter.1 (he hm)).1⟩, rfl, rfl⟩

/-- Coefficients for two labels agreeing on the nearby treated components. -/
theorem assignedShare_eq_of_nearTreated (hR : 22 ≤ C.R n)
    (he : nearTreated ρ Y = nearTreated ρ' Y)
    (hg : PieceGeometry (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated)
      P S (C.R n))
    (hg' : PieceGeometry (fun X : ρ'.treated ↦ X.val) (t'.1.label.pieceSources ρ'.treated)
      P S (C.R n)) :
    assignedShare (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated) P S σ (C.R n) Y =
      assignedShare (fun X : ρ'.treated ↦ X.val) (t'.1.label.pieceSources ρ'.treated)
        P S σ (C.R n) Y :=
  assignedShare_congr hg hg' hR (assignedMatches_of_nearTreated he.subset)
    (assignedMatches_of_nearTreated he.symm.subset)

end CoreLean.WilsonLoop.StepFrame

end
