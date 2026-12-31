module

public import CoreLean.WilsonLoop.Core.CyclicArcHull
public import CoreLean.WilsonLoop.Proof.FiniteCyclicArc

/-!
# Maximal arcs of a set of places — [WL] `def:groups-of-step`

`CyclicArc.maximalArcs` partitions a set of places into maximal intervals. Arcs with
the same places are ranked by their starts, preferring the prescribed piece boundaries.
This fixes the order for reading a fully covered loop.
-/

@[expose] public section

open Finset Fin.NatCast Fin.CommRing

noncomputable section

namespace CoreLean.WilsonLoop.CyclicArc

private theorem union_from_offset {n : ℕ} {a b : CyclicArc n} {d : ℕ}
    (hd : d < a.len) (he : a.pos d = b.start) :
    ∃ c : CyclicArc n, c.positions = a.positions ∪ b.positions := by
  have : NeZero n := ⟨a.start.pos.ne'⟩
  have shift (i : ℕ) : a.pos (d + i) = b.pos i := by
    rw [pos_eq_add, pos_eq_add, ← he, pos_eq_add, Nat.cast_add, add_assoc]
  let c : CyclicArc n := ⟨a.start, min n (max a.len (d + b.len)), min_le_left _ _⟩
  refine ⟨c, Subset.antisymm ?_ (union_subset ?_ ?_)⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_positions.1 hx
    change i < min n (max a.len (d + b.len)) at hi
    by_cases h : i < a.len
    · exact mem_union_left _ (pos_mem_positions h)
    exact mem_union_right _ (mem_positions.2 ⟨i - d, by omega,
      by rw [← shift, Nat.add_sub_of_le (by omega)]; rfl⟩)
  · intro x hx
    exact mem_positions_iff_val_sub_lt.2 (lt_min (Fin.isLt _)
      (lt_max_of_lt_left (mem_positions_iff_val_sub_lt.1 hx)))
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_positions.1 hx
    rw [← shift]
    by_cases h : d + i < n
    · exact mem_positions.2 ⟨d + i, lt_min h (by omega), rfl⟩
    exact mem_positions_iff_val_sub_lt.2 (lt_min (Fin.isLt _) (by omega))

variable {κ : Type*} [DecidableEq κ] {P : κ → ℕ} {I J : Σ c, CyclicArc (P c)}
  {S E : Set (Σ c, Fin (P c))}

/-- Overlapping arcs of the loops have an arc as their union ([WL] `def:groups-of-step`). -/
theorem exists_places_eq_union (h : ¬Disjoint (places I) (places J)) :
    ∃ K, places K = places I ∪ places J := by
  obtain ⟨p, hi, hj⟩ := not_disjoint_iff.1 h
  have e := (fst_eq_of_mem_places hi).symm.trans (fst_eq_of_mem_places hj)
  rcases I with ⟨c, a⟩
  rcases J with ⟨c', b⟩
  obtain rfl : c = c' := e
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hi
  have hy : x ∈ b.positions := mem_places_mk.1 hj
  obtain ⟨i, hi, rfl⟩ := mem_positions.1 (show x ∈ a.positions from hx)
  obtain ⟨j, hj, he⟩ := mem_positions.1 hy
  have : NeZero (P c) := ⟨a.start.pos.ne'⟩
  have offset {a b : CyclicArc (P c)} {i j : ℕ} (e : a.pos i = b.pos j) (h : j ≤ i) :
      a.pos (i - j) = b.start := by
    rw [pos_eq_add, pos_eq_add] at e
    rw [pos_eq_add, Nat.cast_sub h, ← add_sub_assoc, e, add_sub_cancel_right]
  suffices ∃ u : CyclicArc (P c), u.positions = a.positions ∪ b.positions by
    obtain ⟨u, hu⟩ := this
    exact ⟨⟨c, u⟩, by simp [places, hu, map_union]⟩
  rcases le_total j i with h | h
  · exact union_from_offset (by omega) (offset he.symm h)
  rw [union_comm]
  exact union_from_offset (by omega) (offset he h)

open scoped Classical in
/-- Rank the starting places on each loop, taking piece starts first
([WL] `def:groups-of-step`). -/
def startRank (E : Set (Σ c, Fin (P c))) (I : Σ c, CyclicArc (P c)) : ℕ :=
  if ⟨I.1, I.2.start⟩ ∈ E then I.2.start.val else P I.1 + I.2.start.val

/-- Maximal arcs with the prescribed tie breaking, also for an arbitrary family
of loops ([WL] `def:groups-of-step`). -/
def maximalArcSet (S E : Set (Σ c, Fin (P c))) : Set (Σ c, CyclicArc (P c)) :=
  {I | 0 < I.2.len ∧ (places I : Set _) ⊆ S ∧
    (∀ J, places I ⊆ places J → (places J : Set _) ⊆ S → places J ⊆ places I) ∧
    ∀ J, places J = places I → startRank E I ≤ startRank E J}

variable [Finite κ]

open scoped Classical in
/-- The maximal nonempty arcs in `S`, preferring starts in `E` and breaking remaining
ties by the least index ([WL] `def:groups-of-step`). -/
def maximalArcs (S E : Set (Σ c, Fin (P c))) : Finset (Σ c, CyclicArc (P c)) :=
  (Set.toFinite (maximalArcSet S E)).toFinset

omit [DecidableEq κ] in
/-- Membership in the ranked family of maximal arcs ([WL] `def:groups-of-step`). -/
theorem mem_maximalArcs : I ∈ maximalArcs S E ↔
    0 < I.2.len ∧ (places I : Set _) ⊆ S ∧
    (∀ J, places I ⊆ places J → (places J : Set _) ⊆ S → places J ⊆ places I) ∧
    ∀ J, places J = places I → startRank E I ≤ startRank E J := by
  simp only [maximalArcs, Set.Finite.mem_toFinset, maximalArcSet, Set.mem_ofPred_eq]

omit [DecidableEq κ] in
/-- The finite enumeration has exactly the specified arcs ([WL] `def:groups-of-step`). -/
theorem mem_maximalArcSet_iff : I ∈ maximalArcSet S E ↔ I ∈ maximalArcs S E :=
  mem_maximalArcs.symm

omit [DecidableEq κ] [Finite κ] in
/-- The arcs through one place form a finite set even on an arbitrary family
of loops, so a maximal arc contains it ([WL] `def:groups-of-step`). -/
theorem exists_mem_maximalArcSet {p} (hp : p ∈ S) :
    ∃ I ∈ maximalArcSet S E, p ∈ places I := by
  classical
  have fin {T : Set (Σ c, CyclicArc (P c))} (h : ∀ I ∈ T, p ∈ places I) : T.Finite := by
    refine (Set.finite_range (fun a : CyclicArc (P p.1) ↦
      (⟨p.1, a⟩ : Σ c, CyclicArc (P c)))).subset ?_
    rintro ⟨c, a⟩ ha
    obtain rfl : p.1 = c := fst_eq_of_mem_places (h _ ha)
    exact ⟨a, rfl⟩
  let T := (fin (T := {I | p ∈ places I ∧ (places I : Set _) ⊆ S}) fun _ h ↦ h.1).toFinset
  have ht : T.Nonempty := by
    rcases p with ⟨c, x⟩
    refine ⟨⟨c, x, 1, x.pos⟩, ?_⟩
    simpa [T, places, positions, pos, Nat.mod_eq_of_lt x.isLt] using hp
  obtain ⟨I, hi, hmax⟩ := T.exists_max_image (fun I ↦ #(places I)) ht
  obtain ⟨hpi, his⟩ : p ∈ places I ∧ (places I : Set _) ⊆ S := (Set.Finite.mem_toFinset _).1 hi
  let U := (fin (T := {J | places J = places I}) fun J h ↦
    (show places J = places I from h).symm ▸ hpi).toFinset
  obtain ⟨J, hj, hmin⟩ := U.exists_min_image (startRank E) ⟨I, by simp [U]⟩
  have he : places J = places I := (Set.Finite.mem_toFinset _).1 hj
  refine ⟨J, ?_, he.symm ▸ hpi⟩
  simp only [maximalArcSet, Set.mem_ofPred_eq]
  rw [← card_places, he]
  refine ⟨card_pos.2 ⟨_, hpi⟩, his, fun K hk hs ↦ ?_, fun K hk ↦ ?_⟩
  · exact (eq_of_subset_of_card_le hk (hmax K ((Set.Finite.mem_toFinset _).2
      ⟨hk hpi, hs⟩))).symm.subset
  · exact hmin K ((Set.Finite.mem_toFinset _).2 hk)

/-- Maximal arcs cover the set ([WL] `def:groups-of-step`). -/
theorem mem_biUnion_maximalArcs {p} :
    p ∈ (maximalArcs S E).biUnion places ↔ p ∈ S := by
  rw [mem_biUnion]
  refine ⟨fun ⟨_, hi, hp⟩ ↦ (mem_maximalArcs.1 hi).2.1 hp, fun hp ↦ ?_⟩
  obtain ⟨I, hi, hp⟩ := exists_mem_maximalArcSet (E := E) hp
  exact ⟨I, mem_maximalArcSet_iff.1 hi, hp⟩

omit [DecidableEq κ] [Finite κ] in
/-- Distinct maximal pieces have no common bond ([WL] `def:groups-of-step`). -/
theorem pairwiseDisjoint_maximalArcSet :
    (maximalArcSet S E).PairwiseDisjoint places := by
  classical
  intro I hi J hj hne
  by_contra h
  obtain ⟨p, hpi, hpj⟩ := not_disjoint_iff.1 h
  have e := (fst_eq_of_mem_places hpi).symm.trans (fst_eq_of_mem_places hpj)
  obtain ⟨K, hk⟩ := exists_places_eq_union h
  obtain ⟨-, his, him, hir⟩ := hi
  obtain ⟨-, hjs, hjm, hjr⟩ := hj
  have hs : (places K : Set _) ⊆ S := by rw [hk, coe_union]; exact Set.union_subset his hjs
  have hik : places I ⊆ places K := by rw [hk]; exact subset_union_left
  have hjk : places J ⊆ places K := by rw [hk]; exact subset_union_right
  have he : places I = places J := Subset.antisymm
    (hik.trans (hjm K hjk hs)) (hjk.trans (him K hik hs))
  have hr := le_antisymm (hir J he.symm) (hjr I he)
  have hl := congrArg Finset.card he
  rw [card_places, card_places] at hl
  rcases I with ⟨c, a, l, ha⟩
  rcases J with ⟨c', b, m, hb⟩
  obtain rfl : c = c' := e
  obtain rfl : l = m := hl
  have hab : a = b := by
    apply Fin.ext
    simp only [startRank] at hr
    split_ifs at hr <;> omega
  exact hne (by rw [hab])

omit [DecidableEq κ] in
/-- Distinct maximal intervals have no common bond ([WL] `def:groups-of-step`). -/
theorem pairwiseDisjoint_maximalArcs :
    (maximalArcs S E : Set (Σ c, CyclicArc (P c))).PairwiseDisjoint places :=
  fun _ hi _ hj ↦ pairwiseDisjoint_maximalArcSet
    (mem_maximalArcSet_iff.2 hi) (mem_maximalArcSet_iff.2 hj)

omit [DecidableEq κ] [Finite κ] in
/-- Ranking selects a prescribed start if one is available ([WL] `def:groups-of-step`). -/
theorem start_mem_of_mem_maximalArcSet (h : I ∈ maximalArcSet S E)
    (he : places J = places I) (hj : ⟨J.1, J.2.start⟩ ∈ E) : ⟨I.1, I.2.start⟩ ∈ E := by
  have hle := h.2.2.2 J he
  have e : J.1 = I.1 := fst_eq_of_mem_places (I := I)
    (he ▸ mem_places_mk.2 (start_mem_positions (a := J.2) (by
      rw [← card_positions]
      have := congrArg Finset.card he
      rw [card_places, card_places] at this
      rw [card_positions, this]
      exact h.1)))
  by_contra hn
  rw [startRank, startRank, ite_eq_left hj, ite_eq_right hn] at hle
  have := congrArg P e
  omega

omit [DecidableEq κ] in
/-- Whenever a maximal interval admits a prescribed start, its chosen start is
prescribed ([WL] `def:groups-of-step`). -/
theorem start_mem_of_mem_maximalArcs (h : I ∈ maximalArcs S E)
    (he : places J = places I) (hj : ⟨J.1, J.2.start⟩ ∈ E) : ⟨I.1, I.2.start⟩ ∈ E :=
  start_mem_of_mem_maximalArcSet (mem_maximalArcSet_iff.2 h) he hj

omit [DecidableEq κ] in
/-- If all intervals are on one loop, taking the hull gives a single interval
([WL] `def:groups-of-step`). -/
theorem subsingleton_maximalArcs_hullPlaces
    (h : ∀ I ∈ maximalArcs (hullPlaces S) E, ∀ J ∈ maximalArcs (hullPlaces S) E, I.1 = J.1) :
    (maximalArcs (hullPlaces S) E : Set (Σ c, CyclicArc (P c))).Subsingleton := by
  classical
  intro I hi J hj
  by_contra hne
  have hdis := pairwiseDisjoint_maximalArcs hi hj hne
  have one (p) (hp : p ∈ S) : p.1 = I.1 := by
    obtain ⟨K, hk, hp'⟩ := mem_biUnion.1 (mem_biUnion_maximalArcs (E := E) |>.2
      (subset_hullPlaces S hp))
    exact (fst_eq_of_mem_places hp').trans (h K hk I hi)
  obtain ⟨-, his, him, -⟩ := mem_maximalArcs.1 hi
  obtain ⟨hj0, hjs, -, -⟩ := mem_maximalArcs.1 hj
  have hji : places J ⊆ places I := by
    cases he : loopHull S with
    | some K =>
      rw [hullPlaces_of_loopHull_eq_some he] at his hjs
      exact (coe_subset.1 hjs).trans
        (him K (coe_subset.1 his) (hullPlaces_of_loopHull_eq_some he).symm.subset)
    | none =>
      rw [hullPlaces_of_loopHull_eq_none he] at hjs
      have hp := hjs (mem_places_mk.2 (start_mem_positions hj0))
      have := isSome_loopHull_iff.2 ⟨J.1, ⟨_, hp⟩, fun p h ↦ (one p h).trans (one _ hp).symm⟩
      simp [he] at this
  have hp := mem_places_mk.2 (start_mem_positions hj0)
  exact disjoint_left.1 hdis (hji hp) hp

end CoreLean.WilsonLoop.CyclicArc
