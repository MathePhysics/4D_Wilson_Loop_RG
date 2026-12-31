module

public import CoreLean.WilsonLoop.Proof.ComponentPieces

/-!
# Starts of pieces — [WL] `def:groups-of-step`

The first place of a proper maximal interval has no covered predecessor. Trace this
property back through the single-loop hull, traversal filling and the gaps between
tied pieces. Only the starts of the original pieces can remain.

`TermConstituent.startsOf` depends on one constituent, as needed for the flat
comparison in [WL] `prop:interior-groups`(i). The argument for proper intervals
does not require the single-loop hull to preserve the arc set.
-/

@[expose] public section

open Finset Fin.NatCast Fin.CommRing

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*}

namespace CyclicArc

variable {P : κ → ℕ} {S E : Set (Σ c, Fin (P c))} {p : Σ c, Fin (P c)}
  {I : Σ c, CyclicArc (P c)}

/-- The preceding bond on the same loop
([WL] `def:groups-of-step`). -/
def prevPlace (p : Σ c, Fin (P c)) : Σ c, Fin (P c) :=
  haveI := p.2.neZero
  ⟨p.1, p.2 - 1⟩

/-- Each place of an arc either starts it or has its predecessor in the arc
([WL] `def:groups-of-step`). -/
theorem head_eq_or_prevPlace_mem (hp : p ∈ places I) :
    head I = p ∨ prevPlace p ∈ places I := by
  rcases I with ⟨c, a⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hp
  obtain ⟨i, hi, rfl⟩ := mem_positions.1 (show x ∈ a.positions from hx)
  have := a.start.neZero
  cases i with
  | zero => left; rw [pos_zero]; rfl
  | succ i =>
    right
    change ⟨c, a.pos (i + 1) - 1⟩ ∈ places (P := P) ⟨c, a⟩
    rw [mem_places_mk]
    have h : a.pos (i + 1) - 1 = a.pos i := by
      rw [pos_eq_add, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right,
        pos_eq_add]
    rw [h]
    exact pos_mem_positions (by omega)

/-- The bond before a proper piece is uncovered ([WL] `def:groups-of-step`). -/
theorem prevPlace_head_notMem_of_mem_maximalArcSet (hi : I ∈ maximalArcSet S E)
    (hl : I.2.len < P I.1) : prevPlace (head I) ∉ S := by
  intro hp
  rcases I with ⟨c, a⟩
  obtain ⟨-, hs, hmax, -⟩ := hi
  have := a.start.neZero
  let b : CyclicArc (P c) := ⟨a.start - 1, a.len + 1, hl⟩
  have shift (i : ℕ) : b.pos (i + 1) = a.pos i := by
    rw [pos_eq_add, Nat.cast_add, Nat.cast_one, add_comm (i : Fin (P c)), ← add_assoc]
    change a.start - 1 + 1 + _ = _
    rw [sub_add_cancel, pos_eq_add]
  have sub : a.positions ⊆ b.positions := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_positions.1 hx
    exact mem_positions.2 ⟨i + 1, Nat.succ_lt_succ hi, shift i⟩
  have hb : (places (P := P) ⟨c, b⟩ : Set _) ⊆ S := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hq
    obtain ⟨i, hi, rfl⟩ := mem_positions.1 (show x ∈ b.positions from hx)
    cases i with
    | zero => rw [pos_zero]; exact hp
    | succ i =>
      rw [shift]
      exact hs (mem_places_mk.2 (pos_mem_positions (Nat.lt_of_succ_lt_succ hi)))
  have h := card_le_card (hmax ⟨c, b⟩ (map_subset_map.2 sub) hb)
  rw [card_places, card_places] at h
  exact Nat.not_succ_le_self a.len h

/-- A proper maximal interval cannot be extended at the start
([WL] `def:groups-of-step`). -/
theorem prevPlace_head_notMem [Finite κ] (hi : I ∈ maximalArcs S E)
    (hl : I.2.len < P I.1) : prevPlace (head I) ∉ S :=
  prevPlace_head_notMem_of_mem_maximalArcSet (mem_maximalArcSet_iff.2 hi) hl

/-- A boundary of the hull belongs to the original set
([WL] `def:groups-of-step`). -/
theorem mem_of_mem_hullPlaces_of_prevPlace_notMem (hp : p ∈ hullPlaces S)
    (hn : prevPlace p ∉ hullPlaces S) : p ∈ S := by
  cases h : loopHull S with
  | none => rwa [hullPlaces_of_loopHull_eq_none h] at hp
  | some I =>
    rw [hullPlaces_of_loopHull_eq_some h] at hp hn
    have he := (head_eq_or_prevPlace_mem (I := I) hp).resolve_right hn
    rw [← he]
    exact start_mem_of_loopHull_eq_some h

/-- A full loop admits every start on that loop ([WL] `def:groups-of-step`). -/
theorem exists_full_with_head (hl : I.2.len = P I.1) (he : p.1 = I.1) :
    ∃ J, places J = places I ∧ head J = p := by
  rcases I with ⟨d, a⟩
  rcases p with ⟨c, x⟩
  obtain rfl : c = d := he
  let b : CyclicArc (P c) := ⟨x, _, le_rfl⟩
  have ha : a.positions = univ :=
    eq_univ_of_card _ (by rw [card_positions, Fintype.card_fin]; exact hl)
  have hb : b.positions = univ :=
    eq_univ_of_card _ (by rw [card_positions, Fintype.card_fin])
  exact ⟨⟨c, b⟩, by simp [places, ha, hb], rfl⟩

variable [DecidableEq κ]

/-- An added gap lies on the loop of its first endpoint ([WL] `def:groups-of-step`). -/
theorem exists_fst_eq_of_mem_arcGap {A B : Option (Σ c, CyclicArc (P c))}
    (hp : p ∈ arcGap A B) : ∃ I, A = some I ∧ I.1 = p.1 := by
  rcases arcGap_eq_empty_or A B with h | ⟨c, a, b, ha, -, -, h | h⟩
  · simp [h] at hp
  all_goals rw [h] at hp; exact ⟨_, ha, (fst_eq_of_mem_places hp).symm⟩

/-- A gap between two nonempty arcs starts immediately after one of them
([WL] `def:groups-of-step`). -/
theorem prevPlace_mem_of_mem_arcGap {A B : Option (Σ c, CyclicArc (P c))}
    (ha : ∀ I, A = some I → 0 < I.2.len ∧ (places I : Set _) ⊆ S)
    (hb : ∀ I, B = some I → 0 < I.2.len ∧ (places I : Set _) ⊆ S)
    (hg : (arcGap A B : Set _) ⊆ S) (hp : p ∈ arcGap A B) : prevPlace p ∈ S := by
  rcases arcGap_eq_empty_or A B with h | ⟨c, a, b, hA, hB, -, h⟩
  · simp [h] at hp
  have after {x y : CyclicArc (P c)}
      (hx : 0 < x.len ∧ (places (P := P) ⟨c, x⟩ : Set _) ⊆ S)
      (he : arcGap A B = places ⟨c, gapAfter x y⟩) : prevPlace p ∈ S := by
    rw [he] at hg hp
    rcases head_eq_or_prevPlace_mem hp with rfl | hprev
    · have := x.start.neZero
      apply hx.2
      change ⟨c, (gapAfter x y).start - 1⟩ ∈ places (P := P) ⟨c, x⟩
      rw [mem_places_mk, start_gapAfter]
      have shift : x.pos x.len - 1 = x.pos (x.len - 1) := by
        rw [pos_eq_add, pos_eq_add, Nat.cast_sub hx.1, Nat.cast_one, add_sub_assoc]
      rw [shift]
      exact pos_mem_positions (Nat.sub_lt hx.1 Nat.one_pos)
    · exact hg hprev
  exact h.elim (after (ha _ hA)) (after (hb _ hB))

end CyclicArc

open CyclicArc

variable [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}
  {S : Set (Σ c, Fin (γ c).length)} {p : Σ c, Fin (γ c).length}

omit [DecidableEq κ] in
/-- Traversal filling cannot create a first place after an uncovered bond
([WL] `def:groups-of-step`). -/
theorem mem_of_mem_traversalFill_of_prevPlace_notMem {s : ℕ}
    (hp : p ∈ traversalFill (γ := γ) s S)
    (hn : prevPlace p ∉ traversalFill (γ := γ) s S) : p ∈ S := by
  rcases p with ⟨c, x⟩
  obtain ⟨⟨i, a⟩, ha, b, hb, ea, eb, hax, hxb⟩ := Set.mem_blockFill.1 hp
  obtain rfl : i = c := congrArg Prod.fst ea
  change a.val ≤ x.val at hax
  rcases hax.eq_or_lt with h | h
  · exact Fin.ext h ▸ ha
  have := x.neZero
  have hx : (x - 1).val = x.val - 1 :=
    Fin.val_sub_one_of_ne_zero (by intro e; rw [e, Fin.val_zero] at h; omega)
  have h₁ : a.val ≤ (x - 1).val := by omega
  have h₂ : (x - 1).val ≤ x.val := by omega
  have he : (x - 1).val / s = x.val / s := by
    refine le_antisymm (Nat.div_le_div_right h₂) ?_
    have eq : a.val / s = x.val / s := congrArg Prod.snd ea
    rw [← eq]
    exact Nat.div_le_div_right h₁
  exfalso
  apply hn
  have e : (i, x.val / s) = (i, (x - 1).val / s) := by rw [he]
  exact Set.mem_blockFill.2 ⟨_, ha, _, hb, ea.trans e, eb.trans e, h₁, h₂.trans hxb⟩

namespace TermConstituent

/-- Starting ends in [WL] `def:groups-of-step`. An occupied bond must start
each component piece containing it, even if the one-loop hull is full. The
occurrence intervals give geometric candidates subject to the class's factors. -/
def startsOf : TermConstituent γ hk hk' → Set (Σ c, Fin (γ c).length)
  | .inl (.inl W) => CyclicArc.head '' (W.2.intervals : Set _)
  | .inl (.inr v) => ⋃ W ∈ v.1, CyclicArc.head '' (W.2.intervals : Set _)
  | .inr M => {p | p ∈ M.occupied ∧ ∀ P ∈ (M.groups TermGroup.body).parts,
      ∀ I ∈ M.groupPieces P, p ∈ places I → head I = p}

variable {Inc : TermGroup C γ hk → TermGroup C γ hk → Prop}
  {u v : TermConstituent γ hk hk'}

private theorem old_arc_bounds (W : TermGroup C γ hk) (hw : (W.2.places : Set _) ⊆ S)
    (I) (hi : W.2.loopArc = some I) : 0 < I.2.len ∧ (places I : Set _) ⊆ S := by
  rw [InsertionGroup.places_eq_of_loopArc_eq_some hi] at hw
  exact ⟨W.2.len_pos I (by simp [InsertionGroup.loopArc_eq_some_iff.1 hi]), hw⟩

private theorem marked_arc_bounds
    (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))
    (hm : M.pieces ⊆ S) (I) (hi : M.loopArc = some I) :
    0 < I.2.len ∧ (places I : Set _) ⊆ S := by
  have hp := M.occupied_subset_pieces (MarkedConstituent.start_mem_of_loopArc_eq_some hi)
  rw [MarkedConstituent.pieces_eq_of_loopArc_eq_some hi] at hp hm
  exact ⟨by rw [← card_places]; exact card_pos.2 ⟨_, hp⟩, hm⟩

private theorem prevPlace_mem_of_mem_directedGap
    (hu : pieces Inc u ⊆ S) (hv : pieces Inc v ⊆ S)
    (hg : directedGap Inc u v ⊆ S) (hp : p ∈ directedGap Inc u v) : prevPlace p ∈ S := by
  rcases u with ((W | o) | M) <;> rcases v with ((V | w) | N) <;>
    simp only [directedGap, Set.mem_empty_iff_false] at hp
  · obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨h, hp⟩ := Set.mem_iUnion.1 hp
    exact prevPlace_mem_of_mem_arcGap
      (old_arc_bounds q fun _ hx ↦ hu (.inl (Set.mem_iUnion₂.2 ⟨q, hq, hx⟩))) (old_arc_bounds V hv)
      (fun _ hx ↦ hg (Set.mem_iUnion₂.2 ⟨q, hq, Set.mem_iUnion.2 ⟨h, hx⟩⟩)) hp
  · exact prevPlace_mem_of_mem_arcGap (marked_arc_bounds M hu) (old_arc_bounds V hv) hg hp
  · obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨h, hp⟩ := Set.mem_iUnion.1 hp
    exact prevPlace_mem_of_mem_arcGap (marked_arc_bounds M hu)
      (old_arc_bounds q fun _ hx ↦ hv (.inl (Set.mem_iUnion₂.2 ⟨q, hq, hx⟩)))
      (fun _ hx ↦ hg (Set.mem_iUnion₂.2 ⟨q, hq, Set.mem_iUnion.2 ⟨h, hx⟩⟩)) hp
  · exact prevPlace_mem_of_mem_arcGap (marked_arc_bounds M hu) (marked_arc_bounds N hv) hg hp

private theorem mem_startsOf_of_mem_pieces (hp : p ∈ pieces Inc u)
    (hn : prevPlace p ∉ pieces Inc u) : p ∈ startsOf u := by
  have old (W : TermGroup C γ hk) (hw : p ∈ W.2.places) (h : prevPlace p ∉ W.2.places) :
      p ∈ head '' (W.2.intervals : Set _) := by
    obtain ⟨I, hi, hx⟩ := W.2.mem_places.1 hw
    exact ⟨I, hi, (head_eq_or_prevPlace_mem hx).resolve_right
      (fun hprev ↦ h (W.2.places_subset_of_mem hi hprev))⟩
  rcases u with ((W | o) | M)
  · exact old W hp hn
  · rcases hp with hp | hp
    · obtain ⟨W, hw, hp⟩ := Set.mem_iUnion₂.1 hp
      exact Set.mem_iUnion₂.2 ⟨W, hw, old W hp fun h ↦
        hn (.inl (Set.mem_iUnion₂.2 ⟨W, hw, h⟩))⟩
    obtain ⟨W, hw, hp⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨V, hv, hp⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨h, hp⟩ := Set.mem_iUnion.1 hp
    exfalso
    apply hn
    exact prevPlace_mem_of_mem_arcGap
      (old_arc_bounds W fun _ hx ↦ .inl (Set.mem_iUnion₂.2 ⟨W, hw, hx⟩))
      (old_arc_bounds V fun _ hx ↦ .inl (Set.mem_iUnion₂.2 ⟨V, hv, hx⟩))
      (fun _ hx ↦ .inr (Set.mem_iUnion₂.2 ⟨W, hw, Set.mem_iUnion₂.2
        ⟨V, hv, Set.mem_iUnion.2 ⟨h, hx⟩⟩⟩)) hp
  · change p ∈ M.pieces at hp
    change prevPlace p ∉ M.pieces at hn
    refine ⟨mem_of_mem_hullPlaces_of_prevPlace_notMem hp hn, ?_⟩
    intro P hP I hi h
    exact (head_eq_or_prevPlace_mem h).resolve_right fun hx ↦ hn (M.occupied_subset_pieces
      (MarkedConstituent.groupPlaces_subset hP (MarkedConstituent.places_subset_groupPlaces hi hx)))

/-- Every start of an arc set is a constituent piece start ([WL] `def:groups-of-step`). -/
theorem exists_mem_startsOf_of_mem_arcSet {U : Set (TermConstituent γ hk hk')}
    (hp : p ∈ (mergeData Inc).arcSet U) (hn : prevPlace p ∉ (mergeData Inc).arcSet U) :
    ∃ u ∈ U, p ∈ startsOf u := by
  have hpre := mem_of_mem_traversalFill_of_prevPlace_notMem (γ := γ)
    (s := (C.pi (k + 1) hk').side / C.M) (S := (mergeData Inc).preArcSet U) hp hn
  have sub {u} (hu : u ∈ U) : pieces Inc u ⊆ (mergeData Inc).arcSet U :=
    ArcMergeData.pieces_subset_arcSet (D := mergeData Inc) hu
  rcases hpre with h | h
  · obtain ⟨u, hu, h⟩ := Set.mem_iUnion₂.1 h
    exact ⟨u, hu, mem_startsOf_of_mem_pieces (Inc := Inc) h (fun hx ↦ hn (sub hu hx))⟩
  obtain ⟨u, hu, h⟩ := Set.mem_iUnion₂.1 h
  obtain ⟨v, hv, h⟩ := Set.mem_iUnion₂.1 h
  obtain ⟨ht, h⟩ := Set.mem_iUnion.1 h
  have hg : gap Inc u v ⊆ (mergeData Inc).arcSet U :=
    ArcMergeData.gap_subset_arcSet (D := mergeData Inc) hu hv ht
  exfalso
  apply hn
  rcases h with h | h
  · exact prevPlace_mem_of_mem_directedGap (sub hu) (sub hv) (Set.union_subset_iff.1 hg).1 h
  · exact prevPlace_mem_of_mem_directedGap (sub hv) (sub hu) (Set.union_subset_iff.1 hg).2 h

end TermConstituent

end CoreLean.WilsonLoop
