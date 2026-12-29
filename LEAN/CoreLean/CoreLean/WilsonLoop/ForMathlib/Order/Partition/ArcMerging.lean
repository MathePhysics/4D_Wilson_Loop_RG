module

public import Mathlib.Order.Closure
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsIn
public import CoreLean.WilsonLoop.ForMathlib.Order.Partition.MergeTies

/-!
# Merging by ties and by arc sets — the merging rule of [WL] `def:groups-of-step`

The groups of a step of [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`,
`def:groups-of-step`) are the classes of the least equivalence relation on the constituents of a
term which contains the *tied* pairs and in which two classes whose *arc sets* share a bond
coincide.  The arc set of a set of constituents is the union of their *pieces* (arcs of the loops)
and of an arc added between the pieces of each tied pair, *filled* between the occupied positions
of each traversal.  This file sets up the rule for any type `α` of constituents and any type `X`
of positions: the data are a graph of ties, the pieces, the arcs added between tied pairs, and a
closure operator on the sets of positions, the filling (`ArcMergeData`).  The merging condition
(`ArcMergeData.merging`) is monotone in both sets, so that the merge classes of
`ForMathlib/Order/Partition/MergeClasses.lean` are the groups.

## Main definitions

* `ArcMergeData α X`: ties, pieces, added arcs and filling.
* `ArcMergeData.arcSet`: the arc set of a set of constituents, monotone.
* `ArcMergeData.merging`: two sets are merged if a constituent of one is tied to a constituent of
  the other, or if their arc sets meet.
* `Set.blockFill blk pos`: the filling of the gaps between occupied positions of each block (each
  traversal), a closure operator.

## Main statements

* `ArcMergeData.merging_singleton_of_adj`, `ArcMergeData.mergeSetoid_of_reachableIn`: tied
  constituents, and constituents joined by a chain of ties, lie in one class.
* `ArcMergeData.merging_of_subset_arcSet`, `ArcMergeData.mergeSetoid_of_subset_arcSet`,
  `ArcMergeData.mem_part_mergeClasses_of_subset_arcSet`: **[WL]'s
  absorption clause**, "a member one of whose intervals lies in the arc set of a class belongs to
  that class", holds for the classes of the rule: a nonempty part of the pieces of a constituent
  which lies in the arc set of a class merges it with that class.
* `ArcMergeData.isMergeClosed_merging`: an equivalence relation which contains the tied pairs and in
  which classes with meeting arc sets coincide is closed under the rule, so that the groups lie in
  its classes ([WL] `lem:group-covering`(iii), "since the groups are the classes of the smallest
  equivalence relation with these properties").
* `Finset.IsMergeFamily.disjoint_arcSet`, `Finset.IsMergeFamily.not_adj`,
  `Finset.IsMergeFamily.mem_of_adj`: the arc sets of distinct groups are disjoint, and no
  constituent of one is tied to one of another ([WL] `prop:regrouping`).

## Implementation notes

* **Absorption is not a separate clause.**  [WL] adds to the bond-sharing clause that a member of
  `𝔅` one of whose intervals lies in the arc set of a class belongs to that class.  The pieces of a
  member are its intervals, and the arc set of a class contains the pieces of its constituents, so
  that the arc set of the class of the member meets that of the other class in the interval: the
  clause is implied by the bond-sharing clause (`mergeSetoid_of_subset_arcSet`), and the rule is
  stated with two clauses.
* **The pieces and the added arcs are data.**  [WL] determines the pieces of the constituents and
  the arc added between the pieces of a tied pair on one loop (the shorter of the two arcs between
  them); only the ties at equal lengths are broken by a rule and averaged with "equal weights of
  sum one".  Here the pieces and the arc are functions `pieces` and `gap`, and the statements of
  this file hold for all of them; [WL]'s are `TermConstituent.mergeData`
  (`Proof/TermConstituents.lean`).
* **Ties form a graph**: [WL]'s relation is symmetric, and a tie of a constituent with itself
  plays no part, so that the ties are a `SimpleGraph`, and the tie clause is
  `SimpleGraph.adjBetween`.

## References

* [WL] `def:groups-of-step` and the remark after it, `prop:regrouping`, `lem:group-covering`(iii).
-/

@[expose] public section

open Finset

variable {α X β γ : Type*}

/-! ### The filling of the blocks -/

namespace Set

variable [Preorder γ] (blk : X → β) (pos : X → γ)

/-- **The filling of the gaps between occupied positions of each block** ([WL]
`def:groups-of-step`: "we also fill the gaps between occupied positions of a class in the same
traversal"): a position belongs to the filling of `S` if two positions of `S` in its block lie on
either side of it.  For the positions of the loops the blocks are the traversals of the step and
`pos` the index along the loop. -/
def blockFill : ClosureOperator (Set X) where
  toFun S := {p | ∃ a ∈ S, ∃ b ∈ S, blk a = blk p ∧ blk b = blk p ∧ pos a ≤ pos p ∧ pos p ≤ pos b}
  monotone' _ _ h _ := fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, h ha, b, h hb, hab⟩
  le_closure' _ p hp := ⟨p, hp, p, hp, rfl, rfl, le_rfl, le_rfl⟩
  idempotent' S := by
    refine Set.Subset.antisymm ?_ fun p hp ↦ ⟨p, hp, p, hp, rfl, rfl, le_rfl, le_rfl⟩
    rintro p ⟨a, ⟨a', ha', -, -, ha'a, -, ha'a', -⟩, b, ⟨-, -, b', hb', -, hb'b, -, hbb'⟩,
      hap, hbp, hpa, hpb⟩
    exact ⟨a', ha', b', hb', ha'a.trans hap, hb'b.trans hbp, ha'a'.trans hpa, hpb.trans hbb'⟩

variable {blk pos}

theorem mem_blockFill {S : Set X} {p : X} :
    p ∈ blockFill blk pos S ↔
      ∃ a ∈ S, ∃ b ∈ S, blk a = blk p ∧ blk b = blk p ∧ pos a ≤ pos p ∧ pos p ≤ pos b :=
  Iff.rfl

/-- The filling adds no position outside the blocks of `S`. -/
theorem exists_blk_eq_of_mem_blockFill {S : Set X} {p : X} (hp : p ∈ blockFill blk pos S) :
    ∃ a ∈ S, blk a = blk p :=
  let ⟨a, ha, _, _, hap, _⟩ := hp
  ⟨a, ha, hap⟩

end Set

/-! ### The data of the rule -/

variable (α X) in
/-- **The data of a merging rule by ties and arc sets** ([WL] `def:groups-of-step`): the ties
between constituents, the pieces of a constituent (sets of positions on the loops), the arc
`gap a b` added between the pieces of a tied pair, and the filling of a set of positions (a closure
operator; [WL] the filling of the gaps within the traversals, `Set.blockFill`).  The statements of
this file hold for any data.  In [WL] the pieces and the arcs are determined (the arc of a tied
pair on one loop is the shorter arc between the pieces, `∅` otherwise), up to the ties at equal
lengths; the statements about [WL]'s groups which use more than the rule need three properties of
them: (a) the pieces of a marked polymer contain the positions on which its tensor acts (the sets
`S′ᵢ(Y)`; for the factorisation of the word in `prop:regrouping`); (b) an added arc joins the two
pieces at their ends (so that the arc set of a group on one loop is one arc); (c) its length is
bounded by the distance of the pieces along the loop (`lem:group-covering`(ii)). -/
structure ArcMergeData where
  /-- The ties between constituents. -/
  tied : SimpleGraph α
  /-- The pieces of a constituent. -/
  pieces : α → Set X
  /-- The arc added between the pieces of a tied pair (only its values on tied pairs enter). -/
  gap : α → α → Set X
  /-- The filling of a set of positions. -/
  fill : ClosureOperator (Set X)

namespace ArcMergeData

variable (D : ArcMergeData α X)

/-- **The arc set of a set of constituents before the filling**: the union of their pieces and of
the arcs added between their tied pairs. -/
def preArcSet (A : Set α) : Set X :=
  (⋃ a ∈ A, D.pieces a) ∪ ⋃ a ∈ A, ⋃ b ∈ A, ⋃ (_ : D.tied.Adj a b), D.gap a b

theorem preArcSet_mono : Monotone D.preArcSet := by
  intro A B h
  refine Set.union_subset_union (Set.biUnion_subset_biUnion_left h) ?_
  exact Set.iUnion₂_subset fun a ha ↦ Set.iUnion₂_subset fun b hb ↦
    Set.subset_iUnion₂_of_subset a (h ha) (Set.subset_iUnion₂_of_subset b (h hb) subset_rfl)

/-- **The arc set of a set of constituents** ([WL] `def:groups-of-step`): the filling of the union
of their pieces and of the arcs added between their tied pairs.  It grows with the set ("the arc
set of a set of constituents increases with the set"). -/
def arcSet : Set α →o Set X where
  toFun A := D.fill (D.preArcSet A)
  monotone' _ _ h := D.fill.monotone (D.preArcSet_mono h)

theorem arcSet_apply (A : Set α) : D.arcSet A = D.fill (D.preArcSet A) :=
  rfl

theorem preArcSet_subset_arcSet (A : Set α) : D.preArcSet A ⊆ D.arcSet A :=
  D.fill.le_closure _

variable {D}

/-- The pieces of a constituent of `A` lie in the arc set of `A`. -/
theorem pieces_subset_arcSet {A : Set α} {a : α} (ha : a ∈ A) : D.pieces a ⊆ D.arcSet A :=
  fun _ hx ↦ D.preArcSet_subset_arcSet A (Or.inl (Set.mem_biUnion ha hx))

/-- The arc added between a tied pair of constituents of `A` lies in the arc set of `A`. -/
theorem gap_subset_arcSet {A : Set α} {a b : α} (ha : a ∈ A) (hb : b ∈ A) (hab : D.tied.Adj a b) :
    D.gap a b ⊆ D.arcSet A := fun _ hx ↦
  D.preArcSet_subset_arcSet A (Or.inr (Set.mem_iUnion₂.2 ⟨a, ha, Set.mem_iUnion₂.2
    ⟨b, hb, Set.mem_iUnion.2 ⟨hab, hx⟩⟩⟩))

variable (D)

/-- **The meeting of the arc sets** as a merging condition, monotone in both sets. -/
def arcMeets : Set α →o Set α →o Prop where
  toFun A :=
    { toFun B := ¬Disjoint (D.arcSet A) (D.arcSet B)
      monotone' _ _ h hd hd' := hd (hd'.mono_right (D.arcSet.monotone h)) }
  monotone' _ _ h _ hd hd' := hd (hd'.mono_left (D.arcSet.monotone h))

@[simp]
theorem arcMeets_apply {A B : Set α} :
    D.arcMeets A B ↔ ¬Disjoint (D.arcSet A) (D.arcSet B) :=
  Iff.rfl

/-- **The merging rule of [WL] `def:groups-of-step`**: two sets of constituents are merged if a
constituent of one is tied to a constituent of the other, or if their arc sets meet.  The merge
classes of a finite set of constituents (`Finset.mergeClasses`) are its groups; [WL]'s third
clause, the absorption of a member by a class whose arc set contains one of its intervals, is
implied (`mergeSetoid_of_subset_arcSet`). -/
def merging : Set α →o Set α →o Prop :=
  D.tied.adjBetween ⊔ D.arcMeets

@[simp]
theorem merging_apply {A B : Set α} :
    D.merging A B ↔ (∃ a ∈ A, ∃ b ∈ B, D.tied.Adj a b) ∨ ¬Disjoint (D.arcSet A) (D.arcSet B) :=
  Iff.rfl

variable {D}

theorem adjBetween_le_merging : D.tied.adjBetween ≤ D.merging :=
  le_sup_left

/-- **Tied constituents are merged.** -/
theorem merging_singleton_of_adj {a b : α} (h : D.tied.Adj a b) : D.merging {a} {b} :=
  (merging_apply _).2 (Or.inl ⟨a, rfl, b, rfl, h⟩)

/-- **Sets whose arc sets meet are merged.** -/
theorem merging_of_not_disjoint {A B : Set α} (h : ¬Disjoint (D.arcSet A) (D.arcSet B)) :
    D.merging A B :=
  (merging_apply _).2 (Or.inr h)

/-- **Absorption** ([WL] `def:groups-of-step`): if a nonempty part `J` of the pieces of `b` (an
interval of a member) lies in the arc set of `A`, then `A` and `{b}` are merged, their arc sets
meeting in `J`. -/
theorem merging_of_subset_arcSet {A : Set α} {b : α} {J : Set X} (hJ : J.Nonempty)
    (hJb : J ⊆ D.pieces b) (hJA : J ⊆ D.arcSet A) : D.merging A {b} := by
  obtain ⟨x, hx⟩ := hJ
  exact merging_of_not_disjoint (Set.not_disjoint_iff.2
    ⟨x, hJA hx, pieces_subset_arcSet (Set.mem_singleton b) (hJb hx)⟩)

/-! ### The classes of the rule -/

variable {s : Finset α} {a b : α}

/-- **Tied constituents lie in one group.** -/
theorem mergeSetoid_of_adj (ha : a ∈ s) (hb : b ∈ s) (h : D.tied.Adj a b) :
    s.mergeSetoid D.merging a b :=
  mergeSetoid_of_apply_singleton ha hb (merging_singleton_of_adj h)

/-- **Constituents joined by a chain of ties in `s` lie in one group** (the remark after [WL]
`def:groups-of-step`: "a link or an occurrence belongs to one group"). -/
theorem mergeSetoid_of_reachableIn (h : D.tied.ReachableIn s a b) :
    s.mergeSetoid D.merging a b :=
  Setoid.le_def.1 (mergeSetoid_mono_left adjBetween_le_merging)
    (SimpleGraph.mergeSetoid_adjBetween_iff.2 h)

/-- **[WL]'s absorption clause** (`def:groups-of-step`): a constituent `b` of `s` a nonempty part
`J` of whose pieces lies in the arc set of the class of `a` belongs to that class. -/
theorem mergeSetoid_of_subset_arcSet (ha : a ∈ s) (hb : b ∈ s) {J : Set X} (hJ : J.Nonempty)
    (hJb : J ⊆ D.pieces b) (hJA : J ⊆ D.arcSet {x | x ∈ s ∧ s.mergeSetoid D.merging a x}) :
    s.mergeSetoid D.merging a b :=
  have hb' : {b} ⊆ {x | x ∈ s ∧ s.mergeSetoid D.merging b x} :=
    Set.singleton_subset_iff.2 ⟨hb, (s.mergeSetoid D.merging).refl' b⟩
  mergeSetoid_of_apply ha hb <| ((D.merging _).monotone hb') (merging_of_subset_arcSet hJ hJb hJA)

/-- **[WL]'s absorption clause** for the merge classes: a constituent `b` of `s` a nonempty part
`J` of whose pieces lies in the arc set of the class of `a` belongs to that class. -/
theorem mem_part_mergeClasses_of_subset_arcSet [DecidableEq α] (ha : a ∈ s) (hb : b ∈ s)
    {J : Set X} (hJ : J.Nonempty) (hJb : J ⊆ D.pieces b)
    (hJA : J ⊆ D.arcSet ((s.mergeClasses D.merging).part a)) :
    b ∈ (s.mergeClasses D.merging).part a :=
  mem_part_mergeClasses.2 ⟨ha, hb, mergeSetoid_of_subset_arcSet ha hb hJ hJb
    (coe_part_mergeClasses ha ▸ hJA)⟩

/-- **A relation closed under the clauses is closed under the rule** ([WL]
`lem:group-covering`(iii)): an equivalence relation `r` which relates the tied constituents of `s`
and in which two classes in `s` whose arc sets meet coincide is closed under `merging`; hence
the groups lie in its classes (`Finset.mergeSetoid_le`). -/
theorem isMergeClosed_merging {r : Setoid α} (htied : ∀ a ∈ s, ∀ b ∈ s, D.tied.Adj a b → r a b)
    (harc : ∀ a ∈ s, ∀ b ∈ s, ¬Disjoint (D.arcSet {x | x ∈ s ∧ r a x})
      (D.arcSet {x | x ∈ s ∧ r b x}) → r a b) :
    s.IsMergeClosed D.merging r := by
  intro a ha b hb h
  obtain ⟨x, ⟨hx, hax⟩, y, ⟨hy, hby⟩, hxy⟩ | h := (merging_apply _).1 h
  · exact r.trans' hax (r.trans' (htied x hx y hy hxy) (r.symm' hby))
  · exact harc a ha b hb h

end ArcMergeData

/-! ### The groups of a merge family -/

namespace Finset.IsMergeFamily

open ArcMergeData

variable {D : ArcMergeData α X} {S : Finset (Finset α)} {A B : Finset α} {a b : α}

/-- **The arc sets of distinct groups are disjoint** ([WL] `prop:regrouping`, "the arc sets of the
groups of a term are pairwise disjoint"). -/
theorem disjoint_arcSet (hS : IsMergeFamily D.merging S) (hA : A ∈ S) (hB : B ∈ S)
    (hAB : A ≠ B) : Disjoint (D.arcSet A) (D.arcSet B) :=
  not_not.1 fun h ↦ (hS.pairwise hA hB hAB).2 (ArcMergeData.merging_of_not_disjoint h)

/-- **No constituent of a group is tied to a constituent of another** ([WL] `prop:regrouping`). -/
theorem not_adj (hS : IsMergeFamily D.merging S) (hA : A ∈ S) (hB : B ∈ S)
    (hAB : A ≠ B) (ha : a ∈ A) (hb : b ∈ B) : ¬D.tied.Adj a b :=
  fun h ↦ (hS.pairwise hA hB hAB).2 (Or.inl ⟨a, ha, b, hb, h⟩)

/-- **A constituent of the union tied to a constituent of a group belongs to that group** ([WL]
`def:groups-of-step`: tied constituents lie in one group). -/
theorem mem_of_adj [DecidableEq α] (hS : IsMergeFamily D.merging S) (hA : A ∈ S) (ha : a ∈ A)
    (hb : b ∈ S.sup id) (h : D.tied.Adj a b) : b ∈ A := by
  obtain ⟨B, hB, hbB⟩ := mem_sup.1 hb
  obtain rfl | hAB := eq_or_ne A B
  exacts [hbB, (hS.not_adj hA hB hAB ha hbB h).elim]

/-- **The pieces of a constituent of a group are disjoint from the arc set of another group**
([WL] `prop:regrouping`: "no interval of a member meets the arc set of another group"). -/
theorem disjoint_pieces_arcSet (hS : IsMergeFamily D.merging S) (hA : A ∈ S)
    (hB : B ∈ S) (hAB : A ≠ B) (ha : a ∈ A) : Disjoint (D.pieces a) (D.arcSet B) :=
  (hS.disjoint_arcSet hA hB hAB).mono_left (pieces_subset_arcSet (mem_coe.2 ha))

end Finset.IsMergeFamily
