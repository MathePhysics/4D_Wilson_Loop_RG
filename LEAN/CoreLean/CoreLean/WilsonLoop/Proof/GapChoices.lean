module

public import CoreLean.WilsonLoop.Core.CyclicArcHull
public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.ChoiceGraphs
public import CoreLean.WilsonLoop.Proof.FiniteCyclicArc

/-!
# The choices of the added and of the removed gap — [WL] `def:groups-of-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `def:groups-of-step`) adds
the shorter of the two arcs of a loop between two pieces and removes a longest run of unoccupied
bonds: "at equal lengths prefer the gap with more ends supplied by a cube boundary.  For a longest
gap prefer fewer such ends.  Give all remaining choices equal weights of sum one, retaining each
choice and its weight in the index."  This file defines the finite sets of these choices on a
cyclic sequence of `P` positions (`CoreLean.WilsonLoop.CyclicArc`).

An end of a gap is supplied by a cube boundary if the bond of the gap at this end crosses the
boundary of a cube (Supplement `lem:matched-intervals`: "the bond of the loop beyond it crossing the
boundary of the cube").  The construction gives the set `X` of the crossing bonds.

## Main definitions

* `CyclicArc.boundaryEnds X g`: the number (0, 1 or 2) of ends of the gap `g` supplied by a cube
  boundary.
* `CyclicArc.gapRank X g`: the length of `g`, then the number of its boundary ends in the reverse
  order.  Both conventions of [WL] are one linear preorder: the added gap has the least rank, the
  removed gap the greatest.
* `CyclicArc.shortestGaps`, `CyclicArc.longestGaps`: the gaps of least and of greatest rank in a
  finite set, with all remaining ties.
* `CyclicArc.addedGaps X a b`: the choices of the arc added between the pieces `a` and `b`.
* `CyclicArc.compl a`: the complementary arc.
* `CyclicArc.gaps S`: the maximal runs of positions which are not in `S`.
* `CyclicArc.removedGaps X S`, `CyclicArc.hullArcs X S`: the choices of the removed run, and of the
  arc `I_i(M)` around `S`, the whole loop if `S` covers it.

## Main statements

* `CyclicArc.addedGaps_nonempty`, `CyclicArc.hullArcs_nonempty`: there is a choice.
* `CyclicArc.len_of_mem_addedGaps`, `CyclicArc.addedGaps_eq_singleton`: a chosen added gap has the
  length of `CyclicArc.shorterGap`, and is that gap if the two lengths differ.
* `CyclicArc.len_of_mem_hullArcs`, `CyclicArc.subset_positions_of_mem_hullArcs`: a chosen arc is
  a shortest arc around `S`, of the length of `CyclicArc.hull`.
* `Finset.sum_choiceGraphs_prod_one_div_card`: the weights `1 / #(choices)` sum to one, also for the
  simultaneous choices at the members of a finite set.

## Implementation notes

* **The kind of an end is read from the bond beyond it.**  By Supplement `lem:matched-intervals` an
  end of an interval is the end of a traversal, a site of a lattice `T^(k)` with `k ≥ 1`, or the
  last site in a cube, the bond beyond it crossing the boundary.  A bond next to an end of the first
  kind crosses no boundary, since the half bond before a boundary contains no site of `T^(k)`,
  `k ≥ 1` (loc. cit., proof).  So the set `X` of the crossing bonds determines the kinds of all
  ends, and both ends of a gap of one bond are of the same kind.
* `CyclicArc.hull` and `CyclicArc.shorterGap` choose one arc of least start among those of least
  length.  Their bounds on the lengths hold for every choice here.

## References

* [WL] `def:groups-of-step` and the paragraph before it, `lem:arcs-around-set`(ii).
* Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`) `lem:matched-intervals`.
-/

@[expose] public section

open Finset

noncomputable section

/-- **The equal weights of the choices sum to one** ([WL] `def:groups-of-step`: "give all remaining
choices equal weights of sum one"): over the simultaneous choices of an element of `C a` for each
`a ∈ s`, each choice weighted by `1 / #(C a)`. -/
theorem Finset.sum_choiceGraphs_prod_one_div_card {α β K : Type*} [DecidableEq α] [DecidableEq β]
    [Semifield K] [CharZero K] {C : α → Finset β} {s : Finset α} (hC : ∀ a ∈ s, (C a).Nonempty) :
    ∑ t ∈ s.choiceGraphs C, ∏ p ∈ t, (1 : K) / #(C p.2) = 1 := by
  simpa using sum_choiceGraphs_prod_div_card (fun _ ↦ (1 : K)) hC

namespace CoreLean.WilsonLoop.CyclicArc

open Fin.NatCast Fin.CommRing

variable {P : ℕ} (X : Finset (Fin P))

/-! ### The rank of a gap -/

/-- **The number of ends of a gap supplied by a cube boundary** ([WL] `def:groups-of-step`): the
ends at which the bond of the gap is in the set `X` of the bonds which cross the boundary of a
cube.  A gap of one crossing bond has two such ends, an empty gap none. -/
def boundaryEnds (g : CyclicArc P) : ℕ :=
  if 0 < g.len then
    (if g.start ∈ X then 1 else 0) + if g.pos (g.len - 1) ∈ X then 1 else 0
  else 0

theorem boundaryEnds_le_two (g : CyclicArc P) : boundaryEnds X g ≤ 2 := by
  unfold boundaryEnds
  split_ifs <;> omega

variable {X} in
theorem boundaryEnds_of_len_eq_zero {g : CyclicArc P} (h : g.len = 0) : boundaryEnds X g = 0 := by
  simp [boundaryEnds, h]

/-- **The rank of a gap** ([WL] `def:groups-of-step`): shorter gaps first, and at equal lengths
those with more ends supplied by a cube boundary. -/
def gapRank (g : CyclicArc P) : ℕ ×ₗ ℕᵒᵈ :=
  toLex (g.len, OrderDual.toDual (boundaryEnds X g))

variable {X}

theorem gapRank_le_iff {g g' : CyclicArc P} :
    gapRank X g ≤ gapRank X g' ↔
      g.len < g'.len ∨ g.len = g'.len ∧ boundaryEnds X g' ≤ boundaryEnds X g := by
  simp [gapRank, Prod.Lex.toLex_le_toLex]

theorem len_le_of_gapRank_le {g g' : CyclicArc P} (h : gapRank X g ≤ gapRank X g') :
    g.len ≤ g'.len :=
  (gapRank_le_iff.1 h).elim le_of_lt fun h ↦ h.1.le

/-! ### The choices in a finite set of gaps -/

variable (X) in
/-- **The choices of a shortest gap** ([WL] `def:groups-of-step`): the gaps of least length in `G`
and, among them, of the greatest number of ends supplied by a cube boundary. -/
def shortestGaps (G : Finset (CyclicArc P)) : Finset (CyclicArc P) :=
  G.filter fun g ↦ ∀ g' ∈ G, gapRank X g ≤ gapRank X g'

variable (X) in
/-- **The choices of a longest gap** ([WL] `def:groups-of-step`): the gaps of greatest length in `G`
and, among them, of the least number of ends supplied by a cube boundary. -/
def longestGaps (G : Finset (CyclicArc P)) : Finset (CyclicArc P) :=
  G.filter fun g ↦ ∀ g' ∈ G, gapRank X g' ≤ gapRank X g

variable {G : Finset (CyclicArc P)} {g : CyclicArc P}

theorem mem_shortestGaps :
    g ∈ shortestGaps X G ↔ g ∈ G ∧ ∀ g' ∈ G, gapRank X g ≤ gapRank X g' :=
  mem_filter

theorem mem_longestGaps :
    g ∈ longestGaps X G ↔ g ∈ G ∧ ∀ g' ∈ G, gapRank X g' ≤ gapRank X g :=
  mem_filter

theorem shortestGaps_nonempty (hG : G.Nonempty) : (shortestGaps X G).Nonempty := by
  obtain ⟨g, hg⟩ := G.exists_minimalFor (gapRank X) hG
  exact ⟨g, mem_filter.2 ⟨hg.1, fun g' hg' ↦ hg.le hg'⟩⟩

theorem longestGaps_nonempty (hG : G.Nonempty) : (longestGaps X G).Nonempty := by
  obtain ⟨g, hg⟩ := G.exists_maximalFor (gapRank X) hG
  exact ⟨g, mem_filter.2 ⟨hg.1, fun g' hg' ↦ hg.le hg'⟩⟩

/-! ### The added gap -/

variable (X) in
/-- **The choices of the arc added between two pieces** ([WL] `def:groups-of-step`): the shorter of
the two arcs of the loop between `a` and `b`, at equal lengths the one with more ends supplied by a
cube boundary, and both if these numbers agree too. -/
def addedGaps (a b : CyclicArc P) : Finset (CyclicArc P) :=
  shortestGaps X {gapAfter a b, gapAfter b a}

variable {a b : CyclicArc P}

theorem addedGaps_nonempty (a b : CyclicArc P) : (addedGaps X a b).Nonempty :=
  shortestGaps_nonempty (insert_nonempty _ _)

/-- The choices do not depend on the order of the pieces. -/
theorem addedGaps_comm (a b : CyclicArc P) : addedGaps X a b = addedGaps X b a := by
  rw [addedGaps, addedGaps, pair_comm]

theorem eq_or_of_mem_addedGaps (h : g ∈ addedGaps X a b) :
    g = gapAfter a b ∨ g = gapAfter b a := by
  simpa using (mem_shortestGaps.1 h).1

/-- **A chosen added gap is a shorter gap**: it has the length of `CyclicArc.shorterGap`, so that
the bounds on this length apply to every choice. -/
theorem len_of_mem_addedGaps (h : g ∈ addedGaps X a b) : g.len = (shorterGap a b).len := by
  have hle := (mem_shortestGaps.1 h).2
  have h₁ := len_le_of_gapRank_le (hle _ (mem_insert_self _ _))
  have h₂ := len_le_of_gapRank_le (hle _ (mem_insert_of_mem (mem_singleton_self _)))
  rw [len_shorterGap]
  rcases eq_or_of_mem_addedGaps h with rfl | rfl
  · exact (min_eq_left h₂).symm
  · exact (min_eq_right h₁).symm

/-- **If the two gaps have different lengths, the shorter one is the only choice.** -/
theorem addedGaps_eq_singleton (h : (gapAfter a b).len ≠ (gapAfter b a).len) :
    addedGaps X a b = {shorterGap a b} := by
  refine eq_singleton_iff_nonempty_unique_mem.2 ⟨addedGaps_nonempty a b, fun g hg ↦ ?_⟩
  have hlen := len_of_mem_addedGaps hg
  rcases eq_or_of_mem_addedGaps hg with rfl | rfl <;>
    rcases shorterGap_eq_or a b with h' | h' <;> rw [h'] at hlen ⊢
  · exact absurd hlen h
  · exact absurd hlen.symm h

/-! ### The complementary arc -/

/-- **The complementary arc**: from the end of `a` to its start. -/
def compl (a : CyclicArc P) : CyclicArc P where
  start := a.pos a.len
  len := P - a.len
  len_le := Nat.sub_le _ _

@[simp]
theorem start_compl (a : CyclicArc P) : a.compl.start = a.pos a.len :=
  rfl

@[simp]
theorem len_compl (a : CyclicArc P) : a.compl.len = P - a.len :=
  rfl

/-- The positions of the complementary arc continue those of the arc. -/
theorem pos_compl (a : CyclicArc P) (i : ℕ) : a.compl.pos i = a.pos (a.len + i) := by
  ext
  simp [pos, add_assoc]

/-- The positions of an arc have the period `P`. -/
theorem pos_add_self (a : CyclicArc P) (i : ℕ) : a.pos (P + i) = a.pos i := by
  ext
  simp only [pos]
  rw [show (a.start : ℕ) + (P + i) = a.start + i + P by omega, Nat.add_mod_right]

@[simp]
theorem compl_compl (a : CyclicArc P) : a.compl.compl = a := by
  have hs : a.compl.compl.start = a.start := by
    have := a.pos_add_self 0
    rw [start_compl, pos_compl, len_compl, Nat.add_sub_cancel' a.len_le]
    simpa using this
  have hl : a.compl.compl.len = a.len := Nat.sub_sub_self a.len_le
  cases h : a.compl.compl
  cases a
  simp_all

/-- Every position is the position of the arc at an offset less than `P`. -/
theorem exists_pos_eq (a : CyclicArc P) (x : Fin P) : ∃ i < P, a.pos i = x :=
  ⟨_, Fin.isLt _, a.pos_val_sub_start x⟩

/-- Offsets less than `P` with the same position are equal. -/
theorem pos_inj (a : CyclicArc P) {i j : ℕ} (hi : i < P) (hj : j < P) :
    a.pos i = a.pos j ↔ i = j :=
  ⟨fun h ↦ injOn_pos (a := ⟨a.start, P, le_rfl⟩) (mem_coe.2 (mem_range.2 hi))
    (mem_coe.2 (mem_range.2 hj)) h, fun h ↦ h ▸ rfl⟩

/-- The position at an offset less than `P` lies in the arc iff the offset is less than the
length. -/
theorem pos_mem_positions_iff (a : CyclicArc P) {i : ℕ} (hi : i < P) :
    a.pos i ∈ a.positions ↔ i < a.len := by
  refine ⟨fun h ↦ ?_, pos_mem_positions⟩
  obtain ⟨j, hj, hij⟩ := mem_positions.1 h
  rwa [← (a.pos_inj (hj.trans_le a.len_le) hi).1 hij]

/-- **The positions of the complementary arc are the other positions.** -/
theorem mem_positions_compl {x : Fin P} : x ∈ a.compl.positions ↔ x ∉ a.positions := by
  obtain ⟨i, hi, rfl⟩ := a.exists_pos_eq x
  rw [a.pos_mem_positions_iff hi, not_lt]
  constructor
  · intro h
    obtain ⟨j, hj, hij⟩ := mem_positions.1 h
    rw [len_compl] at hj
    rw [pos_compl, a.pos_inj (by omega) hi] at hij
    omega
  · intro h
    refine mem_positions.2 ⟨i - a.len, by rw [len_compl]; omega, ?_⟩
    rw [pos_compl, Nat.add_sub_cancel' h]

/-! ### The gaps of a set of positions -/

/-- **The arc `g` is a maximal run of positions which are not in `S`** ([WL] `def:groups-of-step`,
the paragraph before it): it is not empty, does not meet `S`, and the position before its start and
the one after its end are in `S`. -/
structure IsGap (S : Finset (Fin P)) (g : CyclicArc P) : Prop where
  len_pos : 0 < g.len
  notMem : ∀ i < g.len, g.pos i ∉ S
  pred_mem : g.pos (P - 1) ∈ S
  end_mem : g.pos g.len ∈ S

namespace IsGap

variable {S : Finset (Fin P)} {g' : CyclicArc P}

theorem notMem_of_mem (h : IsGap S g) {x : Fin P} (hx : x ∈ g.positions) : x ∉ S := by
  obtain ⟨i, hi, rfl⟩ := mem_positions.1 hx
  exact h.notMem i hi

theorem len_lt (h : IsGap S g) : g.len < P := by
  refine g.len_le.lt_of_ne fun e ↦ h.notMem 0 h.len_pos ?_
  simpa [e, ← g.pos_add_self 0] using h.end_mem

private theorem offset_le (h : IsGap S g) (h' : IsGap S g') {i j : ℕ} (hj : j < g'.len)
    (e : g.pos i = g'.pos j) : j ≤ i := by
  by_contra! hij
  have : NeZero P := ⟨g.start.pos.ne'⟩
  refine h'.notMem (j - i - 1) (by omega) ?_
  convert h.pred_mem using 1
  have hP := g.start.pos
  rw [pos_eq_add, pos_eq_add] at e ⊢
  rw [Nat.cast_sub (by omega), Nat.cast_sub hij.le, Nat.cast_sub (by omega), Fin.natCast_self]
  linear_combination -e

private theorem len_le_of_start_eq (h : IsGap S g) (h' : IsGap S g') (e : g.start = g'.start) :
    g'.len ≤ g.len := by
  by_contra! hlt
  refine h'.notMem _ hlt ?_
  convert h.end_mem using 1
  ext
  simp only [pos, e]

/-- **Two gaps of a set with a common position are equal.** -/
theorem eq_of_mem (h : IsGap S g) (h' : IsGap S g') {x : Fin P} (hx : x ∈ g.positions)
    (hx' : x ∈ g'.positions) : g = g' := by
  have : NeZero P := ⟨x.pos.ne'⟩
  obtain ⟨i, hi, rfl⟩ := mem_positions.1 hx
  obtain ⟨j, hj, e⟩ := mem_positions.1 hx'
  obtain rfl := (h.offset_le h' hj e.symm).antisymm (h'.offset_le h hi e)
  have hs : g.start = g'.start := by simpa [pos_eq_add] using e.symm
  have hl := (h'.len_le_of_start_eq h hs.symm).antisymm (h.len_le_of_start_eq h' hs)
  cases g
  cases g'
  simp_all

end IsGap

/-- **Every position outside a nonempty set lies in a gap of the set**: a longest arc around it
which does not meet the set. -/
theorem exists_isGap_mem {S : Finset (Fin P)} (hS : S.Nonempty) {x : Fin P} (hx : x ∉ S) :
    ∃ g, IsGap S g ∧ x ∈ g.positions := by
  classical
  have : NeZero P := ⟨x.pos.ne'⟩
  obtain ⟨g, ⟨hxg, hg⟩, hmax⟩ := Set.Finite.exists_maximalFor len
    {g : CyclicArc P | x ∈ g.positions ∧ ∀ i < g.len, g.pos i ∉ S} (Set.toFinite _)
    ⟨⟨x, 1, x.pos⟩, mem_positions.2 ⟨0, one_pos, pos_zero _⟩, fun i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      simpa using hx⟩
  obtain ⟨y, hy⟩ := hS
  obtain ⟨j, hj, rfl⟩ := g.exists_pos_eq y
  have hlt : g.len < P := lt_of_le_of_lt (not_lt.1 fun h ↦ hg j h hy) hj
  have hmax' (g' : CyclicArc P) (hx' : x ∈ g'.positions) (hg' : ∀ i < g'.len, g'.pos i ∉ S) :
      g'.len ≤ g.len := by
    by_contra! h
    exact h.not_ge (hmax ⟨hx', hg'⟩ h.le)
  refine ⟨g, ⟨len_pos_of_mem hxg, hg, ?_, ?_⟩, hxg⟩
  · by_contra h
    let g' : CyclicArc P := ⟨g.pos (P - 1), g.len + 1, hlt⟩
    have hpos (i : ℕ) : g'.pos (i + 1) = g.pos i := by
      rw [← g.pos_add_self i]
      ext
      simp only [g', pos]
      rw [Nat.mod_add_mod]
      congr 1
      omega
    obtain ⟨i, hi, rfl⟩ := mem_positions.1 hxg
    refine (hmax' g' (mem_positions.2 ⟨i + 1, Nat.succ_lt_succ hi, hpos i⟩) ?_).not_gt
      (Nat.lt_succ_self _)
    rintro (_ | i) hi
    · simpa [g'] using h
    · rw [hpos]
      exact hg i (Nat.lt_of_succ_lt_succ hi)
  · by_contra h
    let g' : CyclicArc P := ⟨g.start, g.len + 1, hlt⟩
    obtain ⟨i, hi, rfl⟩ := mem_positions.1 hxg
    refine (hmax' g' (mem_positions.2 ⟨i, hi.trans (Nat.lt_succ_self _), rfl⟩) ?_).not_gt
      (Nat.lt_succ_self _)
    intro i hi
    obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · exact hg i hi
    · exact h

/-- **The gaps of a set of positions**, the maximal runs of positions not in it. -/
def gaps (S : Finset (Fin P)) : Finset (CyclicArc P) :=
  (Set.toFinite {g | IsGap S g}).toFinset

variable {S : Finset (Fin P)}

@[simp]
theorem mem_gaps : g ∈ gaps S ↔ IsGap S g := by
  simp [gaps]

theorem gaps_nonempty (hS : S.Nonempty) (hS' : S ≠ univ) : (gaps S).Nonempty := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by simpa [eq_univ_iff_forall] using hS'
  obtain ⟨g, hg, -⟩ := exists_isGap_mem hS hx
  exact ⟨g, mem_gaps.2 hg⟩

/-! ### The removed gap and the arc around a set -/

variable (X) in
/-- **The choices of the removed run** ([WL] `def:groups-of-step`): the longest maximal runs of
positions not in `S`, among them those with the fewest ends supplied by a cube boundary. -/
def removedGaps (S : Finset (Fin P)) : Finset (CyclicArc P) :=
  longestGaps X (gaps S)

theorem removedGaps_nonempty (hS : S.Nonempty) (hS' : S ≠ univ) : (removedGaps X S).Nonempty :=
  longestGaps_nonempty (gaps_nonempty hS hS')

theorem isGap_of_mem_removedGaps (h : g ∈ removedGaps X S) : IsGap S g :=
  mem_gaps.1 (mem_longestGaps.1 h).1

/-- A chosen run is a longest one. -/
theorem len_le_of_mem_removedGaps (h : g ∈ removedGaps X S) {g' : CyclicArc P} (hg' : IsGap S g') :
    g'.len ≤ g.len :=
  len_le_of_gapRank_le ((mem_longestGaps.1 h).2 g' (mem_gaps.2 hg'))

section Hull

variable [NeZero P]

variable (X) in
/-- **The choices of the arc around a set of positions** ([WL] `def:groups-of-step`, the arc
`I_i(M)`): the loop with one of the runs `CyclicArc.removedGaps` removed, and the whole loop, read
from its first position, if the set covers it. -/
def hullArcs (S : Finset (Fin P)) : Finset (CyclicArc P) :=
  if S = univ then {⟨0, P, le_rfl⟩} else (removedGaps X S).image compl

theorem hullArcs_univ : hullArcs X univ = {⟨0, P, le_rfl⟩} :=
  ite_eq_left rfl

theorem hullArcs_of_ne_univ (hS : S ≠ univ) : hullArcs X S = (removedGaps X S).image compl :=
  ite_eq_right hS

theorem hullArcs_nonempty (hS : S.Nonempty) : (hullArcs X S).Nonempty := by
  unfold hullArcs
  split_ifs with h
  · exact singleton_nonempty _
  · exact (removedGaps_nonempty hS h).image _

/-- **A chosen arc contains the set.** -/
theorem subset_positions_of_mem_hullArcs (ha : a ∈ hullArcs X S) : S ⊆ a.positions := by
  unfold hullArcs at ha
  split_ifs at ha with h
  · obtain rfl := mem_singleton.1 ha
    exact fun x _ ↦ mem_positions_iff_val_sub_lt.2 (Fin.isLt _)
  · obtain ⟨g, hg, rfl⟩ := mem_image.1 ha
    exact fun x hx ↦ mem_positions_compl.2 fun hxg ↦
      (isGap_of_mem_removedGaps hg).notMem_of_mem hxg hx

/-- **A chosen arc begins at a position of the set.** -/
theorem start_mem_of_mem_hullArcs (ha : a ∈ hullArcs X S) : a.start ∈ S := by
  unfold hullArcs at ha
  split_ifs at ha with h
  · simp [h]
  · obtain ⟨g, hg, rfl⟩ := mem_image.1 ha
    exact (isGap_of_mem_removedGaps hg).end_mem

/-- **A chosen arc ends at a position of the set.** -/
theorem pos_pred_len_mem_of_mem_hullArcs (ha : a ∈ hullArcs X S) : a.pos (a.len - 1) ∈ S := by
  unfold hullArcs at ha
  split_ifs at ha with h
  · simp [h]
  · obtain ⟨g, hg, rfl⟩ := mem_image.1 ha
    have hg := isGap_of_mem_removedGaps hg
    have := hg.len_lt
    rw [pos_compl, len_compl, show g.len + (P - g.len - 1) = P - 1 by omega]
    exact hg.pred_mem

/-- The complement of the shortest arc `CyclicArc.hull S` is a gap of `S`. -/
theorem isGap_compl_hull (hS : S.Nonempty) (hS' : S ≠ univ) : IsGap S (hull S).compl := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by simpa [eq_univ_iff_forall] using hS'
  have hlt : (hull S).len < P := by
    have hP := x.pos
    refine lt_of_le_of_lt (len_hull_le (a := compl ⟨x, 1, hP⟩) fun y hy ↦ ?_)
      (Nat.sub_lt hP one_pos)
    refine mem_positions_compl.2 fun h ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_positions.1 h
    obtain rfl : i = 0 := by simpa using hi
    exact hx (by simpa using hy)
  have hpos := len_hull_pos hS
  refine ⟨by rw [len_compl]; omega, fun i hi h ↦ ?_, ?_, ?_⟩
  · exact mem_positions_compl.1 (pos_mem_positions hi) (subset_positions_hull S h)
  · rw [pos_compl, show (hull S).len + (P - 1) = P + ((hull S).len - 1) by omega, pos_add_self]
    exact pos_pred_len_hull_mem hS
  · rw [← start_compl, compl_compl]
    exact start_hull_mem hS

/-- **A chosen arc is a shortest arc around the set**: it has the length of `CyclicArc.hull`
([WL] `lem:arcs-around-set`(ii)). -/
theorem len_of_mem_hullArcs (ha : a ∈ hullArcs X S) : a.len = (hull S).len := by
  refine le_antisymm ?_ (len_hull_le (subset_positions_of_mem_hullArcs ha))
  have hS : S.Nonempty := ⟨_, start_mem_of_mem_hullArcs ha⟩
  by_cases h : S = univ
  · refine a.len_le.trans ?_
    subst h
    simpa only [card_univ, Fintype.card_fin, card_positions] using
      card_le_card (subset_positions_hull (univ : Finset (Fin P)))
  · rw [hullArcs_of_ne_univ h] at ha
    obtain ⟨g, hg, rfl⟩ := mem_image.1 ha
    have := len_le_of_mem_removedGaps hg (isGap_compl_hull hS h)
    have := (hull S).len_le
    rw [len_compl] at *
    omega

end Hull

end CoreLean.WilsonLoop.CyclicArc
