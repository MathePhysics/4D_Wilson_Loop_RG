module

public import CoreLean.WilsonLoop.Core.InsertionGroups

/-!
# The shortest arc around a set of positions, and the arcs between two arcs

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `def:groups-of-step` and the
paragraph before it) gives a marked polymer whose groups occupy positions of one loop `C_i` one
piece, the arc `I_i(M)` "obtained by removing the longest maximal run of bonds which are not in
these arc sets", and adds between the pieces of two tied constituents on one loop "the shorter of
the two arcs of `C_i` between these pieces".  This file defines both on a cyclic sequence of `P`
positions (`CoreLean.WilsonLoop.CyclicArc`), and on the places `(c, p)` of several sequences.

## Main definitions

* `CyclicArc.hull S hS`: the shortest arc around a nonempty set `S` of positions: the arc from a
  position of `S` through the last position of `S` after it, of least length (the complement of a
  longest gap of `S`); at equal lengths the one with the least start.
* `CyclicArc.gapAfter a b`: the positions after the end of `a` and before the start of `b`.
* `CyclicArc.shorterGap a b`: the shorter of `gapAfter a b` and `gapAfter b a`, at equal lengths
  the one with the least start.
* `CyclicArc.loopHull S`: for a set of places which lies on one sequence `c`, the arc
  `⟨c, hull⟩`; `CyclicArc.hullPlaces S`: its places, or `S` itself if `S` does not lie on one
  sequence.
* `CyclicArc.arcGap I J`: for two disjoint arcs of one sequence, the places of their shorter gap;
  `∅` otherwise.
* `InsertionGroup.loopArc W`: the interval of a group which lies on one loop.

## Main statements

* `CyclicArc.mem_positions_iff_val_sub_lt`: a position lies in an arc iff its offset from the start
  is less than the length.
* `CyclicArc.subset_positions_hull`, `CyclicArc.start_hull_mem`,
  `CyclicArc.pos_pred_len_hull_mem`, `CyclicArc.len_hull_le`: the hull contains `S`, begins and ends
  at positions of `S`, and is a shortest arc containing `S` ([WL] `lem:arcs-around-set`(ii): "the
  unique shortest arc which contains `S`").
* `CyclicArc.start_gapAfter`, `CyclicArc.pos_len_gapAfter`: the gap begins right after the end of
  `a` and ends right before the start of `b` ([WL] `lem:group-covering`(ii): the added arc "begins
  at an end of `p`, ends at an end of `p'`").
* `CyclicArc.shorterGap_comm`, `CyclicArc.arcGap_comm`: the added arc does not depend on the order
  of the pair.
* `CyclicArc.len_shorterGap_lt`, `CyclicArc.card_arcGap_lt`: the added arc is shorter than the
  cyclic distance between any position of the one arc and any position of the other (the
  combinatorial step of [WL] `lem:group-covering`(ii): "the shorter of the two arcs of `C_i`
  between `x` and `x'` … Its part between these two ends is one of the two arcs between the
  pieces, and the shorter of the two … is not longer").

## Implementation notes

* **The hull is defined by its start.**  An arc which contains `S` and is not the whole sequence
  is the complement of a run inside a gap of `S`; it is shortest when it begins at a position of
  `S` right after a longest gap, and it then ends at the last position of `S` before that gap.  So
  the complement of a longest gap is the arc from a position `s ∈ S` of least *covering length*
  `1 + max_{x ∈ S} (x - s mod P)`.  If `S` is all of the sequence, every position is a start of
  covering length `P`: the hull is the whole sequence read from the least position.
* **Ties are broken by the least start.**  [WL] breaks ties at equal lengths by the ends supplied
  by a cube boundary and gives the remaining choices equal weights.  Here both choices are
  deterministic: the least start among the arcs of least length.  Nothing later uses a lattice
  symmetry of the grouping: the symmetries of the flat values ([WL] `lem:flat-values`) are proved
  on the densities, where the insertions of the nonempty families vanish at the reference data.
* Positions are `Fin P`, and `x - s` is the subtraction of `Fin P`, modulo `P`.

## References

* [WL] `def:groups-of-step` and the paragraph before it, `lem:arcs-around-set`,
  `lem:group-covering`(i)–(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace CyclicArc

-- The offsets of the positions are computed in the ring `Fin P`, with the cast `ℕ → Fin P`.
open Fin.NatCast Fin.CommRing

variable {P : ℕ}

/-! ### Offsets -/

section Offsets

variable (a : CyclicArc P)

/-- The `i`-th position of an arc is its start moved by `i`. -/
theorem pos_eq_add [NeZero P] (i : ℕ) : a.pos i = a.start + (i : Fin P) := by
  ext
  simp [pos, Fin.val_add]

/-- The position `x` is the position of the arc at its offset from the start. -/
theorem pos_val_sub_start (x : Fin P) : a.pos ((x - a.start : Fin P) : ℕ) = x := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  rw [pos_eq_add, Fin.cast_val_eq_self, add_sub_cancel]

variable {a}

/-- **A position lies in an arc iff its offset from the start is less than the length.** -/
theorem mem_positions_iff_val_sub_lt {x : Fin P} :
    x ∈ a.positions ↔ ((x - a.start : Fin P) : ℕ) < a.len := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  rw [mem_positions]
  refine ⟨?_, fun h ↦ ⟨_, h, a.pos_val_sub_start x⟩⟩
  rintro ⟨i, hi, rfl⟩
  rwa [pos_eq_add, add_sub_cancel_left, Fin.val_natCast,
    Nat.mod_eq_of_lt (hi.trans_le a.len_le)]

/-- The start of an arc of positive length lies in it. -/
theorem start_mem_positions (h : 0 < a.len) : a.start ∈ a.positions :=
  a.pos_zero ▸ pos_mem_positions h

theorem len_pos_of_mem {x : Fin P} (hx : x ∈ a.positions) : 0 < a.len :=
  (Nat.zero_le _).trans_lt (mem_positions_iff_val_sub_lt.1 hx)

end Offsets

/-! ### The shortest arc around a set -/

section Hull

variable (S : Finset (Fin P))

/-- **The covering length of `S` from `s`**: the number of positions from `s` through the last
position of `S` after `s`, `1 + max_{x ∈ S} (x - s mod P)`. -/
def coverLen (s : Fin P) : ℕ :=
  S.sup (fun x ↦ ((x - s : Fin P) : ℕ)) + 1

theorem coverLen_le (s : Fin P) : coverLen S s ≤ P :=
  Nat.succ_le_of_lt <| (Finset.sup_lt_iff s.pos).2 fun x _ ↦ (x - s).isLt

theorem val_sub_lt_coverLen {x : Fin P} (hx : x ∈ S) (s : Fin P) :
    ((x - s : Fin P) : ℕ) < coverLen S s :=
  Nat.lt_succ_of_le (le_sup (f := fun x ↦ ((x - s : Fin P) : ℕ)) hx)

variable (hS : S.Nonempty)

/-- The length of the shortest arc around `S`: the least covering length from a position of
`S`. -/
def hullLen : ℕ :=
  S.inf' hS (coverLen S)

theorem exists_coverLen_eq_hullLen : ∃ s ∈ S, coverLen S s = hullLen S hS :=
  let ⟨s, hs, h⟩ := S.exists_mem_eq_inf' hS (coverLen S)
  ⟨s, hs, h.symm⟩

/-- The start of the shortest arc around `S`: the least position of `S` of least covering
length. -/
def hullStart : Fin P :=
  (S.filter fun s ↦ coverLen S s = hullLen S hS).min' <| by
    obtain ⟨s, hs, h⟩ := exists_coverLen_eq_hullLen S hS
    exact ⟨s, mem_filter.2 ⟨hs, h⟩⟩

theorem hullStart_mem_filter :
    hullStart S hS ∈ S.filter fun s ↦ coverLen S s = hullLen S hS :=
  min'_mem _ _

/-- **The shortest arc around a nonempty set of positions** ([WL] the arc `I_i(M)` of a marked
polymer, and `I(S)` of `lem:arcs-around-set`(ii)): the arc obtained by removing a longest run of
positions not in `S`; at equal lengths the one with the least start, and the whole sequence read
from the least position if `S` covers it. -/
def hull : CyclicArc P where
  start := hullStart S hS
  len := hullLen S hS
  len_le := (S.inf'_le _ hS.choose_spec).trans (coverLen_le S _)

@[simp]
theorem start_hull : (hull S hS).start = hullStart S hS :=
  rfl

@[simp]
theorem len_hull : (hull S hS).len = hullLen S hS :=
  rfl

theorem coverLen_hullStart : coverLen S (hullStart S hS) = hullLen S hS :=
  (mem_filter.1 (hullStart_mem_filter S hS)).2

variable {S}

/-- **The hull begins at a position of `S`.** -/
theorem start_hull_mem : (hull S hS).start ∈ S :=
  (mem_filter.1 (hullStart_mem_filter S hS)).1

/-- **The hull contains `S`.** -/
theorem subset_positions_hull : S ⊆ (hull S hS).positions := fun x hx ↦
  mem_positions_iff_val_sub_lt.2 <| by
    simpa [coverLen_hullStart] using val_sub_lt_coverLen S hx (hullStart S hS)

theorem len_hull_pos : 0 < (hull S hS).len := by
  rw [len_hull, ← coverLen_hullStart]
  exact Nat.succ_pos _

/-- **The hull ends at a position of `S`.** -/
theorem pos_pred_len_hull_mem : (hull S hS).pos ((hull S hS).len - 1) ∈ S := by
  obtain ⟨x, hx, hmax⟩ := S.exists_mem_eq_sup hS fun x ↦ ((x - hullStart S hS : Fin P) : ℕ)
  have h : (hull S hS).len - 1 = ((x - (hull S hS).start : Fin P) : ℕ) := by
    rw [len_hull, ← coverLen_hullStart, coverLen, hmax, start_hull, Nat.add_sub_cancel]
  rw [h, pos_val_sub_start]
  exact hx

/-- **The hull is a shortest arc containing `S`** ([WL] `lem:arcs-around-set`(ii)): an arc which
contains `S` has at least as many positions.  The arc from the first position of `S` along `a`
contains `S` and is not longer than `a`. -/
theorem len_hull_le {a : CyclicArc P} (hSa : S ⊆ a.positions) : (hull S hS).len ≤ a.len := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  obtain ⟨s, hs, hmin⟩ := S.exists_min_image (fun x ↦ ((x - a.start : Fin P) : ℕ)) hS
  have hcov : coverLen S s ≤ a.len := by
    have hlen := len_pos_of_mem (hSa hs)
    refine Nat.succ_le_of_lt (lt_of_le_of_lt (Finset.sup_le fun x hx ↦ ?_)
      (Nat.sub_lt hlen one_pos))
    have hx' := mem_positions_iff_val_sub_lt.1 (hSa hx)
    have hle : s - a.start ≤ x - a.start := Fin.le_iff_val_le_val.2 (hmin x hx)
    rw [← sub_sub_sub_cancel_right x s a.start, (Fin.coe_sub_iff_le).2 hle]
    omega
  exact (S.inf'_le _ hs).trans hcov

end Hull

/-! ### The arcs between two arcs -/

section Gaps

variable (a b : CyclicArc P)

/-- **The gap from `a` to `b`**: the positions after the end of `a` and before the start of `b`,
read forward. -/
def gapAfter : CyclicArc P where
  start := a.pos a.len
  len := ((b.start - a.pos a.len : Fin P) : ℕ)
  len_le := (Fin.is_lt _).le

@[simp]
theorem start_gapAfter : (gapAfter a b).start = a.pos a.len :=
  rfl

@[simp]
theorem len_gapAfter : (gapAfter a b).len = ((b.start - a.pos a.len : Fin P) : ℕ) :=
  rfl

/-- **The gap from `a` to `b` ends right before the start of `b`.** -/
theorem pos_len_gapAfter : (gapAfter a b).pos (gapAfter a b).len = b.start :=
  pos_val_sub_start (gapAfter a b) b.start

/-- **The shorter gap between two arcs** ([WL] `def:groups-of-step`, "the shorter of the two arcs
of `C_i` between these pieces"): the shorter of `gapAfter a b` and `gapAfter b a`, at equal lengths
the one with the least start. -/
def shorterGap : CyclicArc P :=
  if toLex ((gapAfter a b).len, (gapAfter a b).start) ≤
      toLex ((gapAfter b a).len, (gapAfter b a).start) then
    gapAfter a b
  else gapAfter b a

theorem shorterGap_eq_or : shorterGap a b = gapAfter a b ∨ shorterGap a b = gapAfter b a := by
  unfold shorterGap
  split_ifs <;> simp

/-- **The shorter gap does not depend on the order of the two arcs.** -/
theorem shorterGap_comm : shorterGap a b = shorterGap b a := by
  unfold shorterGap
  split_ifs with h₁ h₂ h₂
  · obtain ⟨hl, hs⟩ := Prod.ext_iff.1 (toLex.injective (le_antisymm h₁ h₂))
    cases hab : gapAfter a b
    cases hba : gapAfter b a
    simp_all
  · rfl
  · rfl
  · exact absurd (le_total _ _) (by tauto)

/-- The shorter gap has the length of the shorter of the two gaps. -/
theorem len_shorterGap :
    (shorterGap a b).len = min (gapAfter a b).len (gapAfter b a).len := by
  unfold shorterGap
  split_ifs with h
  · exact (min_eq_left (Prod.Lex.le_iff.1 h |>.elim le_of_lt fun h ↦ h.1.le)).symm
  · refine (min_eq_right ?_).symm
    rw [not_le] at h
    exact Prod.Lex.lt_iff.1 h |>.elim le_of_lt fun h ↦ h.1.le

variable {a b}

/-- **The gap from `a` to `b` is shorter than the forward distance from any position of `a` to
any position of `b`**, for disjoint arcs: going forward from `u ∈ a` to `v ∈ b` one runs through
the rest of `a`, the whole gap, and the beginning of `b`. -/
theorem len_gapAfter_lt_val_sub (hab : Disjoint a.positions b.positions) {u v : Fin P}
    (hu : u ∈ a.positions) (hv : v ∈ b.positions) :
    (gapAfter a b).len < ((v - u : Fin P) : ℕ) := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  have hu' := mem_positions_iff_val_sub_lt.1 hu
  have hv' := mem_positions_iff_val_sub_lt.1 hv
  have ha0 := len_pos_of_mem hu
  set β := ((b.start - a.start : Fin P) : ℕ) with hβdef
  have hbβ : b.start = a.start + (β : Fin P) := by
    rw [hβdef, Fin.cast_val_eq_self, add_sub_cancel]
  -- the start of `b` lies after the end of `a`
  have hβ : a.len ≤ β := by
    by_contra h
    exact disjoint_left.1 hab (mem_positions_iff_val_sub_lt.2 (by omega))
      (start_mem_positions (len_pos_of_mem hv))
  have hβP : β < P := Fin.is_lt _
  -- `b` does not run past the start of `a`
  set j := ((v - b.start : Fin P) : ℕ) with hjdef
  have hj : β + j < P := by
    by_contra h
    have hmem : b.pos (P - β) ∈ b.positions := pos_mem_positions (by omega)
    have heq : b.pos (P - β) = a.start := by
      rw [pos_eq_add, hbβ, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hβP.le,
        Fin.natCast_self, add_zero]
    exact disjoint_left.1 hab (heq ▸ start_mem_positions ha0) hmem
  have hvα : ((v - a.start : Fin P) : ℕ) = β + j := by
    have : v - a.start = ((β + j : ℕ) : Fin P) := by
      rw [Nat.cast_add, hjdef, hβdef, Fin.cast_val_eq_self, Fin.cast_val_eq_self]
      abel
    rw [this, Fin.val_natCast, Nat.mod_eq_of_lt hj]
  have hgap : (gapAfter a b).len = β - a.len := by
    have : b.start - a.pos a.len = (b.start - a.start) - (a.len : Fin P) := by
      rw [pos_eq_add, sub_add_eq_sub_sub]
    have hlen : ((a.len : Fin P) : ℕ) = a.len := by
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [len_gapAfter, this, (Fin.coe_sub_iff_le).2 (Fin.le_iff_val_le_val.2 (by omega)), hlen]
  have hvu : ((v - u : Fin P) : ℕ) = β + j - ((u - a.start : Fin P) : ℕ) := by
    rw [← sub_sub_sub_cancel_right v u a.start,
      (Fin.coe_sub_iff_le).2 (Fin.le_iff_val_le_val.2 (by omega)), hvα]
  omega

/-- **The shorter gap between two disjoint arcs is shorter than the cyclic distance between any
position of the one and any position of the other**, in either direction (the combinatorial step
of [WL] `lem:group-covering`(ii)). -/
theorem len_shorterGap_lt (hab : Disjoint a.positions b.positions) {u v : Fin P}
    (hu : u ∈ a.positions) (hv : v ∈ b.positions) :
    (shorterGap a b).len < min ((v - u : Fin P) : ℕ) ((u - v : Fin P) : ℕ) := by
  rw [len_shorterGap]
  exact lt_min ((min_le_left _ _).trans_lt (len_gapAfter_lt_val_sub hab hu hv))
    ((min_le_right _ _).trans_lt (len_gapAfter_lt_val_sub hab.symm hv hu))

end Gaps

/-! ### Arcs on several sequences -/

section Places

variable {κ : Type*} {P : κ → ℕ}

section LoopHull

open Classical in
/-- **The arc of a set of places on one sequence** ([WL] the arc `I_i(M)`): if the set is
nonempty and lies on one sequence `c`, the shortest arc of `c` around it (`CyclicArc.hull`);
otherwise `none`. -/
def loopHull (S : Set (Σ c, Fin (P c))) : Option (Σ c, CyclicArc (P c)) :=
  if h : ∃ c, (∃ i, ⟨c, i⟩ ∈ S) ∧ ∀ p ∈ S, p.1 = c then
    some ⟨h.choose, hull (univ.filter fun i ↦ ⟨h.choose, i⟩ ∈ S) <| by
      obtain ⟨i, hi⟩ := h.choose_spec.1
      exact ⟨i, by simpa using hi⟩⟩
  else none

variable {S : Set (Σ c, Fin (P c))} {I : Σ c, CyclicArc (P c)}

theorem isSome_loopHull_iff :
    (loopHull S).isSome ↔ ∃ c, (∃ i, ⟨c, i⟩ ∈ S) ∧ ∀ p ∈ S, p.1 = c := by
  unfold loopHull
  split_ifs with h <;> simp [h]

open Classical in
/-- The data of the arc of a set on one sequence: `S` lies on its sequence, and its positions
there are those of `S`. -/
theorem exists_of_loopHull_eq_some (h : loopHull S = some I) :
    (∀ p ∈ S, p.1 = I.1) ∧ ∃ hS : (univ.filter fun i ↦ (⟨I.1, i⟩ : Σ c, Fin (P c)) ∈ S).Nonempty,
      I.2 = hull _ hS := by
  unfold loopHull at h
  split_ifs at h with hc
  obtain rfl := Option.some_injective _ h
  exact ⟨hc.choose_spec.2, _, rfl⟩

/-- **A set on one sequence lies in its arc.** -/
theorem subset_places_of_loopHull_eq_some (h : loopHull S = some I) : S ⊆ CyclicArc.places I := by
  rcases I with ⟨c, a⟩
  obtain ⟨hfst, hS, hI⟩ := exists_of_loopHull_eq_some h
  dsimp only at hfst hS hI
  rw [hI]
  rintro ⟨c', i⟩ hp
  obtain rfl : c' = c := hfst _ hp
  exact mem_places_mk.2 (subset_positions_hull hS (by simpa using hp))

/-- **The arc of a set on one sequence begins and ends at places of the set** ([WL]
`lem:group-covering`(i): "its piece `I_i(M)` begins and ends with such bonds"). -/
theorem start_mem_and_pos_pred_len_mem_of_loopHull_eq_some (h : loopHull S = some I) :
    (⟨I.1, I.2.start⟩ : Σ c, Fin (P c)) ∈ S ∧
      (⟨I.1, I.2.pos (I.2.len - 1)⟩ : Σ c, Fin (P c)) ∈ S := by
  rcases I with ⟨c, a⟩
  obtain ⟨-, hS, hI⟩ := exists_of_loopHull_eq_some h
  dsimp only at hS hI ⊢
  rw [hI]
  exact ⟨by simpa using start_hull_mem hS, by simpa using pos_pred_len_hull_mem hS⟩

/-- **The arc of a set on one sequence is a shortest arc containing it.** -/
theorem len_le_of_loopHull_eq_some (h : loopHull S = some I) {a : CyclicArc (P I.1)}
    (hSa : S ⊆ CyclicArc.places ⟨I.1, a⟩) : I.2.len ≤ a.len := by
  obtain ⟨-, hS, hI⟩ := exists_of_loopHull_eq_some h
  rw [hI]
  exact len_hull_le hS fun i hi ↦ mem_places_mk.1 (hSa (by simpa using hi))

/-- **The pieces of a set of places** ([WL] `def:groups-of-step`, the pieces of a marked polymer):
its arc if it lies on one sequence (`loopHull`), the set itself otherwise. -/
def hullPlaces (S : Set (Σ c, Fin (P c))) : Set (Σ c, Fin (P c)) :=
  (loopHull S).elim S fun I ↦ ↑(CyclicArc.places I)

theorem hullPlaces_of_loopHull_eq_some (h : loopHull S = some I) :
    hullPlaces S = ↑(CyclicArc.places I) := by
  simp [hullPlaces, h]

theorem hullPlaces_of_loopHull_eq_none (h : loopHull S = none) : hullPlaces S = S := by
  simp [hullPlaces, h]

/-- **A set lies in its pieces.** -/
theorem subset_hullPlaces (S : Set (Σ c, Fin (P c))) : S ⊆ hullPlaces S := by
  cases h : loopHull S with
  | none => exact (hullPlaces_of_loopHull_eq_none h).symm.subset
  | some I => exact (hullPlaces_of_loopHull_eq_some h).symm ▸ subset_places_of_loopHull_eq_some h

end LoopHull

section ArcGap

variable [DecidableEq κ]

/-- **The arc added between two arcs** ([WL] `def:groups-of-step`): if both are arcs of one
sequence and disjoint, the places of their shorter gap (`CyclicArc.shorterGap`); `∅` if they lie
on different sequences, meet, or one of them is not an arc of one sequence (`none`, "no arc is
added for a tied pair one of whose members has pieces on several loops"). -/
def arcGap : Option (Σ c, CyclicArc (P c)) → Option (Σ c, CyclicArc (P c)) →
    Finset (Σ c, Fin (P c))
  | some ⟨c, a⟩, some ⟨c', b⟩ =>
    if h : c = c' then
      if Disjoint (h ▸ a).positions b.positions then places ⟨c', shorterGap (h ▸ a) b⟩ else ∅
    else ∅
  | _, _ => ∅

@[simp]
theorem arcGap_none_left (J : Option (Σ c, CyclicArc (P c))) : arcGap none J = ∅ :=
  rfl

@[simp]
theorem arcGap_none_right (I : Option (Σ c, CyclicArc (P c))) : arcGap I none = ∅ := by
  rcases I with _ | ⟨c, a⟩ <;> rfl

@[simp]
theorem arcGap_some_some {c : κ} (a b : CyclicArc (P c)) :
    arcGap (some ⟨c, a⟩) (some ⟨c, b⟩) =
      if Disjoint a.positions b.positions then places ⟨c, shorterGap a b⟩ else ∅ := by
  simp [arcGap]

theorem arcGap_of_ne {c c' : κ} (h : c ≠ c') (a : CyclicArc (P c)) (b : CyclicArc (P c')) :
    arcGap (some ⟨c, a⟩) (some ⟨c', b⟩) = ∅ := by
  simp [arcGap, h]

/-- **The added arc does not depend on the order of the pair.** -/
theorem arcGap_comm (I J : Option (Σ c, CyclicArc (P c))) : arcGap I J = arcGap J I := by
  rcases I with _ | ⟨c, a⟩ <;> rcases J with _ | ⟨c', b⟩
  · rfl
  · simp
  · simp
  · obtain rfl | h := eq_or_ne c c'
    · simp [shorterGap_comm a b, disjoint_comm]
    · rw [arcGap_of_ne h, arcGap_of_ne h.symm]

/-- **The added arc is a gap between the two arcs**: it is empty, or the arcs lie on one sequence,
are disjoint, and the added arc is the gap from the one to the other in one of the two orders
(so that it begins right after the end of the one and ends right before the start of the other,
`CyclicArc.start_gapAfter`, `CyclicArc.pos_len_gapAfter`). -/
theorem arcGap_eq_empty_or (I J : Option (Σ c, CyclicArc (P c))) :
    arcGap I J = ∅ ∨ ∃ c, ∃ a b : CyclicArc (P c), I = some ⟨c, a⟩ ∧ J = some ⟨c, b⟩ ∧
      Disjoint a.positions b.positions ∧
        (arcGap I J = places ⟨c, gapAfter a b⟩ ∨ arcGap I J = places ⟨c, gapAfter b a⟩) := by
  rcases I with _ | ⟨c, a⟩
  · simp
  rcases J with _ | ⟨c', b⟩
  · simp
  obtain rfl | h := eq_or_ne c c'
  · by_cases hab : Disjoint a.positions b.positions
    · refine Or.inr ⟨c, a, b, rfl, rfl, hab, ?_⟩
      simp only [arcGap_some_some, hab, ↓reduceIte]
      exact (shorterGap_eq_or a b).imp (congrArg fun x ↦ places ⟨c, x⟩)
        (congrArg fun x ↦ places ⟨c, x⟩)
    · simp [hab]
  · exact Or.inl (arcGap_of_ne h a b)

/-- **The added arc is shorter than the cyclic distance between any two distinct places of the two
arcs** (the combinatorial step of [WL] `lem:group-covering`(ii): with the chord–arc constant it
bounds the added arc by `Λ̄ (d(c) + d(c'))`). -/
theorem card_arcGap_lt {c : κ} {a b : CyclicArc (P c)} {u v : Fin (P c)} (hu : u ∈ a.positions)
    (hv : v ∈ b.positions) (huv : u ≠ v) :
    #(arcGap (some ⟨c, a⟩) (some ⟨c, b⟩)) <
      min ((v - u : Fin (P c)) : ℕ) ((u - v : Fin (P c)) : ℕ) := by
  have : NeZero (P c) := ⟨u.pos.ne'⟩
  rw [arcGap_some_some]
  split_ifs with hab
  · rw [card_places]
    exact len_shorterGap_lt hab hu hv
  · have h₁ : v - u ≠ 0 := sub_ne_zero.2 huv.symm
    have h₂ : u - v ≠ 0 := sub_ne_zero.2 huv
    simp only [card_empty, lt_min_iff]
    exact ⟨Nat.pos_of_ne_zero (Fin.val_ne_iff.2 h₁), Nat.pos_of_ne_zero (Fin.val_ne_iff.2 h₂)⟩

end ArcGap

end Places

end CyclicArc

/-! ### The arc of a group on one loop -/

namespace InsertionGroup

variable {n : ℕ} {g : CubeGrid n} {κ : Type*} {γ : κ → List (Bond n)}

open Classical in
/-- **The arc of a group which lies on one loop** ([WL] `sec:dressed-loops`(a): "a group whose
intervals lie on one loop has one interval"): its interval if it has exactly one, `none`
otherwise. -/
def loopArc (W : InsertionGroup g γ) : Option (Σ c, CyclicArc (γ c).length) :=
  if h : W.intervals.card = 1 then some (card_eq_one.1 h).choose else none

theorem loopArc_eq_some_iff {W : InsertionGroup g γ} {I : Σ c, CyclicArc (γ c).length} :
    W.loopArc = some I ↔ W.intervals = {I} := by
  unfold loopArc
  split_ifs with h
  · have hI := (card_eq_one.1 h).choose_spec
    refine ⟨fun h' ↦ Option.some_injective _ h' ▸ hI, fun h' ↦ ?_⟩
    exact congrArg some (singleton_injective (hI.symm.trans h'))
  · simp only [false_iff]
    rintro h'
    exact h (by rw [h', card_singleton])

/-- The places of a group with an arc are those of the arc. -/
theorem places_eq_of_loopArc_eq_some [DecidableEq κ] {W : InsertionGroup g γ}
    {I : Σ c, CyclicArc (γ c).length} (h : W.loopArc = some I) : W.places = CyclicArc.places I := by
  rw [places, loopArc_eq_some_iff.1 h, singleton_biUnion]

end InsertionGroup

end CoreLean.WilsonLoop
