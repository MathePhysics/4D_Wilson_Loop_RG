module

public import CoreLean.WilsonLoop.Proof.GapChoices

/-!
# Shortest arcs and gaps inside a short arc — [WL] `lem:locality`(i)

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, proof of `lem:locality`(i)):
"The length of the loop enters only through the rule which takes the smallest arc containing a set
[…].  If `A` has fewer than half of the traversals of a loop, […] the smallest arc containing `S` is
[…] the part of `A` between the first and the last traversal of `S`. […]  Likewise the shorter gap
between two disjoint pieces is the one inside `A`."  This file proves both statements for the rules
of `def:groups-of-step` on a cyclic sequence (`CyclicArc.hull`, `CyclicArc.hullArcs`,
`CyclicArc.shorterGap`, `CyclicArc.addedGaps`), and that these rules give the same arcs on two
sequences of different lengths which contain `A`.

## Main definitions

* `CyclicArc.movePos a a'`: the map `a.pos i ↦ a'.pos i` from the positions of one sequence to
  those of another.
* `CyclicArc.move a a' b`: the arc of the second sequence with the same offset from `a'` as `b` has
  from `a`, and the same length.

## Main statements

Here `a` is an arc of fewer than half of the positions.

* `CyclicArc.hull_image_pos`, `CyclicArc.hullArcs_image_pos`: the shortest arc around a set of
  positions of `a` runs from the first to the last of them, and it is the only choice.
* `CyclicArc.shorterGap_eq_gapAfter`, `CyclicArc.addedGaps_eq_of_short`: the shorter gap between
  two disjoint pieces of `a` is the one inside `a`, and it is the only choice.
* `CyclicArc.loopHull_image_place`: the arc of a set of places on one of several sequences.
* `CyclicArc.hull_image_movePos`, `CyclicArc.hullArcs_image_movePos`,
  `CyclicArc.shorterGap_move`, `CyclicArc.addedGaps_move`: **the arcs, the gaps and their choices on
  two sequences correspond** under the offset map between two arcs of one length, both less than
  half of their sequences.

## Implementation notes

* The sets `X`, `X'` of the crossing bonds, which decide between arcs of one length, are arbitrary
  and unrelated on the two sequences: inside a short arc there are no ties.
* Some bound on the length of `a` is needed for the uniqueness: in a sequence of `4` positions, two
  opposite positions of an arc of length `3` have two shortest arcs around them.  We take the
  source's, fewer than half of the positions; for the shortest arc `2 * a.len < P + 2` suffices.
* The last rule of `def:groups-of-step`, which fills the gaps between the occupied positions of a
  class and merges until this is stable, is not treated.
* The comparison of the clusters of two loops, the full statement of `lem:locality`(i), is not part
  of this file.

## References

* [WL] `lem:locality`(i), `def:groups-of-step`, `lem:arcs-around-set`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.CyclicArc

open Fin.NatCast Fin.CommRing

variable {P P' : ℕ}

/-! ### Offsets in an arc -/

@[deprecated (since := "2027-01-01")] alias eq_of_start_eq_of_len_eq := CyclicArc.ext

/-- The forward distance from the offset `i` to a later offset `j`. -/
theorem val_pos_sub_pos (a : CyclicArc P) {i j : ℕ} (hij : i ≤ j) (hj : j < P) :
    ((a.pos j - a.pos i : Fin P) : ℕ) = j - i := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  rw [pos_eq_add, pos_eq_add, add_sub_add_left_eq_sub, ← Nat.cast_sub hij, Fin.val_natCast,
    Nat.mod_eq_of_lt (by omega)]

/-- The forward distance from the offset `j` to an earlier offset `i`, around the sequence. -/
theorem val_pos_sub_pos_of_lt (a : CyclicArc P) {i j : ℕ} (hij : i < j) (hj : j < P) :
    ((a.pos i - a.pos j : Fin P) : ℕ) = P - (j - i) := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  rw [← neg_sub (a.pos j), Fin.val_neg', val_pos_sub_pos a hij.le hj, Nat.mod_eq_of_lt (by omega)]

/-- The positions of an arc which begins at the offset `i` of `a`. -/
theorem pos_of_start_eq {a b : CyclicArc P} {i : ℕ} (hb : b.start = a.pos i) (k : ℕ) :
    b.pos k = a.pos (i + k) := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  rw [pos_eq_add, hb, pos_eq_add, pos_eq_add, Nat.cast_add, add_assoc]

/-- **A nonempty arc inside an arc `a` which is not the whole sequence is a stretch of offsets of
`a`.** -/
theorem exists_start_eq_pos_of_subset {a b : CyclicArc P} (ha : a.len < P) (hb : 0 < b.len)
    (h : b.positions ⊆ a.positions) : ∃ i, b.start = a.pos i ∧ i + b.len ≤ a.len := by
  obtain ⟨i, hi, he⟩ := mem_positions.1 (h (start_mem_positions hb))
  refine ⟨i, he.symm, not_lt.1 fun hlt ↦ ?_⟩
  have hmem : b.pos (a.len - i) ∈ a.positions := h (pos_mem_positions (by omega))
  rw [pos_of_start_eq he.symm, Nat.add_sub_cancel' hi.le, pos_mem_positions_iff a ha] at hmem
  exact hmem.false

/-- **Two disjoint nonempty arcs inside `a` are stretches of offsets of `a`, one before the
other.** -/
theorem exists_start_eq_pos_of_disjoint {a b c : CyclicArc P} (ha : a.len < P)
    (hb : b.positions ⊆ a.positions) (hc : c.positions ⊆ a.positions) (hb₀ : 0 < b.len)
    (hc₀ : 0 < c.len) (hbc : Disjoint b.positions c.positions) :
    ∃ i j, b.start = a.pos i ∧ c.start = a.pos j ∧ i + b.len ≤ a.len ∧ j + c.len ≤ a.len ∧
      (i + b.len ≤ j ∨ j + c.len ≤ i) := by
  obtain ⟨i, hbi, hi⟩ := exists_start_eq_pos_of_subset ha hb₀ hb
  obtain ⟨j, hcj, hj⟩ := exists_start_eq_pos_of_subset ha hc₀ hc
  refine ⟨i, j, hbi, hcj, hi, hj, ?_⟩
  by_contra! h
  -- otherwise the position at the larger of the two offsets is in both pieces
  refine disjoint_left.1 hbc (pos_mem_positions (show max i j - i < b.len by omega)) ?_
  rw [pos_of_start_eq hbi, show i + (max i j - i) = j + (max i j - j) by omega,
    ← pos_of_start_eq hcj]
  exact pos_mem_positions (by omega)

/-! ### The shortest arc around positions of a short arc -/

/-- **An arc no longer than the short arc `a`, which contains a set of positions of `a` and begins
and ends in it, runs from the first to the last of them** ([WL] `lem:locality`(i), proof). -/
theorem start_eq_and_len_eq_of_len_le {a b : CyclicArc P} (ha : 2 * a.len < P) {I : Finset ℕ}
    (hI : I ⊆ range a.len) (hne : I.Nonempty) (hsub : I.image a.pos ⊆ b.positions)
    (hlen : b.len ≤ a.len) (h₀ : b.start ∈ I.image a.pos)
    (h₁ : b.pos (b.len - 1) ∈ I.image a.pos) :
    b.start = a.pos (I.min' hne) ∧ b.len = I.max' hne - I.min' hne + 1 := by
  have hlt {i} (hi : i ∈ I) : i < a.len := mem_range.1 (hI hi)
  have hmem {i} (hi : i ∈ I) : ((a.pos i - b.start : Fin P) : ℕ) < b.len :=
    mem_positions_iff_val_sub_lt.1 (hsub (mem_image_of_mem _ hi))
  obtain ⟨i, hi, he⟩ := mem_image.1 h₀
  have hia := hlt hi
  -- From a later start, `b` would have to run around the sequence to reach the first position.
  have hmin : I.min' hne = i := by
    refine (I.min'_le i hi).antisymm (not_lt.1 fun h ↦ ?_)
    have := hmem (I.min'_mem hne)
    rw [← he, val_pos_sub_pos_of_lt a h (by omega)] at this
    omega
  refine ⟨by rw [hmin, he], ?_⟩
  -- The last position of `b` is at an offset `j` of `I`, and the last offset of `I` is in `b`.
  obtain ⟨j, hj, hje⟩ := mem_image.1 h₁
  have hja := hlt hj
  have hij : i ≤ j := hmin ▸ I.min'_le j hj
  have hjm := I.le_max' j hj
  have hma := hlt (I.max'_mem hne)
  have hmax := hmem (I.max'_mem hne)
  rw [← he, val_pos_sub_pos a (hij.trans hjm) (by omega)] at hmax
  rw [pos_of_start_eq he.symm, pos_inj a (by omega) (by omega)] at hje
  omega

@[deprecated (since := "2027-01-01")] alias eq_of_isShortest := start_eq_and_len_eq_of_len_le

section Hull

variable [NeZero P]

/-- The shortest arc around positions of `a` is no longer than `a`. -/
theorem len_hull_image_pos_le {a : CyclicArc P} {I : Finset ℕ} (hI : I ⊆ range a.len) :
    (hull (I.image a.pos)).len ≤ a.len :=
  len_hull_le (image_subset_image hI)

/-- **The shortest arc around positions of a short arc is the part between the first and the last
of them** ([WL] `lem:locality`(i), proof). -/
theorem hull_image_pos {a : CyclicArc P} (ha : 2 * a.len < P) {I : Finset ℕ}
    (hI : I ⊆ range a.len) (hne : I.Nonempty) :
    (hull (I.image a.pos)).start = a.pos (I.min' hne) ∧
      (hull (I.image a.pos)).len = I.max' hne - I.min' hne + 1 :=
  start_eq_and_len_eq_of_len_le ha hI hne (subset_positions_hull _) (len_hull_image_pos_le hI)
    (start_hull_mem (hne.image _)) (pos_pred_len_hull_mem (hne.image _))

/-- **Inside a short arc the shortest arc around a set is unique** ([WL] `lem:locality`(i), proof):
it is the only choice, whatever the set `X` of the crossing bonds. -/
theorem hullArcs_image_pos (X : Finset (Fin P)) {a : CyclicArc P} (ha : 2 * a.len < P)
    {I : Finset ℕ} (hI : I ⊆ range a.len) (hne : I.Nonempty) :
    hullArcs X (I.image a.pos) = {hull (I.image a.pos)} := by
  refine eq_singleton_iff_nonempty_unique_mem.2
    ⟨hullArcs_nonempty (hne.image _), fun b hb ↦ ?_⟩
  have h := hull_image_pos ha hI hne
  have h' := start_eq_and_len_eq_of_len_le ha hI hne (subset_positions_of_mem_hullArcs hb)
    ((len_of_mem_hullArcs hb).trans_le (len_hull_image_pos_le hI)) (start_mem_of_mem_hullArcs hb)
    (pos_pred_len_mem_of_mem_hullArcs hb)
  exact CyclicArc.ext (h'.1.trans h.1.symm) (h'.2.trans h.2.symm)

end Hull

/-- **The arc of a set of places on one sequence `c`** is the shortest arc of `c` around its
positions. -/
theorem loopHull_image_mk {κ : Type*} {P : κ → ℕ} {c : κ} [NeZero (P c)] {S : Finset (Fin (P c))}
    (hne : S.Nonempty) :
    loopHull ((fun x ↦ (⟨c, x⟩ : Σ c, Fin (P c))) '' (S : Set (Fin (P c)))) = some ⟨c, hull S⟩ := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨⟨c', b⟩, h⟩ := Option.isSome_iff_exists.1 <| isSome_loopHull_iff.2
    ⟨c, ⟨x, Set.mem_image_of_mem (fun x ↦ (⟨c, x⟩ : Σ c, Fin (P c))) hx⟩,
      Set.forall_mem_image.2 fun _ _ ↦ rfl⟩
  obtain ⟨hf, _, -, hb⟩ := fst_eq_and_eq_hull_of_loopHull_eq_some h
  obtain rfl : c = c' := hf ⟨c, x⟩ (Set.mem_image_of_mem _ hx)
  dsimp only at hb
  rw [h, hb]
  congr 3
  ext x
  simp

/-- **The arc of a set of places on one sequence `c`**, given by offsets in an arc, is the shortest
arc of `c` around its positions. -/
theorem loopHull_image_place {κ : Type*} {P : κ → ℕ} [∀ c, NeZero (P c)] {c : κ}
    (a : CyclicArc (P c)) {I : Finset ℕ} (hne : I.Nonempty) :
    loopHull ((fun i ↦ (⟨c, a.pos i⟩ : Σ c, Fin (P c))) '' (I : Set ℕ)) =
      some ⟨c, hull (I.image a.pos)⟩ := by
  rw [← loopHull_image_mk (hne.image _), coe_image, Set.image_image]

/-! ### The gap between two pieces of a short arc -/

/-- **The shorter gap between two disjoint pieces of a short arc is the one inside it** ([WL]
`lem:locality`(i), proof), and the other one is strictly longer.  The pieces `b` and `c` begin at
the offsets `i` and `j` of `a`. -/
theorem shorterGap_eq_gapAfter {a b c : CyclicArc P} (ha : 2 * a.len < P) {i j : ℕ}
    (hb : b.start = a.pos i) (hc : c.start = a.pos j) (hij : i + b.len ≤ j)
    (hj : j + c.len ≤ a.len) (hc₀ : 0 < c.len) :
    shorterGap b c = gapAfter b c ∧ (gapAfter b c).start = a.pos (i + b.len) ∧
      (gapAfter b c).len = j - (i + b.len) ∧ (gapAfter b c).len < (gapAfter c b).len := by
  have hin : (gapAfter b c).len = j - (i + b.len) := by
    rw [len_gapAfter, pos_of_start_eq hb, hc, val_pos_sub_pos a hij (by omega)]
  have hout : (gapAfter c b).len = P - (j + c.len - i) := by
    rw [len_gapAfter, pos_of_start_eq hc, hb, val_pos_sub_pos_of_lt a (by omega) (by omega)]
  have hlt : (gapAfter b c).len < (gapAfter c b).len := by omega
  refine ⟨(shorterGap_eq_or b c).resolve_right fun h ↦ ?_, ?_, hin, hlt⟩
  · have := len_shorterGap b c
    rw [h] at this
    omega
  · rw [start_gapAfter, pos_of_start_eq hb]

/-- **Inside a short arc the added gap is unique** ([WL] `lem:locality`(i), proof): the gap inside
is the only choice, whatever the set `X` of the crossing bonds. -/
theorem addedGaps_eq_of_short {a b c : CyclicArc P} (X : Finset (Fin P)) (ha : 2 * a.len < P)
    {i j : ℕ} (hb : b.start = a.pos i) (hc : c.start = a.pos j) (hij : i + b.len ≤ j)
    (hj : j + c.len ≤ a.len) (hc₀ : 0 < c.len) :
    addedGaps X b c = {gapAfter b c} := by
  obtain ⟨h, -, -, hlt⟩ := shorterGap_eq_gapAfter ha hb hc hij hj hc₀
  rw [addedGaps_eq_singleton hlt.ne, h]

/-! ### Two sequences -/

section Move

variable (a : CyclicArc P) (a' : CyclicArc P')

/-- **The offset map between two arcs** of two sequences, `a.pos i ↦ a'.pos i` for `i < P`
(`CyclicArc.movePos_pos`). -/
def movePos (x : Fin P) : Fin P' :=
  a'.pos ((x - a.start : Fin P) : ℕ)

/-- **The arc moved along the offset map**: it begins at the image of the start and has the same
length.  The length is cut off at `P'`, which plays no role if `b.len ≤ P'`
(`CyclicArc.len_move`). -/
def move (b : CyclicArc P) : CyclicArc P' where
  start := movePos a a' b.start
  len := min b.len P'
  len_le := min_le_right _ _

@[simp]
theorem start_move (b : CyclicArc P) : (move a a' b).start = movePos a a' b.start :=
  rfl

variable {a a'}

theorem len_move {b : CyclicArc P} (hb : b.len ≤ P') : (move a a' b).len = b.len :=
  min_eq_left hb

theorem movePos_pos {i : ℕ} (hi : i < P) : movePos a a' (a.pos i) = a'.pos i := by
  have h := val_pos_sub_pos a (Nat.zero_le i) hi
  rw [pos_zero, Nat.sub_zero] at h
  rw [movePos, h]

/-- The start of the moved arc, for an arc which begins at an offset of `a`. -/
theorem start_move_of_start_eq {b : CyclicArc P} {i : ℕ} (hb : b.start = a.pos i) (hi : i < P) :
    (move a a' b).start = a'.pos i := by
  rw [start_move, hb, movePos_pos hi]

/-- The offset map is injective on the positions of `a`, if `a'` has at least the length of `a`. -/
theorem injOn_movePos (hl : a.len ≤ a'.len) : Set.InjOn (movePos a a') a.positions := by
  rintro _ hx _ hy h
  obtain ⟨i, hi, rfl⟩ := mem_positions.1 hx
  obtain ⟨j, hj, rfl⟩ := mem_positions.1 hy
  have := a.len_le
  have := a'.len_le
  rw [movePos_pos (by omega), movePos_pos (by omega), pos_inj a' (by omega) (by omega)] at h
  rw [h]

theorem image_movePos_image_pos {I : Finset ℕ} (hI : I ⊆ range P) :
    (I.image a.pos).image (movePos a a') = I.image a'.pos := by
  rw [image_image]
  exact image_congr fun i hi ↦ movePos_pos (mem_range.1 (hI hi))

/-- **The positions of the moved arc** are the images of the positions, for an arc which begins at
an offset of `a` and does not run past the end of the sequence read from the start of `a`. -/
theorem positions_move {b : CyclicArc P} {i : ℕ} (hb : b.start = a.pos i) (hi : i + b.len ≤ P)
    (hi' : i < P) (hb' : b.len ≤ P') :
    (move a a' b).positions = b.positions.image (movePos a a') := by
  have hs := start_move_of_start_eq (a' := a') hb hi'
  rw [positions, positions, len_move hb', image_image]
  refine image_congr fun k hk ↦ ?_
  have hk := mem_range.1 hk
  rw [Function.comp_apply, pos_of_start_eq hs, pos_of_start_eq hb, movePos_pos (by omega)]

/-- **Two nonempty pieces of `a` are disjoint iff the moved pieces are.** -/
theorem disjoint_positions_move_iff (ha : a.len < P) (hl : a.len ≤ a'.len) {b d : CyclicArc P}
    (hb : b.positions ⊆ a.positions) (hd : d.positions ⊆ a.positions) (hb₀ : 0 < b.len)
    (hd₀ : 0 < d.len) :
    Disjoint (move a a' b).positions (move a a' d).positions ↔
      Disjoint b.positions d.positions := by
  have := a'.len_le
  obtain ⟨i, hbi, hi⟩ := exists_start_eq_pos_of_subset ha hb₀ hb
  obtain ⟨j, hdj, hj⟩ := exists_start_eq_pos_of_subset ha hd₀ hd
  rw [positions_move hbi (by omega) (by omega) (by omega),
    positions_move hdj (by omega) (by omega) (by omega), ← disjoint_coe, ← disjoint_coe,
    coe_image, coe_image, Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty,
    ← (injOn_movePos hl).image_inter (coe_subset.2 hb) (coe_subset.2 hd), Set.image_eq_empty]

variable (ha : 2 * a.len < P) (ha' : 2 * a'.len < P') (hl : a.len = a'.len)
include ha ha' hl

/-- **The shortest arc around a set inside a short arc does not depend on the loop** ([WL]
`lem:locality`(i), proof: "it gives the same arc on both"): for two arcs of one length, each less
than half of its sequence, it begins at the same offset and has the same length on both. -/
theorem hull_image_movePos [NeZero P] [NeZero P'] {S : Finset (Fin P)} (hS : S ⊆ a.positions)
    (hne : S.Nonempty) : hull (S.image (movePos a a')) = move a a' (hull S) := by
  obtain ⟨I, hI, rfl⟩ := subset_image_iff.1 hS
  have hI : I ⊆ range a.len := by exact_mod_cast hI
  have hne := image_nonempty.1 hne
  have hlt := mem_range.1 (hI (I.min'_mem hne))
  rw [image_movePos_image_pos (hI.trans (range_subset_range.2 a.len_le))]
  obtain ⟨hs, hn⟩ := hull_image_pos ha hI hne
  obtain ⟨hs', hn'⟩ := hull_image_pos ha' (hl ▸ hI) hne
  have hle := len_hull_image_pos_le hI
  ext1
  · rw [hs', start_move, hs, movePos_pos (by omega)]
  · rw [hn', len_move (by omega), hn]

/-- **The choices of the arc around a set inside a short arc do not depend on the loop** ([WL]
`lem:locality`(i), proof), whatever the crossing bonds `X`, `X'` of the two loops. -/
theorem hullArcs_image_movePos [NeZero P] [NeZero P'] (X : Finset (Fin P)) (X' : Finset (Fin P'))
    {S : Finset (Fin P)} (hS : S ⊆ a.positions) (hne : S.Nonempty) :
    hullArcs X' (S.image (movePos a a')) = (hullArcs X S).image (move a a') := by
  have hmove := hull_image_movePos ha ha' hl hS hne
  obtain ⟨I, hI, rfl⟩ := subset_image_iff.1 hS
  have hI : I ⊆ range a.len := by exact_mod_cast hI
  have hne := image_nonempty.1 hne
  rw [image_movePos_image_pos (hI.trans (range_subset_range.2 a.len_le))] at hmove ⊢
  rw [hullArcs_image_pos X ha hI hne, hullArcs_image_pos X' ha' (hl ▸ hI) hne, image_singleton,
    hmove]

/-- The gaps inside correspond, for pieces at the offsets `i` and `j` of `a` in this order. -/
theorem gapAfter_move_of_le {b c : CyclicArc P} {i j : ℕ} (hb : b.start = a.pos i)
    (hc : c.start = a.pos j) (hij : i + b.len ≤ j) (hj : j + c.len ≤ a.len) (hc₀ : 0 < c.len) :
    gapAfter (move a a' b) (move a a' c) = move a a' (gapAfter b c) := by
  have hbl : (move a a' b).len = b.len := len_move (by omega)
  have hcl : (move a a' c).len = c.len := len_move (by omega)
  obtain ⟨-, hs, hn, -⟩ := shorterGap_eq_gapAfter ha hb hc hij hj hc₀
  obtain ⟨-, hs', hn', -⟩ := shorterGap_eq_gapAfter ha'
    (start_move_of_start_eq hb (by omega)) (start_move_of_start_eq hc (by omega))
    (by omega) (by omega) (by omega)
  ext1
  · rw [hs', start_move_of_start_eq hs (by omega), hbl]
  · rw [hn', hbl, len_move (by omega), hn]

/-- The shorter gaps correspond, for pieces at the offsets `i` and `j` of `a` in this order. -/
theorem shorterGap_move_of_le {b c : CyclicArc P} {i j : ℕ} (hb : b.start = a.pos i)
    (hc : c.start = a.pos j) (hij : i + b.len ≤ j) (hj : j + c.len ≤ a.len) (hc₀ : 0 < c.len) :
    shorterGap (move a a' b) (move a a' c) = move a a' (shorterGap b c) := by
  have hbl : (move a a' b).len = b.len := len_move (by omega)
  have hcl : (move a a' c).len = c.len := len_move (by omega)
  rw [(shorterGap_eq_gapAfter ha hb hc hij hj hc₀).1,
    (shorterGap_eq_gapAfter ha' (start_move_of_start_eq hb (by omega))
      (start_move_of_start_eq hc (by omega)) (by omega) (by omega) (by omega)).1,
    gapAfter_move_of_le ha ha' hl hb hc hij hj hc₀]

/-- The choices of the added gap correspond, for pieces at the offsets `i` and `j` of `a` in this
order. -/
theorem addedGaps_move_of_le (X : Finset (Fin P)) (X' : Finset (Fin P')) {b c : CyclicArc P}
    {i j : ℕ} (hb : b.start = a.pos i) (hc : c.start = a.pos j) (hij : i + b.len ≤ j)
    (hj : j + c.len ≤ a.len) (hc₀ : 0 < c.len) :
    addedGaps X' (move a a' b) (move a a' c) = (addedGaps X b c).image (move a a') := by
  have hbl : (move a a' b).len = b.len := len_move (by omega)
  have hcl : (move a a' c).len = c.len := len_move (by omega)
  rw [addedGaps_eq_of_short X ha hb hc hij hj hc₀,
    addedGaps_eq_of_short X' ha' (start_move_of_start_eq hb (by omega))
      (start_move_of_start_eq hc (by omega)) (by omega) (by omega) (by omega),
    image_singleton, gapAfter_move_of_le ha ha' hl hb hc hij hj hc₀]

/-- **The shorter gap between two disjoint pieces of a short arc does not depend on the loop** ([WL]
`lem:locality`(i), proof: "Likewise the shorter gap between two disjoint pieces is the one inside
`A`"): for two arcs of one length, each less than half of its sequence, it begins at the same
offset and has the same length on both. -/
theorem shorterGap_move {b c : CyclicArc P} (hb : b.positions ⊆ a.positions)
    (hc : c.positions ⊆ a.positions) (hb₀ : 0 < b.len) (hc₀ : 0 < c.len)
    (hbc : Disjoint b.positions c.positions) :
    shorterGap (move a a' b) (move a a' c) = move a a' (shorterGap b c) := by
  obtain ⟨i, j, hbi, hcj, hi, hj, h | h⟩ :=
    exists_start_eq_pos_of_disjoint (by omega) hb hc hb₀ hc₀ hbc
  · exact shorterGap_move_of_le ha ha' hl hbi hcj h hj hc₀
  · rw [shorterGap_comm, shorterGap_comm b]
    exact shorterGap_move_of_le ha ha' hl hcj hbi h hi hb₀

/-- **The choices of the gap added between two disjoint pieces of a short arc do not depend on the
loop** ([WL] `lem:locality`(i), proof: "Likewise the shorter gap between two disjoint pieces is the
one inside `A`"), whatever the crossing bonds `X`, `X'` of the two loops. -/
theorem addedGaps_move (X : Finset (Fin P)) (X' : Finset (Fin P')) {b c : CyclicArc P}
    (hb : b.positions ⊆ a.positions) (hc : c.positions ⊆ a.positions) (hb₀ : 0 < b.len)
    (hc₀ : 0 < c.len) (hbc : Disjoint b.positions c.positions) :
    addedGaps X' (move a a' b) (move a a' c) = (addedGaps X b c).image (move a a') := by
  obtain ⟨i, j, hbi, hcj, hi, hj, h | h⟩ :=
    exists_start_eq_pos_of_disjoint (by omega) hb hc hb₀ hc₀ hbc
  · exact addedGaps_move_of_le ha ha' hl X X' hbi hcj h hj hc₀
  · rw [addedGaps_comm, addedGaps_comm b]
    exact addedGaps_move_of_le ha ha' hl X X' hcj hbi h hi hb₀

end Move

end CoreLean.WilsonLoop.CyclicArc
