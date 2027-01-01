module

public import CoreLean.WilsonLoop.Proof.GapChoices
public import CoreLean.WilsonLoop.Proof.MatchedCyclicArcs

/-!
# The choices of the gaps on a refined loop — Supplement `lem:matched-intervals`

A loop of `P` bonds of the fine lattice of one run has `P * L` bonds in the fine lattice of the next
run, `L` odd; the bond `p` consists of the bonds `p L + t`, `t < L` (`Fin.mkDivMod p t`).  A bond
`p` which crosses the boundary of a cube crosses it at its midpoint.  So the bond
`p L + (L - 1) / 2` is the one which crosses it in the finer run, and an interval which ends before
`p` is longer by `(L - 1) / 2` bonds there.

This file proves that the choices of the added and of the removed gaps
([WL] `def:groups-of-step`, `Proof/GapChoices.lean`) correspond in the two runs (Supplement
`lem:matched-intervals`, proof: "at equality in A the convention of Paper, `def:groups-of-step`,
gives exactly the same alternatives and weights").

## Main definitions

* `CyclicArc.refineCrossing L X`: the crossing bonds of the refined loop.
* `CyclicArc.refineGap L X g`: the gap of the refined loop corresponding to the gap `g`: the bonds
  of `g` without `(L - 1) / 2` bonds at each end supplied by a cube boundary.
* `CyclicArc.refineArc L X a`: the interval corresponding to `a`, the complement of the refined gap.
* `CyclicArc.refineSet L X S`: the refined set of positions, the bonds of `S` and the half bonds
  before the crossings next to `S`.

## Main statements

* `CyclicArc.boundaryEnds_refineGap`, `CyclicArc.gapRank_refineGap_le_iff`: the refinement keeps the
  number of boundary ends and the order of the ranks, also at equal lengths.
* `CyclicArc.addedGaps_refineArc`, `CyclicArc.hullArcs_refineSet`: **the choices on the refined loop
  are the refinements of the choices**, and `CyclicArc.refineGap_injective`,
  `CyclicArc.refineArc_injective`: each corresponds to one choice, so that the numbers of choices
  and the weights agree (`CyclicArc.card_addedGaps_refineArc`,
  `CyclicArc.card_hullArcs_refineSet`).
* `CyclicArc.disjoint_refineArc_iff`: `CyclicArc.disjoint_refined_iff` for the refined intervals.
* `CyclicArc.refineSet_union`, `CyclicArc.refineSet_positions`: the refined set of a union of
  intervals is the union of the refined intervals, which is the hypothesis of
  `CyclicArc.hullArcs_refineSet` for the places occupied by a marked polymer.

## References

* Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`) `lem:matched-intervals`.
* [WL] `def:groups-of-step`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.CyclicArc

open Fin.NatCast Fin.CommRing

variable {P : ℕ} (L : ℕ) [NeZero L] (X : Finset (Fin P))

/-- The bond of the middle of a refined bond, `(L - 1) / 2` for odd `L`. -/
def half : Fin L :=
  ⟨L / 2, Nat.div_lt_self (NeZero.pos L) one_lt_two⟩

@[simp]
theorem val_half : (half L : ℕ) = L / 2 :=
  rfl

/-- **The crossing bonds of the refined loop** (Supplement `lem:matched-intervals`): the middle
bonds of the crossing bonds. -/
def refineCrossing : Finset (Fin (P * L)) :=
  univ.filter fun y ↦ y.divNat ∈ X ∧ y.modNat = half L

variable {L X} in
@[simp]
theorem mkDivMod_mem_refineCrossing {p : Fin P} {t : Fin L} :
    Fin.mkDivMod p t ∈ refineCrossing L X ↔ p ∈ X ∧ t = half L := by
  simp [refineCrossing]

/-- The excess at the beginning of a gap: `(L - 1) / 2` bonds at an end supplied by a cube boundary
(Supplement `lem:matched-intervals`). -/
def startExcess (g : CyclicArc P) : Fin L :=
  if 0 < g.len ∧ g.start ∈ X then half L else 0

/-- The excess at the end of a gap. -/
def endExcess (g : CyclicArc P) : Fin L :=
  if 0 < g.len ∧ g.pos (g.len - 1) ∈ X then half L else 0

theorem startExcess_add_endExcess (g : CyclicArc P) :
    (startExcess L X g : ℕ) + endExcess L X g = boundaryEnds X g * (L / 2) := by
  unfold startExcess endExcess boundaryEnds
  split_ifs <;> simp_all; omega

omit [NeZero L] in
/-- The excesses at the two ends of a gap fit into its bonds. -/
theorem boundaryEnds_le_len_mul (g : CyclicArc P) :
    boundaryEnds X g * (L / 2) ≤ g.len * L := by
  obtain h | h := Nat.eq_zero_or_pos g.len
  · simp [boundaryEnds_of_len_eq_zero h]
  · have := Nat.mul_le_mul_right (L / 2) (boundaryEnds_le_two X g)
    have := Nat.le_mul_of_pos_left L h
    omega

/-- **The refined gap** (Supplement `lem:matched-intervals`, proof: "for a gap of `l` bonds in A
whose bounding ends include `m` of the second kind the length in B is `L l - m (L - 1) / 2`"). -/
def refineGap (g : CyclicArc P) : CyclicArc (P * L) where
  start := Fin.mkDivMod g.start (startExcess L X g)
  len := g.len * L - boundaryEnds X g * (L / 2)
  len_le := (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ g.len_le)

@[simp]
theorem start_refineGap (g : CyclicArc P) :
    (refineGap L X g).start = Fin.mkDivMod g.start (startExcess L X g) :=
  rfl

@[simp]
theorem len_refineGap (g : CyclicArc P) :
    (refineGap L X g).len = g.len * L - boundaryEnds X g * (L / 2) :=
  rfl

/-- **The refined interval** (Supplement `lem:matched-intervals`): the bonds of `a`, and
`(L - 1) / 2` bonds more at each end beyond which the loop crosses the boundary of a cube.  It is
the complement of the refined complement. -/
def refineArc (a : CyclicArc P) : CyclicArc (P * L) :=
  (refineGap L X a.compl).compl

variable {L X}

omit [NeZero L] in
/-- **The positions of an arc of the refined loop**: if it begins in the bond `a.start`, at `s`,
then its position at the offset `i L + t - s` is the bond `t` of the `i`-th bond of `a`. -/
theorem pos_mul_add_sub {a : CyclicArc P} {A : CyclicArc (P * L)} {s : Fin L}
    (hA : A.start = Fin.mkDivMod a.start s) (i : ℕ) (t : Fin L) (h : (s : ℕ) ≤ i * L + t) :
    A.pos (i * L + t - s) = Fin.mkDivMod (a.pos i) t := by
  ext
  simp only [pos, hA, Fin.mkDivMod]
  rw [show L * (a.start : ℕ) + s + (i * L + t - s) = t + L * (a.start + i) by
      rw [Nat.mul_add, Nat.mul_comm L i]; omega,
    Nat.mul_comm P L, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt t.isLt), Nat.div_eq_of_lt t.isLt, Nat.zero_add,
    Nat.add_comm]

/-! ### The rank of a refined gap -/

private theorem boundaryEnds_mul_half_lt (hL : Odd L) (g : CyclicArc P) :
    boundaryEnds X g * (L / 2) < L := by
  have := Nat.mul_le_mul_right (L / 2) (boundaryEnds_le_two X g)
  obtain ⟨k, rfl⟩ := hL
  omega

/-- A gap which is not empty stays not empty. -/
theorem len_refineGap_pos (hL : Odd L) {g : CyclicArc P} (hg : 0 < g.len) :
    0 < (refineGap L X g).len := by
  have := boundaryEnds_mul_half_lt (X := X) hL g
  have := Nat.le_mul_of_pos_left L hg
  rw [len_refineGap]
  omega

/-- The last bond of a refined gap. -/
theorem pos_pred_len_refineGap (hL : Odd L) {g : CyclicArc P} (hg : 0 < g.len) :
    (refineGap L X g).pos ((refineGap L X g).len - 1) =
      Fin.mkDivMod (g.pos (g.len - 1)) (endExcess L X g).rev := by
  have hlt := boundaryEnds_mul_half_lt (X := X) hL g
  have hsum := startExcess_add_endExcess L X g
  have he := (endExcess L X g).isLt
  have hr := Fin.val_rev (endExcess L X g)
  obtain ⟨m, hm⟩ : ∃ m, g.len = m + 1 := ⟨g.len - 1, by omega⟩
  rw [← pos_mul_add_sub (start_refineGap L X g) _ _ (by omega)]
  congr 1
  rw [len_refineGap, hm, Nat.add_sub_cancel, Nat.add_mul]
  omega

private theorem rev_half (hL : Odd L) : (half L).rev = half L := by
  obtain ⟨k, rfl⟩ := hL
  ext
  rw [Fin.val_rev, val_half]
  omega

/-- **The refinement keeps the number of ends supplied by a cube boundary** (Supplement
`lem:matched-intervals`: the two kinds of the ends are the same in the two runs). -/
theorem boundaryEnds_refineGap (hL : Odd L) (g : CyclicArc P) :
    boundaryEnds (refineCrossing L X) (refineGap L X g) = boundaryEnds X g := by
  obtain h | h := Nat.eq_zero_or_pos g.len
  · rw [boundaryEnds_of_len_eq_zero h, boundaryEnds_of_len_eq_zero (by simp [h])]
  have hs : (refineGap L X g).start ∈ refineCrossing L X ↔ g.start ∈ X := by
    simp +contextual [startExcess, h]
  have he : (refineGap L X g).pos ((refineGap L X g).len - 1) ∈ refineCrossing L X ↔
      g.pos (g.len - 1) ∈ X := by
    rw [pos_pred_len_refineGap hL h, mkDivMod_mem_refineCrossing]
    refine and_iff_left_of_imp fun hX ↦ ?_
    rw [endExcess, ite_eq_left ⟨h, hX⟩, rev_half hL]
  simp only [boundaryEnds, len_refineGap_pos hL h, h, hs, he]

/-- **The refinement preserves the strict order of the lengths** (Supplement
`lem:matched-intervals`, proof: "this preserves a strict ordering since `L - (L - 1) = 1`"). -/
theorem len_refineGap_lt (hL : Odd L) {g g' : CyclicArc P} (h : g.len < g'.len) :
    (refineGap L X g).len < (refineGap L X g').len := by
  have := boundaryEnds_mul_half_lt (X := X) hL g'
  have := Nat.mul_le_mul_right L h
  rw [Nat.succ_mul] at this
  simp only [len_refineGap]
  omega

/-- **The refinement preserves and reflects the order of the ranks** (Supplement
`lem:matched-intervals`, proof): also at equal lengths, since of two gaps of one length the one with
more boundary ends is not longer in the finer run, and the numbers of these ends agree. -/
theorem gapRank_refineGap_le_iff (hL : Odd L) {g g' : CyclicArc P} :
    gapRank (refineCrossing L X) (refineGap L X g) ≤
      gapRank (refineCrossing L X) (refineGap L X g') ↔ gapRank X g ≤ gapRank X g' := by
  have mono {g g' : CyclicArc P} (h : gapRank X g ≤ gapRank X g') :
      gapRank (refineCrossing L X) (refineGap L X g) ≤
        gapRank (refineCrossing L X) (refineGap L X g') := by
    rw [gapRank_le_iff, boundaryEnds_refineGap hL, boundaryEnds_refineGap hL]
    obtain h | ⟨hl, he⟩ := gapRank_le_iff.1 h
    · exact Or.inl (len_refineGap_lt hL h)
    · rw [and_iff_left he, ← le_iff_lt_or_eq, len_refineGap, len_refineGap, hl]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ he) _
  refine ⟨fun h ↦ ?_, mono⟩
  rcases lt_trichotomy g.len g'.len with hl | hl | hl
  · exact gapRank_le_iff.2 (Or.inl hl)
  · refine gapRank_le_iff.2 (Or.inr ⟨hl, ?_⟩)
    rw [gapRank_le_iff, boundaryEnds_refineGap hL, boundaryEnds_refineGap hL] at h
    by_contra! hlt
    have := Nat.mul_le_mul_right (L / 2) hlt.le
    simp only [len_refineGap, hl] at h
    omega
  · exact absurd (len_le_of_gapRank_le h) (len_refineGap_lt hL hl).not_ge

/-- The refinement of the gaps is injective. -/
theorem refineGap_injective (hL : Odd L) : Function.Injective (refineGap (P := P) L X) := by
  intro g g' h
  have hs : g.start = g'.start := by
    simpa using congrArg Fin.divNat (congrArg start h)
  have hl : g.len = g'.len := by
    have := congrArg len h
    rcases lt_trichotomy g.len g'.len with hl | hl | hl
    · exact absurd this (len_refineGap_lt hL hl).ne
    · exact hl
    · exact absurd this (len_refineGap_lt hL hl).ne'
  cases g
  cases g'
  simp_all

theorem refineArc_injective (hL : Odd L) : Function.Injective (refineArc (P := P) L X) :=
  have hc {Q : ℕ} : Function.Injective (compl (P := Q)) :=
    Function.LeftInverse.injective compl_compl
  hc.comp ((refineGap_injective hL).comp hc)

/-- **The choices of a shortest gap correspond.** -/
theorem shortestGaps_image_refineGap (hL : Odd L) (G : Finset (CyclicArc P)) :
    shortestGaps (refineCrossing L X) (G.image (refineGap L X)) =
      (shortestGaps X G).image (refineGap L X) := by
  simp only [shortestGaps, filter_image, forall_mem_image, gapRank_refineGap_le_iff hL]

/-- **The choices of a longest gap correspond.** -/
theorem longestGaps_image_refineGap (hL : Odd L) (G : Finset (CyclicArc P)) :
    longestGaps (refineCrossing L X) (G.image (refineGap L X)) =
      (longestGaps X G).image (refineGap L X) := by
  simp only [longestGaps, filter_image, forall_mem_image, gapRank_refineGap_le_iff hL]

/-! ### The refined set of positions -/

section RefineSet

variable [NeZero P]

theorem pos_succ (a : CyclicArc P) (i : ℕ) : a.pos (i + 1) = a.pos i + 1 := by
  simp [pos_eq_add, add_assoc]

/-- The position before the start of an arc. -/
theorem pos_pred_add_one (a : CyclicArc P) : a.pos (P - 1) + 1 = a.start := by
  rw [← pos_succ, Nat.sub_add_cancel (NeZero.pos P)]
  simpa using a.pos_add_self 0

variable (L X) in
/-- **The refined set of positions** (Supplement `lem:matched-intervals`, proof: "the bonds of a
loop which lie in a union of cubes run, in each run, from the first to the last site of its fine
lattice there"): the bonds of the bonds of `S`, and of a crossing bond next to `S` the `(L - 1) / 2`
bonds on the side of `S`. -/
def refineSet (S : Finset (Fin P)) : Finset (Fin (P * L)) :=
  univ.filter fun y ↦ y.divNat ∈ S ∨ y.divNat ∈ X ∧
    (y.modNat < half L ∧ y.divNat - 1 ∈ S ∨ half L < y.modNat ∧ y.divNat + 1 ∈ S)

variable {S T : Finset (Fin P)} {p : Fin P} {t : Fin L}

theorem mkDivMod_mem_refineSet :
    Fin.mkDivMod p t ∈ refineSet L X S ↔ p ∈ S ∨ p ∈ X ∧
      (t < half L ∧ p - 1 ∈ S ∨ half L < t ∧ p + 1 ∈ S) := by
  simp [refineSet]

/-- **The refinement commutes with unions**: the refined set of a union of intervals is the union of
the refined intervals. -/
theorem refineSet_union : refineSet L X (S ∪ T) = refineSet L X S ∪ refineSet L X T := by
  ext y
  simp only [refineSet, mem_filter, mem_univ, true_and, mem_union]
  tauto

theorem refineSet_eq_univ_iff : refineSet L X S = univ ↔ S = univ := by
  refine ⟨fun h ↦ eq_univ_of_forall fun p ↦ ?_, fun h ↦ by simp [refineSet, h]⟩
  simpa [mkDivMod_mem_refineSet] using eq_univ_iff_forall.1 h (Fin.mkDivMod p (half L))

theorem nonempty_of_mem_refineSet {y : Fin (P * L)} (h : y ∈ refineSet L X S) : S.Nonempty := by
  simp only [refineSet, mem_filter] at h
  obtain ⟨-, h | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩⟩ := h <;> exact ⟨_, h⟩

omit [NeZero P] in
/-- The bonds of a refined gap, by their offset from the first bond of `g.start`. -/
theorem mkDivMod_pos_mem_refineGap (g : CyclicArc P) {i : ℕ} (hi : i < P) :
    Fin.mkDivMod (g.pos i) t ∈ (refineGap L X g).positions ↔
      (startExcess L X g : ℕ) ≤ i * L + t ∧ i * L + t + endExcess L X g < g.len * L := by
  have hsum := startExcess_add_endExcess L X g
  have hs := (startExcess L X g).isLt
  have hiP := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hi)
  have hgP := Nat.mul_le_mul_right L g.len_le
  rw [Nat.succ_mul] at hiP
  have ht := t.isLt
  obtain h | h := le_or_gt (startExcess L X g : ℕ) (i * L + t)
  · rw [← pos_mul_add_sub (start_refineGap L X g) _ _ h, pos_mem_positions_iff _ (by omega),
      len_refineGap]
    omega
  · rw [← g.pos_add_self i, ← pos_mul_add_sub (start_refineGap L X g) _ _ (by
      rw [Nat.add_mul]; omega), pos_mem_positions_iff _ (by rw [Nat.add_mul]; omega),
      len_refineGap, Nat.add_mul]
    omega

/-- **The refined gap consists of the bonds of the gap which are not in the refined set.** -/
theorem IsGap.mkDivMod_mem_refineGap_iff (hL : Odd L) {g : CyclicArc P} (hg : IsGap S g) :
    Fin.mkDivMod p t ∈ (refineGap L X g).positions ↔
      p ∈ g.positions ∧ Fin.mkDivMod p t ∉ refineSet L X S := by
  obtain ⟨i, hi, rfl⟩ := g.exists_pos_eq p
  have ht := t.isLt
  have hLodd : 2 * (L / 2) + 1 = L := by obtain ⟨k, rfl⟩ := hL; omega
  rw [mkDivMod_pos_mem_refineGap g hi, g.pos_mem_positions_iff hi, mkDivMod_mem_refineSet]
  simp only [Fin.lt_def, val_half]
  constructor
  · rintro ⟨hs, he⟩
    have hilt : i < g.len := lt_of_mul_lt_mul_right (by omega : i * L < g.len * L) (Nat.zero_le _)
    refine ⟨hilt, ?_⟩
    rintro (h | ⟨hX, ⟨hth, h⟩ | ⟨hth, h⟩⟩)
    · exact hg.notMem i hilt h
    · obtain _ | i := i
      · rw [startExcess, ite_eq_left ⟨hg.len_pos, by simpa using hX⟩, val_half] at hs
        omega
      · rw [pos_succ, add_sub_cancel_right] at h
        exact hg.notMem i (by omega) h
    · rw [← pos_succ] at h
      obtain hlt | heq := Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hilt)
      · exact hg.notMem _ hlt h
      · rw [endExcess, ite_eq_left ⟨hg.len_pos, by
          rwa [← heq, Nat.succ_eq_add_one, Nat.add_sub_cancel]⟩, val_half, ← heq,
          Nat.succ_mul] at he
        omega
  · rintro ⟨hilt, h⟩
    push Not at h
    constructor
    · obtain _ | i := i
      · unfold startExcess
        split_ifs with hX
        · have hpred : g.pos 0 - 1 ∈ S := by
            rw [pos_zero, ← pos_pred_add_one, add_sub_cancel_right]
            exact hg.pred_mem
          have := mt ((h.2 (by simpa using hX.2)).1) (not_not.2 hpred)
          rw [val_half]
          omega
        · simp
      · have := (startExcess L X g).isLt
        rw [Nat.succ_mul]
        omega
    · obtain hlt | heq := Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hilt)
      · have := Nat.mul_le_mul_right L hlt
        have := (endExcess L X g).isLt
        simp only [Nat.succ_mul] at *
        omega
      · unfold endExcess
        rw [← heq, Nat.succ_mul]
        split_ifs with hX
        · have hsucc : g.pos i + 1 ∈ S := by
            rw [← pos_succ, ← Nat.succ_eq_add_one, heq]
            exact hg.end_mem
          have := mt ((h.2 (by simpa using hX.2)).2) (not_not.2 hsucc)
          rw [val_half]
          omega
        · simp

/-- **A refined gap is a gap of the refined set.** -/
theorem IsGap.refineGap (hL : Odd L) {g : CyclicArc P} (hg : IsGap S g) :
    IsGap (refineSet L X S) (refineGap L X g) := by
  have hpos := NeZero.pos L
  have hsum := startExcess_add_endExcess L X g
  have hlen := Nat.mul_lt_mul_of_pos_right hg.len_lt hpos
  have hgL := Nat.le_mul_of_pos_left L hg.len_pos
  have hs := (startExcess L X g).isLt
  have he := (endExcess L X g).isLt
  -- a bond outside the refined gap which belongs to `S` or to the gap is in the refined set
  have key (i : ℕ) (hi : (CyclicArc.refineGap L X g).len ≤ i) (hi' : i < P * L)
      (j : ℕ) (hj : g.pos j ∈ S ∨ g.pos j ∈ g.positions) (t : Fin L)
      (hij : j * L + t = i + startExcess L X g) :
      (CyclicArc.refineGap L X g).pos i ∈ refineSet L X S := by
    have hnot := mt (pos_mem_positions_iff (CyclicArc.refineGap L X g) hi').1 hi.not_gt
    have heq := pos_mul_add_sub (start_refineGap L X g) j t (by omega)
    rw [hij, Nat.add_sub_cancel] at heq
    rw [heq] at hnot ⊢
    obtain hj | hj := hj
    · exact mkDivMod_mem_refineSet.2 (Or.inl hj)
    · by_contra h
      exact hnot ((hg.mkDivMod_mem_refineGap_iff hL).2 ⟨hj, h⟩)
  have hlen' : (CyclicArc.refineGap L X g).len < P * L :=
    (Nat.sub_le _ _).trans_lt hlen
  refine ⟨len_refineGap_pos hL hg.len_pos, fun i hi h ↦ ?_, ?_, ?_⟩
  · have hmem := pos_mem_positions hi
    generalize (CyclicArc.refineGap L X g).pos i = y at h hmem
    rw [← Fin.divNat_mkDivMod_modNat y] at h hmem
    exact ((hg.mkDivMod_mem_refineGap_iff hL).1 hmem).2 h
  · obtain h0 | h0 := Nat.eq_zero_or_pos (startExcess L X g : ℕ)
    · refine key _ (by omega) (by omega) (P - 1) (Or.inl hg.pred_mem) ⟨L - 1, by omega⟩ ?_
      have := Nat.sub_mul P 1 L
      have := Nat.le_mul_of_pos_left L (NeZero.pos P)
      simp only
      omega
    · refine key _ (by omega) (by omega) P (Or.inr ?_) ⟨startExcess L X g - 1, by omega⟩ ?_
      · have := pos_mem_positions hg.len_pos
        rwa [← g.pos_add_self 0] at this
      · simp only
        omega
  · obtain h0 | h0 := Nat.eq_zero_or_pos (endExcess L X g : ℕ)
    · refine key _ le_rfl hlen' g.len (Or.inl hg.end_mem) 0 ?_
      rw [len_refineGap, Fin.val_zero]
      omega
    · refine key _ le_rfl hlen' (g.len - 1) (Or.inr (pos_mem_positions ?_))
        ⟨L - endExcess L X g, by omega⟩ ?_
      · have := hg.len_pos
        omega
      · have := Nat.sub_mul g.len 1 L
        have := boundaryEnds_le_len_mul L X g
        rw [len_refineGap]
        simp only [one_mul] at *
        omega

/-- **The gaps of the refined set are the refined gaps.** -/
theorem gaps_refineSet (hL : Odd L) (S : Finset (Fin P)) :
    gaps (refineSet L X S) = (gaps S).image (CyclicArc.refineGap L X) := by
  ext g'
  simp only [mem_gaps, mem_image]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmem := start_mem_positions h.len_pos
    have hnot := h.notMem_of_mem hmem
    rw [← Fin.divNat_mkDivMod_modNat g'.start] at hnot
    obtain ⟨g, hg, hxg⟩ := exists_isGap_mem (nonempty_of_mem_refineSet h.end_mem)
      fun hS ↦ hnot (mkDivMod_mem_refineSet.2 (Or.inl hS))
    refine ⟨g, hg, (hg.refineGap hL).eq_of_mem h (x := g'.start) ?_ hmem⟩
    rw [← Fin.divNat_mkDivMod_modNat g'.start]
    exact (hg.mkDivMod_mem_refineGap_iff hL).2 ⟨hxg, hnot⟩
  · rintro ⟨g, hg, rfl⟩
    exact hg.refineGap hL

/-- **The choices of the removed run correspond.** -/
theorem removedGaps_refineSet (hL : Odd L) (S : Finset (Fin P)) :
    removedGaps (refineCrossing L X) (refineSet L X S) =
      (removedGaps X S).image (CyclicArc.refineGap L X) := by
  rw [removedGaps, gaps_refineSet hL, longestGaps_image_refineGap hL, removedGaps]

/-- **The choices of the arc around a set on the refined loop are the refinements of the choices**
(Supplement `lem:matched-intervals`, proof, for the arc `I_i(M)` of [WL] `def:groups-of-step`). -/
theorem hullArcs_refineSet (hL : Odd L) (S : Finset (Fin P)) :
    hullArcs (refineCrossing L X) (refineSet L X S) = (hullArcs X S).image (refineArc L X) := by
  by_cases hS : S = univ
  · rw [refineSet_eq_univ_iff.2 hS, hS, hullArcs_univ, hullArcs_univ, image_singleton]
    have hs : (refineArc L X (⟨0, P, le_rfl⟩ : CyclicArc P)).start = 0 := by
      ext
      simp [refineArc, startExcess, boundaryEnds, pos, Fin.mkDivMod]
    have hl : (refineArc L X (⟨0, P, le_rfl⟩ : CyclicArc P)).len = P * L := by
      simp [refineArc]
    congr 1
    cases h : refineArc L X (⟨0, P, le_rfl⟩ : CyclicArc P)
    simp_all
  · rw [hullArcs_of_ne_univ hS, hullArcs_of_ne_univ (mt refineSet_eq_univ_iff.1 hS),
      removedGaps_refineSet hL, image_image, image_image]
    refine image_congr fun g _ ↦ ?_
    simp only [Function.comp_apply, refineArc, compl_compl]

/-- The numbers of the choices, hence their equal weights, agree. -/
theorem card_hullArcs_refineSet (hL : Odd L) (S : Finset (Fin P)) :
    #(hullArcs (refineCrossing L X) (refineSet L X S)) = #(hullArcs X S) := by
  rw [hullArcs_refineSet hL, card_image_of_injective _ (refineArc_injective hL)]

/-- **The refined set of the positions of an interval is the refined interval.** -/
theorem refineSet_positions (hL : Odd L) {a : CyclicArc P} (ha : 0 < a.len) :
    refineSet L X a.positions = (refineArc L X a).positions := by
  ext y
  rw [refineArc, mem_positions_compl]
  obtain h | h := a.len_le.eq_or_lt
  · have hu : a.positions = univ :=
      eq_univ_of_card _ (by rw [card_positions, h, Fintype.card_fin])
    have hl : ¬0 < (CyclicArc.refineGap L X a.compl).len := by simp [h]
    rw [refineSet_eq_univ_iff.2 hu]
    exact iff_of_true (mem_univ y) fun hy ↦ hl (len_pos_of_mem hy)
  · have hg : IsGap a.positions a.compl := by
      refine ⟨by rw [len_compl]; omega,
        fun i hi ↦ mem_positions_compl.1 (pos_mem_positions hi), ?_, ?_⟩
      · rw [pos_compl, show a.len + (P - 1) = P + (a.len - 1) by omega, pos_add_self]
        exact pos_mem_positions (by omega)
      · rw [← start_compl, compl_compl]
        exact start_mem_positions ha
    rw [← Fin.divNat_mkDivMod_modNat y, hg.mkDivMod_mem_refineGap_iff hL, mem_positions_compl]
    have := fun h ↦ mkDivMod_mem_refineSet (L := L) (X := X) (t := y.modNat).2
      (Or.inl (h : y.divNat ∈ a.positions))
    tauto

end RefineSet

/-! ### The refined intervals and the added gap -/

/-- The length of a refined interval: the bonds of its bonds and the excesses at its ends. -/
theorem len_refineArc (a : CyclicArc P) :
    (refineArc L X a).len =
      endExcess L X a.compl + a.len * L + startExcess L X a.compl := by
  have h₁ := startExcess_add_endExcess L X a.compl
  have h₂ := boundaryEnds_le_len_mul L X a.compl
  have h₃ := Nat.mul_le_mul_right L a.len_le
  rw [refineArc, len_compl, len_refineGap, len_compl, Nat.sub_mul]
  rw [len_compl, Nat.sub_mul] at h₂
  omega

/-- The end of a refined gap, at an end which no cube boundary supplies. -/
theorem pos_len_refineGap {g : CyclicArc P} (h : endExcess L X g = 0) :
    (refineGap L X g).pos (refineGap L X g).len = Fin.mkDivMod (g.pos g.len) 0 := by
  have h₁ := startExcess_add_endExcess L X g
  have h₂ := boundaryEnds_le_len_mul L X g
  rw [h, Fin.val_zero] at h₁
  rw [← pos_mul_add_sub (start_refineGap L X g) _ _ (by rw [Fin.val_zero]; omega), len_refineGap,
    ← h₁, Fin.val_zero]
  rfl

/-- The first bond of the first bond of `a` is the bond of the refined interval at the excess at its
beginning. -/
theorem pos_refineArc (a : CyclicArc P) :
    (refineArc L X a).pos (endExcess L X a.compl) = Fin.mkDivMod a.start 0 := by
  have h₁ := startExcess_add_endExcess L X a.compl
  have h₂ := boundaryEnds_le_len_mul L X a.compl
  rw [refineArc, pos_compl, len_refineGap, show a.start = a.compl.pos a.compl.len by
      rw [← start_compl, compl_compl],
    ← pos_mul_add_sub (start_refineGap L X a.compl) _ _ (by rw [Fin.val_zero]; omega),
    Fin.val_zero]
  congr 1
  omega

/-- **An interval of the finer run with the bonds of `a` and the excesses of its two ends is the
refined interval** (the form of the hypotheses of `CyclicArc.disjoint_refined_iff`). -/
theorem eq_refineArc {a : CyclicArc P} {A : CyclicArc (P * L)}
    (hA : A.pos (endExcess L X a.compl) = Fin.mkDivMod a.start 0)
    (hlen : A.len = endExcess L X a.compl + a.len * L + startExcess L X a.compl) :
    A = refineArc L X a := by
  have : NeZero (P * L) := ⟨A.start.pos.ne'⟩
  have hs : A.start = (refineArc L X a).start := by
    have := hA.trans (pos_refineArc (L := L) (X := X) a).symm
    rwa [pos_eq_add, pos_eq_add, add_left_inj] at this
  rw [← len_refineArc] at hlen
  cases A
  cases h : refineArc L X a
  simp_all

/-- **Two intervals touch off the boundaries** (Supplement `lem:matched-intervals`, proof: "two
intervals of run A without a common bond meet at most at an end of the first kind"): if `b` begins
where `a` ends, the two bonds at this site do not cross the boundary of a cube. -/
def TouchesOffBoundary (X : Finset (Fin P)) (a b : CyclicArc P) : Prop :=
  a.pos a.len = b.start → a.pos a.len ∉ X ∧ a.pos (a.len - 1) ∉ X

variable {a b : CyclicArc P}

theorem startExcess_compl_eq_zero (h : a.pos a.len ∉ X) : startExcess L X a.compl = 0 := by
  simp [startExcess, h]

/-- The bond before the start of `b` is the last bond of its complement. -/
theorem endExcess_compl_eq_zero (h : b.pos (P - 1) ∉ X) : endExcess L X b.compl = 0 := by
  refine ite_eq_right fun ⟨hl, hX⟩ ↦ h ?_
  rw [len_compl] at hl
  rwa [pos_compl, len_compl, show b.len + (P - b.len - 1) = P - 1 by omega] at hX

private theorem pos_pred_eq (ha : 0 < a.len) (h : a.pos a.len = b.start) :
    b.pos (P - 1) = a.pos (a.len - 1) := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  refine add_right_cancel (b := (1 : Fin P)) ?_
  rw [pos_pred_add_one, ← pos_succ, Nat.sub_add_cancel ha, h]

/-- **Two refined intervals have a bond in common iff the intervals do** (Supplement
`lem:matched-intervals`, last statement; `CyclicArc.disjoint_refined_iff`). -/
theorem disjoint_refineArc_iff (ha : 0 < a.len) (hb : 0 < b.len)
    (hab : TouchesOffBoundary X a b) (hba : TouchesOffBoundary X b a) :
    Disjoint (refineArc L X a).positions (refineArc L X b).positions ↔
      Disjoint a.positions b.positions := by
  have hs (g : CyclicArc P) : (startExcess L X g : ℕ) ≤ L / 2 := by
    unfold startExcess; split_ifs <;> simp
  have he (g : CyclicArc P) : (endExcess L X g : ℕ) ≤ L / 2 := by
    unfold endExcess; split_ifs <;> simp
  have hpos (a : CyclicArc P) : (refineArc L X a).pos (endExcess L X a.compl) =
      ⟨a.start.val * L, Nat.mul_lt_mul_of_pos_right a.start.isLt (NeZero.pos L)⟩ := by
    rw [pos_refineArc]
    ext
    simp [Fin.mkDivMod, Nat.mul_comm]
  have touch {a b : CyclicArc P} (ha : 0 < a.len) (hab : TouchesOffBoundary X a b)
      (h : a.pos a.len = b.start) :
      (startExcess L X a.compl : ℕ) = 0 ∧ (endExcess L X b.compl : ℕ) = 0 := by
    rw [startExcess_compl_eq_zero (hab h).1,
      endExcess_compl_eq_zero (by rw [pos_pred_eq ha h]; exact (hab h).2)]
    simp
  exact disjoint_refined_iff (NeZero.pos L) a b _ _ _ _ _ _ ha hb (he _) (hs _) (he _) (hs _)
    (hpos a) (hpos b) (len_refineArc a) (len_refineArc b) (fun _ ↦ touch ha hab)
    fun _ ↦ touch hb hba

/-- **The gap between two refined intervals is the refined gap** (Supplement
`lem:matched-intervals`, proof). -/
theorem gapAfter_refineArc (hL : Odd L) (ha : 0 < a.len) (hb : 0 < b.len)
    (hd : Disjoint a.positions b.positions) (hab : TouchesOffBoundary X a b) :
    gapAfter (refineArc L X a) (refineArc L X b) = refineGap L X (gapAfter a b) := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  have : NeZero (P * L) := ⟨(refineArc L X a).start.pos.ne'⟩
  obtain ⟨h₁, h₂⟩ := (disjoint_positions_iff ha hb).1 hd
  have hac : 0 < a.compl.len := by rw [len_compl]; omega
  have hbc : 0 < b.compl.len := by rw [len_compl]; omega
  have htouch (h : (gapAfter a b).len = 0) : a.pos a.len = b.start := by
    rw [← pos_len_gapAfter a b, h, pos_zero, start_gapAfter]
  have hstart : (gapAfter (refineArc L X a) (refineArc L X b)).start =
      (refineGap L X (gapAfter a b)).start := by
    rw [start_gapAfter, ← start_compl, refineArc, compl_compl, start_refineGap, start_refineGap]
    congr 1
    obtain h | h := Nat.eq_zero_or_pos (gapAfter a b).len
    · rw [startExcess_compl_eq_zero (hab (htouch h)).1]
      exact (ite_eq_right fun h' ↦ h'.1.ne' h).symm
    · simp only [startExcess, h, hac, start_compl, start_gapAfter]
  have hend : (refineGap L X (gapAfter a b)).pos (refineGap L X (gapAfter a b)).len =
      (refineArc L X b).start := by
    have hb' : b.compl.pos b.compl.len = b.start := by rw [← start_compl, compl_compl]
    rw [refineArc, start_compl]
    obtain h | h := Nat.eq_zero_or_pos (gapAfter a b).len
    · rw [pos_len_refineGap (ite_eq_right fun h' ↦ h'.1.ne' h), pos_len_refineGap
        (endExcess_compl_eq_zero (by rw [pos_pred_eq ha (htouch h)]; exact (hab (htouch h)).2)),
        pos_len_gapAfter, hb']
    · have hlast : (gapAfter a b).pos ((gapAfter a b).len - 1) =
          b.compl.pos (b.compl.len - 1) := by
        refine add_right_cancel (b := (1 : Fin P)) ?_
        rw [← pos_succ, ← pos_succ, Nat.sub_add_cancel h, Nat.sub_add_cancel hbc, hb',
          pos_len_gapAfter]
      rw [← Nat.sub_add_cancel (len_refineGap_pos (X := X) hL h), pos_succ,
        ← Nat.sub_add_cancel (len_refineGap_pos (X := X) hL hbc), pos_succ,
        pos_pred_len_refineGap hL h, pos_pred_len_refineGap hL hbc]
      simp only [endExcess, h, hbc, hlast]
  have hlen : (gapAfter (refineArc L X a) (refineArc L X b)).len =
      (refineGap L X (gapAfter a b)).len := by
    have hlt : (refineGap L X (gapAfter a b)).len < P * L := (Nat.sub_le _ _).trans_lt
      (Nat.mul_lt_mul_of_pos_right (Fin.is_lt _) (NeZero.pos L))
    have hlt' : (gapAfter (refineArc L X a) (refineArc L X b)).len < P * L := Fin.is_lt _
    refine ((refineGap L X (gapAfter a b)).pos_inj hlt' hlt).1 ?_
    rw [hend, ← pos_len_gapAfter (refineArc L X a) (refineArc L X b)]
    ext
    simp only [pos, hstart]
  cases h : gapAfter (refineArc L X a) (refineArc L X b)
  cases h' : refineGap L X (gapAfter a b)
  simp_all

/-- **The choices of the added gap on the refined loop are the refinements of the choices**
(Supplement `lem:matched-intervals`, proof: "at equality in A the convention of Paper,
`def:groups-of-step`, gives exactly the same alternatives and weights"). -/
theorem addedGaps_refineArc (hL : Odd L) (ha : 0 < a.len) (hb : 0 < b.len)
    (hd : Disjoint a.positions b.positions) (hab : TouchesOffBoundary X a b)
    (hba : TouchesOffBoundary X b a) :
    addedGaps (refineCrossing L X) (refineArc L X a) (refineArc L X b) =
      (addedGaps X a b).image (refineGap L X) := by
  rw [addedGaps, gapAfter_refineArc hL ha hb hd hab, gapAfter_refineArc hL hb ha hd.symm hba,
    addedGaps, ← shortestGaps_image_refineGap hL, image_insert, image_singleton]

/-- The numbers of the choices, hence their equal weights, agree. -/
theorem card_addedGaps_refineArc (hL : Odd L) (ha : 0 < a.len) (hb : 0 < b.len)
    (hd : Disjoint a.positions b.positions) (hab : TouchesOffBoundary X a b)
    (hba : TouchesOffBoundary X b a) :
    #(addedGaps (refineCrossing L X) (refineArc L X a) (refineArc L X b)) =
      #(addedGaps X a b) := by
  rw [addedGaps_refineArc hL ha hb hd hab hba,
    card_image_of_injective _ (refineGap_injective hL)]

end CoreLean.WilsonLoop.CyclicArc
