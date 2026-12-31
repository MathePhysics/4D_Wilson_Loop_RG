module

public import CoreLean.WilsonLoop.Core.CyclicArcHull

/-!
# Arcs of a loop and of its refinement: disjointness and gaps

The bonds of a loop of the fine lattice of one run are the positions of a cyclic sequence of `P`
positions; in the fine lattice of the next run, finer by the factor `L`, the same loop has `P * L`
bonds, and the bond `p` consists of the bonds `p L, …, p L + L - 1`.  An interval `a` of the first
run corresponds to an interval `A` of the second which contains the bonds of `a` and exceeds them by
`l` bonds at its beginning and `r` bonds at its end.  By Supplement `lem:matched-intervals` the
excess is `0` at an end which is the end of a traversal, and `(L - 1) / 2` at an end supplied by the
boundary of a cube, where the loop goes on for at least one bond before another interval begins.

This file proves the last statement of that lemma for arcs of a cyclic sequence
(`CoreLean.WilsonLoop.CyclicArc`): two intervals of the finer run have a bond in common iff the
corresponding intervals of the other run do.  It also proves the formula for the gaps in its proof.

## Main statements

* `CyclicArc.pos_add_mul`: the bond `p L` of the refined loop, for the `i`-th bond `p` of `a`, is
  the bond `l + i L` of `A`.
* `CyclicArc.disjoint_refined_iff`: `A` and `B` are disjoint iff `a` and `b` are.
* `CyclicArc.len_gapAfter_refined`: a gap of `g` bonds becomes a gap of `g L - r - u` bonds, where
  `r` and `u` are the excesses at its two ends.
* `CyclicArc.len_gapAfter_refined_lt`: for odd `L` the shorter of two gaps remains the shorter.

## Implementation notes

* The excesses are any numbers at most `L / 2`; the two values of the source are not needed.  The
  parity of `L` is used only for the order of the gaps: two excesses are together at most `L - 1`.
* The two hypotheses `htouch`, `htouch'` say that two disjoint intervals which touch do so at an end
  without excess (in the source, an end of the first kind).  They are needed: two adjacent single
  bonds with an excess at their common end overlap after the refinement.  Nothing is asked of
  intervals with a bond in common.
* Nothing is said of two equal gaps: their refinements can differ, by the excesses at their ends.
  The source then prefers the gap with more ends supplied by a cube boundary, whereas
  `CyclicArc.shorterGap` takes the one with the least start.
* That the ends of the intervals of a group are of the two kinds, and that the sets read by the
  two runs correspond, is not part of this file.

## References

* Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `lem:matched-intervals`,
  `def:matched-groups`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

namespace CyclicArc

-- The offsets of the positions are computed in the rings `Fin P` and `Fin (P * L)`.
open Fin.NatCast Fin.CommRing

variable {P L : ℕ} {a b : CyclicArc P} {A B : CyclicArc (P * L)} {l r u v : ℕ}

/-- **The first fine bond of the `i`-th bond of an arc** is the position `l + i L` of the refined
arc, if the first fine bond of its first bond is the position `l`. -/
theorem pos_add_mul (hL : 0 < L)
    (hA : A.pos l = ⟨a.start.val * L, Nat.mul_lt_mul_of_pos_right a.start.isLt hL⟩) (i : ℕ) :
    A.pos (l + i * L) = ⟨(a.pos i).val * L, Nat.mul_lt_mul_of_pos_right (a.pos i).isLt hL⟩ := by
  have h : (A.start + l) % (P * L) = a.start * L := Fin.ext_iff.1 hA
  ext
  simp only [pos]
  rw [← add_assoc, ← Nat.mod_add_mod, h, ← add_mul, Nat.mul_mod_mul_right]

/-- **Refined arcs have a common position if the arcs do**: the first fine bond of a common
bond. -/
theorem not_disjoint_refined (hL : 0 < L)
    (hA : A.pos l = ⟨a.start.val * L, Nat.mul_lt_mul_of_pos_right a.start.isLt hL⟩)
    (hB : B.pos u = ⟨b.start.val * L, Nat.mul_lt_mul_of_pos_right b.start.isLt hL⟩)
    (hAlen : l + a.len * L ≤ A.len) (hBlen : u + b.len * L ≤ B.len)
    (h : ¬Disjoint a.positions b.positions) : ¬Disjoint A.positions B.positions := by
  obtain ⟨p, hpa, hpb⟩ := not_disjoint_iff.1 h
  obtain ⟨i, hi, rfl⟩ := mem_positions.1 hpa
  obtain ⟨j, hj, hij⟩ := mem_positions.1 hpb
  have hi' := Nat.mul_lt_mul_of_pos_right hi hL
  have hj' := Nat.mul_lt_mul_of_pos_right hj hL
  refine not_disjoint_iff.2 ⟨A.pos (l + i * L), pos_mem_positions (by omega), ?_⟩
  have hAB : A.pos (l + i * L) = B.pos (u + j * L) := by
    rw [pos_add_mul hL hA, pos_add_mul hL hB]
    simp only [hij]
  exact hAB ▸ pos_mem_positions (by omega)

/-- **The offset of the starts of two refined arcs**: `d L + l - u`, for the offset `d` of the
starts of the arcs, if this number is an offset. -/
theorem val_start_sub_start_refined (hL : 0 < L)
    (hA : A.pos l = ⟨a.start.val * L, Nat.mul_lt_mul_of_pos_right a.start.isLt hL⟩)
    (hB : B.pos u = ⟨b.start.val * L, Nat.mul_lt_mul_of_pos_right b.start.isLt hL⟩)
    (hu : u ≤ ((b.start - a.start : Fin P) : ℕ) * L + l)
    (hlt : ((b.start - a.start : Fin P) : ℕ) * L + l - u < P * L) :
    ((B.start - A.start : Fin (P * L)) : ℕ) = ((b.start - a.start : Fin P) : ℕ) * L + l - u := by
  have : NeZero (P * L) := ⟨A.start.pos.ne'⟩
  have h : A.pos (l + ((b.start - a.start : Fin P) : ℕ) * L) = B.pos u := by
    rw [pos_add_mul hL hA, hB]
    simp only [pos_val_sub_start]
  rw [pos_eq_add, pos_eq_add, add_comm l] at h
  have hsub : B.start - A.start =
      ((((b.start - a.start : Fin P) : ℕ) * L + l - u : ℕ) : Fin (P * L)) := by
    rw [Nat.cast_sub hu, sub_eq_sub_iff_add_eq_add, ← h, add_comm]
  rw [hsub, Fin.val_natCast, Nat.mod_eq_of_lt hlt]

/-- A stretch of `m ≤ n` bonds followed by `n - m` bonds has room for an excess `e ≤ L` of fine
bonds after it, if there is no excess when `m = n`. -/
private theorem mul_add_le_mul {m n e : ℕ} (hmn : m ≤ n) (he : e ≤ L) (h : m = n → e = 0) :
    m * L + e ≤ n * L := by
  obtain rfl | hlt := hmn.eq_or_lt
  · simp [h rfl]
  · calc m * L + e ≤ (m + 1) * L := by rw [add_one_mul]; omega
      _ ≤ n * L := Nat.mul_le_mul_right L hlt

/-- **The room for the excesses between two disjoint arcs**, in fine bonds: the excesses `r` and `u`
fit into the gap from `a` to `b`, and `v` and `l` into the gap from `b` to `a`. -/
theorem refined_len_add_le (ha : 0 < a.len) (hb : 0 < b.len)
    (hl : l ≤ L / 2) (hr : r ≤ L / 2) (hu : u ≤ L / 2) (hv : v ≤ L / 2)
    (htouch : a.pos a.len = b.start → r = 0 ∧ u = 0)
    (htouch' : b.pos b.len = a.start → v = 0 ∧ l = 0)
    (hab : Disjoint a.positions b.positions) :
    a.len * L + (r + u) ≤ ((b.start - a.start : Fin P) : ℕ) * L ∧
      ((b.start - a.start : Fin P) : ℕ) * L + b.len * L + (v + l) ≤ P * L := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  obtain ⟨h₁, h₂⟩ := (disjoint_positions_iff ha hb).1 hab
  rw [← add_mul]
  refine ⟨mul_add_le_mul h₁ (by omega) fun h ↦ ?_, mul_add_le_mul h₂ (by omega) fun h ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := htouch (by rw [h, pos_val_sub_start])
    rfl
  · have hend : b.pos b.len = a.start := by
      have h0 : (((b.start - a.start : Fin P) : ℕ) : Fin P) + (b.len : Fin P) = 0 := by
        rw [← Nat.cast_add, h, Fin.natCast_self]
      rw [Fin.cast_val_eq_self] at h0
      rw [pos_eq_add, ← sub_eq_zero, ← h0]
      abel
    obtain ⟨rfl, rfl⟩ := htouch' hend
    rfl

/-- **Two intervals of the finer run have a bond in common iff the corresponding intervals of the
other run do** (Supplement `lem:matched-intervals`, last statement).  The refined arc `A` consists
of the fine bonds of `a`, of `l` bonds before them and of `r` bonds after them, and `B` of those of
`b`, of `u` before and of `v` after; each excess is at most half a bond.  If the disjoint arcs `a`
and `b` touch, there is no excess at the common end (an end of the first kind in the source). -/
theorem disjoint_refined_iff (hL : 0 < L) (a b : CyclicArc P) (A B : CyclicArc (P * L))
    (l r u v : ℕ) (ha : 0 < a.len) (hb : 0 < b.len)
    (hl : l ≤ L / 2) (hr : r ≤ L / 2) (hu : u ≤ L / 2) (hv : v ≤ L / 2)
    (hA : A.pos l = ⟨a.start.val * L, Nat.mul_lt_mul_of_pos_right a.start.isLt hL⟩)
    (hB : B.pos u = ⟨b.start.val * L, Nat.mul_lt_mul_of_pos_right b.start.isLt hL⟩)
    (hAlen : A.len = l + a.len * L + r) (hBlen : B.len = u + b.len * L + v)
    (htouch : Disjoint a.positions b.positions → a.pos a.len = b.start → r = 0 ∧ u = 0)
    (htouch' : Disjoint a.positions b.positions → b.pos b.len = a.start → v = 0 ∧ l = 0) :
    Disjoint A.positions B.positions ↔ Disjoint a.positions b.positions := by
  refine ⟨not_imp_not.1 (not_disjoint_refined hL hA hB (by omega) (by omega)), fun hab ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := refined_len_add_le ha hb hl hr hu hv (htouch hab) (htouch' hab) hab
  have ha' := Nat.mul_pos ha hL
  have hb' := Nat.mul_pos hb hL
  rw [disjoint_positions_iff (by omega) (by omega),
    val_start_sub_start_refined hL hA hB (by omega) (by omega)]
  omega

/-- **The gap between two refined arcs** (Supplement `lem:matched-intervals`, proof: "for a gap of
`l` bonds in A whose bounding ends include `m` of the second kind the length in B is
`L l - m (L - 1) / 2`"): the fine bonds of the gap less the excesses at its two ends. -/
theorem len_gapAfter_refined (hL : 0 < L) (ha : 0 < a.len) (hb : 0 < b.len)
    (hl : l ≤ L / 2) (hr : r ≤ L / 2) (hu : u ≤ L / 2) (hv : v ≤ L / 2)
    (hA : A.pos l = ⟨a.start.val * L, Nat.mul_lt_mul_of_pos_right a.start.isLt hL⟩)
    (hB : B.pos u = ⟨b.start.val * L, Nat.mul_lt_mul_of_pos_right b.start.isLt hL⟩)
    (hAlen : A.len = l + a.len * L + r)
    (htouch : a.pos a.len = b.start → r = 0 ∧ u = 0)
    (htouch' : b.pos b.len = a.start → v = 0 ∧ l = 0)
    (hab : Disjoint a.positions b.positions) :
    (gapAfter A B).len + (r + u) = (gapAfter a b).len * L := by
  obtain ⟨h₁, h₂⟩ := refined_len_add_le ha hb hl hr hu hv htouch htouch' hab
  have hb' := Nat.mul_pos hb hL
  have hD := val_start_sub_start_refined hL hA hB (by omega) (by omega)
  have hgap := congrArg (· * L) (len_gapAfter_add_len ((disjoint_positions_iff ha hb).1 hab).1)
  have hgap' := len_gapAfter_add_len (a := A) (b := B) (by omega)
  simp only [add_mul] at hgap
  omega

/-- **The refinement preserves the strict order of the two gaps between two disjoint arcs**, for odd
`L` (Supplement `lem:matched-intervals`, proof: "this preserves a strict ordering since
`L - (L - 1) = 1`"). -/
theorem len_gapAfter_refined_lt (hL : Odd L) (ha : 0 < a.len) (hb : 0 < b.len)
    (hl : l ≤ L / 2) (hr : r ≤ L / 2) (hu : u ≤ L / 2) (hv : v ≤ L / 2)
    (hA : A.pos l = ⟨a.start.val * L, Nat.mul_lt_mul_of_pos_right a.start.isLt hL.pos⟩)
    (hB : B.pos u = ⟨b.start.val * L, Nat.mul_lt_mul_of_pos_right b.start.isLt hL.pos⟩)
    (hAlen : A.len = l + a.len * L + r) (hBlen : B.len = u + b.len * L + v)
    (htouch : a.pos a.len = b.start → r = 0 ∧ u = 0)
    (htouch' : b.pos b.len = a.start → v = 0 ∧ l = 0)
    (hab : Disjoint a.positions b.positions) (h : (gapAfter a b).len < (gapAfter b a).len) :
    (gapAfter A B).len < (gapAfter B A).len := by
  have h₁ := len_gapAfter_refined hL.pos ha hb hl hr hu hv hA hB hAlen htouch htouch' hab
  have h₂ := len_gapAfter_refined hL.pos hb ha hu hv hl hr hB hA hBlen htouch' htouch hab.symm
  have h₃ : (gapAfter a b).len * L + L ≤ (gapAfter b a).len * L := by
    rw [← add_one_mul]
    exact Nat.mul_le_mul_right L h
  obtain ⟨k, rfl⟩ := hL
  omega

end CyclicArc

end CoreLean.WilsonLoop
