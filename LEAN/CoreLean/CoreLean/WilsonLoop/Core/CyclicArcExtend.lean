module

public import CoreLean.WilsonLoop.Core.InsertionGroups

/-!
# The extension of an arc of a cyclic sequence

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:count`) gives a
constituent `c` of a group which lies on a loop a *window* `win(c)`: its piece and the points of
the loop within a given distance of an end of the piece, measured along the loop.  On a cyclic
sequence of `P` positions this is the arc extended by `e` positions at each end, or the whole
sequence if that is longer than `P`.

## Main definitions

* `CoreLean.WilsonLoop.CyclicArc.extend a e`: the arc `a` extended by `e` positions at each end,
  of length `min P (len + 2 e)`.

## Main statements

* `CoreLean.WilsonLoop.CyclicArc.positions_subset_extend`: an arc lies in its extensions.
* `CoreLean.WilsonLoop.CyclicArc.len_extend_le`: the extension has at most `len + 2 e`
  positions.
* `CoreLean.WilsonLoop.CyclicArc.pos_extend_add`: the extension runs through the arc `e`
  positions after its start.

## References

* [WL] `sec:count`, "Bodies, windows, and cube sets".
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

namespace CyclicArc

variable {P : ℕ} (a : CyclicArc P) (e : ℕ)

/-- **The extension of an arc by `e` positions at each end**: the arc of `min P (len + 2 e)`
positions which starts `e` positions before `a` ([WL] `sec:count`, the window of a constituent). -/
def extend : CyclicArc P where
  start := ⟨(a.start + (P - e % P)) % P, Nat.mod_lt _ a.start.pos⟩
  len := min P (a.len + 2 * e)
  len_le := min_le_left _ _

@[simp]
theorem len_extend : (a.extend e).len = min P (a.len + 2 * e) := rfl

theorem len_extend_le : (a.extend e).len ≤ a.len + 2 * e := min_le_right _ _

theorem le_len_extend : a.len ≤ (a.extend e).len := le_min a.len_le (Nat.le_add_right _ _)

/-- The `i`-th position of the extension is the `(i - e)`-th position of the arc, read
cyclically. -/
theorem pos_extend_add (i : ℕ) : (a.extend e).pos (i + e) = a.pos i := by
  have hP := a.start.pos
  ext
  simp only [pos, extend]
  rw [Nat.mod_add_mod]
  have : P - e % P + (i + e) = i + P * (e / P + 1) := by
    have h1 := Nat.mod_add_div e P
    have h2 := Nat.mod_lt e hP
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [Nat.add_assoc, this, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

/-- **An arc lies in its extensions.** -/
theorem positions_subset_extend : a.positions ⊆ (a.extend e).positions := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := mem_positions.1 hq
  by_cases h : a.len + 2 * e ≤ P
  · exact mem_positions.2 ⟨i + e, by simp [len_extend, min_eq_right h]; omega,
      a.pos_extend_add e i⟩
  · -- the extension is the whole sequence
    push Not at h
    refine mem_positions.2 ⟨((a.pos i).1 + (P - (a.extend e).start)) % P, ?_, ?_⟩
    · rw [len_extend, min_eq_left h.le]
      exact Nat.mod_lt _ a.start.pos
    · ext
      simp only [pos]
      have hS := (a.extend e).start.isLt
      generalize ((a.extend e).start : ℕ) = S at hS ⊢
      rw [Nat.add_mod_mod, show S + ((a.start + i) % P + (P - S)) = (a.start + i) % P + P by omega,
        Nat.add_mod_right, Nat.mod_mod]

end CyclicArc

end CoreLean.WilsonLoop
