module

public import Mathlib.Analysis.Complex.Norm

/-!
# The real part of a complex number near another one

## Main statements

* `Complex.sub_le_re_of_norm_sub_le`: a lower bound of the real part passes to the numbers at a
  given distance.
-/

@[expose] public section

/-- A number at the distance at most `b` from `w`, `a ≤ Re w`, has a real part at least `a - b`. -/
theorem Complex.sub_le_re_of_norm_sub_le {z w : ℂ} {a b : ℝ} (h : ‖z - w‖ ≤ b) (hw : a ≤ w.re) :
    a - b ≤ z.re := by
  have := (abs_le.1 ((Complex.abs_re_le_norm _).trans h)).1
  rw [Complex.sub_re] at this
  linarith
