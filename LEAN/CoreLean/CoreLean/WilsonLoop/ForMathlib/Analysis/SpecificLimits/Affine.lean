module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iterating an affine inequality on a natural interval

## Main statements

* `sub_le_geom_mul_sub_of_le_mul_add` bounds `u n - z` in terms of `u b - z` using only
  the affine inequalities on `Ico b n`.
* `le_geom_add_of_le_mul_add` adds the fixed point `z` back to bound `u n`.

## Implementation notes

Shifting the index by `b` and subtracting `z` gives the homogeneous recurrence of
`le_geom` in `Mathlib.Analysis.SpecificLimits.Basic`. This avoids division by `1 - q`
and includes `q = 1`.

In Mathlib, `arithGeom` in `Mathlib.Analysis.SpecificLimits.ArithmeticGeometric` satisfies
the affine recurrence with equality. The variable-coefficient bound
`discrete_gronwall_prod_general` in `Mathlib.Analysis.ODE.DiscreteGronwall` assumes the
step inequality at every index from the starting index onwards.

## References

Supplement `lem:young-constants`, iteration of the birth maxima at the rate of
`eq:comparison-scales`.
-/

public section

open Finset

/-- Iterate an affine upper bound on `Ico b n` after subtracting the fixed point `z`
(Supplement `lem:young-constants`). Any nonnegative slope is allowed, and both `u` and
`z` may have either sign. -/
theorem sub_le_geom_mul_sub_of_le_mul_add {q : ℝ} (hq : 0 ≤ q)
    (u : ℕ → ℝ) (z : ℝ) {b n : ℕ} (hn : b ≤ n)
    (h : ∀ k ∈ Ico b n, u (k + 1) ≤ q * u k + (1 - q) * z) :
    u n - z ≤ q ^ (n - b) * (u b - z) := by
  have hstep (k : ℕ) (hk : k < n - b) :
      u (b + (k + 1)) - z ≤ q * (u (b + k) - z) := by
    rw [← Nat.add_assoc, sub_le_iff_le_add]
    refine (h (b + k) (mem_Ico.mpr (by omega))).trans_eq ?_
    ring
  simpa only [Nat.add_sub_of_le hn, Nat.add_zero] using
    le_geom (u := fun k ↦ u (b + k) - z) hq (n - b) hstep

/-- Iterate the upper bound given by the affine map with slope `q` and fixed point `z`
from `b` to `n` (Supplement `lem:young-constants`). -/
theorem le_geom_add_of_le_mul_add {q : ℝ} (hq : 0 ≤ q)
    (u : ℕ → ℝ) (z : ℝ) {b n : ℕ} (hn : b ≤ n)
    (h : ∀ k ∈ Ico b n, u (k + 1) ≤ q * u k + (1 - q) * z) :
    u n ≤ q ^ (n - b) * (u b - z) + z :=
  sub_le_iff_le_add.mp (sub_le_geom_mul_sub_of_le_mul_add hq u z hn h)
