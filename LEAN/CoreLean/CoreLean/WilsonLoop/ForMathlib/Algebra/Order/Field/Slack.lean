module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

/-!
# The slack of a strict linear inequality

A strict inequality `a x + b y < c` in a linearly ordered field still holds for some larger
`x' > x`, `y' > y`.  In the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of
`lem:pair-terms`(ii)) the strict admissibility condition `eq:space-admissible` is used this way:
it holds with constants larger than the given ones.

A Mathlib candidate, for `Mathlib/Algebra/Order/Field/Basic.lean`.
-/

@[expose] public section

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- **The slack of a strict linear inequality**: if `a x + b y < c`, then `a x' + b y' < c` for
some `x' > x` and `y' > y`. -/
theorem exists_gt_gt_mul_add_mul_lt {a b x y c : α} (h : a * x + b * y < c) :
    ∃ x' > x, ∃ y' > y, a * x' + b * y' < c := by
  set δ := (c - (a * x + b * y)) / (|a| + |b| + 1)
  have hd : 0 < |a| + |b| + 1 := by positivity
  have hδ : 0 < δ := div_pos (by linarith) hd
  have e : (|a| + |b| + 1) * δ = c - (a * x + b * y) := mul_div_cancel₀ _ hd.ne'
  have ha : a * δ ≤ |a| * δ := mul_le_mul_of_nonneg_right (le_abs_self a) hδ.le
  have hb : b * δ ≤ |b| * δ := mul_le_mul_of_nonneg_right (le_abs_self b) hδ.le
  exact ⟨x + δ, by linarith, y + δ, by linarith, by linarith⟩
