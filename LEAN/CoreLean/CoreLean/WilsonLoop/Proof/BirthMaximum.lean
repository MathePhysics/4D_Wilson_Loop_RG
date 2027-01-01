module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring.Basic

/-!
# The maximum over births before and after an operation

## Main definitions

`birthMaximum r b₀ d i` is the maximum of zero and the discrepancies `d b i` for
births `b ∈ [b₀, i]`, weighted by `r ^ (i - b)`. With `r = exp (-1)` this gives
`Yᵢ` for the discrepancies after the operation and `Yᵢ⁻` for the fresh ones.

## Main statements

* `birthMaximum_le_iff` tests an upper bound one birth at a time.
* `birthMaximum_succ_le` bounds the fresh maximum and then both maxima at the next order
  in terms of the previous maximum after the operation.

## Implementation notes

Zero accounts for the initial value before birth. It leaves the maximum unchanged on
a nonempty interval with nonnegative weighted discrepancies. The step works for signed
entries and any `0 ≤ r ≤ 1`. Only the old births acquire a further factor of `r`.

## References

Supplement `prop:two-run-density-operation`, `eq:two-run-density-operation` and
`lem:young-constants`.
-/

public section

namespace CoreLean.WilsonLoop

open Finset

/-- The weighted maximum over births defined just before Supplement
`prop:two-run-density-operation`. Inserting zero gives the pre-birth value on an empty interval. -/
@[expose] noncomputable def birthMaximum (r : ℝ) (b₀ : ℕ) (d : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  (insert 0 ((Icc b₀ i).image fun b ↦ r ^ (i - b) * d b i)).max'
    (insert_nonempty _ _)

/-- An upper bound for the maximum of Supplement `prop:two-run-density-operation` is
equivalent to bounds for zero and for each weighted discrepancy. -/
theorem birthMaximum_le_iff {r M : ℝ} {b₀ i : ℕ} {d : ℕ → ℕ → ℝ} :
    birthMaximum r b₀ d i ≤ M ↔ 0 ≤ M ∧ ∀ b ∈ Icc b₀ i, r ^ (i - b) * d b i ≤ M := by
  rw [birthMaximum, max'_le_iff, forall_mem_insert, forall_mem_image]

/-- The maximum of Supplement `prop:two-run-density-operation` is nonnegative even
before the first birth. -/
theorem birthMaximum_nonneg (r : ℝ) (b₀ : ℕ) (d : ℕ → ℕ → ℝ) (i : ℕ) :
    0 ≤ birthMaximum r b₀ d i :=
  (birthMaximum_le_iff.mp le_rfl).1

/-- Each birth contributes at most the maximum of Supplement `prop:two-run-density-operation`. -/
theorem mul_le_birthMaximum {b₀ b i : ℕ} (r : ℝ) (d : ℕ → ℕ → ℝ) (hb : b ∈ Icc b₀ i) :
    r ^ (i - b) * d b i ≤ birthMaximum r b₀ d i :=
  (birthMaximum_le_iff.mp le_rfl).2 b hb

/-- The step for the birth maxima in Supplement `lem:young-constants`, before using
smallness of `s`. The fresh bound on `f` (`hnew` at birth and `hold` afterwards) and the
post-operation bound on `d` (`hop`) are assumed here (expected from the first two inequalities
of `eq:two-run-density-operation` in `prop:two-run-density-operation`). For `b₀ ≤ n + 1`,
take `r = exp (-1)`, `E = r ^ (n + 1 - b₀)` and `A` bounding `C F_{n+1}`. -/
theorem birthMaximum_succ_le {b₀ n : ℕ} {r s A E : ℝ} {d f : ℕ → ℕ → ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hnew : f (n + 1) (n + 1) ≤ A)
    (hold : ∀ b ∈ Icc b₀ n, f b (n + 1) ≤ d b n + A)
    (hop : ∀ b ∈ Icc b₀ (n + 1), d b (n + 1) ≤ f b (n + 1) + A +
      s * (birthMaximum r b₀ f (n + 1) + E + f b (n + 1))) :
    birthMaximum r b₀ f (n + 1) ≤ r * birthMaximum r b₀ d n + A ∧
    max (birthMaximum r b₀ f (n + 1)) (birthMaximum r b₀ d (n + 1)) ≤
      (1 + 2 * s) * r * birthMaximum r b₀ d n + (2 + 2 * s) * A + s * E := by
  have hprev := mul_nonneg hr (birthMaximum_nonneg r b₀ d n)
  have hf : birthMaximum r b₀ f (n + 1) ≤ r * birthMaximum r b₀ d n + A := by
    refine birthMaximum_le_iff.mpr ⟨add_nonneg hprev hA, ?_⟩
    intro b hb
    obtain ⟨hb₀, hbn⟩ := mem_Icc.mp hb
    rcases hbn.eq_or_lt with rfl | hlt
    · rw [Nat.sub_self, pow_zero, one_mul]
      exact hnew.trans (le_add_of_nonneg_left hprev)
    have hle := Nat.le_of_lt_succ hlt
    have hb' := mem_Icc.mpr ⟨hb₀, hle⟩
    refine (mul_le_mul_of_nonneg_left (hold b hb') (pow_nonneg hr _)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (mul_le_of_le_one_left hA (pow_le_one₀ hr hr'))
    rw [Nat.succ_sub hle, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_birthMaximum r d hb') hr
  refine ⟨hf, ?_⟩
  -- Keep the weight on both occurrences of the fresh discrepancy.
  let Y := birthMaximum r b₀ f (n + 1)
  have hY : 0 ≤ Y := birthMaximum_nonneg _ _ _ _
  have hcost := add_nonneg hA (mul_nonneg hs (add_nonneg hY hE))
  have hYle : Y ≤ (1 + s) * Y + (A + s * (Y + E)) :=
    (le_mul_of_one_le_left hY (le_add_of_nonneg_right hs)).trans (le_add_of_nonneg_right hcost)
  calc
    _ ≤ (1 + s) * Y + (A + s * (Y + E)) := by
      refine max_le hYle (birthMaximum_le_iff.mpr ⟨hY.trans hYle, ?_⟩)
      intro b hb
      calc
        _ ≤ r ^ (n + 1 - b) * (f b (n + 1) + A + s * (Y + E + f b (n + 1))) :=
          mul_le_mul_of_nonneg_left (hop b hb) (pow_nonneg hr _)
        _ = (1 + s) * (r ^ (n + 1 - b) * f b (n + 1)) +
            r ^ (n + 1 - b) * (A + s * (Y + E)) := by ring1
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_birthMaximum r f hb) (add_nonneg zero_le_one hs))
          (mul_le_of_le_one_left hcost (pow_le_one₀ hr hr'))
    _ = (1 + 2 * s) * Y + A + s * E := by ring1
    _ ≤ (1 + 2 * s) * (r * birthMaximum r b₀ d n + A) + A + s * E := by
      have hc := add_nonneg zero_le_one (mul_nonneg zero_le_two hs)
      exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hf hc) _) _
    _ = _ := by ring1

end CoreLean.WilsonLoop
