module

public import Mathlib.Data.Int.Notation

/-!
# The quotient of a successor

For `b > 0` the Euclidean quotient `(a + 1) / b` exceeds `a / b` by one exactly when `b` divides
`a + 1`: the integer analogue of `Nat.succ_div`.

## Main results

* `Int.add_one_ediv`: `(a + 1) / b = a / b + if b ∣ a + 1 then 1 else 0` for `b > 0`.
* `Int.ediv_sub_sub_one_ediv`: `y / n - (y - 1) / n = if n ∣ y then 1 else 0` for `n > 0`, the
  form in which the crossings of a hyperplane by a loop are counted ([WL] `rem:winding`, in
  `CoreLean.WilsonLoop.Loop.sum_crossing`).

## Implementation notes

`Int.add_one_ediv` is a candidate for Lean core's `Init/Data/Int/DivMod/Lemmas.lean`, next to
the lemmas on `Int.ediv`, or for Mathlib's `Mathlib/Data/Int/Init.lean`.
-/

@[expose] public section

namespace Int

/-- For `b > 0` the quotient of `a + 1` by `b` exceeds that of `a` by one exactly when `b`
divides `a + 1`; the integer analogue of `Nat.succ_div`. -/
theorem add_one_ediv {a b : ℤ} (hb : 0 < b) :
    (a + 1) / b = a / b + if b ∣ a + 1 then 1 else 0 := by
  rw [add_ediv_of_pos hb, one_emod, one_ediv]
  by_cases h1 : b = 1
  · subst h1
    simp
  · have hn : b.natAbs ≠ 1 := by omega
    have h0 : 0 ≤ a % b := emod_nonneg a (by omega)
    have hlt : a % b < b := emod_lt_of_pos a hb
    -- `a % b + 1 ∈ [1, b]` vanishes modulo `b` exactly when it is `b`
    have hdvd : b ≤ a % b + 1 ↔ b ∣ a + 1 := by
      rw [dvd_iff_emod_eq_zero, ← emod_add_emod]
      refine ⟨fun h ↦ ?_, fun h ↦ Int.not_lt.1 fun h' ↦ ?_⟩
      · rw [show a % b + 1 = b by omega, emod_self]
      · rw [emod_eq_of_lt (by omega) h'] at h
        omega
    simp only [hn, ↓reduceIte, Int.add_zero, hdvd]

/-- For `n > 0`, the quotients of `y` and of `y - 1` by `n` differ, by one, exactly when `n`
divides `y`. -/
theorem ediv_sub_sub_one_ediv {n : ℤ} (hn : 0 < n) (y : ℤ) :
    y / n - (y - 1) / n = if n ∣ y then 1 else 0 := by
  have h := add_one_ediv (a := y - 1) hn
  rw [Int.sub_add_cancel] at h
  omega

end Int
