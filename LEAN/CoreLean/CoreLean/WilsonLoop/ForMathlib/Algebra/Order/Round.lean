module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Nearest integers and representatives of least absolute value

* `abs_le_abs_sub_mul_of_abs_le_half`: a number of absolute value at most `N / 2` is a
  representative of least absolute value of its class modulo `N`.
* `exists_int_mem_Icc_abs_sub_le_half`: a number within `1/2` of an interval of integers is within
  `1/2` of an integer of the interval.
* `exists_int_abs_le_and_abs_sub_le_half`: a number within `l + 1/2` of `0` is within `1/2` of an
  integer within `l` of `0`.

Mathlib candidates, for `Mathlib/Algebra/Order/Round.lean`, next to `round_le` and
`abs_sub_round`.
-/

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- A number of absolute value at most `N / 2` is a representative of least absolute value of
its class modulo `N`. -/
theorem abs_le_abs_sub_mul_of_abs_le_half {N d : α} (hd : |d| ≤ N / 2) (z : ℤ) :
    |d| ≤ |d - N * z| := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have h1 : (1 : α) ≤ |(z : α)| := by exact_mod_cast Int.one_le_abs hz
    have hN : 0 ≤ N := by linarith [abs_nonneg d]
    have h2 : |N * z| - |d| ≤ |d - N * z| := by
      have := abs_sub_abs_le_abs_sub (N * z) d
      rwa [abs_sub_comm (N * z) d] at this
    rw [abs_mul, abs_of_nonneg hN] at h2
    nlinarith

/-- **A number within `1/2` of an interval of integers is within `1/2` of an integer of the
interval**: `round t`, or the nearer end of the interval when `round t` lies outside it. -/
theorem exists_int_mem_Icc_abs_sub_le_half [FloorRing α] {lo hi : ℤ} (hle : lo ≤ hi) {t : α}
    (h₁ : (lo : α) - 1 / 2 ≤ t) (h₂ : t ≤ hi + 1 / 2) :
    ∃ k : ℤ, lo ≤ k ∧ k ≤ hi ∧ |t - k| ≤ 1 / 2 := by
  have hr := abs_le.1 (abs_sub_round t)
  rcases lt_or_ge (round t) lo with hl | hl
  · have : (round t : α) + 1 ≤ lo := by exact_mod_cast hl
    exact ⟨lo, le_rfl, hle, abs_le.2 ⟨by linarith, by linarith⟩⟩
  rcases lt_or_ge hi (round t) with hh | hh
  · have : (hi : α) + 1 ≤ round t := by exact_mod_cast hh
    exact ⟨hi, hle, le_rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩
  exact ⟨round t, hl, hh, abs_le.2 hr⟩

/-- A number within `l + 1/2` of `0` is within `1/2` of an integer within `l` of `0`: the
intervals `[k - 1/2, k + 1/2]`, `|k| ≤ l`, cover `[-(l + 1/2), l + 1/2]`.  The integer is not
`round x` in general, since `round (l + 1/2) = l + 1`. -/
theorem exists_int_abs_le_and_abs_sub_le_half [FloorRing α] {x : α} {l : ℕ}
    (hx : |x| ≤ l + 1 / 2) : ∃ k : ℤ, |k| ≤ l ∧ |x - k| ≤ 1 / 2 := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
  obtain ⟨k, hlo, hhi, hk⟩ := exists_int_mem_Icc_abs_sub_le_half (lo := -l) (hi := l) (t := x)
    (by omega) (by push_cast; linarith) (by push_cast; linarith)
  exact ⟨k, abs_le.2 ⟨hlo, hhi⟩, hk⟩
