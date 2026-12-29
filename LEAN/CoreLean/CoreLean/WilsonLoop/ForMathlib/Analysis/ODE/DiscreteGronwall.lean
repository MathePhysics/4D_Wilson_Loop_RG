module

public import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# Discrete Grönwall inequalities on a finite interval

## Main statements

* `discrete_gronwall_max_zero` bounds a signed sequence using the positive parts of the
  initial value, additive increments and growth rates.
* `discrete_gronwall_const_of_le_Ico` gives a linear bound for constant forcing when the
  sum of the growth rates is bounded.

## Implementation notes

These results belong next to `discrete_gronwall` in `Mathlib/Analysis/ODE/DiscreteGronwall.lean`.
To apply it, we take the positive part of the sequence and extend it constantly past the
last index.

## References

Supplement `lem:young-constants`, the unweighted estimate from each birth.
-/

public section

open Finset Real

/-- Discrete Grönwall for signed data on a finite interval (Supplement `lem:young-constants`).
Mathlib's `discrete_gronwall_Ico` assumes a recurrence for every `n ≥ n₀` and gives a uniform
bound on a half-open interval. Here the recurrence and nonnegativity of `1 + c n` are needed
only on `Ico n₀ N`. The bound at each `i ∈ Icc n₀ N` uses positive parts summed up to `i`,
allowing either sign for `u n₀`, `b n` and `c n`. -/
theorem discrete_gronwall_max_zero {u b c : ℕ → ℝ} {n₀ N i : ℕ}
    (hu : ∀ n ∈ Ico n₀ N, u (n + 1) ≤ (1 + c n) * u n + b n)
    (hc : ∀ n ∈ Ico n₀ N, 0 ≤ 1 + c n) (hi : i ∈ Icc n₀ N) :
    u i ≤ (max (u n₀) 0 + ∑ n ∈ Ico n₀ i, max (b n) 0) *
      exp (∑ n ∈ Ico n₀ i, max (c n) 0) := by
  -- Extend the positive part constantly beyond N for Mathlib's discrete Grönwall lemma.
  let x (n : ℕ) := max (u (min n N)) 0
  have hx (n : ℕ) : 0 ≤ x n := le_max_right _ _
  have hrec (n : ℕ) (hn : n₀ ≤ n) :
      x (n + 1) ≤ (1 + max (c n) 0) * x n + max (b n) 0 := by
    have hx₀ := hx n
    rcases lt_or_ge n N with h | h
    · have hmem := mem_Ico.mpr ⟨hn, h⟩
      have hxn : u n ≤ x n := by unfold x; rw [min_eq_left h.le]; exact le_max_left _ _
      change max (u (min (n + 1) N)) 0 ≤ _
      rw [min_eq_left h]
      refine max_le ((hu n hmem).trans ?_) (by positivity)
      apply add_le_add _ (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_left hxn (hc n hmem)).trans
        (mul_le_mul_of_nonneg_right (add_le_add_right (le_max_left _ _) _) hx₀)
    · have heq : x (n + 1) = x n := by
        unfold x
        rw [min_eq_right h, min_eq_right (by omega : N ≤ n + 1)]
      rw [heq, add_mul, one_mul]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (le_max_right _ _)
  obtain ⟨h₀, hN⟩ := mem_Icc.mp hi
  calc
    u i ≤ x i := by unfold x; rw [min_eq_left hN]; exact le_max_left _ _
    _ ≤ (x n₀ + ∑ n ∈ Ico n₀ i, max (b n) 0) * exp (∑ n ∈ Ico n₀ i, max (c n) 0) :=
      discrete_gronwall (b := fun n ↦ max (b n) 0) (c := fun n ↦ max (c n) 0)
        (hx n₀) hrec (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _) h₀
    _ = _ := by unfold x; rw [min_eq_left (h₀.trans hN)]

/-- Constant forcing in finite-interval Grönwall gives linear growth in the length of the
interval when the total multiplicative loss is bounded (Supplement `lem:young-constants`). -/
theorem discrete_gronwall_const_of_le_Ico {l b i N : ℕ} {d s : ℕ → ℝ} {D S : ℝ}
    (hD : 0 ≤ D) (hs : ∀ n ∈ Ico l N, 0 ≤ s n) (hS : ∑ n ∈ Ico l N, s n ≤ S)
    (hb : l ≤ b) (hi : b ≤ i) (hiN : i ≤ N)
    (h₀ : d b ≤ D) (hstep : ∀ n ∈ Ico b N, d (n + 1) ≤ (1 + s n) * d n + D) :
    d i ≤ exp S * (1 + (i - b : ℕ)) * D := by
  have hsub : Ico b N ⊆ Ico l N := Ico_subset_Ico hb le_rfl
  have hc (n : ℕ) (hn : n ∈ Ico b N) : 0 ≤ 1 + s n :=
    add_nonneg zero_le_one (hs n (hsub hn))
  have hsum : ∑ n ∈ Ico b i, max (s n) 0 ≤ S := by
    refine le_trans ?_ hS
    calc
      _ = ∑ n ∈ Ico b i, s n := sum_congr rfl fun n hn ↦
        max_eq_left (hs n (Ico_subset_Ico hb hiN hn))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hb hiN) (fun n hn _ ↦ hs n hn)
  calc
    d i ≤ (max (d b) 0 + ∑ _n ∈ Ico b i, max D 0) * exp (∑ n ∈ Ico b i, max (s n) 0) :=
      discrete_gronwall_max_zero (b := fun _ ↦ D) hstep hc (mem_Icc.mpr ⟨hi, hiN⟩)
    _ ≤ (D + ∑ _n ∈ Ico b i, D) * exp S := by
      rw [max_eq_left hD]
      exact mul_le_mul (add_le_add_left (max_le h₀ hD) _) (exp_le_exp.mpr hsum)
        (exp_pos _).le (add_nonneg hD (sum_nonneg fun _ _ ↦ hD))
    _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
