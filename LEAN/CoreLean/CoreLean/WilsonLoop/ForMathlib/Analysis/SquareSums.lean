module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.MeanInequalities

/-!
# Square sums on finite sets

Three bounds of finite square sums in the form of square roots of sums of squares, the `ℓ²` norms
on a finite set.

## Main statements

* `Real.sqrt_sum_add_sq_le`: Minkowski's inequality `‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂` with square roots
  (`Real.Lp_add_le` at `p = 2`).
* `Real.sqrt_sum_sq_le_of_le_add`: `0 ≤ f ≤ m + e` on `s` with `e ≥ 0` gives
  `‖f‖₂ ≤ ‖m‖₂ + |s|^{1/2} e`.
* `Finset.sum_sq_sum_le_of_injOn`: the square sum of sums along maps which are injective in the
  outer variables is at most the number of terms times the multiplicity times the square sum
  (the Cauchy–Schwarz inequality with a count of the multiplicity).
-/

@[expose] public section

open Finset

variable {ι κ τ α : Type*}

/-- **Minkowski's inequality in `ℓ²`** on a finite set, with square roots:
`‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂` (`Real.Lp_add_le` at `p = 2`). -/
theorem Real.sqrt_sum_add_sq_le (s : Finset ι) (f g : ι → ℝ) :
    √(∑ i ∈ s, (f i + g i) ^ 2) ≤ √(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2) := by
  have h := Real.Lp_add_le s f g (p := 2) one_le_two
  simpa only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using h

/-- **A pointwise bound up to a constant error, in `ℓ²`**: if `0 ≤ f ≤ m + e` on `s` with
`e ≥ 0`, then `‖f‖₂ ≤ ‖m‖₂ + |s|^{1/2} e`. -/
theorem Real.sqrt_sum_sq_le_of_le_add {s : Finset ι} {f m : ι → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ m i + e) :
    √(∑ i ∈ s, f i ^ 2) ≤ √(∑ i ∈ s, m i ^ 2) + √(#s : ℝ) * e := by
  calc √(∑ i ∈ s, f i ^ 2) ≤ √(∑ i ∈ s, (m i + e) ^ 2) :=
        Real.sqrt_le_sqrt (sum_le_sum fun i hi ↦ pow_le_pow_left₀ (hf i hi) (h i hi) 2)
    _ ≤ √(∑ i ∈ s, m i ^ 2) + √(∑ _i ∈ s, e ^ 2) := Real.sqrt_sum_add_sq_le s m fun _ ↦ e
    _ = √(∑ i ∈ s, m i ^ 2) + √(#s : ℝ) * e := by
        rw [sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he]

/-- **Square sums of sums of bounded multiplicity**: let `e a b c ∈ u` for `a ∈ s`, `b ∈ t`,
`c ∈ T`, with `(a, b) ↦ e a b c` injective on `s × t` for each `c`.  Then
`Σ_{a ∈ s} (Σ_{b ∈ t} Σ_{c ∈ T} F(e a b c))² ≤ |t| |T|² Σ_{z ∈ u} F(z)²`: the Cauchy–Schwarz
inequality for the `|t| |T|` terms of each sum, and each `z` is hit at most once for each `c`. -/
theorem Finset.sum_sq_sum_le_of_injOn {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : Finset ι} {t : Finset κ} {T : Finset τ}
    {u : Finset α} (e : ι → κ → τ → α)
    (he : ∀ c ∈ T, Set.InjOn (fun q : ι × κ ↦ e q.1 q.2 c) ↑(s ×ˢ t))
    (hu : ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ T, e a b c ∈ u) (F : α → R) :
    ∑ a ∈ s, (∑ b ∈ t, ∑ c ∈ T, F (e a b c)) ^ 2 ≤ (#t * #T * #T : ℕ) * ∑ z ∈ u, F z ^ 2 := by
  classical
  calc ∑ a ∈ s, (∑ b ∈ t, ∑ c ∈ T, F (e a b c)) ^ 2
      ≤ ∑ a ∈ s, (#(t ×ˢ T) : R) * ∑ q ∈ t ×ˢ T, F (e a q.1 q.2) ^ 2 :=
        sum_le_sum fun a _ ↦ by rw [← sum_product']; exact sq_sum_le_card_mul_sum_sq
    _ = (#t * #T : ℕ) * ∑ c ∈ T, ∑ p ∈ s ×ˢ t, F (e p.1 p.2 c) ^ 2 := by
        rw [← mul_sum, card_product]
        congr 1
        simp only [sum_product]
        rw [sum_comm (s := T)]
        exact sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ (#t * #T : ℕ) * ∑ _c ∈ T, ∑ z ∈ u, F z ^ 2 := by
        gcongr with c hc
        exact sum_le_sum_of_injOn (fun p ↦ e p.1 p.2 c) (he c hc)
          (fun z hz ↦ by
            obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
            exact hu _ (mem_product.1 hp).1 _ (mem_product.1 hp).2 c hc)
          (fun _ _ ↦ le_rfl) fun _ _ _ ↦ sq_nonneg _
    _ = (#t * #T * #T : ℕ) * ∑ z ∈ u, F z ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
        push_cast
        ring
