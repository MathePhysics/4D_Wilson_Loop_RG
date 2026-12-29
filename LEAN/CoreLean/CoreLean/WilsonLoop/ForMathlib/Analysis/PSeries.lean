module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Ring.Star

/-!
# Powers of a logarithm times a summable power

`(1 + log (x + 2))^p ≤ A x^δ` for `x ≥ 1`, every real `p` and every `δ > 0`
(`exists_one_add_log_rpow_le`), hence `∑_K (1 + log (K + 2))^p K^q < ∞` for every real `p` and
`q < -1` (`summable_one_add_log_rpow_mul_rpow`).  The comparison of two cutoffs of [WL]
(`eq:cauchy-sequence`, Supplement `S-eq:comparison-scales`) sums such sequences.

Mathlib candidates, for `Mathlib/Analysis/PSeries.lean`.
-/

@[expose] public section

open Filter

/-- **A logarithmic factor grows more slowly than every power**: for every real `p` and `δ > 0`
there is `A` with `(1 + log (x + 2))^p ≤ A x^δ` for `x ≥ 1`. -/
theorem exists_one_add_log_rpow_le (p : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, ∀ x : ℝ, 1 ≤ x → (1 + Real.log (x + 2)) ^ p ≤ A * x ^ δ := by
  rcases le_or_gt p 0 with hp | hp
  · refine ⟨1, fun x hx ↦ ?_⟩
    rw [one_mul]
    refine (Real.rpow_le_one_of_one_le_of_nonpos ?_ hp).trans (Real.one_le_rpow hx hδ.le)
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ x + 2 by linarith)]
  · set ε := δ / p with hε_def
    have hε : 0 < ε := div_pos hδ hp
    refine ⟨(1 + 3 ^ ε / ε) ^ p, fun x hx ↦ ?_⟩
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hxε : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
    have hlog : Real.log (x + 2) ≤ 3 ^ ε / ε * x ^ ε := by
      calc Real.log (x + 2) ≤ Real.log (3 * x) := Real.log_le_log (by linarith) (by linarith)
        _ ≤ (3 * x) ^ ε / ε := Real.log_le_rpow_div (by positivity) hε
        _ = 3 ^ ε / ε * x ^ ε := by
          rw [Real.mul_rpow (by norm_num) hx0.le]
          ring
    have hbase : 0 ≤ 1 + Real.log (x + 2) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ x + 2 by linarith)]
    calc (1 + Real.log (x + 2)) ^ p ≤ ((1 + 3 ^ ε / ε) * x ^ ε) ^ p := by
          gcongr
          nlinarith
      _ = (1 + 3 ^ ε / ε) ^ p * x ^ δ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le, hε_def,
            div_mul_cancel₀ _ hp.ne']

/-- A nonnegative sequence which is at most `A K^q`, `q < -1`, from `K = 1` on is summable. -/
theorem summable_of_le_rpow_of_one_le {f : ℕ → ℝ} {A q : ℝ} (hq : q < -1)
    (hf0 : ∀ K, 0 ≤ f K) (hf : ∀ K : ℕ, 1 ≤ K → f K ≤ A * (K : ℝ) ^ q) : Summable f :=
  Summable.of_norm_bounded_eventually_nat ((Real.summable_nat_rpow.2 hq).mul_left A)
    (eventually_atTop.2 ⟨1, fun K hK ↦ by rw [Real.norm_of_nonneg (hf0 K)]; exact hf K hK⟩)

/-- **A power of the logarithm times a summable power is summable**: for every real `p` and every
`q < -1`, `∑_K (1 + log (K + 2))^p K^q < ∞`. -/
theorem summable_one_add_log_rpow_mul_rpow (p : ℝ) {q : ℝ} (hq : q < -1) :
    Summable fun K : ℕ ↦ (1 + Real.log (K + 2)) ^ p * (K : ℝ) ^ q := by
  obtain ⟨A, hA⟩ := exists_one_add_log_rpow_le p (show 0 < (-1 - q) / 2 by linarith)
  refine summable_of_le_rpow_of_one_le (A := A) (q := (q - 1) / 2) (by linarith)
    (fun K ↦ mul_nonneg (Real.rpow_nonneg (by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ K + 2 by linarith [K.cast_nonneg (α := ℝ)])]) _)
      (Real.rpow_nonneg K.cast_nonneg _)) fun K hK ↦ ?_
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  calc (1 + Real.log (K + 2)) ^ p * (K : ℝ) ^ q ≤ A * (K : ℝ) ^ ((-1 - q) / 2) * (K : ℝ) ^ q :=
        mul_le_mul_of_nonneg_right (hA K hK1) (Real.rpow_nonneg hK0.le _)
    _ = A * (K : ℝ) ^ ((q - 1) / 2) := by
        rw [mul_assoc, ← Real.rpow_add hK0]
        ring_nf
