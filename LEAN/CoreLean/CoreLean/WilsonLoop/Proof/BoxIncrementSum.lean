module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Field.GeomSum

/-!
# Summing two endpoint estimates over the layers of a box

In Supplement `sec:two-run-density-operation`, before `eq:box-aligned`, and in the proof of
`eq:centred-action` in `prop:two-run-density-operation`, the increments of the two least
actions are compared block by block. On a block of physical index `j ≤ n` the difference is
at most `C min (L^{-κ j}, exp(-d (n - j - 2)₊))`, with `d = 27 M_c δ₂ ≥ 32 log L`, and there
are at most `C R_n⁴ L^{4(n-j)}` blocks. The geometric mean of the two bounds is summable over
the layers, with total `C R_n⁴ L^{-κ n/2}`.

## Main results

* `abs_le_mul_mul_of_abs_le_mul_sq`: a number bounded by `A a²` and by `A b²` is bounded by
  the geometric mean `A a b`.
* `pow_tsub_le_inv_pow_mul_pow`: for `0 < p ≤ 1` the truncated power `p^{(k-m)₊}` is at most
  `p^{-m} p^k`, which counts the lags `k < m`.
* `abs_sum_boxIncrements_le`: the abstract layered sum. Per-block bounds `A q^{2j}` and
  `A p^{2(n-j-2)₊}`, with at most `V B^{n-j}` blocks on layer `j` and `B p < q`, sum to
  `V A p^{-2} q^n / (1 - B p / q)`.
* `boxIncrement_ratio_lt`: the ratio condition `L⁴ e^{-d/2} < L^{-κ/2}` for `d ≥ 32 log L`.
* `abs_sum_boxIncrements_le_rpow`: the sum in the units of the Supplement,
  `|∑| ≤ V A L³² L^{-κ n/2} / (1 - L^{κ/2-12})`, with a constant independent of the actual `d`.

## Implementation notes

The index type of the blocks is arbitrary: it may be the disjoint union of the block sets of
all layers, orientations included. The bottom strip is the layer `j = 0`, where the first bound
is the constant `A`. The lags `n - j ∈ {0, 1}`, where the second bound is only `A`, cost the
factor `p^{-2}`. For the Supplement's units we first weaken the input bound
`exp(-d (n-j-2)₊)` to the uniform `d₀ = 32 log L`, i.e. `p = L^{-16}`, so that the constant
depends only on `L` and `κ`. This file proves the summation only. The two pointwise estimates,
the block count and the strong convexity step are separate.

## References

* Supplement `sec:two-run-density-operation` (the paragraph before `eq:box-aligned`),
  `prop:two-run-density-operation` (proof of `eq:centred-action`).
-/

public section

open Finset Real

namespace CoreLean.WilsonLoop

/-- The minimum of two bounds is at most their geometric mean: if `|x| ≤ A a²` and
`|x| ≤ A b²` then `|x| ≤ A (a b)`. This is the geometric mean of the two endpoint errors in
Supplement `sec:two-run-density-operation`, before `eq:box-aligned`. -/
theorem abs_le_mul_mul_of_abs_le_mul_sq {x A a b : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : |x| ≤ A * a ^ 2) (h₂ : |x| ≤ A * b ^ 2) : |x| ≤ A * (a * b) := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc x ^ 2 = |x| * |x| := by rw [abs_mul_abs_self, sq]
    _ ≤ (A * a ^ 2) * (A * b ^ 2) := mul_le_mul h₁ h₂ (abs_nonneg x) (by positivity)
    _ = (A * (a * b)) ^ 2 := by ring

/-- For `0 < p ≤ 1` the truncated power `p ^ (k - m)` is at most `p⁻¹ ^ m * p ^ k`. For
`k ≥ m` this is an equality; for `k < m` the left side is `1`. -/
theorem pow_tsub_le_inv_pow_mul_pow {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {p : K} (hp : 0 < p) (hp₁ : p ≤ 1) (k m : ℕ) :
    p ^ (k - m) ≤ p⁻¹ ^ m * p ^ k := by
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hp m), ← pow_add]
  exact pow_le_pow_of_le_one hp.le hp₁ (by omega)

/-- **The increments summed over the layers of a box**, Supplement
`sec:two-run-density-operation` before `eq:box-aligned`, and the proof of `eq:centred-action`
in `prop:two-run-density-operation`.

The blocks of layer `j ≤ n` form the finite set `s j`, with at most `V B^{n-j}` elements. The
increment difference `f j i` on a block is bounded by the endpoint error `A q^{2j}` and by the
decay `A p^{2(n-j-2)₊}`. If `B p < q`, the geometric mean of the two bounds sums to
`V A p^{-2} q^n / (1 - B p / q)`. In the Supplement `B = L⁴`, `V = C R_n⁴` and
`q = L^{-κ/2}`. -/
theorem abs_sum_boxIncrements_le {ι : Type*} (s : ℕ → Finset ι) (f : ℕ → ι → ℝ) {n : ℕ}
    {B A V q p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 < q) (hp : 0 < p) (hp₁ : p ≤ 1)
    (hBpq : B * p < q) (hcard : ∀ j ≤ n, ((s j).card : ℝ) ≤ V * B ^ (n - j))
    (hf : ∀ j ≤ n, ∀ i ∈ s j, |f j i| ≤ A * q ^ (2 * j) ∧
      |f j i| ≤ A * p ^ (2 * (n - j - 2))) :
    |∑ j ∈ range (n + 1), ∑ i ∈ s j, f j i| ≤
      V * A * p⁻¹ ^ 2 * q ^ n / (1 - B * p / q) := by
  have hV : 0 ≤ V := by simpa using (Nat.cast_nonneg _).trans (hcard n le_rfl)
  have hx₀ : 0 ≤ B * p / q := by positivity
  have hx₁ : B * p / q < 1 := (div_lt_one hq).2 hBpq
  -- On one block: the geometric mean, with the lags `n - j < 2` counted by `p⁻¹ ^ 2`.
  have hblock : ∀ j ≤ n, ∀ i ∈ s j, |f j i| ≤ A * p⁻¹ ^ 2 * q ^ j * p ^ (n - j) := by
    intro j hj i hi
    obtain ⟨h₁, h₂⟩ := hf j hj i hi
    rw [pow_mul'] at h₁ h₂
    calc |f j i| ≤ A * (q ^ j * p ^ (n - j - 2)) :=
          abs_le_mul_mul_of_abs_le_mul_sq hA (by positivity) (by positivity) h₁ h₂
      _ ≤ A * (q ^ j * (p⁻¹ ^ 2 * p ^ (n - j))) := by
          gcongr; exact pow_tsub_le_inv_pow_mul_pow hp hp₁ _ _
      _ = A * p⁻¹ ^ 2 * q ^ j * p ^ (n - j) := by ring
  -- On one layer: the block count times the block bound.
  have hlayer : ∀ j ∈ range (n + 1), |∑ i ∈ s j, f j i| ≤
      V * A * p⁻¹ ^ 2 * q ^ n * (B * p / q) ^ (n - j) := by
    intro j hj
    have hj : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    calc |∑ i ∈ s j, f j i| ≤ ∑ i ∈ s j, |f j i| := abs_sum_le_sum_abs _ _
      _ ≤ (s j).card * (A * p⁻¹ ^ 2 * q ^ j * p ^ (n - j)) := by
          simpa using sum_le_card_nsmul _ _ _ (hblock j hj)
      _ ≤ V * B ^ (n - j) * (A * p⁻¹ ^ 2 * q ^ j * p ^ (n - j)) := by
          gcongr; exact hcard j hj
      _ = V * A * p⁻¹ ^ 2 * (q ^ j * q ^ (n - j)) * (B * p / q) ^ (n - j) := by
          rw [div_pow, mul_pow]; field_simp
      _ = V * A * p⁻¹ ^ 2 * q ^ n * (B * p / q) ^ (n - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hj]
  calc |∑ j ∈ range (n + 1), ∑ i ∈ s j, f j i|
      ≤ ∑ j ∈ range (n + 1), |∑ i ∈ s j, f j i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (n + 1), V * A * p⁻¹ ^ 2 * q ^ n * (B * p / q) ^ (n - j) :=
        sum_le_sum hlayer
    _ = V * A * p⁻¹ ^ 2 * q ^ n * ∑ j ∈ range (n + 1), (B * p / q) ^ (n - j) :=
        (mul_sum _ _ _).symm
    _ ≤ V * A * p⁻¹ ^ 2 * q ^ n * (1 - B * p / q)⁻¹ := by
        gcongr
        exact sum_pow_sub_le_inv_one_sub (fun j hj ↦ Nat.lt_succ_iff.1 (mem_range.1 hj)) hx₀ hx₁
    _ = V * A * p⁻¹ ^ 2 * q ^ n / (1 - B * p / q) := (div_eq_mul_inv _ _).symm

/-- The ratio condition of the layer sum in Supplement `sec:two-run-density-operation`: with
`B = L⁴`, `p = e^{-d/2}` and `q = L^{-κ/2}`, `B p < q` as soon as `d ≥ 32 log L`
(Core `def:minimal-sequence` gives `27 M_c δ₂ ≥ 32 log L`). -/
theorem boxIncrement_ratio_lt {L κ d : ℝ} (hL : 1 < L) (hκ : κ < 1) (hd : 32 * log L ≤ d) :
    L ^ 4 * exp (-d / 2) < L ^ (-κ / 2) := by
  have hlog : 0 < log L := log_pos hL
  rw [rpow_def_of_pos (by linarith), ← exp_log (pow_pos (by linarith : 0 < L) 4), log_pow,
    ← exp_add]
  refine exp_lt_exp.2 ?_
  push_cast
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 12 - κ / 2) hlog]

/-- **The layer sum in the units of the Supplement**, `sec:two-run-density-operation` before
`eq:box-aligned`, and the proof of `eq:centred-action` in `prop:two-run-density-operation`.

On layer `j ≤ n` there are at most `V L^{4(n-j)}` blocks, and the increment difference on a
block is at most `A L^{-κ j}` and at most `A exp(-d (n - j - 2)₊)`, with `d ≥ 32 log L`. Then the
total is at most `V A L³² L^{-κ n/2} / (1 - L^{κ/2-12})`. The constant depends only on `L` and
`κ`: the decay is first weakened to the uniform rate `32 log L`. -/
theorem abs_sum_boxIncrements_le_rpow {ι : Type*} (s : ℕ → Finset ι) (f : ℕ → ι → ℝ) {n : ℕ}
    {L κ d A V : ℝ} (hL : 1 < L) (hκ : κ < 1) (hd : 32 * log L ≤ d) (hA : 0 ≤ A)
    (hcard : ∀ j ≤ n, ((s j).card : ℝ) ≤ V * L ^ (4 * (n - j)))
    (hf : ∀ j ≤ n, ∀ i ∈ s j, |f j i| ≤ A * L ^ (-κ * j) ∧
      |f j i| ≤ A * exp (-d * (n - j - 2 : ℕ))) :
    |∑ j ∈ range (n + 1), ∑ i ∈ s j, f j i| ≤
      V * A * L ^ 32 * L ^ (-κ * n / 2) / (1 - L ^ (κ / 2 - 12)) := by
  have hL₀ : 0 < L := by linarith
  have hlog : 0 < log L := log_pos hL
  -- The decay rate of the uniform `d₀ = 32 log L`: `p = L^{-16}`.
  have hp : L ^ (-16 : ℝ) = exp (-(32 * log L) / 2) := by
    rw [rpow_def_of_pos hL₀]; ring_nf
  have hpow (x : ℝ) (m : ℕ) : (L ^ x) ^ m = L ^ (x * m) := (rpow_mul_natCast hL₀.le x m).symm
  -- The endpoint error is `A q^{2j}` with `q = L^{-κ/2}`.
  have hq (j : ℕ) : L ^ (-κ * j) = (L ^ (-κ / 2)) ^ (2 * j) := by
    rw [hpow]; push_cast; ring_nf
  -- The decay at the actual `d` is at most the decay `A p^{2m}` at `d₀ = 32 log L`.
  have hdecay (m : ℕ) : exp (-d * m) ≤ (L ^ (-16 : ℝ)) ^ (2 * m) := by
    rw [hpow, rpow_def_of_pos hL₀, exp_le_exp]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have key := abs_sum_boxIncrements_le s f (B := L ^ 4) (q := L ^ (-κ / 2))
    (p := L ^ (-16 : ℝ)) hA (by positivity) (by positivity) (by positivity)
    (rpow_le_one_of_one_le_of_nonpos hL.le (by norm_num))
    (by rw [hp]; exact boxIncrement_ratio_lt hL hκ le_rfl)
    (fun j hj ↦ by rw [← pow_mul]; exact hcard j hj) fun j hj i hi ↦
      ⟨(hf j hj i hi).1.trans_eq (by rw [hq]),
        (hf j hj i hi).2.trans (mul_le_mul_of_nonneg_left (hdecay _) hA)⟩
  have e₁ : (L ^ (-16 : ℝ))⁻¹ ^ 2 = L ^ 32 := by
    rw [← rpow_neg hL₀.le, neg_neg, hpow]; norm_num
  have e₂ : (L ^ (-κ / 2)) ^ n = L ^ (-κ * n / 2) := by
    rw [hpow]; ring_nf
  have e₃ : L ^ 4 * L ^ (-16 : ℝ) / L ^ (-κ / 2) = L ^ (κ / 2 - 12) := by
    rw [← rpow_natCast, ← rpow_add hL₀, ← rpow_sub hL₀]; norm_num; ring_nf
  rwa [e₁, e₂, e₃] at key

end CoreLean.WilsonLoop
