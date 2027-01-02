module

public import CoreLean.WilsonLoop.Proof.ConstantThresholds

/-!
# A common radius bound for the construction

At stages 3 and 4 of [WL] `app:constants`, the block size is `M = L^m` and the regular
terms have radii `ᾱ₀` and `ᾱ₁`. The condition on their minimum in `WLThresholds.Admits`
asks that it be at least `Θ.ᾱ M`.

## Main statement

* `WLThresholds.eventually_radius_le` bounds this request by the reciprocal of `L^B`,
  where `B = L^(m / 2)`. This bound depends only on `L` and `m`. How large `m` must be
  can depend on `Θ`.

## Implementation notes

The exponent `B` tends to infinity and satisfies `B² ≤ M`, including for odd `m`.
Thus the exponential bound in `WLThresholds.exists_ᾱ_le` eventually suffices.
The construction still needs a lower bound by the same reciprocal for both actual
radii, which may depend on the rate `κ`.

## References

* [WL] `app:constants`, `app:conditions`, stages 3 and 4, and `def:construction`.
-/

public section

open Filter

namespace CoreLean.WilsonLoop

/-- Scalar comparison for [WL] `app:conditions`. For large `n`, every block size
`M ≥ n²` gives enough exponential decay to absorb both `c` and `x^n`. -/
private theorem eventually_mul_exp_le_inv_pow_of_sq_le (c : ℝ) {δ x : ℝ}
    (hδ : 0 < δ) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℝ, (n : ℝ) ^ 2 ≤ M →
      c * Real.exp (-δ * M) ≤ (x ^ n)⁻¹ := by
  let b := max 1 c
  have hb : 1 ≤ b := le_max_left _ _
  have hlim : Tendsto (fun n : ℕ ↦ δ * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hδ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    hlim.eventually_ge_atTop (Real.log b + Real.log x)] with n hn hlarge
  intro M hM
  have hlog : Real.log b + n * Real.log x ≤ δ * M := by
    calc
      _ ≤ n * Real.log b + n * Real.log x :=
        add_le_add (le_mul_of_one_le_left (Real.log_nonneg hb) hn) le_rfl
      _ = n * (Real.log b + Real.log x) := (mul_add ..).symm
      _ ≤ (n : ℝ) * (δ * n) := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg n)
      _ = δ * (n : ℝ) ^ 2 := by ring
      _ ≤ δ * M := mul_le_mul_of_nonneg_left hM hδ.le
  calc
    c * Real.exp (-δ * M) ≤ b * Real.exp (-δ * M) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    _ = Real.exp (Real.log b + -δ * M) := by
      rw [Real.exp_add, Real.exp_log (one_pos.trans_le hb)]
    _ ≤ Real.exp (-(n * Real.log x)) := Real.exp_le_exp.mpr (by linarith only [hlog])
    _ = (x ^ n)⁻¹ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hx]

/-- For each threshold of [WL] `app:constants`, the requested lower bound on the
regular-term radii is eventually at most the reciprocal of `L^(L^(m / 2))`.
This comparison precedes the choice of the small-field numbers in `def:construction`. -/
theorem WLThresholds.eventually_radius_le (Θ : WLThresholds) {L : ℕ} (hL : 2 ≤ L) :
    ∀ᶠ m : ℕ in atTop, Θ.ᾱ (L ^ m) ≤ ((L : ℝ) ^ (L ^ (m / 2)))⁻¹ := by
  obtain ⟨c, δ, hδ, hc⟩ := Θ.exists_ᾱ_le
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L from hL)
  have hB : Tendsto (fun m : ℕ ↦ L ^ (m / 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < L from hL)).comp
      (Nat.tendsto_div_const_atTop two_ne_zero)
  have hdecay := eventually_mul_exp_le_inv_pow_of_sq_le c hδ (one_pos.trans hL')
  filter_upwards [hB.eventually hdecay] with m hm
  refine (hc (L ^ m)).trans (hm _ ?_)
  rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
  exact pow_le_pow_right₀ hL'.le (Nat.div_mul_le_self m 2)

end CoreLean.WilsonLoop
