module

public import CoreLean.WilsonLoop.Proof.ConstantConditions

/-!
# The two-run recursion at the choice of the constants

## Main statement

`eventually_exp_mul_twoRunSum_le` proves the stage 3 upper bound of [WL] `app:conditions`
for all large block sizes `M = L^m`. The threshold for `m` depends only on `L`. The rate
and the radius may both vary with `m`, subject to the lower bounds in the statement.

## Implementation notes

The number `twoRunDepth L a` counts the depth needed to reach radius `a`. The radius
bound gives a witness `L^(m / 2)` for this depth. Even the coarser bound by `M` suffices
since the geometric part of `twoRunSum L a` is fixed once `L` is fixed, while the rate
gives `exp (2κ) ≥ M²`.

For [WL] `def:construction` one takes `a` to be the smaller of the two radii of the
regular terms. Choosing the radii and the rate in this range is a separate step.

## References

* [WL] `app:constants`, `app:conditions` (stage 3), `def:construction`.
* Supplement `sec:age-weights`, `lem:two-run-recursion`.
-/

public section

open Filter

namespace CoreLean.WilsonLoop

/-- For all sufficiently large `M`, the sum `S'` of Supplement `lem:two-run-recursion`
is at most `3 M` whenever the depth is at most `M`. The threshold is uniform in the radius. -/
private theorem eventually_twoRunSum_le_three_mul (L : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ a : ℝ, (twoRunDepth L a : ℝ) ≤ M →
      twoRunSum L a ≤ 3 * M := by
  let D := 4 * (1 - (L : ℝ) ^ (-(19 / 40) : ℝ))⁻¹
  filter_upwards [eventually_ge_atTop (2 + D)] with M hM a ha
  calc
    twoRunSum L a = 2 * ((twoRunDepth L a : ℝ) + 1) + D := rfl
    _ ≤ 2 * (M + 1) + D := by gcongr
    _ ≤ 3 * M := by linarith only [hM]

/-- The upper bound of [WL] `app:conditions` (stage 3) for Supplement `lem:two-run-recursion`.
For all sufficiently large `m` it holds simultaneously for every rate `κ ≥ m log L`
and every radius `a ≥ L^(-L^⌊m/2⌋)`. -/
theorem eventually_exp_mul_twoRunSum_le {L : ℕ} (hL : 2 ≤ L) :
    ∀ᶠ m : ℕ in atTop, ∀ κ a : ℝ, m * Real.log L ≤ κ →
      ((L : ℝ) ^ (L ^ (m / 2)))⁻¹ ≤ a →
      Real.exp (-2 * κ) * twoRunSum L a ≤ 1 / 2 := by
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L from hL)
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hL'
  filter_upwards [hpow.eventually (eventually_twoRunSum_le_three_mul L),
    hpow.eventually_ge_atTop 8] with m hsum hm κ a hκ ha
  let M := (L : ℝ) ^ m
  change 8 ≤ M at hm
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hm
  -- The radius itself supplies a witness for the least depth.
  have hdepth : (twoRunDepth L a : ℝ) ≤ (L : ℝ) ^ m := by
    have hle : L ^ (m / 2) ≤ L ^ m :=
      Nat.pow_le_pow_right (by omega) (Nat.div_le_self m 2)
    exact_mod_cast (twoRunDepth_le ha).trans hle
  have hnonneg : 0 ≤ twoRunSum L a :=
    le_trans (by positivity) (two_mul_twoRunDepth_add_one_le hL a)
  have hbound : twoRunSum L a ≤ M ^ 2 / 2 := by
    calc
      twoRunSum L a ≤ 3 * M := hsum a hdepth
      _ ≤ M ^ 2 / 2 := by nlinarith only [hm, hM]
  -- At the lower endpoint of the rate interval the exponential is exactly M⁻².
  have hexp : M ≤ Real.exp κ := by
    calc
      M = Real.exp (m * Real.log L) := by
        rw [Real.exp_nat_mul, Real.exp_log (one_pos.trans hL')]
      _ ≤ Real.exp κ := Real.exp_le_exp.mpr hκ
  have hdecay : Real.exp (-2 * κ) ≤ (M ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg, two_mul, Real.exp_add, ← sq]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hM.le hexp 2)
  calc
    Real.exp (-2 * κ) * twoRunSum L a ≤ (M ^ 2)⁻¹ * twoRunSum L a :=
      mul_le_mul_of_nonneg_right hdecay hnonneg
    _ ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one_div]
      exact hbound

end CoreLean.WilsonLoop
