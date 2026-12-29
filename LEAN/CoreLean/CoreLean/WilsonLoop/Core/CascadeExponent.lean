module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The coefficient and the exponent of the cascade

Core `lem:cascade-factor` (`eq:cascade-factor`) bounds the cascade of the depths of the operations
by the factor `2^{7+r} L² (log ĝ_l⁻²)^{r_F}`, with the exponent `r_F = r log 4 / log L`.  The
coefficient `2^{7+r} L²` and the exponent `r_F` depend on the exponent `r` of the cube sizes and the
blocking factor `L` alone; this file defines them as such functions, for the systems of parameters
of `Core/AdmissibleSystem.lean` (`AdmissibleConstants.cascadeCoeff`,
`AdmissibleConstants.cascadeExponent`) and of `Core/AdmissibleParams.lean` (`ThresholdData.rF`).

## Main definitions

* `CoreLean.WilsonLoop.cascadeCoeff`: the coefficient `2^{7+r} L²`.
* `CoreLean.WilsonLoop.cascadeExponent`: the exponent `r_F = r log 4 / log L`.

## Main statements

* `CoreLean.WilsonLoop.cascadeExponent_lt_two_mul`: `r_F < 2r` for `L ≥ 3`.
* `CoreLean.WilsonLoop.cascadeExponent_le`: `r_F ≤ r` for `L ≥ 4`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:cascade-factor`, `eq:cascade-factor`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- The coefficient of the cascade in Core `eq:cascade-factor`, determined by the exponent
of the cube sizes and the blocking factor alone. -/
def cascadeCoeff (r : ℝ) (L : ℕ) : ℝ := 2 ^ (7 + r) * (L : ℝ) ^ 2

/-- The coefficient of Core `eq:cascade-factor` is at least one for nonnegative `r` and positive
`L`. -/
theorem one_le_cascadeCoeff {r : ℝ} {L : ℕ} (hr : 0 ≤ r) (hL : 1 ≤ L) :
    1 ≤ cascadeCoeff r L :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by positivity))
    (one_le_pow₀ (Nat.one_le_cast.2 hL))

/-- **The exponent `r_F = r log 4 / log L`** of the cascade in Core `lem:cascade-factor`
(`eq:cascade-factor`), determined by the exponent `r` of the cube sizes and the blocking factor `L`
alone: `4^{N₀} ≤ 16 (2 log ĝ⁻²)^{r_F}` for the number `N₀` of the depth. -/
def cascadeExponent (r : ℝ) (L : ℕ) : ℝ := r * Real.log 4 / Real.log L

/-- `r_F ≥ 0` for `r ≥ 0`. -/
theorem cascadeExponent_nonneg {r : ℝ} (hr : 0 ≤ r) (L : ℕ) : 0 ≤ cascadeExponent r L :=
  div_nonneg (mul_nonneg hr (Real.log_nonneg (by norm_num))) (Real.log_natCast_nonneg L)

/-- `r_F > 0` for `r > 0` and `L ≥ 2`. -/
theorem cascadeExponent_pos {r : ℝ} (hr : 0 < r) {L : ℕ} (hL : 1 < L) :
    0 < cascadeExponent r L :=
  div_pos (mul_pos hr (Real.log_pos (by norm_num))) (Real.log_pos (Nat.one_lt_cast.2 hL))

/-- `r_F < 2r` for `r > 0` and `L ≥ 3`, since `4 < L²`. -/
theorem cascadeExponent_lt_two_mul {r : ℝ} (hr : 0 < r) {L : ℕ} (hL : 3 ≤ L) :
    cascadeExponent r L < 2 * r := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have h4 : Real.log 4 < 2 * Real.log L := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Real.log_pow]
    exact Real.log_lt_log (by norm_num) (by nlinarith)
  rw [cascadeExponent, div_lt_iff₀ (Real.log_pos (by linarith))]
  nlinarith

/-- `r_F ≤ r` for `r ≥ 0` and `L ≥ 4` (Core, the proof of `lem:cascade-factor`(ii)). -/
theorem cascadeExponent_le {r : ℝ} (hr : 0 ≤ r) {L : ℕ} (hL : 4 ≤ L) : cascadeExponent r L ≤ r := by
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  exact (div_le_iff₀ (Real.log_pos (by linarith))).2
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hL') hr)

end WilsonLoop

end CoreLean
