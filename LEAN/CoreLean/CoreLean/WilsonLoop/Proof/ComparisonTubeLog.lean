module

public import CoreLean.WilsonLoop.Proof.ComparisonDecay
public import CoreLean.WilsonLoop.Proof.ComparisonWeights
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.OneAddLog
import CoreLean.WilsonLoop.Proof.TubeUpper

/-!
# Tube logarithms in the comparison of two runs

## Main definitions

The reference logarithm is `ℓ_n = log ĝ_n⁻²`, with `ĝ_n = R.ref n`. The weight
`comparisonWeight` is the sum of `Λ (n + 1) t^n` and `ĝ_n w`, where `Λ = S.logFactor R.K`
and `w = S.comparisonRate R.K`.

## Main statements

* `ParameterConstants.TubeSetting.log_ref_le_log_cutoff` bounds the reference logarithm by
  a multiple of `1 + log (K + 2)`.
* `ParameterConstants.TubeSetting.log_ref_rpow_le_mul` bounds the logarithmic factor of
  the geometric error in [WL] `eq:tested-quantities` and Supplement `eq:fresh-distance`.
  The other factor is bounded by `pow_le_exp_neg_of_le_four_mul` in `ComparisonDecay`.
* `ParameterConstants.TubeSetting.error_le_comparisonWeight` absorbs the geometric error of
  the first comparison into the next weight.
* `ParameterConstants.exists_collection_lag_le_log` bounds the lag `n + 1 - j` of orders in
  the range of the collection estimate by a uniform multiple of `1 + log K`.

## Implementation notes

The cutoff condition `R.tube.t ≤ R.K` holds for each fixed target coupling `ḡ` once
`K ≥ ⌈ḡ⁻²⌉`. The geometric ratio `t` in the comparison weight is independent of the tube
parameter `R.tube.t = ḡ⁻²`.

## References

[WL] `def:tube`, `eq:tube-class`, `eq:tube-couplings`, `eq:tested-quantities`.
Supplement `eq:fresh-distance`,
`prop:two-run-density-step`, `eq:first-comparison`, `eq:comparison-scales`,
`lem:young-constants`. Core `lem:collection-depth`.
-/

public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {L : ℕ} {C : ParameterConstants L} (R : C.TubeSetting)

/-- Once the cutoff dominates the tube parameter, the logarithm in Supplement
`eq:fresh-distance` is bounded uniformly in the order by [WL] `eq:tube-class` and
`eq:tube-couplings`. For `n > R.K` the distance from the cutoff is truncated to zero. -/
theorem ParameterConstants.TubeSetting.log_ref_le_log_cutoff
    (ht : R.tube.t ≤ R.K) (n : ℕ) :
    Real.log (R.ref n ^ (-2 : ℤ)) ≤
      (1 + Real.log (2 + C.bUpp)) * (1 + Real.log (R.K + 2)) := by
  have hb : 1 ≤ 2 + C.bUpp := le_add_of_le_of_nonneg one_le_two C.bUpp_pos.le
  have hK : (1 : ℝ) ≤ R.K + 2 := le_add_of_nonneg_of_le (Nat.cast_nonneg _) one_le_two
  rw [R.ref_zpow]
  refine (le_add_of_nonneg_left zero_le_one).trans
    (Real.one_add_log_le_mul (R.tube.upper_pos _) hb hK ?_)
  exact (R.tube.upper_le_of_t_le ht R.tube.b'_le_bUpp (Nat.sub_le R.K n)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_two) (zero_le_one.trans hb))

/-- For the reference coupling of [WL] `eq:tube-couplings`, the logarithmic power
in [WL] `eq:tested-quantities` is bounded by a power of a linear function of the cutoff.
The bound holds at every order, including orders beyond the cutoff. -/
theorem ParameterConstants.TubeSetting.log_ref_rpow_le_mul
    {b p : ℝ} (hp : 0 ≤ p) (ht : R.tube.t ≤ R.K) (hb : C.bUpp ≤ b) (n : ℕ) :
    Real.log (R.ref n ^ (-2 : ℤ)) ^ p ≤
      (3 * (1 + Real.log (2 + b))) ^ p * (R.K : ℝ) ^ p := by
  have hK : (1 : ℝ) ≤ R.K :=
    Nat.one_le_cast.mpr (Nat.cast_pos.mp (R.tube.t_pos.trans_le ht))
  have hcut : 1 + Real.log (R.K + 2) ≤ 3 * R.K := by
    linarith only [hK, Real.log_le_sub_one_of_pos (show 0 < (R.K : ℝ) + 2 by positivity)]
  have hlog := Real.log_nonneg (le_add_of_le_of_nonneg one_le_two C.bUpp_pos.le)
  have hslope := Real.log_le_log (add_pos two_pos C.bUpp_pos) (add_le_add_right hb 2)
  have hb' : 0 ≤ Real.log (2 + b) := hlog.trans hslope
  rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg R.K)]
  refine Real.rpow_le_rpow (zero_le_two.trans (R.two_le_log_ref n)) ?_ hp
  calc
    _ ≤ (1 + Real.log (2 + C.bUpp)) * (1 + Real.log (R.K + 2)) :=
      R.log_ref_le_log_cutoff ht n
    _ ≤ (1 + Real.log (2 + C.bUpp)) * (3 * R.K) :=
      mul_le_mul_of_nonneg_left hcut (by positivity)
    _ ≤ (1 + Real.log (2 + b)) * (3 * R.K) :=
      mul_le_mul_of_nonneg_right (add_le_add_right hslope 1) (by positivity)
    _ = _ := by rw [mul_left_comm, mul_assoc]

/-- The factor `ℓ_n^p q^n` in the additive error of Supplement `eq:first-comparison` is
bounded by a fixed multiple of the next weight from `eq:comparison-scales`. Multiplying by
the nonnegative error coefficient gives the bound in `HasForwardComparisonBounds.error_le`
for this term. -/
theorem ParameterConstants.TubeSetting.error_le_comparisonWeight
    (ht : R.tube.t ≤ R.K) (S : ComparisonScales) {p q t : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ S.logPower) (hq : 0 ≤ q) (hqt : q ≤ t) (ht' : 0 < t)
    (n : ℕ) :
    Real.log (R.ref n ^ (-2 : ℤ)) ^ p * q ^ n ≤
      ((1 + Real.log (2 + C.bUpp)) ^ p / t) *
        comparisonWeight (S.logFactor R.K) t (S.comparisonRate R.K) R.ref (n + 1) := by
  have hb := Real.log_nonneg (le_add_of_le_of_nonneg one_le_two C.bUpp_pos.le)
  have hK : (1 : ℝ) ≤ 1 + Real.log (R.K + 2) :=
    le_add_of_nonneg_right (Real.log_nonneg
      (le_add_of_nonneg_of_le (Nat.cast_nonneg _) one_le_two))
  have hlog := Real.rpow_le_rpow (zero_le_two.trans (R.two_le_log_ref n))
    (R.log_ref_le_log_cutoff ht n) hp
  rw [Real.mul_rpow (by positivity) (zero_le_one.trans hK)] at hlog
  have hΛ : (1 + Real.log (R.K + 2)) ^ p ≤ S.logFactor R.K :=
    Real.rpow_le_rpow_of_exponent_le hK hp'
  have hΛ₀ := S.logFactor_nonneg R.K
  calc
    _ ≤ (1 + Real.log (2 + C.bUpp)) ^ p * S.logFactor R.K * t ^ n :=
      mul_le_mul (hlog.trans (mul_le_mul_of_nonneg_left hΛ (by positivity)))
        (pow_le_pow_left₀ hq hqt n) (by positivity) (by positivity)
    _ = ((1 + Real.log (2 + C.bUpp)) ^ p / t) * (S.logFactor R.K * t ^ (n + 1)) := by
      rw [pow_succ', mul_left_comm (S.logFactor R.K), ← mul_assoc, div_mul_cancel₀ _ ht'.ne',
        mul_assoc]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (R.ref_pos _).le (S.comparisonRate_nonneg _))
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hΛ₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by positivity)

/-- The lag bound of Supplement `lem:young-constants` for orders satisfying the numerical
bound on `n - j`, assumed here (expected from Core `lem:collection-depth` with `D = C_D`).
The constant is independent of the tube, the cutoff and the orders. -/
theorem ParameterConstants.exists_collection_lag_le_log (P : ParameterConstants L)
    {D : ℝ} (hD : 0 < D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ R : P.TubeSetting, R.tube.t ≤ R.K →
      ∀ n j : ℕ, j ≤ n →
      ((n - j : ℕ) : ℝ) ≤ Real.log (2 * D ^ 2 * R.ref n ^ (-2 : ℤ)) / Real.log L →
      ((n + 1 - j : ℕ) : ℝ) ≤ B * (1 + Real.log R.K) := by
  have hL := Real.log_pos P.one_lt_cast_L
  have hb := Real.log_nonneg (le_add_of_le_of_nonneg one_le_two P.bUpp_pos.le)
  have h₃ := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  let A := 1 + Real.log (2 + P.bUpp)
  let M := |Real.log (2 * D ^ 2)| + A * (1 + Real.log 3)
  have hA : 0 ≤ A := by unfold A; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨1 + M / Real.log L, le_add_of_nonneg_right (by positivity), ?_⟩
  intro R ht n j hj hlag
  have hK : (1 : ℝ) ≤ R.K := Nat.one_le_cast.mpr (Nat.cast_pos.mp (R.tube.t_pos.trans_le ht))
  have hlogK : 1 ≤ 1 + Real.log R.K := le_add_of_nonneg_right (Real.log_nonneg hK)
  have hcut : 1 + Real.log (R.K + 2) ≤ (1 + Real.log 3) * (1 + Real.log R.K) :=
    Real.one_add_log_le_mul (by positivity) (by norm_num) hK (by linarith)
  have hnum : Real.log (2 * D ^ 2 * R.ref n ^ (-2 : ℤ)) ≤ M * (1 + Real.log R.K) := by
    rw [Real.log_mul (by positivity) (zpow_pos (R.ref_pos n) _).ne']
    unfold M
    rw [add_mul, mul_assoc A]
    exact add_le_add ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK))
      ((R.log_ref_le_log_cutoff ht n).trans (mul_le_mul_of_nonneg_left hcut hA))
  rw [Nat.sub_add_comm hj, Nat.cast_add, Nat.cast_one, add_comm, add_mul, one_mul,
    div_mul_eq_mul_div]
  exact add_le_add hlogK (hlag.trans (div_le_div_of_nonneg_right hnum hL.le))

end CoreLean.WilsonLoop
