module

public import CoreLean.WilsonLoop.Proof.ComparisonDecay
public import CoreLean.WilsonLoop.Proof.ComparisonTubeLog
import CoreLean.WilsonLoop.Proof.TwoRunTerms

/-!
# Geometric costs of the tests on a young pair

## Quantities

The reference coupling is `R.ref n` from [WL] `eq:tube-couplings`. For each test at
order `n`, its geometric cost per unit weight is `(log ĝ_n⁻²)^p q^n`. This is also
the form of the geometric summand of Supplement `eq:fresh-distance`.

## Main statement

`ComparisonScales.eventually_sum_test_cost_le` bounds the sum of the geometric terms
in [WL] `eq:tested-quantities` by `(1 + P) w`, where `w` is the rate of Supplement
`eq:comparison-scales`. The threshold is uniform in the tube and the finite family
of tests, subject to a common slope bound and a polynomial bound on the total weight.
In particular, summing over a family chosen after the cutoff incurs no additional
factor for the cardinality of the index set.

## Implementation notes

At cutoff `K` the stopping order is `K - j`, and the depth of a young pair is
`m = S.youngDepth K`. Even the earliest test at order `K - j - m - 1` has order at
least `K / 4` for large `K`. A linear bound on the reference logarithm then suffices
for every fixed nonnegative power, independently of `S.logPower`.

In the application `q = L^(-κ)` and `P` is the volume by descent. The weights can include
multiplicities and the factor `depth + 1` for the narrower tests of the cascade.
At the stopping order the count in [WL] `prop:stopping-shells` is independent of
the cutoff and can enter the constant `B` even for `P = 0`.

Only the numerical sum is estimated here. Applying it to actual displacements also
requires the pointwise comparison of [WL] `cor:tested-quantities`.

## References

[WL] `def:tube`, `eq:tube-couplings`, `cor:tested-quantities`, `eq:tested-quantities`,
`thm:lf-comparison`, `prop:stopping-shells`. Supplement `eq:fresh-distance`,
`eq:comparison-scales`, `lem:young-constants`, `prop:two-run-stopping`.
-/

public section

namespace CoreLean.WilsonLoop.ComparisonScales

open Filter Finset

/-- The geometric part of the test costs in [WL] `thm:lf-comparison`, summed at the
rate of Supplement `eq:comparison-scales`. The lower bound on the test orders is
assumed here (expected from [WL] `thm:lf-comparison` and Supplement
`prop:two-run-stopping`). The polynomial bound on the total weight is assumed here
(expected from the test counts in [WL] `thm:lf-comparison` and `prop:stopping-shells`).
The stopping order itself is allowed. The cutoff condition on the tube holds eventually
for each fixed target coupling of [WL] `def:tube`. -/
theorem eventually_sum_test_cost_le (S : ComparisonScales) {b p q : ℝ}
    (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q < 1) (B d : ℝ) (j : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ {L : ℕ} {C : ParameterConstants L} (R : C.TubeSetting),
      R.K = K → R.tube.t ≤ K → C.bUpp ≤ b →
      ∀ {ι : Type*} (s : Finset ι) (n : ι → ℕ) (a : ι → ℝ) (P : ℝ), 0 ≤ P →
        (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, K - j - S.youngDepth K - 1 ≤ n i) →
        (∑ i ∈ s, a i) ≤ B * (K : ℝ) ^ d * (1 + P) →
        (∑ i ∈ s, a i * Real.log (R.ref (n i) ^ (-2 : ℤ)) ^ p * q ^ n i) ≤
          S.comparisonRate K * (1 + P) := by
  let A := 3 * (1 + Real.log (2 + b))
  have hlog := Real.log_nonneg (le_add_of_le_of_nonneg one_le_two hb.le)
  have hA : 0 ≤ A := by unfold A; positivity
  have hc : 0 < (1 - q) / 4 := div_pos (sub_pos.mpr hq') (by norm_num)
  -- Fix the threshold before the choice of any tube or test index.
  filter_upwards [eventually_ge_atTop (4 * (j + 1)),
    S.eventually_exp_intervalLength_sub_mul_le_comparisonRate hc 0 (d + p) (|B| * A ^ p)]
    with K hK hrate L C R hRK ht hb' ι s n a P hP ha hn hsum
  subst K
  have hK₀ : (0 : ℝ) < R.K := R.tube.t_pos.trans_le ht
  rw [zero_mul, zero_sub] at hrate
  let E := Real.exp (-((1 - q) / 4 * R.K))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  -- Bound the cost of each test by the same multiple of its weight.
  have htest (i : ι) (hi : i ∈ s) :
      a i * Real.log (R.ref (n i) ^ (-2 : ℤ)) ^ p * q ^ n i ≤
        a i * (A ^ p * (R.K : ℝ) ^ p * E) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (ha i hi)
    have hlate : R.K ≤ 4 * n i := by
      have hH := S.eight_mul_intervalLength_le R.K
      have hi' := hn i hi
      unfold youngDepth at hi'
      omega
    exact mul_le_mul (R.log_ref_rpow_le_mul hp ht hb' (n i))
      (pow_le_exp_neg_of_le_four_mul hq hq'.le hlate) (pow_nonneg hq _) (by positivity)
  -- After summation the only power of the cutoff to absorb is d + p.
  calc
    _ ≤ ∑ i ∈ s, a i * (A ^ p * (R.K : ℝ) ^ p * E) := sum_le_sum htest
    _ = (∑ i ∈ s, a i) * (A ^ p * (R.K : ℝ) ^ p * E) := (sum_mul ..).symm
    _ ≤ |B| * (R.K : ℝ) ^ d * (1 + P) * (A ^ p * (R.K : ℝ) ^ p * E) := by
      refine mul_le_mul_of_nonneg_right (hsum.trans ?_) (by positivity)
      gcongr
      exact le_abs_self B
    _ = |B| * A ^ p * (R.K : ℝ) ^ (d + p) * E * (1 + P) := by
      rw [Real.rpow_add hK₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hrate (by positivity)

end CoreLean.WilsonLoop.ComparisonScales
