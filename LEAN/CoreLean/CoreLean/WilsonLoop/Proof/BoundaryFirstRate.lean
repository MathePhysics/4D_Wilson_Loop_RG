module

public import CoreLean.WilsonLoop.Proof.BoundaryComparisonSum
import CoreLean.WilsonLoop.Proof.ComparisonDecay
import CoreLean.WilsonLoop.Proof.TwoRunTerms

/-!
# The first family above the boundary order — Supplement `lem:young-constants`

## Main statement

`ComparisonScales.eventually_sum_boundary_first_le` bounds the first double sum for
`F_n` by `B (1 + U) w` for every `K - 2 H < n ≤ K`. Here `H` is the interval length
of `def:close-densities` and `w` is the rate of `eq:comparison-scales`.

## Implementation notes

A common geometric rate strictly below one dominates both kernels, the mesh ratio
and the geometric part of the comparison weight. We sum with the actual kernels
before bounding the prefactor uniformly in `θ`, since the errors can have either sign.
Above the boundary order the lag from `J = K / 2` is at least `K / 4`.

## References

Supplement `def:close-densities`, `eq:comparison-scales`, `lem:young-constants`
and `prop:theorem-two-pullback`.
-/

public section

noncomputable section

namespace CoreLean.WilsonLoop.ComparisonScales

open Filter Finset

/-- In the first family of Supplement `lem:young-constants`, the exterior exponential
absorbs the volume factor even for `θ ≤ 1/4`. -/
private theorem boundary_first_ratio_le {L θ : ℝ} (hL : 1 < L) (hθ : θ ≤ 1 / 4) :
    L ^ 4 * Real.exp (-(1 - θ) * (6 * (1 + Real.log L))) ≤ Real.exp (-9 / 2) := by
  have hlog := Real.log_pos hL
  have hvol : L ^ 4 = Real.exp ((4 : ℕ) * Real.log L) := by
    rw [Real.exp_nat_mul, Real.exp_log (one_pos.trans hL)]
  rw [hvol, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith only [hlog, mul_le_mul_of_nonneg_right hθ (show 0 ≤ 1 + Real.log L by positivity)]

variable (S : ComparisonScales)

/-- The tail in `sum_boundary_first_le_of_comparisonWeight` for the orders above
`b₁ = K - 2 H` in Supplement `lem:young-constants`. Both the logarithmically weighted
power and the bare power are bounded at the rate of `eq:comparison-scales`. -/
private theorem eventually_boundary_first_tail_le {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, K - 2 * S.intervalLength K < n → n ≤ K →
      ∀ U : ℝ, 0 ≤ U →
      U * S.comparisonRate K + (U * S.logFactor K * (n + 1) + 2) * r ^ (n - K / 2) ≤
        2 * (1 + U) * S.comparisonRate K := by
  filter_upwards [S.eventually_logFactor_mul_pow_le_comparisonRate hr hr' 2 1,
    S.eventually_pow_le_comparisonRate 0 hr hr'] with K hlog hpow n hn hnK U hU
  have hH := S.eight_mul_intervalLength_le K
  have hlag : K ≤ 4 * (n - K / 2) := by omega
  have hcount : (n : ℝ) + 1 ≤ 2 * K := by
    exact_mod_cast (show n + 1 ≤ 2 * K by omega)
  have htail := hpow (n - K / 2) (by omega)
  have hΛ := S.logFactor_nonneg K
  have hweighted : S.logFactor K * (n + 1) * r ^ (n - K / 2) ≤ S.comparisonRate K := by
    specialize hlog _ hlag
    rw [Real.rpow_one, mul_comm (2 * (K : ℝ))] at hlog
    exact le_trans (by gcongr) hlog
  calc
    _ = U * S.comparisonRate K + U * (S.logFactor K * (n + 1) * r ^ (n - K / 2)) +
        2 * r ^ (n - K / 2) := by ring
    _ ≤ U * S.comparisonRate K + U * S.comparisonRate K + 2 * S.comparisonRate K := by
      gcongr
    _ = _ := by ring

/-- The first-family double sum in the boundary estimate for `F_n` in Supplement
`lem:young-constants`, uniformly for `K - 2 H < n ≤ K`. The constant and the threshold
precede the choice of `θ ≤ 1/4` (the source uses `θ ≤ 1/8`) and the trial bound `U`.

We assume the trial inequality of `lem:young-constants` with the weights of
`eq:comparison-scales` and the bound `G j ≤ 1` through order `n`, as holds for the
reference couplings of [WL] `eq:tube-couplings`. The reduction of the cell readings
to this numerical sum using `prop:theorem-two-pullback` is separate. -/
theorem eventually_sum_boundary_first_le {L β t : ℝ}
    (hL : 1 < L) (hβ : 0 < β) (ht : 0 ≤ t) (ht' : t < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, K - 2 * S.intervalLength K < n →
      n ≤ K → ∀ (θ U : ℝ) (G e : ℕ → ℝ), θ ≤ 1 / 4 → 0 ≤ U →
      (∀ j ≤ n, G j ≤ 1) →
      (∀ j ≤ n, e j ≤ U * comparisonWeight (S.logFactor K) t (S.comparisonRate K) G j) →
      ∑ i ∈ range (n + 1), L ^ (4 * (n - i)) *
        Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
        (∑ j ∈ range (i + 1), (L ^ (-β)) ^ (i - j) *
          (e j + L⁻¹ ^ j + if j < K / 2 then 1 else 0)) ≤
        B * (1 + U) * S.comparisonRate K := by
  -- Choose the geometric rate before the cutoff and the interpolation exponent.
  let u₀ := Real.exp (-9 / 2)
  let v := L ^ (-β)
  have hL₀ := one_pos.trans hL
  have hu₁ : u₀ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hv₁ : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (neg_neg_of_pos hβ)
  obtain ⟨r, hmax, hr₁⟩ := exists_between
    (max_lt (max_lt hu₁ hv₁) (max_lt ht' (inv_lt_one_of_one_lt₀ hL)))
  simp only [max_lt_iff] at hmax
  obtain ⟨⟨hu₀r, hvr⟩, htr, har⟩ := hmax
  have hr := ht.trans_lt htr
  have hden : 0 < 1 - u₀ / r := sub_pos.mpr ((div_lt_one hr).mpr hu₀r)
  have hvden : 0 < 1 - v / r := sub_pos.mpr ((div_lt_one hr).mpr hvr)
  let C := (1 - u₀ / r)⁻¹ * (1 - v / r)⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [S.eventually_boundary_first_tail_le hr.le hr₁]
    with K htail n hn hnK θ U G e hθ hU hG he
  let u := L ^ 4 * Real.exp (-(1 - θ) * (6 * (1 + Real.log L)))
  have hu : 0 ≤ u := by unfold u; positivity
  have hu_le : u ≤ u₀ := boundary_first_ratio_le hL hθ
  have houter (k : ℕ) :
      L ^ (4 * k) * Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * k) = u ^ k := by
    rw [pow_mul, mul_comm _ (k : ℝ), Real.exp_nat_mul, ← mul_pow]
  simp_rw [houter]
  have hΛ := S.logFactor_nonneg K
  have hw := S.comparisonRate_nonneg K
  -- Since the errors may be signed, enlarge the prefactor only after summation.
  have hsum := sum_boundary_first_le_of_comparisonWeight (J := K / 2) hu
    (Real.rpow_nonneg hL₀.le _) (hu_le.trans_lt hu₀r) hvr hr₁.le ht htr.le
    (inv_nonneg.mpr hL₀.le) har.le hΛ hw hU hG he
  have hpref : (1 - u / r)⁻¹ * (1 - v / r)⁻¹ ≤ C :=
    mul_le_mul_of_nonneg_right (inv_anti₀ hden
      (sub_le_sub_left (div_le_div_of_nonneg_right hu_le hr.le) _)) (by positivity)
  refine hsum.trans ?_
  calc
    _ ≤ C * (2 * (1 + U) * S.comparisonRate K) :=
      mul_le_mul hpref (htail n hn hnK U hU) (by positivity) hC
    _ = _ := by ring

end CoreLean.WilsonLoop.ComparisonScales
