module

public import CoreLean.WilsonLoop.Proof.ComparisonStrip
import CoreLean.WilsonLoop.Proof.StoppedCouplingSum

/-!
# Second-family and operation powers at the boundary

## Main statement

`ComparisonScales.eventually_sum_boundary_second_le` bounds five sums in the boundary
calculation of Supplement `lem:young-constants` by `B (1 + V) w`. The rate `w` is that of
`eq:comparison-scales`, and `V` is any nonnegative trial value for the maximum `Z`.

## Implementation notes

The individual estimates below `J` and in the strip below `b₀` both use the power `2a_*`.
For the operation terms below `b₀`, the two inverse radii leave the power `2a_* + 2`.
The inherited estimates use a common bound on the sum of the powers `a_*`.

The constants for the readings stay outside these sums. The approximation by fixed tests,
the count for orders still present before collection, the differentiated terms and the
reduction of the readings to these sums are separate from this numerical estimate.

## References

Supplement `def:close-densities`, `eq:fixed-second-disc`, `eq:comparison-scales`,
`lem:young-constants` and [WL] `eq:tube-couplings`.
-/

public section

namespace CoreLean.WilsonLoop.ComparisonScales

open Finset Filter

variable (S : ComparisonScales)

/-- The individual operation powers below the first retained birth in Supplement
`lem:young-constants`. The gap estimate costs a constant times `H^(-a_*)`, absorbed by
`w` for every logarithmic power in `eq:comparison-scales`. -/
private theorem eventually_sum_boundary_operation_le (c : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ {G : ℕ → ℝ} {gbar : ℝ}, IsCouplingSlope G K c gbar →
      ∀ b : ℕ, b + S.intervalLength K ≤ K →
        ∑ j ∈ range b, G j ^ (2 * S.aStar + 2) ≤ S.comparisonRate K := by
  filter_upwards [S.eventually_log_mul_intervalLength_rpow_le (u := S.aStar) S.sub_one_lt_mul
    (c⁻¹ ^ (S.aStar + 1) * (1 + S.aStar⁻¹)) 0, S.tendsto_intervalLength.eventually_ge_atTop 1]
      with K hw hH G gbar hG b hb
  have hgap := hG.sum_rpow_le_of_gap hH hb (b := S.aStar + 1) (by linarith [S.two_lt_aStar])
  rw [show 2 * (S.aStar + 1) = 2 * S.aStar + 2 by ring, add_sub_cancel_right,
    show 1 - (S.aStar + 1) = -S.aStar by ring, sum_range_succ] at hgap
  rw [Real.rpow_zero, mul_one] at hw
  exact (le_add_of_nonneg_right (Real.rpow_nonneg (hG.pos b (by omega)).le _)).trans
    (hgap.trans hw)

/-- The inherited sums of Supplement `lem:young-constants`, with common factor `x = V w`.
The second family costs at most one copy of the power sum and the operation terms two. -/
private theorem sum_boundary_inherited_le {G : ℕ → ℝ} {K : ℕ} {c gbar a A x : ℝ}
    (hG : IsCouplingSlope G K c gbar) (hA : ∑ j ∈ range (K + 1), G j ^ a ≤ A)
    (hx : 0 ≤ x) (J b : ℕ) :
    (∑ j ∈ Icc J K, G j ^ a * x) +
      (∑ j ∈ Icc b K, (G j ^ (a + 2) + G j ^ a) * x) ≤ 3 * A * x := by
  have hsum (l : ℕ) : ∑ j ∈ Icc l K, G j ^ a ≤ A := by
    refine le_trans ?_ hA
    refine sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j hj _ ↦ ?_)
    · exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
    · exact Real.rpow_nonneg (hG.pos j (Nat.le_of_lt_succ (mem_range.mp hj))).le _
  have hshift : ∑ j ∈ Icc b K, G j ^ (a + 2) ≤ A := by
    refine le_trans (sum_le_sum fun j hj ↦ ?_) (hsum b)
    have hjK := (mem_Icc.mp hj).2
    exact Real.rpow_le_rpow_of_exponent_ge (hG.pos j hjK)
      ((hG.le_bound j hjK).trans hG.bound_le_one) (by linarith)
  rw [← sum_mul, ← sum_mul, sum_add_distrib, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hx
  calc
    _ ≤ A + (A + A) := add_le_add (hsum J) (add_le_add hshift (hsum b))
    _ = 3 * A := by ring

/-- The second-family and operation sums at the boundary in Supplement `lem:young-constants`.
The constant and cutoff threshold precede the couplings, endpoints, strip width and trial
value `V`. The slope condition holds for the reference couplings of [WL] `eq:tube-couplings`.

The choices of `def:close-densities` are `J = K / 2` and `b = K - 4 H`, with `p = 1` for
the logarithmic strip. The first two sums may overlap. The fourth covers the fixed tests
of `eq:fixed-second-disc` and the inherited second-family powers through order `K`. -/
theorem eventually_sum_boundary_second_le {c : ℝ} (hc : 0 < c)
    (hΛ : 0 ≤ S.logPower) (D p : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop,
      ∀ {G : ℕ → ℝ} {gbar : ℝ}, IsCouplingSlope G K c gbar →
      ∀ J b m : ℕ, 2 * J ≤ K → b + S.intervalLength K ≤ K →
      (m : ℝ) ≤ D * (1 + Real.log (K + 2)) ^ p →
      ∀ V : ℝ, 0 ≤ V →
        (∑ j ∈ range J, G j ^ (2 * S.aStar)) +
        (∑ j ∈ Ico (b - m) b, G j ^ (2 * S.aStar)) +
        (∑ j ∈ range b, G j ^ (2 * S.aStar + 2)) +
        (∑ j ∈ Icc J K, G j ^ S.aStar * (V * S.comparisonRate K)) +
        (∑ j ∈ Icc b K, (G j ^ (S.aStar + 2) + G j ^ S.aStar) *
          (V * S.comparisonRate K)) ≤ B * (1 + V) * S.comparisonRate K := by
  obtain ⟨A, hA, hsum⟩ := IsCouplingSlope.exists_sum_rpow_le hc S.two_lt_aStar
  have hC : 0 ≤ (2 / c) ^ S.aStar := by positivity
  refine ⟨(2 / c) ^ S.aStar + 2 + 3 * A, by positivity, ?_⟩
  filter_upwards [S.eventually_sum_strip_le hc D p, S.eventually_sum_boundary_operation_le c]
    with K hstrip hop G gbar hG J b m hJ hb hm V hV
  have hw := S.comparisonRate_nonneg K
  have hearly := (hG.sum_rpow_lt_le hJ (b := S.aStar) (by linarith [S.two_lt_aStar])).trans
    (mul_le_mul_of_nonneg_left (S.rpow_le_comparisonRate hΛ K) hC)
  have hindividual := add_le_add (add_le_add hearly (hstrip hG b m hb hm)) (hop hG b hb)
  have hinherited := sum_boundary_inherited_le hG (hsum hG) (mul_nonneg hV hw) J b
  rw [add_assoc (_ + _ + _)]
  refine (add_le_add hindividual hinherited).trans ?_
  calc
    _ = ((2 / c) ^ S.aStar + 2 + 3 * A * V) * S.comparisonRate K := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hw
      linarith only [mul_nonneg hC hV, hV, hA]

end CoreLean.WilsonLoop.ComparisonScales
