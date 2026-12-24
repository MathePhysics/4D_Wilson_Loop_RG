module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-!
# The two-sided geometric series

`Σ_{n ∈ ℤ} r^{|n|} = (1 + r)/(1 - r)` for `|r| < 1` (`hasSum_pow_natAbs_of_abs_lt_one`). It bounds
sums of quantities which decay exponentially in the distance from a point of `ℤ`, as the corner
coefficients of [WL] `lem:coefficients`(ii).

A Mathlib candidate, for `Mathlib/Analysis/SpecificLimits/Normed.lean`.
-/

/-- **The two-sided geometric series**: `Σ_{n ∈ ℤ} r^{|n|} = (1 + r)/(1 - r)` for `|r| < 1`. -/
theorem hasSum_pow_natAbs_of_abs_lt_one {r : ℝ} (h : |r| < 1) :
    HasSum (fun n : ℤ => r ^ n.natAbs) ((1 + r) / (1 - r)) := by
  set f : ℤ → ℝ := fun n => r ^ n.natAbs with hf
  have hpos : HasSum (fun n : ℕ => f n) (1 - r)⁻¹ := by
    simpa only [hf, Int.natAbs_natCast] using hasSum_geometric_of_abs_lt_one h
  have hneg : HasSum (fun n : ℕ => f (-(n + 1))) (r * (1 - r)⁻¹) := by
    refine ((hasSum_geometric_of_abs_lt_one h).mul_left r).congr_fun fun n => ?_
    simp only [hf, Int.natAbs_neg]
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast, pow_succ']
  have he : (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) := by
    rw [div_eq_mul_inv]
    ring
  exact he ▸ hpos.of_nat_of_neg_add_one hneg

/-- The two-sided geometric series `Σ_{n ∈ ℤ} r^{|n|}` converges for `|r| < 1`. -/
theorem summable_pow_natAbs_of_abs_lt_one {r : ℝ} (h : |r| < 1) :
    Summable fun n : ℤ => r ^ n.natAbs :=
  (hasSum_pow_natAbs_of_abs_lt_one h).summable

/-- The sum of the two-sided geometric series: `Σ_{n ∈ ℤ} r^{|n|} = (1 + r)/(1 - r)` for
`|r| < 1`. -/
theorem tsum_pow_natAbs_of_abs_lt_one {r : ℝ} (h : |r| < 1) :
    ∑' n : ℤ, r ^ n.natAbs = (1 + r) / (1 - r) :=
  (hasSum_pow_natAbs_of_abs_lt_one h).tsum_eq
