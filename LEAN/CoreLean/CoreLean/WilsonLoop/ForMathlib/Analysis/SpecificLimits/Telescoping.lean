module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Telescoping series

A summable telescoping series `Σ_m (g (m + 1) - g m)` of a convergent sequence `g → l` sums to
`l - g 0`; in particular, if `‖g m‖ ≤ C r^m` with `0 ≤ r < 1`, the series converges to `-g 0`.
This is the telescoping by which [WL] (the paragraph before `eq:recover-step`) recovers
`e^{p a_v} = D_0 exp (Σ_m L^{-m-1} log (D_{m+1} / D_m^L))` from the circuits.

## Main statements

* `hasSum_sub_of_tendsto`: the sum of a summable telescoping series.
* `hasSum_sub_of_norm_le_geometric`: the sum of a telescoping series with geometrically small
  terms.

Mathlib candidates, for `Mathlib/Topology/Algebra/InfiniteSum/NatInt.lean` and
`Mathlib/Analysis/SpecificLimits/Normed.lean`.
-/

@[expose] public section

open Filter Topology

/-- **A summable telescoping series**: if `g` tends to `l` and `Σ_m (g (m + 1) - g m)` is
summable, then its sum is `l - g 0`. -/
theorem hasSum_sub_of_tendsto {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] {g : ℕ → G} {l : G}
    (hs : Summable fun m ↦ g (m + 1) - g m) (hg : Tendsto g atTop (𝓝 l)) :
    HasSum (fun m ↦ g (m + 1) - g m) (l - g 0) := by
  refine hs.hasSum_iff_tendsto_nat.2 ?_
  simp only [Finset.sum_range_sub]
  exact hg.sub_const (g 0)

/-- **A telescoping series with geometrically small terms**: if `‖g m‖ ≤ C r^m` with `0 ≤ r < 1`,
then `Σ_m (g (m + 1) - g m) = - g 0`. -/
theorem hasSum_sub_of_norm_le_geometric {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {g : ℕ → E} {C r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (hg : ∀ m, ‖g m‖ ≤ C * r ^ m) :
    HasSum (fun m ↦ g (m + 1) - g m) (-g 0) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg 0)
  have hsum : Summable fun m ↦ g (m + 1) - g m := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr₀ hr).mul_left (2 * C))
      fun m ↦ (norm_sub_le _ _).trans ?_
    have h₁ : C * r ^ (m + 1) ≤ C * r ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₀ hr.le (Nat.le_succ m)) hC
    linarith [hg (m + 1), hg m]
  have hg0 : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm hg ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr).const_mul C
  simpa using hasSum_sub_of_tendsto hsum hg0
