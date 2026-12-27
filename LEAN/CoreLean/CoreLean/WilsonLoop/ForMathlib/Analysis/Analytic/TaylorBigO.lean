module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.VanishingOrder

/-!
# The Taylor remainder of an analytic function

An analytic function `f` at `x` is its Taylor polynomial of degree `n - 1` at `x` up to
`O(‖y‖ ^ n)`: `f (x + y) = Σ_{k < n} (k!)⁻¹ D^k f(x)(y, …, y) + O(‖y‖ ^ n)`.  This is Mathlib's
`HasFPowerSeriesAt.isBigO_sub_partialSum_pow` with the coefficients of the power series written as
the iterated derivatives (`HasFPowerSeriesOnBall.factorial_smul`).

## Main statements

* `HasFPowerSeriesAt.apply_eq_inv_factorial_smul_iteratedFDeriv`: the coefficient
  `p k (y, …, y)` of a power series of `f` at `x` is `(k!)⁻¹ D^k f(x)(y, …, y)`.
* `AnalyticAt.isBigO_sub_sum_iteratedFDeriv`: the Taylor remainder of order `n` is
  `O(‖y‖ ^ n)`.
* `AnalyticAt.isBigO_sub_taylor_two`: the case `n = 3`,
  `f (x + y) - f x - Df(x) y - ½ D²f(x)(y, y) = O(‖y‖³)`.
* `AnalyticAt.isBigO_norm_sub_pow`: an analytic function vanishing to the order `n` at `x`
  (`VanishesToOrder`) is `O(‖y - x‖ ^ n)`.

## Implementation notes

Upstream's `CoreLean.quad_taylor` (`CoreLean/ActionPhi.lean`) and
`CoreLean.PotentialOrders.order_three_of_jets` (`CoreLean/RetainedPotentialOrders.lean`) carry out
the same argument inline for holomorphic functions and `n = 3`; they could use these statements.
`AnalyticOnNhd.norm_taylor_remainder_two_le_of_ball`
(`ForMathlib/Analysis/Complex/TaylorRemainder.lean`) is a quantitative form of the case `n = 3`,
with a constant on a ball.
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped Topology Nat

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {f : E → F} {x : E}

/-- **The coefficients of a power series are the iterated derivatives over `k!`**: for a power
series `p` of `f` at `x`, `p k (y, …, y) = (k!)⁻¹ D^k f(x)(y, …, y)`
(`HasFPowerSeriesOnBall.factorial_smul`). -/
theorem HasFPowerSeriesAt.apply_eq_inv_factorial_smul_iteratedFDeriv
    {p : FormalMultilinearSeries 𝕜 E F} (hf : HasFPowerSeriesAt f p x) (k : ℕ) (y : E) :
    p k (fun _ ↦ y) = ((k ! : ℕ) : 𝕜)⁻¹ • iteratedFDeriv 𝕜 k f x (fun _ ↦ y) := by
  obtain ⟨r, hr⟩ := hf
  rw [← hr.factorial_smul y k, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_smul]

/-- **The Taylor remainder of an analytic function**: if `f` is analytic at `x`, then
`f (x + y) - Σ_{k < n} (k!)⁻¹ D^k f(x)(y, …, y) = O(‖y‖ ^ n)` as `y → 0`
(`HasFPowerSeriesAt.isBigO_sub_partialSum_pow`). -/
theorem AnalyticAt.isBigO_sub_sum_iteratedFDeriv (hf : AnalyticAt 𝕜 f x) (n : ℕ) :
    (fun y ↦ f (x + y) -
        ∑ k ∈ range n, ((k ! : ℕ) : 𝕜)⁻¹ • iteratedFDeriv 𝕜 k f x (fun _ ↦ y)) =O[𝓝 0]
      fun y ↦ ‖y‖ ^ n := by
  obtain ⟨p, hp⟩ := hf
  refine (hp.isBigO_sub_partialSum_pow n).congr_left fun y ↦ ?_
  simp only [FormalMultilinearSeries.partialSum, hp.apply_eq_inv_factorial_smul_iteratedFDeriv]

/-- **The Taylor remainder of order three of an analytic function**: if `f` is analytic at `x`,
then `f (x + y) - f x - Df(x) y - ½ D²f(x)(y, y) = O(‖y‖³)` as `y → 0`
(`AnalyticAt.isBigO_sub_sum_iteratedFDeriv`). -/
theorem AnalyticAt.isBigO_sub_taylor_two (hf : AnalyticAt 𝕜 f x) :
    (fun y ↦ f (x + y) - f x - fderiv 𝕜 f x y - (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) x y y) =O[𝓝 0]
      fun y ↦ ‖y‖ ^ 3 := by
  refine (hf.isBigO_sub_sum_iteratedFDeriv 3).congr_left fun y ↦ ?_
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, inv_one, one_smul,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply,
    Nat.cast_ofNat]
  abel

/-- **An analytic function vanishing to the order `n` is `O(‖y - x‖ ^ n)`**: if `f` is analytic at
`x` and its derivatives of order less than `n` vanish at `x`, then `f y = O(‖y - x‖ ^ n)` as
`y → x`; its Taylor polynomial of degree `n - 1` vanishes
(`AnalyticAt.isBigO_sub_sum_iteratedFDeriv`). -/
theorem AnalyticAt.isBigO_norm_sub_pow (hf : AnalyticAt 𝕜 f x) {n : ℕ}
    (h : VanishesToOrder 𝕜 f x n) : f =O[𝓝 x] fun y ↦ ‖y - x‖ ^ n := by
  have h0 : (fun y ↦ f (x + y)) =O[𝓝 0] fun y ↦ ‖y‖ ^ n := by
    refine (hf.isBigO_sub_sum_iteratedFDeriv n).congr_left fun y ↦ ?_
    rw [sum_eq_zero fun k hk ↦ by rw [h.iteratedFDeriv_eq_zero (mem_range.1 hk)]; simp, sub_zero]
  have ht : Tendsto (fun y ↦ y - x) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 x)).sub_const x
  refine (h0.comp_tendsto ht).congr_left fun y ↦ ?_
  simp
