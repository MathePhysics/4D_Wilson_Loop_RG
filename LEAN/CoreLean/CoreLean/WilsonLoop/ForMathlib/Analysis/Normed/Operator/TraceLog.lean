import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.MatrixExponential
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Charpoly
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Trace

/-!
# The trace of the logarithm of `1 + T`, by its series

For a linear map `T` of a finite-dimensional space over `ℝ` or `ℂ`, the trace of the logarithm of
`1 + T` given by its series is

`tr log (1 + T) = Σ_{k ≥ 1} (-1)^{k-1} tr (T^k) / k`.

This file defines this number (`LinearMap.traceLogOneAdd`) and proves, for `‖T‖ < 1`, the identity
`exp (tr log (1 + T)) = det (1 + T)`, the analyticity in `T`, the product formula
`tr log ((1 + A)(1 + B)) = tr log (1 + A) + tr log (1 + B)` for small `A`, `B`, and, over `ℂ`, the
bound `|tr log (1 + T)| ≤ d ‖T‖/(1 - ‖T‖)`, `d` the dimension.

## Main definitions

* `LinearMap.traceLogOneAdd T`: `Σ_{k ≥ 0} (-1)^k tr (T^{k+1}) / (k + 1)`, a total definition
  (the sum is `0` where it does not converge).

## Main statements

* `LinearMap.traceLogOneAdd_zero`, `LinearMap.traceLogOneAdd_conj`: `tr log 1 = 0`, and the
  invariance under a linear equivalence.
* `ContinuousLinearMap.hasSum_traceLogOneAdd`: the series converges for `‖T‖ < 1`.
* `ContinuousLinearMap.exp_traceLogOneAdd`: **`exp (tr log (1 + T)) = det (1 + T)`** for
  `‖T‖ < 1`.
* `ContinuousLinearMap.analyticOnNhd_traceLogOneAdd`: `T ↦ tr log (1 + T)` is analytic on the open
  unit ball.
* `ContinuousLinearMap.traceLogOneAdd_add_add_mul`,
  `LinearMap.traceLogOneAdd_add_add_mul_of_norm_comp_le`:
  **`tr log ((1 + A)(1 + B)) = tr log (1 + A) + tr log (1 + B)`** for `‖A‖, ‖B‖ < 1` and
  `‖A + B + A B‖ < 1`.
* `ContinuousLinearMap.norm_lt_one_of_norm_apply_le`: `‖T‖ < 1` if `‖T x‖ ≤ ε ‖x‖`, `ε < 1`.
* `LinearMap.norm_traceLogOneAdd_le`: over `ℂ`, `|tr log (1 + T)| ≤ d ε/(1 - ε)` if
  `‖ι (T x)‖ ≤ ε ‖ι x‖` with `ε < 1`, for an injective linear map `ι` into a normed space.
* `LinearMap.traceLogOneAdd_eq_log_det_of_norm_comp_le`: over `ℝ`,
  `tr log (1 + T) = log det (1 + T)`.
* `LinearMap.traceLogOneAdd_eq_ofReal_of_realForm`: `tr log (1 + T)` of the complex linear
  extension `T` of a real linear map `S` (along a `RealForm`) is the real `tr log (1 + S)`; and
  `LinearMap.traceLogOneAdd_eq_zero_of_realForm`: it is `0` if `|det (1 + S)| = 1`.

## Implementation notes

* **The identity.**  `D(t) = det (1 + t T)` and `S(t) = tr log (1 + t T)` satisfy
  `D' = D tr ((1 + t T)⁻¹ T)` (Jacobi's formula, `Matrix.hasDerivAt_det_one_add_smul`, at
  `1 + s T = (1 + t T)(1 + (s - t)(1 + t T)⁻¹ T)`) and `S' = Σ_k (-t)^k tr (T^{k+1}) =
  tr ((1 + t T)⁻¹ T)` (the geometric series of `(1 + t T)⁻¹`), so that `D e^{-S}` is constant on a
  disc around `[0, 1]`, where it is `1` at `0`.
* **The analyticity** is that of the power series `Σ_{n ≥ 1} (-1)^{n+1} T^n / n` of the operator
  `log (1 + T)` (`FormalMultilinearSeries.ofScalars`), of radius at least `1`, composed with the
  trace.
* **The product formula** does not assume that `1 + A` and `1 + B` commute: along
  `t ↦ (1 + t A)(1 + B)`, on the convex set of the `t` where the three operators stay in the unit
  ball, the difference of the two sides is holomorphic with exponential `1`, by
  the multiplicativity of the determinant, hence constant.  This replaces the Core's continuity
  argument for `tr log ((I + t E_c) O)` in the proof of `lem:jacobian-factor`(i).
* **The norms.**  The convergence uses only that the trace is a continuous linear form on the
  operators; the bound `|tr T^k| ≤ d ‖T‖^k` of the eigenvalues
  (`LinearMap.norm_algebraMap_trace_le`) gives the sharp constant `d` over `ℂ`.  As in
  `Mathlib.Analysis.Normed.Operator.Charpoly`'s companions here, the norm of the bound is read
  through an injective linear map `ι`, so that a subspace (`𝔤^c ⊆ M_N(ℂ)`) is measured in the norm
  of the ambient space.

A Mathlib candidate, next to `Matrix.det_exp`.

## References

* Core `lem:jacobian-factor`(i)–(iv): `𝗓_c = -tr log (I + E_c)` with the logarithm given by its
  series, `exp tr log (I + T) = det (I + T)`, `|tr log (I + T)| ≤ d ‖T‖/(1 - ‖T‖)`, the
  independence of the gauge, the holomorphy, and the real case.
-/

open Module NormedSpace Filter Topology

noncomputable section

namespace LinearMap

variable {𝕜 M : Type*} [RCLike 𝕜] [AddCommGroup M] [Module 𝕜 M]

/-- **The trace of the logarithm of `1 + T`, given by its series** (Core, `lem:jacobian-factor`,
`eq:jacobian-term`): `tr log (1 + T) = Σ_{k ≥ 0} (-1)^k tr (T^{k+1}) / (k + 1)`.  The series
converges for `‖T‖ < 1` (`ContinuousLinearMap.hasSum_traceLogOneAdd`), and its value is `0` where
it does not. -/
def traceLogOneAdd (T : M →ₗ[𝕜] M) : 𝕜 :=
  ∑' k : ℕ, (-1) ^ k / (k + 1) * trace 𝕜 M (T ^ (k + 1))

@[simp]
theorem traceLogOneAdd_zero : traceLogOneAdd (0 : M →ₗ[𝕜] M) = 0 := by
  simp [traceLogOneAdd]

/-- **`tr log (1 + T)` is invariant under a linear equivalence**: `tr log (1 + e T e⁻¹) =
tr log (1 + T)`. -/
theorem traceLogOneAdd_conj {N : Type*} [AddCommGroup N] [Module 𝕜 N] (e : M ≃ₗ[𝕜] N)
    (T : M →ₗ[𝕜] M) : traceLogOneAdd (e.conj T) = traceLogOneAdd T := by
  have h (k : ℕ) : e.conj T ^ k = e.conj (T ^ k) := (map_pow (e.conjAlgEquiv 𝕜) T k).symm
  simp only [traceLogOneAdd, h, trace_conj']

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- The trace as a continuous linear form on the operators. -/
private def traceCLM : (E →L[𝕜] E) →L[𝕜] 𝕜 :=
  (LinearMap.trace 𝕜 E ∘ₗ ContinuousLinearMap.coeLM 𝕜).toContinuousLinearMap

private theorem traceCLM_apply (S : E →L[𝕜] E) :
    traceCLM S = LinearMap.trace 𝕜 E (S : E →ₗ[𝕜] E) :=
  rfl

/-- The terms of the series of `tr log (1 + T)`. -/
private theorem traceLogOneAdd_eq (T : E →L[𝕜] E) :
    LinearMap.traceLogOneAdd (T : E →ₗ[𝕜] E) =
      ∑' k : ℕ, (-1) ^ k / (k + 1) * traceCLM (T ^ (k + 1)) := by
  simp only [LinearMap.traceLogOneAdd, traceCLM_apply, toLinearMap_pow]

/-- The terms of the series of `tr log (1 + T)` are bounded by a geometric series in `‖T‖`. -/
private theorem norm_term_le (T : E →L[𝕜] E) (k : ℕ) :
    ‖(-1) ^ k / (k + 1) * traceCLM (T ^ (k + 1))‖ ≤ ‖(traceCLM : (E →L[𝕜] E) →L[𝕜] 𝕜)‖ *
      ‖T‖ ^ (k + 1) := by
  have h1 : ‖((-1) ^ k / (k + 1) : 𝕜)‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
    have : (1 : ℝ) ≤ ‖(k : 𝕜) + 1‖ := by
      rw [← Nat.cast_succ, RCLike.norm_natCast]
      exact_mod_cast Nat.succ_pos k
    exact div_le_one_of_le₀ this (norm_nonneg _)
  calc _ ≤ 1 * (‖(traceCLM : (E →L[𝕜] E) →L[𝕜] 𝕜)‖ * ‖T ^ (k + 1)‖) := by
        rw [norm_mul]
        exact mul_le_mul h1 (le_opNorm _ _) (norm_nonneg _) zero_le_one
    _ ≤ _ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (norm_pow_le' _ k.succ_pos) (norm_nonneg _)

/-- **The series of `tr log (1 + T)` converges** for `‖T‖ < 1`. -/
theorem hasSum_traceLogOneAdd {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    HasSum (fun k : ℕ ↦ (-1) ^ k / (k + 1) * LinearMap.trace 𝕜 E ((T : E →ₗ[𝕜] E) ^ (k + 1)))
      (LinearMap.traceLogOneAdd (T : E →ₗ[𝕜] E)) := by
  have hs : Summable fun k : ℕ ↦ (-1) ^ k / (k + 1) * traceCLM (T ^ (k + 1)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg T) hT).mul_left
      (‖(traceCLM : (E →L[𝕜] E) →L[𝕜] 𝕜)‖ * ‖T‖) |>.congr fun k ↦ by ring) (norm_term_le T)
  rw [traceLogOneAdd_eq]
  simpa only [traceCLM_apply, toLinearMap_pow] using hs.hasSum

/-! ### `exp (tr log (1 + T)) = det (1 + T)` -/

/-- `tr log (1 + t T)` as a power series in `t`. -/
private theorem traceLogOneAdd_smul (T : E →L[𝕜] E) (t : 𝕜) :
    LinearMap.traceLogOneAdd ((t • T : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      ∑' k : ℕ, (-1) ^ k / (k + 1) * t ^ (k + 1) * traceCLM (T ^ (k + 1)) := by
  rw [traceLogOneAdd_eq]
  congr 1
  funext k
  rw [smul_pow, map_smul, smul_eq_mul]
  ring

/-- **Jacobi's formula at `1 + t T`**: `d/ds det (1 + s T) = det (1 + t T) tr ((1 + t T)⁻¹ T)` at
`s = t`, for a right inverse `P` of `1 + t T`. -/
private theorem hasDerivAt_det_one_add_smul (T : E →L[𝕜] E) {t : 𝕜} {P : E →L[𝕜] E}
    (hP : (1 + t • T) * P = 1) :
    HasDerivAt (fun s : 𝕜 ↦ LinearMap.det ((1 + s • T : E →L[𝕜] E) : E →ₗ[𝕜] E))
      (LinearMap.det ((1 + t • T : E →L[𝕜] E) : E →ₗ[𝕜] E) * traceCLM (P * T)) t := by
  set M := P * T
  let b := Module.finBasis 𝕜 E
  have hφ : HasDerivAt (fun h : 𝕜 ↦ LinearMap.det ((1 + h • M : E →L[𝕜] E) : E →ₗ[𝕜] E))
      (traceCLM M) (t - t) := by
    rw [sub_self]
    convert Matrix.hasDerivAt_det_one_add_smul (LinearMap.toMatrix b b (M : E →ₗ[𝕜] E)) using 1
    · funext h
      rw [← LinearMap.det_toMatrix b, toLinearMap_add, toLinearMap_one, toLinearMap_smul, map_add,
        map_smul, LinearMap.toMatrix_one]
    · rw [traceCLM_apply, LinearMap.trace_eq_matrix_trace 𝕜 b]
  have e : ∀ s : 𝕜, (1 + s • T : E →L[𝕜] E) = (1 + t • T) * (1 + (s - t) • M) := fun s ↦ by
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, hP, one_mul, sub_smul]
    abel
  refine ((hφ.comp_sub_const t t).const_mul _).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)
  simp only [e s, toLinearMap_mul, map_mul]

/-- The terms of the series of `S'(t)`: `tr ((-t T)^k T) = (-1)^k t^k tr (T^{k+1})`. -/
private theorem traceCLM_neg_smul_pow_mul (T : E →L[𝕜] E) (t : 𝕜) (k : ℕ) :
    traceCLM ((-(t • T)) ^ k * T) = (-1) ^ k * t ^ k * traceCLM (T ^ (k + 1)) := by
  rw [← neg_smul, smul_pow, smul_mul_assoc, ← pow_succ, map_smul, smul_eq_mul, neg_pow]

/-- **`exp (tr log (1 + T)) = det (1 + T)`** (Core, the proof of `lem:jacobian-factor`(ii)) for an
operator `T` of norm less than `1` of a finite-dimensional normed space over `ℝ` or `ℂ`. -/
theorem exp_traceLogOneAdd {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    exp (LinearMap.traceLogOneAdd (T : E →ₗ[𝕜] E)) = LinearMap.det (1 + (T : E →ₗ[𝕜] E)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  set ρ := ‖T‖
  set C := ‖(traceCLM : (E →L[𝕜] E) →L[𝕜] 𝕜)‖
  have hρ : 0 ≤ ρ := norm_nonneg T
  set r : ℝ := 2 / (1 + ρ)
  have hr1 : 1 < r := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hrρ : r * ρ < 1 := by rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  set B := Metric.ball (0 : 𝕜) r
  have hsmall : ∀ y ∈ B, ‖-(y • T)‖ < 1 := fun y hy ↦ by
    rw [norm_neg]
    refine (norm_smul_le y T).trans_lt (lt_of_le_of_lt ?_ hrρ)
    exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hy).le hρ
  -- the series `S(t) = tr log (1 + t T)` and its derivative
  set g : ℕ → 𝕜 → 𝕜 := fun k t ↦ (-1) ^ k / (k + 1) * t ^ (k + 1) * traceCLM (T ^ (k + 1))
  set g' : ℕ → 𝕜 → 𝕜 := fun k t ↦ (-1) ^ k * t ^ k * traceCLM (T ^ (k + 1))
  have hg : ∀ k, ∀ y ∈ B, HasDerivAt (g k) (g' k y) y := fun k y _ ↦ by
    have := ((hasDerivAt_pow (k + 1) y).const_mul ((-1) ^ k / (k + 1) : 𝕜)).mul_const
      (traceCLM (T ^ (k + 1)))
    convert this using 1
    simp only [g', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [Nat.cast_add_one_ne_zero k]
  have hg' : ∀ k, ∀ y ∈ B, ‖g' k y‖ ≤ C * ρ * (r * ρ) ^ k := fun k y hy ↦ by
    have hy' : ‖y‖ ≤ r := (mem_ball_zero_iff.1 hy).le
    calc ‖g' k y‖ ≤ ‖y‖ ^ k * (C * ‖T ^ (k + 1)‖) := by
          simp only [g', norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact mul_le_mul_of_nonneg_left (le_opNorm _ _) (by positivity)
      _ ≤ r ^ k * (C * ρ ^ (k + 1)) := by
          gcongr
          exact norm_pow_le' _ k.succ_pos
      _ = C * ρ * (r * ρ) ^ k := by ring
  have hu : Summable fun k : ℕ ↦ C * ρ * (r * ρ) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hrρ).mul_left _
  have h0B : (0 : 𝕜) ∈ B := Metric.mem_ball_self (by linarith)
  have hS : ∀ y ∈ B, HasDerivAt (fun t ↦ ∑' k, g k t) (∑' k, g' k y) y := fun y hy ↦
    hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball 0 r).isPreconnected hg
      hg' h0B (by simp [g]) hy
  -- `S'(t) = tr ((1 + t T)⁻¹ T)`, with the geometric series of `(1 + t T)⁻¹`
  have hS' : ∀ y ∈ B, ∑' k, g' k y = traceCLM ((∑' k, (-(y • T)) ^ k) * T) := fun y hy ↦ by
    have hsum := summable_geometric_of_norm_lt_one (hsmall y hy)
    rw [← hsum.tsum_mul_right, traceCLM.map_tsum (hsum.mul_right T)]
    exact tsum_congr fun k ↦ (traceCLM_neg_smul_pow_mul T y k).symm
  -- `D(t) e^{-S(t)}` has derivative zero on the disc
  set F : 𝕜 → 𝕜 := fun t ↦ LinearMap.det ((1 + t • T : E →L[𝕜] E) : E →ₗ[𝕜] E) *
    exp (-∑' k, g k t)
  have hF : ∀ y ∈ B, HasDerivAt F 0 y := fun y hy ↦ by
    have hP : (1 + y • T) * ∑' k, (-(y • T)) ^ k = 1 := by
      simpa [sub_neg_eq_add] using mul_neg_geom_series _ (hsmall y hy)
    have hD := hasDerivAt_det_one_add_smul T hP
    have hE : HasDerivAt (fun t ↦ exp (-∑' k, g k t))
        (exp (-∑' k, g k y) * -∑' k, g' k y) y :=
      (hasDerivAt_exp (𝕂 := 𝕜)).comp y (hS y hy).neg
    convert hD.mul hE using 1
    rw [hS' y hy]
    ring
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : 𝕜) r).isPreconnected
    (fun y hy ↦ (hF y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hF y hy).deriv) h0B (mem_ball_zero_iff.2 (by rw [norm_one]; exact hr1))
  have hS1 : ∑' k, g k 1 = LinearMap.traceLogOneAdd (T : E →ₗ[𝕜] E) := by
    simp only [g, one_pow, mul_one, traceLogOneAdd_eq]
  simp only [F, zero_smul, toLinearMap_one, one_smul, toLinearMap_add, hS1] at hconst
  have h0 : ∑' k, g k 0 = 0 := by simp [g]
  rw [h0, neg_zero, exp_zero, exp_neg] at hconst
  rw [toLinearMap_zero, add_zero, map_one, one_mul,
    eq_mul_inv_iff_mul_eq₀ (isUnit_exp _).ne_zero, one_mul] at hconst
  exact hconst

/-! ### Analyticity -/

/-- The power series `Σ_{n ≥ 1} (-1)^{n+1} x^n / n` of `log (1 + x)`, in the algebra of the
operators. -/
private def logSeries : FormalMultilinearSeries 𝕜 (E →L[𝕜] E) (E →L[𝕜] E) :=
  FormalMultilinearSeries.ofScalars (E →L[𝕜] E) fun n ↦ (-1) ^ (n + 1) / n

omit [FiniteDimensional 𝕜 E] in
/-- The series of `log (1 + x)` has a radius of convergence of at least `1`. -/
private theorem one_le_radius_logSeries : 1 ≤ (logSeries (𝕜 := 𝕜) (E := E)).radius := by
  have h := (logSeries (𝕜 := 𝕜) (E := E)).le_radius_of_bound 1 (r := 1) fun n ↦ by
    rw [NNReal.coe_one, one_pow, mul_one]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [logSeries, FormalMultilinearSeries.ofScalars]
    · refine (FormalMultilinearSeries.ofScalars_norm_le _ _ _ hn).trans ?_
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_natCast]
      exact div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)
  simpa using h

/-- The trace of the series of `log (1 + T)` is the series of `tr log (1 + T)`. -/
private theorem hasSum_traceCLM_logSeries {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    HasSum (fun n ↦ traceCLM (logSeries n fun _ ↦ T))
      (LinearMap.traceLogOneAdd (T : E →ₗ[𝕜] E)) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [Finset.range_one, Finset.sum_singleton, logSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, map_smul, smul_eq_mul, CharP.cast_eq_zero,
    div_zero, zero_mul, sub_zero]
  convert hasSum_traceLogOneAdd hT using 1
  funext k
  rw [traceCLM_apply, toLinearMap_pow]
  push_cast
  ring

/-- **`T ↦ tr log (1 + T)` is analytic on the open unit ball** of the operators: it is the trace of
the sum of the power series `Σ_{n ≥ 1} (-1)^{n+1} T^n / n`, of radius at least `1`. -/
theorem analyticOnNhd_traceLogOneAdd :
    AnalyticOnNhd 𝕜 (fun T : E →L[𝕜] E ↦ LinearMap.traceLogOneAdd (T : E →ₗ[𝕜] E))
      (Metric.ball 0 1) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hq := traceCLM.comp_hasFPowerSeriesOnBall
    ((logSeries (𝕜 := 𝕜) (E := E)).hasFPowerSeriesOnBall
      (zero_lt_one.trans_le one_le_radius_logSeries))
  have hmem : ∀ T ∈ Metric.ball (0 : E →L[𝕜] E) 1,
      T ∈ Metric.eball (0 : E →L[𝕜] E) (logSeries (𝕜 := 𝕜) (E := E)).radius := fun T hT ↦ by
    refine Metric.mem_eball.2 (lt_of_lt_of_le ?_ one_le_radius_logSeries)
    rw [edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    exact mem_ball_zero_iff.1 hT
  intro T hT
  refine (hq.analyticAt_of_mem (hmem T hT)).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hT] with S hS
  have h := hq.hasSum (hmem S hS)
  rw [zero_add] at h
  exact h.unique (hasSum_traceCLM_logSeries (mem_ball_zero_iff.1 hS))

/-- `T ↦ tr log (1 + T)` is continuous on the open unit ball of the operators. -/
theorem continuousOn_traceLogOneAdd :
    ContinuousOn (fun T : E →L[𝕜] E ↦ LinearMap.traceLogOneAdd (T : E →ₗ[𝕜] E))
      (Metric.ball 0 1) :=
  analyticOnNhd_traceLogOneAdd.continuousOn

/-! ### `tr log ((1 + A)(1 + B)) = tr log (1 + A) + tr log (1 + B)` -/

omit [FiniteDimensional 𝕜 E] in
/-- The parameters `t` with `‖u + t v‖ < 1` are a convex set. -/
private theorem convex_setOf_norm_add_smul_lt_one (u v : E →L[𝕜] E) :
    Convex ℝ {t : 𝕜 | ‖u + t • v‖ < 1} := fun x hx y hy a b ha hb hab ↦ by
  have e : u + (a • x + b • y) • v = (a : 𝕜) • (u + x • v) + (b : 𝕜) • (u + y • v) := by
    have hab' : (a : 𝕜) + b = 1 := by exact_mod_cast hab
    simp only [RCLike.real_smul_eq_coe_mul, smul_add, add_smul, smul_smul]
    linear_combination (norm := module) (-hab') • u
  simp only [Set.mem_ofPred_eq, e]
  calc _ ≤ a * ‖u + x • v‖ + b * ‖u + y • v‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by assumption)]
    _ < 1 := convex_Iio (1 : ℝ) hx hy ha hb hab

/-- **`tr log ((1 + A)(1 + B)) = tr log (1 + A) + tr log (1 + B)`**, `(1 + A)(1 + B) = 1 + C` with
`C = A + B + A B`, for operators with `‖A‖ < 1`, `‖B‖ < 1` and `‖C‖ < 1`.

The maps `(1 + A)` and `(1 + B)` need not commute.  On the open convex set `U` of the `t` with
`‖t A‖ < 1` and `‖B + t (A + A B)‖ < 1`, which contains `0` and `1`,
`φ(t) = tr log ((1 + t A)(1 + B)) - tr log (1 + t A) - tr log (1 + B)` is holomorphic
(`analyticOnNhd_traceLogOneAdd`) with `e^{φ(t)} = 1`, since `exp tr log (1 + T) = det (1 + T)`
(`exp_traceLogOneAdd`) and the determinant is multiplicative; so `φ' = 0`, and `φ(1) = φ(0) = 0`. -/
theorem traceLogOneAdd_add_add_mul {A B : E →L[𝕜] E} (hA : ‖A‖ < 1) (hB : ‖B‖ < 1)
    (hAB : ‖A + B + A * B‖ < 1) :
    LinearMap.traceLogOneAdd ((A + B + A * B : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      LinearMap.traceLogOneAdd (A : E →ₗ[𝕜] E) + LinearMap.traceLogOneAdd (B : E →ₗ[𝕜] E) := by
  set f : (E →L[𝕜] E) → 𝕜 := fun T ↦ LinearMap.traceLogOneAdd (T : E →ₗ[𝕜] E) with hf
  set X : 𝕜 → E →L[𝕜] E := fun t ↦ B + t • (A + A * B)
  set U : Set 𝕜 := {t | ‖0 + t • A‖ < 1} ∩ {t | ‖B + t • (A + A * B)‖ < 1}
  have hU : IsOpen U := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have hUc : Convex ℝ U :=
    (convex_setOf_norm_add_smul_lt_one _ _).inter (convex_setOf_norm_add_smul_lt_one _ _)
  have htA : ∀ t ∈ U, ‖t • A‖ < 1 := fun t ht ↦ by simpa using ht.1
  have hX : ∀ t ∈ U, ‖X t‖ < 1 := fun t ht ↦ ht.2
  have hfd : ∀ T : E →L[𝕜] E, ‖T‖ < 1 → DifferentiableAt 𝕜 f T := fun T hT ↦
    (analyticOnNhd_traceLogOneAdd T (mem_ball_zero_iff.2 hT)).differentiableAt
  set φ : 𝕜 → 𝕜 := fun t ↦ f (X t) - f (t • A) - f B
  have hφd : ∀ t ∈ U, DifferentiableAt 𝕜 φ t := fun t ht ↦ by
    have hXd : DifferentiableAt 𝕜 X t := by fun_prop
    have hAd : DifferentiableAt 𝕜 (fun t : 𝕜 ↦ t • A) t := by fun_prop
    exact (((hfd _ (hX t ht)).comp t hXd).sub ((hfd _ (htA t ht)).comp t hAd)).sub_const _
  have hexp : ∀ t ∈ U, exp (φ t) = 1 := fun t ht ↦ by
    have e : (1 : E →L[𝕜] E) + X t = (1 + t • A) * (1 + B) := by
      simp only [X, mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc]
      abel
    have hdet : exp (f (X t)) = exp (f (t • A)) * exp (f B) := by
      simp only [hf, exp_traceLogOneAdd (hX t ht), exp_traceLogOneAdd (htA t ht),
        exp_traceLogOneAdd hB, ← toLinearMap_one, ← toLinearMap_add, e, toLinearMap_mul, map_mul]
    have hne : exp (f (t • A)) * exp (f B) ≠ 0 := mul_ne_zero (isUnit_exp _).ne_zero
      (isUnit_exp _).ne_zero
    have h3 : exp (φ t + f (t • A) + f B) = exp (f (X t)) := by
      congr 1
      simp only [φ]
      ring
    rw [exp_add, exp_add, hdet, mul_assoc] at h3
    exact (mul_eq_right₀ hne).1 h3
  have hφ' : ∀ t ∈ U, deriv φ t = 0 := fun t ht ↦ by
    have h1 : HasDerivAt (fun t ↦ exp (φ t)) (exp (φ t) * deriv φ t) t :=
      (hasDerivAt_exp (𝕂 := 𝕜)).comp t (hφd t ht).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ exp (φ t)) 0 t :=
      (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds ht) hexp)
    exact (mul_eq_zero.1 (h1.unique h2)).resolve_left (isUnit_exp _).ne_zero
  have hX1 : X 1 = A + B + A * B := by
    simp only [X, one_smul]
    abel
  have h0 : (0 : 𝕜) ∈ U := ⟨by simp, by simpa using hB⟩
  have h1 : (1 : 𝕜) ∈ U := ⟨by simpa using hA, by
    change ‖X 1‖ < 1
    rwa [hX1]⟩
  have hconst := hU.is_const_of_deriv_eq_zero hUc.isPreconnected
    (fun t ht ↦ (hφd t ht).differentiableWithinAt) hφ' h1 h0
  simp only [φ, X, one_smul, zero_smul, add_zero, hf, toLinearMap_zero,
    LinearMap.traceLogOneAdd_zero, sub_zero, sub_self] at hconst
  rw [show B + (A + A * B) = A + B + A * B by abel] at hconst
  linear_combination hconst

/-- **An operator with `‖T x‖ ≤ ε ‖x‖` for some `ε < 1` has norm less than `1`.** -/
theorem norm_lt_one_of_norm_apply_le {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : F →L[𝕜] F} {ε : ℝ} (hε : ε < 1) (hT : ∀ x, ‖T x‖ ≤ ε * ‖x‖) : ‖T‖ < 1 :=
  (T.opNorm_le_bound (le_max_right ε 0) fun x ↦ (hT x).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))).trans_lt (max_lt hε one_pos)

end ContinuousLinearMap


namespace LinearMap

/-- **`exp (tr log (1 + T)) = det (1 + T)`** for a linear map `T` of a finite-dimensional space
with `‖ι (T x)‖ ≤ ε ‖ι x‖`, `ε < 1`, for an injective linear map `ι` into a normed space
(`ContinuousLinearMap.exp_traceLogOneAdd`, for the norm `‖ι x‖`). -/
theorem exp_traceLogOneAdd_of_norm_comp_le {𝕜 M F : Type*} [RCLike 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [FiniteDimensional 𝕜 M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : M →ₗ[𝕜] F} (hι : Function.Injective ι) (T : M →ₗ[𝕜] M) {ε : ℝ} (hε : ε < 1)
    (hT : ∀ x, ‖ι (T x)‖ ≤ ε * ‖ι x‖) :
    exp (traceLogOneAdd T) = LinearMap.det (1 + T) := by
  let _ : NormedAddCommGroup M := NormedAddCommGroup.induced M F ι hι
  let _ : NormedSpace 𝕜 M := NormedSpace.induced 𝕜 M F ι
  have h := ContinuousLinearMap.exp_traceLogOneAdd
    ((LinearMap.toContinuousLinearMap T).norm_lt_one_of_norm_apply_le hε hT)
  rwa [LinearMap.coe_toContinuousLinearMap] at h

/-- **`tr log ((1 + A)(1 + B)) = tr log (1 + A) + tr log (1 + B)`** for linear maps `A`, `B` of a
finite-dimensional space with `‖ι (A x)‖ ≤ a ‖ι x‖`, `‖ι (B x)‖ ≤ b ‖ι x‖` and
`‖ι ((A + B + A B) x)‖ ≤ c ‖ι x‖`, `a, b, c < 1`, for an injective linear map `ι` into a normed
space (`ContinuousLinearMap.traceLogOneAdd_add_add_mul`, for the norm `‖ι x‖`). -/
theorem traceLogOneAdd_add_add_mul_of_norm_comp_le {𝕜 M F : Type*} [RCLike 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [FiniteDimensional 𝕜 M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : M →ₗ[𝕜] F} (hι : Function.Injective ι) (A B : M →ₗ[𝕜] M) {a b c : ℝ} (ha : a < 1)
    (hb : b < 1) (hc : c < 1) (hA : ∀ x, ‖ι (A x)‖ ≤ a * ‖ι x‖)
    (hB : ∀ x, ‖ι (B x)‖ ≤ b * ‖ι x‖) (hC : ∀ x, ‖ι ((A + B + A * B) x)‖ ≤ c * ‖ι x‖) :
    traceLogOneAdd (A + B + A * B) = traceLogOneAdd A + traceLogOneAdd B := by
  let _ : NormedAddCommGroup M := NormedAddCommGroup.induced M F ι hι
  let _ : NormedSpace 𝕜 M := NormedSpace.induced 𝕜 M F ι
  let A' : M →L[𝕜] M := LinearMap.toContinuousLinearMap A
  let B' : M →L[𝕜] M := LinearMap.toContinuousLinearMap B
  have h := ContinuousLinearMap.traceLogOneAdd_add_add_mul (A := A') (B := B')
    (A'.norm_lt_one_of_norm_apply_le ha hA) (B'.norm_lt_one_of_norm_apply_le hb hB)
    (ContinuousLinearMap.norm_lt_one_of_norm_apply_le hc hC)
  simpa [A', B'] using h

end LinearMap

/-! ### Real linear maps and complex linear extensions -/

namespace LinearMap

/-- **`tr log (1 + T) = log det (1 + T)`** for a real linear map `T` of a finite-dimensional space
with `‖ι (T x)‖ ≤ ε ‖ι x‖`, `ε < 1`, for an injective linear map `ι` into a normed space: the
determinant is `exp (tr log (1 + T)) > 0` (`exp_traceLogOneAdd_of_norm_comp_le`). -/
theorem traceLogOneAdd_eq_log_det_of_norm_comp_le {M F : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : M →ₗ[ℝ] F}
    (hι : Function.Injective ι) (T : M →ₗ[ℝ] M) {ε : ℝ} (hε : ε < 1)
    (hT : ∀ x, ‖ι (T x)‖ ≤ ε * ‖ι x‖) :
    traceLogOneAdd T = Real.log (LinearMap.det (1 + T)) := by
  rw [← exp_traceLogOneAdd_of_norm_comp_le hι T hε hT, ← Real.exp_eq_exp_ℝ, Real.log_exp]

/-- **`tr log (1 + T)` of a complex linear extension is the real `tr log (1 + S)`**: for a real
form `E` of the complex space `V` and a complex linear map `T` which extends the real linear map
`S` of `E` (`T (incl x) = incl (S x)`), the series agree term by term, `Tr_ℂ T^k = Tr_ℝ S^k`
(`LinearMap.trace_eq_ofReal_trace_of_realForm`). -/
theorem traceLogOneAdd_eq_ofReal_of_realForm {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup E] [Module ℝ E] (e : RealForm E V) (T : V →ₗ[ℂ] V)
    (S : E →ₗ[ℝ] E) (hTS : ∀ x, T (e.incl x) = e.incl (S x)) :
    traceLogOneAdd T = ((traceLogOneAdd S : ℝ) : ℂ) := by
  have hpow : ∀ (k : ℕ) (x : E), (T ^ k) (e.incl x) = e.incl ((S ^ k) x) := fun k ↦ by
    induction k with
    | zero => exact fun x ↦ rfl
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, hTS, ih]
  rw [traceLogOneAdd, traceLogOneAdd, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [trace_eq_ofReal_trace_of_realForm e (T ^ (k + 1)) (S ^ (k + 1)) (hpow (k + 1))]
  push_cast
  ring

/-- **`tr log T = 0` for the complex linear extension of a real map of determinant `±1` near the
identity**: for a real form `E` of `V`, a complex linear map `T` which extends the real linear map
`S` of `E`, `‖ι (S x)‖ ≤ ε ‖ι x‖` with `ε < 1` for an injective linear map `ι` into a normed
space, and `|det (1 + S)| = 1` (for instance `1 + S` an isometry), `tr log (1 + T) = 0`: it is
the real number `log det (1 + S)` (`traceLogOneAdd_eq_ofReal_of_realForm`,
`traceLogOneAdd_eq_log_det_of_norm_comp_le`), and `det (1 + S) = 1`, being positive
(an exponential) of modulus `1`. -/
theorem traceLogOneAdd_eq_zero_of_realForm {V E F : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : RealForm E V) (T : V →ₗ[ℂ] V)
    (S : E →ₗ[ℝ] E) (hTS : ∀ x, T (e.incl x) = e.incl (S x)) {ι : E →ₗ[ℝ] F}
    (hι : Function.Injective ι) {ε : ℝ} (hε : ε < 1) (hS : ∀ x, ‖ι (S x)‖ ≤ ε * ‖ι x‖)
    (hdet : |LinearMap.det (1 + S)| = 1) :
    traceLogOneAdd T = 0 := by
  have hpos : 0 < LinearMap.det (1 + S) := by
    rw [← exp_traceLogOneAdd_of_norm_comp_le hι S hε hS, ← Real.exp_eq_exp_ℝ]
    exact Real.exp_pos _
  rw [traceLogOneAdd_eq_ofReal_of_realForm e T S hTS,
    traceLogOneAdd_eq_log_det_of_norm_comp_le hι S hε hS, ← abs_of_pos hpos, hdet, Real.log_one,
    Complex.ofReal_zero]

end LinearMap

/-! ### The bound over `ℂ` -/

namespace LinearMap

variable {M F : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {ι : M →ₗ[ℂ] F}

/-- **`|tr T^k| ≤ d ε^k`** if `‖ι (T x)‖ ≤ ε ‖ι x‖` with `ε ≥ 0`, for an injective linear map `ι`
into a normed space: the eigenvalues of `T^k` have a modulus of at most `ε^k`. -/
theorem norm_trace_pow_le_of_norm_comp_le (T : M →ₗ[ℂ] M) (hι : Function.Injective ι) {ε : ℝ}
    (hε : 0 ≤ ε) (hT : ∀ x, ‖ι (T x)‖ ≤ ε * ‖ι x‖) (k : ℕ) :
    ‖trace ℂ M (T ^ k)‖ ≤ finrank ℂ M * ε ^ k := by
  have hTk : ∀ x, ‖ι ((T ^ k) x - (0 : ℂ) • x)‖ ≤ ε ^ k * ‖ι x‖ := fun x ↦ by
    rw [zero_smul, sub_zero]
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (hT _).trans (mul_le_mul_of_nonneg_left (ih x) hε)
  simpa using norm_algebraMap_trace_le (Ω := ℂ) (T ^ k) fun μ hμ ↦ by
    simpa using (T ^ k).norm_sub_le_of_mem_roots_charpoly hι hTk (by simpa using hμ)

/-- **`|tr log (1 + T)| ≤ d ε / (1 - ε)`** (Core, the proof of `lem:jacobian-factor`(ii)) for a
complex linear map `T` with `‖ι (T x)‖ ≤ ε ‖ι x‖`, `0 ≤ ε < 1`, for an injective linear map `ι`
into a normed space, `d` the dimension: `|tr T^k| ≤ d ε^k`
(`norm_trace_pow_le_of_norm_comp_le`), and `Σ_k ε^k / k = -log (1 - ε) ≤ ε / (1 - ε)`. -/
theorem norm_traceLogOneAdd_le (T : M →ₗ[ℂ] M) (hι : Function.Injective ι) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1) (hT : ∀ x, ‖ι (T x)‖ ≤ ε * ‖ι x‖) :
    ‖traceLogOneAdd T‖ ≤ finrank ℂ M * (ε / (1 - ε)) := by
  have hb := (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hε₀])).mul_left
    (finrank ℂ M : ℝ)
  have hle : ∀ k : ℕ, ‖(-1) ^ k / (k + 1) * trace ℂ M (T ^ (k + 1))‖ ≤
      finrank ℂ M * (ε ^ (k + 1) / (k + 1)) := fun k ↦ by
    have hk : ‖((k : ℂ) + 1)‖ = k + 1 := by
      rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, hk, one_div_mul_eq_div,
      mul_div_assoc']
    exact div_le_div_of_nonneg_right (norm_trace_pow_le_of_norm_comp_le T hι hε₀ hT (k + 1))
      (by positivity)
  refine (tsum_of_norm_bounded hb hle).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h1 : 0 < 1 - ε := by linarith
  have := Real.log_le_sub_one_of_pos (inv_pos.2 h1)
  rw [Real.log_inv] at this
  calc -Real.log (1 - ε) ≤ (1 - ε)⁻¹ - 1 := this
    _ = ε / (1 - ε) := by field_simp; ring

end LinearMap
