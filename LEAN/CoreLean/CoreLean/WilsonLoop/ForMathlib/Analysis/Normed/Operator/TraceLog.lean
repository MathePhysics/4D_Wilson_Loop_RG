import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.MatrixExponential
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Charpoly

/-!
# The trace of the logarithm of `1 + T`, by its series

For a linear map `T` of a finite-dimensional space over `ℝ` or `ℂ`, the trace of the logarithm of
`1 + T` given by its series is

`tr log (1 + T) = Σ_{k ≥ 1} (-1)^{k-1} tr (T^k) / k`.

This file defines this number (`LinearMap.traceLogOneAdd`) and proves, for `‖T‖ < 1`, the identity
`exp (tr log (1 + T)) = det (1 + T)` and, over `ℂ`, the bound `|tr log (1 + T)| ≤ d ‖T‖/(1 - ‖T‖)`,
`d` the dimension.

## Main definitions

* `LinearMap.traceLogOneAdd T`: `Σ_{k ≥ 0} (-1)^k tr (T^{k+1}) / (k + 1)`, a total definition
  (the sum is `0` where it does not converge).

## Main statements

* `LinearMap.traceLogOneAdd_zero`, `LinearMap.traceLogOneAdd_conj`: `tr log 1 = 0`, and the
  invariance under a linear equivalence.
* `ContinuousLinearMap.hasSum_traceLogOneAdd`: the series converges for `‖T‖ < 1`.
* `ContinuousLinearMap.exp_traceLogOneAdd`: **`exp (tr log (1 + T)) = det (1 + T)`** for
  `‖T‖ < 1`.
* `LinearMap.norm_traceLogOneAdd_le`: over `ℂ`, `|tr log (1 + T)| ≤ d ε/(1 - ε)` if
  `‖ι (T x)‖ ≤ ε ‖ι x‖` with `ε < 1`, for an injective linear map `ι` into a normed space.

## Implementation notes

* **The identity.**  `D(t) = det (1 + t T)` and `S(t) = tr log (1 + t T)` satisfy
  `D' = D tr ((1 + t T)⁻¹ T)` (Jacobi's formula, `Matrix.hasDerivAt_det_one_add_smul`, at
  `1 + s T = (1 + t T)(1 + (s - t)(1 + t T)⁻¹ T)`) and `S' = Σ_k (-t)^k tr (T^{k+1}) =
  tr ((1 + t T)⁻¹ T)` (the geometric series of `(1 + t T)⁻¹`), so that `D e^{-S}` is constant on a
  disc around `[0, 1]`, where it is `1` at `0`.
* **The norms.**  The convergence uses only that the trace is a continuous linear form on the
  operators; the bound `|tr T^k| ≤ d ‖T‖^k` of the eigenvalues
  (`LinearMap.norm_algebraMap_trace_le`) gives the sharp constant `d` over `ℂ`.  As in
  `Mathlib.Analysis.Normed.Operator.Charpoly`'s companions here, the norm of the bound is read
  through an injective linear map `ι`, so that a subspace (`𝔤^c ⊆ M_N(ℂ)`) is measured in the norm
  of the ambient space.

A Mathlib candidate, next to `Matrix.det_exp`.

## References

* Core `lem:jacobian-factor`(i), (ii): `𝗓_c = -tr log (I + E_c)` with the logarithm given by its
  series, `exp tr log (I + T) = det (I + T)` and `|tr log (I + T)| ≤ d ‖T‖/(1 - ‖T‖)`.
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
  let T' : M →L[𝕜] M := LinearMap.toContinuousLinearMap T
  have hT' : ‖T'‖ < 1 := by
    refine (T'.opNorm_le_bound (le_max_right ε 0) fun x ↦ ?_).trans_lt (max_lt hε one_pos)
    exact (hT x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (ι x)))
  have h := ContinuousLinearMap.exp_traceLogOneAdd hT'
  rwa [LinearMap.coe_toContinuousLinearMap] at h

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
