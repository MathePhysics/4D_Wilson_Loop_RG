module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates

/-!
# Estimates from single-coordinate bounds on a finite product

## Main statements

* `LinearMap.norm_apply_le_sum_of_single` bounds the image of a vector by the sum of the bounds
  of the images of its coordinates.
* `ContinuousLinearMap.norm_apply_le_mul_sqrt_card_of_single` bounds the image of
  a vector in terms of the Euclidean norm of the coordinate bounds.
* `ContinuousLinearMap.opNorm_le_sum_norm_comp_single` bounds the operator norm
  by the sum of the operator norms of the coordinate restrictions.
* `Convex.norm_image_sub_le_of_norm_fderiv_single_le` gives the mean value estimate
  for a map whose derivative is bounded in each coordinate, and
  `Convex.norm_image_sub_le_of_norm_fderivWithin_single_le` for the derivative within the set.
* `AnalyticOnNhd.norm_fderiv_fderiv_le_of_single` bounds the second derivative
  at the centre of a polydisc.

## Implementation notes

The product carries the sup norm. Its factors may be different normed spaces.
The pointwise bounds can use other norms on the factors, with the comparison
constants included in the bounds.

## References

* Core, `prop:box-denominator`, where the bounds of the coordinates are those of the bonds.
* The mean value inequality in `Mathlib.Analysis.Calculus.MeanValue`.
* Cauchy's estimate `norm_fderiv_le_of_forall_mem_ball_norm_le`.
-/

@[expose] public section

open Metric

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} {F : Type*} {C : ℝ}

/-- Sum bounds for the images of the individual coordinates of a vector, for a linear map which
need not be continuous. -/
theorem LinearMap.norm_apply_le_sum_of_single {R : Type*} [Semiring R]
    [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)] [SeminormedAddCommGroup F] [Module R F]
    (L : (∀ i, E i) →ₗ[R] F) {v : ∀ i, E i} {u : ι → ℝ}
    (h : ∀ i, ‖L (Pi.single i (v i))‖ ≤ u i) : ‖L v‖ ≤ ∑ i, u i := by
  rw [← Finset.univ_sum_single v, map_sum]
  exact norm_sum_le_of_le _ fun i _ ↦ h i

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [∀ i, SeminormedAddCommGroup (E i)]
  [SeminormedAddCommGroup F] [∀ i, NormedSpace 𝕜 (E i)] [NormedSpace 𝕜 F]
  {L : (∀ i, E i) →L[𝕜] F}

/-- Sum bounds for the images of the individual coordinates of a vector. -/
theorem norm_apply_le_sum_of_single {v : ∀ i, E i} {u : ι → ℝ}
    (h : ∀ i, ‖L (Pi.single i (v i))‖ ≤ u i) : ‖L v‖ ≤ ∑ i, u i :=
  L.toLinearMap.norm_apply_le_sum_of_single h

/-- Cauchy–Schwarz bounds the image of a vector by the Euclidean norm of
its coordinate bounds times the square root of the number of coordinates. -/
theorem norm_apply_le_mul_sqrt_card_of_single {v : ∀ i, E i} {u : ι → ℝ}
    (h : ∀ i, ‖L (Pi.single i (v i))‖ ≤ u i) :
    ‖L v‖ ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, u i ^ 2) := by
  refine (norm_apply_le_sum_of_single h).trans ?_
  simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι ↦ 1) u

/-- The sum of the norms of the restrictions to the coordinate spaces bounds
the operator norm for the sup norm on the product. -/
theorem opNorm_le_sum_norm_comp_single (L : (∀ i, E i) →L[𝕜] F) :
    ‖L‖ ≤ ∑ i, ‖L.comp (single 𝕜 E i)‖ := by
  refine L.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [Finset.sum_mul]
  refine norm_apply_le_sum_of_single fun i ↦ ?_
  exact ((L.comp (single 𝕜 E i)).le_opNorm (v i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _))

/-- A uniform bound on the coordinate restrictions costs a factor of the
number of coordinates in the operator norm. -/
theorem opNorm_le_mul_card_of_single (hC : 0 ≤ C)
    (h : ∀ i (w : E i), ‖L (Pi.single i w)‖ ≤ C * ‖w‖) :
    ‖L‖ ≤ C * Fintype.card ι := by
  refine L.opNorm_le_sum_norm_comp_single.trans ?_
  have hi (i : ι) : ‖L.comp (single 𝕜 E i)‖ ≤ C :=
    (L.comp (single 𝕜 E i)).opNorm_le_bound hC (h i)
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hi i

end ContinuousLinearMap

variable [∀ i, NormedAddCommGroup (E i)] [NormedAddCommGroup F]

namespace Convex

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [∀ i, NormedSpace 𝕜 (E i)] [NormedSpace 𝕜 F] [∀ i, NormedSpace ℝ (E i)]
  {s : Set (∀ i, E i)} {f : (∀ i, E i) → F} {u v : ∀ i, E i}

/-- The mean value inequality from coordinate bounds on the derivative within
a convex set. -/
theorem norm_image_sub_le_of_norm_fderivWithin_single_le (hs : Convex ℝ s)
    (hf : DifferentiableOn 𝕜 f s) (hC : 0 ≤ C)
    (h : ∀ y ∈ s, ∀ i (w : E i), ‖fderivWithin 𝕜 f s y (Pi.single i w)‖ ≤ C * ‖w‖)
    (hu : u ∈ s) (hv : v ∈ s) :
    ‖f v - f u‖ ≤ C * Fintype.card ι * ‖v - u‖ :=
  hs.norm_image_sub_le_of_norm_fderivWithin_le hf
    (fun y hy ↦ ContinuousLinearMap.opNorm_le_mul_card_of_single hC (h y hy)) hu hv

/-- The mean value inequality from coordinate bounds on the derivative at
each point of a convex set. -/
theorem norm_image_sub_le_of_norm_fderiv_single_le (hs : Convex ℝ s)
    (hf : ∀ y ∈ s, DifferentiableAt 𝕜 f y) (hC : 0 ≤ C)
    (h : ∀ y ∈ s, ∀ i (w : E i), ‖fderiv 𝕜 f y (Pi.single i w)‖ ≤ C * ‖w‖)
    (hu : u ∈ s) (hv : v ∈ s) :
    ‖f v - f u‖ ≤ C * Fintype.card ι * ‖v - u‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le hf
    (fun y hy ↦ ContinuousLinearMap.opNorm_le_mul_card_of_single hC (h y hy)) hu hv

end Convex

/-- Cauchy's estimate for the second derivative at the centre of a polydisc
from bounds on the first derivative in each coordinate. Compare
`AnalyticOnNhd.norm_fderiv_fderiv_le_of_ball`, which assumes a bound on the map itself. -/
theorem AnalyticOnNhd.norm_fderiv_fderiv_le_of_single
    [∀ i, NormedSpace ℂ (E i)] [NormedSpace ℂ F]
    {f : (∀ i, E i) → F} {x : ∀ i, E i} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball x r)) (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ y ∈ ball x r, ∀ i (w : E i), ‖fderiv ℂ f y (Pi.single i w)‖ ≤ C * ‖w‖) :
    ‖fderiv ℂ (fderiv ℂ f) x‖ ≤ C * Fintype.card ι / r :=
  norm_fderiv_le_of_forall_mem_ball_norm_le hr
    (hf.fderiv_of_isOpen isOpen_ball).differentiableOn
    (fun y hy ↦ ContinuousLinearMap.opNorm_le_mul_card_of_single hC (h y hy))
