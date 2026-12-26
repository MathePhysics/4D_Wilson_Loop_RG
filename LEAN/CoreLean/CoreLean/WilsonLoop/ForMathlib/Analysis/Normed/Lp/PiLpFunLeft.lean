module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ExtendByZero
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The pull-back of the `ℓ²` functions along a map

Along a map `φ : Y' → Y` the functions pull back, `f ↦ f ∘ φ` (`LinearMap.funLeft`,
`ContinuousLinearMap.funLeft`); on the `ℓ²` functions this is `PiLp.funLeftL 𝕜 E φ`.  If at most
`ν` points have the same image, its norm is at most `√ν` (`PiLp.norm_funLeftL_le`).

## Main definitions

* `PiLp.funLeftL 𝕜 E φ`: the pull-back of the `ℓ²` functions.

## Main statements

* `PiLp.norm_funLeftL_le`: `‖f ∘ φ‖ ≤ √ν ‖f‖` if the fibres of `φ` have at most `ν` points.
-/

@[expose] public section

noncomputable section

namespace PiLp

variable {𝕜 E Y Y' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (φ : Y' → Y)

variable (𝕜 E) in
/-- **The pull-back of the `ℓ²` functions along a map** `φ`: `f ↦ f ∘ φ`. -/
def funLeftL : PiLp 2 (fun _ : Y ↦ E) →L[𝕜] PiLp 2 fun _ : Y' ↦ E :=
  (PiLp.continuousLinearEquiv 2 𝕜 fun _ : Y' ↦ E).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.funLeft 𝕜 E φ ∘L
      (PiLp.continuousLinearEquiv 2 𝕜 fun _ : Y ↦ E).toContinuousLinearMap

@[simp]
theorem funLeftL_apply (f : PiLp 2 fun _ : Y ↦ E) (y : Y') : funLeftL 𝕜 E φ f y = f (φ y) :=
  rfl

variable {φ} [Fintype Y] [Fintype Y']

/-- The pull-back along a map with at most `ν` points in a fibre has the norm at most `√ν`. -/
theorem norm_funLeftL_le [DecidableEq Y] {ν : ℕ}
    (hφ : ∀ y, (Finset.univ.filter fun y' ↦ φ y' = y).card ≤ ν) :
    ‖funLeftL 𝕜 E φ‖ ≤ √ν := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Nat.cast_nonneg _), Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ ‖f y‖ ^ 2) fun y' hy ↦ by
    rw [funLeftL_apply, (Finset.mem_filter.1 hy).2], Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hφ y) (by positivity)

end PiLp
