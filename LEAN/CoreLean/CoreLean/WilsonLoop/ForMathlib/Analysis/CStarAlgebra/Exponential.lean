import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The distance from `1` of the exponential of a skew-adjoint element

If `t ↦ e^{td}` is a unitary one-parameter group on `[0, 1]`, then `‖e^d - 1‖ ≤ ‖d‖`: the
derivative `e^{td} d` has norm `‖d‖`.  In particular `‖e^d - 1‖ ≤ ‖d‖` for skew-adjoint `d` in
a C⋆-algebra.  For a self-adjoint `a` with `‖a‖ ≤ π` the distance is exactly
`‖e^{ia} - 1‖ = 2 sin (‖a‖ / 2)`.

## Main results

* `norm_exp_sub_one_le_of_forall_mem_unitary`: `‖e^d - 1‖ ≤ ‖d‖` if `e^{td}` is unitary for
  `t ∈ [0, 1]`.
* `NormedSpace.norm_exp_sub_one_le_of_mem_skewAdjoint`: `‖e^d - 1‖ ≤ ‖d‖` for skew-adjoint `d`.
* `selfAdjoint.coe_expUnitary_smul_one`: the exponential unitary of `θ • 1` is the scalar
  `e^{iθ}`.
* `IsSelfAdjoint.norm_exp_I_smul_sub_one`: `‖e^{ia} - 1‖ = 2 sin (‖a‖/2)` for self-adjoint `a`
  with `‖a‖ ≤ π`, from Mathlib's `selfAdjoint.norm_sq_expUnitary_sub_one`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/CStarAlgebra/Unitary/Connected.lean`.
-/

open Complex

section Unitary

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [CStarRing A]

/-- If `e^{td}` is unitary for `t ∈ [0, 1]`, then `‖e^d - 1‖ ≤ ‖d‖`: the derivative `e^{td} d`
of `t ↦ e^{td}` has norm `‖d‖` there. -/
theorem norm_exp_sub_one_le_of_forall_mem_unitary {d : A}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, NormedSpace.exp (t • d) ∈ unitary A) :
    ‖NormedSpace.exp d - 1‖ ≤ ‖d‖ := by
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1) (C := ‖d‖)
    (f := fun t : ℝ ↦ NormedSpace.exp (t • d)) (f' := fun t ↦ NormedSpace.exp (t • d) * d)
    (fun t _ ↦ (hasDerivAt_exp_smul_const (𝕂 := ℝ) d t).hasDerivWithinAt)
    (fun t ht ↦ (CStarRing.norm_mem_unitary_mul d (h t (Set.Ico_subset_Icc_self ht))).le)
    1 (Set.right_mem_Icc.2 zero_le_one)
  simpa using hmv

end Unitary

/-- `‖e^d - 1‖ ≤ ‖d‖` for a skew-adjoint `d` in a C⋆-algebra. -/
theorem NormedSpace.norm_exp_sub_one_le_of_mem_skewAdjoint {A : Type*} [CStarAlgebra A] {d : A}
    (hd : d ∈ skewAdjoint A) : ‖NormedSpace.exp d - 1‖ ≤ ‖d‖ :=
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  norm_exp_sub_one_le_of_forall_mem_unitary fun t _ ↦
    exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t hd)

/-- The exponential unitary of a real multiple of `1` is the scalar `e^{iθ}`. -/
theorem selfAdjoint.coe_expUnitary_smul_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] (θ : ℝ) :
    (selfAdjoint.expUnitary (θ • (1 : selfAdjoint A)) : A) = algebraMap ℂ A (exp (θ * I)) := by
  rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, selfAdjoint.val_one,
    ← algebraMap_smul ℂ θ (1 : A), smul_smul, Algebra.smul_def, mul_one, exp_eq_exp_ℂ,
    NormedSpace.algebraMap_exp_comm, mul_comm I, Complex.coe_algebraMap]

namespace IsSelfAdjoint

variable {A : Type*} [CStarAlgebra A] {a : A}

/-- `‖e^{ia} - 1‖ = 2 sin (‖a‖/2)` for a self-adjoint `a` with `‖a‖ ≤ π`. -/
theorem norm_exp_I_smul_sub_one (ha : IsSelfAdjoint a) (hπ : ‖a‖ ≤ Real.pi) :
    ‖NormedSpace.exp (I • a) - 1‖ = 2 * Real.sin (‖a‖ / 2) := by
  have h := selfAdjoint.norm_sq_expUnitary_sub_one (x := ⟨a, ha⟩) hπ
  simp only [selfAdjoint.expUnitary_coe] at h
  have hs : 0 ≤ Real.sin (‖a‖ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), h]
  have hc := Real.cos_two_mul (‖a‖ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc
  change 2 * (1 - Real.cos ‖a‖) = _
  nlinarith [Real.sin_sq_add_cos_sq (‖a‖ / 2)]

end IsSelfAdjoint
