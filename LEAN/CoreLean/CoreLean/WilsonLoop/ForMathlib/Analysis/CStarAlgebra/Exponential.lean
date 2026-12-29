module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The distance from `1` of the exponential of a skew-adjoint element

If `t ↦ e^{td}` is a unitary one-parameter group on `[0, 1]`, then `‖e^d - 1‖ ≤ ‖d‖`: the
derivative `e^{td} d` has norm `‖d‖`.  In particular `‖e^d - 1‖ ≤ ‖d‖` for skew-adjoint `d` in
a C⋆-algebra.  For a self-adjoint `a` with `‖a‖ ≤ π` the distance is exactly
`‖e^{ia} - 1‖ = 2 sin (‖a‖ / 2)`.  Conversely the distance controls the generator: if
`‖e^{td} - 1‖ < 2` for `0 < t < δ`, then `‖d‖ ≤ π/δ`.

## Main results

* `norm_exp_sub_one_le_of_forall_mem_unitary`: `‖e^d - 1‖ ≤ ‖d‖` if `e^{td}` is unitary for
  `t ∈ [0, 1]`.
* `mem_skewAdjoint_of_forall_exp_smul_mem_unitary`, `forall_exp_smul_mem_unitary_iff`: the
  generator `d` of a unitary one-parameter group `t ↦ e^{td}` is skew-adjoint, and conversely.
* `NormedSpace.norm_exp_sub_one_le_of_mem_skewAdjoint`: `‖e^d - 1‖ ≤ ‖d‖` for skew-adjoint `d`.
* `selfAdjoint.coe_expUnitary_smul_one`: the exponential unitary of `θ • 1` is the scalar
  `e^{iθ}`.
* `IsSelfAdjoint.norm_exp_I_smul_sub_one`: `‖e^{ia} - 1‖ = 2 sin (‖a‖/2)` for self-adjoint `a`
  with `‖a‖ ≤ π`, from Mathlib's `selfAdjoint.norm_sq_expUnitary_sub_one`.
* `norm_le_pi_div_of_forall_norm_exp_smul_sub_one_lt`: if `d` is skew-adjoint and
  `‖e^{td} - 1‖ < 2` for `0 < t < δ`, then `‖d‖ ≤ π/δ`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/CStarAlgebra/Unitary/Connected.lean`.
-/

@[expose] public section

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

section SkewAdjoint

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [ContinuousStar A] [StarModule ℝ A]

/-- If `e^{td}` is unitary for every real `t`, then `d` is skew-adjoint: the derivative at `0` of
`e^{td^*} e^{td} = 1` is `d^* + d = 0`. -/
theorem mem_skewAdjoint_of_forall_exp_smul_mem_unitary {d : A}
    (h : ∀ t : ℝ, NormedSpace.exp (t • d) ∈ unitary A) : d ∈ skewAdjoint A := by
  have hc : (fun t : ℝ ↦ NormedSpace.exp (t • star d) * NormedSpace.exp (t • d)) = fun _ ↦ 1 :=
    funext fun t ↦ by
      have hu := Unitary.star_mul_self_of_mem (h t)
      rwa [NormedSpace.star_exp, star_smul, star_trivial] at hu
  have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (star d) 0).mul
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) d 0)
  rw [Pi.mul_def, hc] at hd
  simpa [skewAdjoint.mem_iff, eq_neg_iff_add_eq_zero] using
    ((hasDerivAt_const (0 : ℝ) 1).unique hd).symm

/-- `t ↦ e^{td}` is a unitary one-parameter group if and only if `d` is skew-adjoint.  The
direction `⇐` is Mathlib's `NormedSpace.exp_mem_unitary_of_mem_skewAdjoint`. -/
theorem forall_exp_smul_mem_unitary_iff {d : A} :
    (∀ t : ℝ, NormedSpace.exp (t • d) ∈ unitary A) ↔ d ∈ skewAdjoint A := by
  refine ⟨mem_skewAdjoint_of_forall_exp_smul_mem_unitary, fun hd t ↦ ?_⟩
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t hd)

end SkewAdjoint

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

/-- A bound on the generator of a unitary one-parameter group by its modulus of continuity: if
`d` is skew-adjoint and `‖e^{td} - 1‖ < 2` for `0 < t < δ`, then `‖d‖ ≤ π/δ`.  Indeed
`‖e^{td} - 1‖ = 2 sin (t ‖d‖ / 2)` as long as `t ‖d‖ ≤ π`, which is `2` at `t = π/‖d‖`. -/
theorem norm_le_pi_div_of_forall_norm_exp_smul_sub_one_lt {A : Type*} [CStarAlgebra A] {d : A}
    (hd : d ∈ skewAdjoint A) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t ∈ Set.Ioo 0 δ, ‖NormedSpace.exp (t • d) - 1‖ < 2) : ‖d‖ ≤ Real.pi / δ := by
  by_contra! hlt
  have hpos : 0 < ‖d‖ := (div_pos Real.pi_pos hδ).trans hlt
  set a := -(I • d)
  have ha : IsSelfAdjoint a := (Complex.isSelfAdjoint_I_smul_iff_mem_skewAdjoint.2 hd).neg
  have hda : d = I • a := by simp [a, smul_smul]
  have hna : ‖a‖ = ‖d‖ := by simp [a, norm_smul]
  set t := Real.pi / ‖d‖
  have ht : t ∈ Set.Ioo 0 δ :=
    ⟨div_pos Real.pi_pos hpos, (div_lt_iff₀ hpos).2 (by rwa [div_lt_iff₀ hδ, mul_comm] at hlt)⟩
  have hta : ‖t • a‖ = Real.pi := by
    rw [norm_smul, hna, Real.norm_eq_abs, abs_of_pos ht.1, div_mul_cancel₀ _ hpos.ne']
  have e := IsSelfAdjoint.norm_exp_I_smul_sub_one ((IsSelfAdjoint.all t).smul ha) hta.le
  rw [hta, smul_comm, ← hda, Real.sin_pi_div_two, mul_one] at e
  exact (h t ht).ne e
