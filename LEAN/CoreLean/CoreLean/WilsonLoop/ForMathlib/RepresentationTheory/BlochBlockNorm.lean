import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.LogDet
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian

/-!
# Norms of the blocks, and the Hessian of `log det` of a block

Let `ρ` be a real representation of a finite abelian group `H` (the translations of a torus) on a
finite-dimensional real inner product space `V`, and `ψ₀` a character of `H`.  The block
`X_j = ι_j^* X ι_j` of an operator `X` on the real Bloch block of `j`
(`Representation.blochBlockMapL`) is the compression `P_j X ι_j` by the orthogonal projection
(`Representation.blochBlockMapL_apply`), so it is no larger than `X`, a lower bound
`c ‖v‖² ≤ ⟪v, X v⟫` passes to it, and then its inverse has norm at most `c⁻¹`
(`ContinuousLinearMap.norm_orthogonalProjectionOnto_comp_comp_subtypeL_le`,
`ContinuousLinearMap.norm_ringInverse_orthogonalProjectionOnto_comp_comp_subtypeL_le`).

With these, the second derivative of `x ↦ log det A(x)_j` is bounded by the dimension of the block
times the norms of the inverse of the block and of the first two derivatives of `A`
(`norm_fderiv_fderiv_log_det_comp_le`), and so is that of the logarithm of the Gaussian integral
of the block, `(dim X_j / 2) log 2π - ½ log det A(x)_j`.  This is the estimate of Supplement
`S-prop:one-loop-window`, Step 2, for the block of the cosets `ℤp`: its polarisation is at most a
constant times the number of the fibres when the blocks have bounded inverses and bounded first two
derivatives, uniformly in the torus.

## Main statements

* `Representation.blochBlockMapL_apply`: the block is the compression `P_j X ι_j`.
* `Representation.norm_blochBlockMapL_apply_le`, `Representation.norm_blochBlockMapL_le_one`: the
  block of `X` has norm at most `‖X‖`.
* `Representation.isUnit_blochBlockMapL_of_forall_mul_sq_le_inner`,
  `Representation.norm_ringInverse_blochBlockMapL_le`: the block of a coercive operator is
  invertible, with an inverse of norm at most `c⁻¹`; the operator need not commute with `T_p`.
* `Representation.norm_fderiv_fderiv_log_det_blochBlockMapL_le`: **the bound of the second
  derivative of `log det` of a block**.
* `Representation.norm_fderiv_fderiv_log_blochGaussianIntegral_le`: the same bound, halved, for
  the logarithm of the Gaussian integral of a family of positive blocks.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:one-loop-window` (Step 2), `S-lem:coercive-step`.
-/

open Filter Module
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Representation

variable {H V E : Type*} [AddCommGroup H] [Fintype H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ : Representation ℝ (Multiplicative H) V} {ψ₀ : AddChar H ℂ}
  {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}

/-- The block of `X` at a vector of the block is the orthogonal projection of `X x`. -/
@[simp]
theorem blochBlockMapL_apply_apply (X : V →L[ℝ] V) (x : ρ.blochBlock ψ₀ j) :
    ρ.blochBlockMapL ψ₀ j X x = (ρ.blochBlock ψ₀ j).subtype.adjoint (X x) :=
  rfl

/-- **The block of an operator is its compression `P_j X ι_j`** by the orthogonal projection onto
the block (`Submodule.adjoint_subtype`). -/
theorem blochBlockMapL_apply (X : V →L[ℝ] V) :
    ρ.blochBlockMapL ψ₀ j X =
      (ρ.blochBlock ψ₀ j).orthogonalProjectionOnto ∘L X ∘L (ρ.blochBlock ψ₀ j).subtypeL := by
  ext1 x
  rw [blochBlockMapL_apply_apply, Submodule.adjoint_subtype]
  rfl

variable (ρ ψ₀ j) in
/-- **The block of an operator has norm at most that of the operator**: it is a compression
(`ContinuousLinearMap.norm_orthogonalProjectionOnto_comp_comp_subtypeL_le`). -/
theorem norm_blochBlockMapL_apply_le (X : V →L[ℝ] V) : ‖ρ.blochBlockMapL ψ₀ j X‖ ≤ ‖X‖ := by
  rw [blochBlockMapL_apply]
  exact ContinuousLinearMap.norm_orthogonalProjectionOnto_comp_comp_subtypeL_le _ X

variable (ρ ψ₀ j) in
/-- **The map of the blocks has norm at most `1`** (`norm_blochBlockMapL_apply_le`). -/
theorem norm_blochBlockMapL_le_one : ‖ρ.blochBlockMapL ψ₀ j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ by
    simpa using norm_blochBlockMapL_apply_le ρ ψ₀ j X

variable {X : V →L[ℝ] V} {c : ℝ}

/-- **The block of a coercive operator is invertible**: `c ‖v‖² ≤ ⟪v, X v⟫` with `c > 0`
(`ContinuousLinearMap.isUnit_orthogonalProjectionOnto_comp_comp_subtypeL`).  The operator need not
commute with `T_p`. -/
theorem isUnit_blochBlockMapL_of_forall_mul_sq_le_inner (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, X v⟫) : IsUnit (ρ.blochBlockMapL ψ₀ j X) := by
  rw [blochBlockMapL_apply]
  exact ContinuousLinearMap.isUnit_orthogonalProjectionOnto_comp_comp_subtypeL hc h

/-- **The inverse of the block of a coercive operator has norm at most `c⁻¹`** (the inequality in
the proof of Supplement `S-lem:coercive-step`, on a block): `c ‖v‖² ≤ ⟪v, X v⟫` with `c > 0`
(`ContinuousLinearMap.norm_ringInverse_orthogonalProjectionOnto_comp_comp_subtypeL_le`).  The
operator need not commute with `T_p`. -/
theorem norm_ringInverse_blochBlockMapL_le (hc : 0 < c) (h : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, X v⟫) :
    ‖Ring.inverse (ρ.blochBlockMapL ψ₀ j X)‖ ≤ c⁻¹ := by
  rw [blochBlockMapL_apply]
  exact ContinuousLinearMap.norm_ringInverse_orthogonalProjectionOnto_comp_comp_subtypeL_le hc h

/-- **The second derivative of `log det` of a block** (Supplement `S-prop:one-loop-window`,
Step 2): for a family `A` of operators of class `C²` at `x₀` whose block `a_j = A(x₀)_j` is
invertible, `‖D² log det A(x)_j‖ ≤ dim X_j (‖a_j⁻¹‖ ‖D²A‖ + ‖a_j⁻¹‖² ‖DA‖²)` at `x₀`
(`norm_fderiv_fderiv_log_det_comp_le`, the map of the blocks having norm at most `1`). -/
theorem norm_fderiv_fderiv_log_det_blochBlockMapL_le {A : E → V →L[ℝ] V} {x₀ : E}
    (hA : ContDiffAt ℝ 2 A x₀) (hu : IsUnit (ρ.blochBlockMapL ψ₀ j (A x₀))) :
    ‖fderiv ℝ (fderiv ℝ fun x ↦
        Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A x : V →ₗ[ℝ] V) j))) x₀‖ ≤
      finrank ℝ (ρ.blochBlock ψ₀ j) *
        (‖Ring.inverse (ρ.blochBlockMapL ψ₀ j (A x₀))‖ * ‖fderiv ℝ (fderiv ℝ A) x₀‖ +
          ‖Ring.inverse (ρ.blochBlockMapL ψ₀ j (A x₀))‖ ^ 2 * ‖fderiv ℝ A x₀‖ ^ 2) := by
  have h := norm_fderiv_fderiv_log_det_comp_le (ρ.blochBlockMapL ψ₀ j) hA hu
  simp only [toLinearMap_blochBlockMapL_apply] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _))
  · exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (norm_blochBlockMapL_le_one ρ ψ₀ j)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (norm_blochBlockMapL_le_one ρ ψ₀ j)) 2)
      (by positivity)

/-- **The second derivative of the logarithm of the Gaussian integral of a block** (Supplement
`S-prop:one-loop-window`, Step 2, the factors `Z^{(j)}`): for a family `A` of operators of class
`C²` at `x₀` whose blocks are positive near `x₀` (e.g. a family of positive operators,
`isPositive_blochBlockMap`) and whose block `a_j = A(x₀)_j` is invertible,
`‖D² log ∫_{X_j} e^{-⟨x, A(x) x⟩/2}‖ ≤ ½ dim X_j (‖a_j⁻¹‖ ‖D²A‖ + ‖a_j⁻¹‖² ‖DA‖²)` at `x₀`.  Near
`x₀` the blocks are invertible, and the logarithm is `(dim X_j / 2) log 2π - ½ log det A(x)_j`
(`log_blochGaussianIntegral_eq_of_isUnit`, `norm_fderiv_fderiv_log_det_blochBlockMapL_le`). -/
theorem norm_fderiv_fderiv_log_blochGaussianIntegral_le [MeasurableSpace V] [BorelSpace V]
    {A : E → V →L[ℝ] V} {x₀ : E} (hA : ContDiffAt ℝ 2 A x₀)
    (hpos : ∀ᶠ x in 𝓝 x₀, (blochBlockMap ρ ρ ψ₀ (A x : V →ₗ[ℝ] V) j).IsPositive)
    (hu : IsUnit (ρ.blochBlockMapL ψ₀ j (A x₀))) :
    ‖fderiv ℝ (fderiv ℝ fun x ↦
        Real.log (blochGaussianIntegral ρ ψ₀ (A x : V →ₗ[ℝ] V) j)) x₀‖ ≤
      2⁻¹ * (finrank ℝ (ρ.blochBlock ψ₀ j) *
        (‖Ring.inverse (ρ.blochBlockMapL ψ₀ j (A x₀))‖ * ‖fderiv ℝ (fderiv ℝ A) x₀‖ +
          ‖Ring.inverse (ρ.blochBlockMapL ψ₀ j (A x₀))‖ ^ 2 * ‖fderiv ℝ A x₀‖ ^ 2)) := by
  set f := fun x ↦ Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A x : V →ₗ[ℝ] V) j))
  -- near `x₀` the blocks are invertible, the invertible operators being open
  have hunit : ∀ᶠ x in 𝓝 x₀, IsUnit (ρ.blochBlockMapL ψ₀ j (A x)) :=
    ((ρ.blochBlockMapL ψ₀ j).continuous.continuousAt.comp hA.continuousAt).preimage_mem_nhds
      (Units.isOpen.mem_nhds hu)
  have heq : (fun x ↦ Real.log (blochGaussianIntegral ρ ψ₀ (A x : V →ₗ[ℝ] V) j)) =ᶠ[𝓝 x₀]
      fun x ↦ (finrank ℝ (ρ.blochBlock ψ₀ j) : ℝ) / 2 * Real.log (2 * Real.pi) -
        ((2⁻¹ : ℝ) • f) x := by
    filter_upwards [hpos, hunit] with x hx hux
    exact log_blochGaussianIntegral_eq_of_isUnit hx
      (hux.map ContinuousLinearMap.toLinearMapRingHom)
  have h₁ : fderiv ℝ (fun x ↦ (finrank ℝ (ρ.blochBlock ψ₀ j) : ℝ) / 2 * Real.log (2 * Real.pi) -
      ((2⁻¹ : ℝ) • f) x) = -((2⁻¹ : ℝ) • fderiv ℝ f) := by
    ext1 x
    rw [fderiv_const_sub, fderiv_const_smul_field]
    rfl
  rw [heq.fderiv.fderiv_eq, h₁, fderiv_neg, fderiv_const_smul_field, norm_neg, Pi.smul_apply,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_two]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_log_det_blochBlockMapL_le hA hu)
    (by norm_num)

end Representation
