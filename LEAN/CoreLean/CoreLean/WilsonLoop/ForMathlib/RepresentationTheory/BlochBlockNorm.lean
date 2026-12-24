module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.LogDet
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian

@[expose] public section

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
* `Representation.contDiffAt_log_det_blochBlockMap`,
  `Representation.contDiffAt_log_blochGaussianIntegral`: `log det` of the blocks and the logarithm
  of their Gaussian integrals are as regular as the family, where the block is invertible;
  `Representation.log_blochGaussianIntegral_eventuallyEq`: near such a point the second is
  `(dim X_j / 2) log 2π - ½ log det A(x)_j`.
* `Representation.norm_fderiv_fderiv_log_det_blochBlockMapL_le`: **the bound of the second
  derivative of `log det` of a block**.
* `Representation.norm_fderiv_fderiv_log_blochGaussianIntegral_le`: the same bound, halved, for
  the logarithm of the Gaussian integral of a family of positive blocks.
* `Representation.norm_fderiv_fderiv_log_det_blochBlockMapL_le_of_coercive`,
  `Representation.norm_fderiv_fderiv_log_blochGaussianIntegral_le_of_coercive`: the two bounds for
  a family which is coercive at the point, `dim X_j (c⁻¹ C + c⁻² C²)` and half of it.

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

/-- **`log det` of the blocks of a family of class `Cⁿ` is of class `Cⁿ`** where the block is
invertible (`ContDiffAt.log_det`). -/
theorem contDiffAt_log_det_blochBlockMap {n : WithTop ℕ∞} {A : E → V →L[ℝ] V} {x₀ : E}
    (hA : ContDiffAt ℝ n A x₀) (hu : IsUnit (ρ.blochBlockMapL ψ₀ j (A x₀))) :
    ContDiffAt ℝ n
      (fun x ↦ Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A x : V →ₗ[ℝ] V) j))) x₀ := by
  simpa only [Function.comp_apply, toLinearMap_blochBlockMapL_apply] using
    ((ρ.blochBlockMapL ψ₀ j).contDiff.contDiffAt.comp x₀ hA).log_det hu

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

omit [NormedSpace ℝ E] in
/-- **Near a point where the block is invertible, the logarithm of the Gaussian integral of the
block is `(dim X_j / 2) log 2π - ½ log det A(x)_j`**, for a continuous family `A` of operators
whose blocks are positive near `x₀` (`log_blochGaussianIntegral_eq_of_isUnit`): the invertible
operators are open. -/
theorem log_blochGaussianIntegral_eventuallyEq [MeasurableSpace V] [BorelSpace V]
    {A : E → V →L[ℝ] V} {x₀ : E} (hA : ContinuousAt A x₀)
    (hpos : ∀ᶠ x in 𝓝 x₀, (blochBlockMap ρ ρ ψ₀ (A x : V →ₗ[ℝ] V) j).IsPositive)
    (hu : IsUnit (ρ.blochBlockMapL ψ₀ j (A x₀))) :
    (fun x ↦ Real.log (blochGaussianIntegral ρ ψ₀ (A x : V →ₗ[ℝ] V) j)) =ᶠ[𝓝 x₀]
      fun x ↦ (finrank ℝ (ρ.blochBlock ψ₀ j) : ℝ) / 2 * Real.log (2 * Real.pi) -
        2⁻¹ * Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A x : V →ₗ[ℝ] V) j)) := by
  have hunit : ∀ᶠ x in 𝓝 x₀, IsUnit (ρ.blochBlockMapL ψ₀ j (A x)) :=
    ((ρ.blochBlockMapL ψ₀ j).continuous.continuousAt.comp hA).preimage_mem_nhds
      (Units.isOpen.mem_nhds hu)
  filter_upwards [hpos, hunit] with x hx hux
  exact log_blochGaussianIntegral_eq_of_isUnit hx (hux.map ContinuousLinearMap.toLinearMapRingHom)

/-- **The logarithm of the Gaussian integral of the blocks of a family of class `Cⁿ` is of class
`Cⁿ`** where the blocks are positive and the block is invertible
(`log_blochGaussianIntegral_eventuallyEq`, `contDiffAt_log_det_blochBlockMap`). -/
theorem contDiffAt_log_blochGaussianIntegral [MeasurableSpace V] [BorelSpace V]
    {n : WithTop ℕ∞} {A : E → V →L[ℝ] V} {x₀ : E} (hA : ContDiffAt ℝ n A x₀)
    (hpos : ∀ᶠ x in 𝓝 x₀, (blochBlockMap ρ ρ ψ₀ (A x : V →ₗ[ℝ] V) j).IsPositive)
    (hu : IsUnit (ρ.blochBlockMapL ψ₀ j (A x₀))) :
    ContDiffAt ℝ n (fun x ↦ Real.log (blochGaussianIntegral ρ ψ₀ (A x : V →ₗ[ℝ] V) j)) x₀ :=
  (contDiffAt_const.sub (contDiffAt_const.mul
    (contDiffAt_log_det_blochBlockMap hA hu))).congr_of_eventuallyEq
      (log_blochGaussianIntegral_eventuallyEq hA.continuousAt hpos hu)

/-- **The second derivative of the logarithm of the Gaussian integral of a block** (Supplement
`S-prop:one-loop-window`, Step 2, the factors `Z^{(j)}`): for a family `A` of operators of class
`C²` at `x₀` whose blocks are positive near `x₀` (e.g. a family of positive operators,
`isPositive_blochBlockMap`) and whose block `a_j = A(x₀)_j` is invertible,
`‖D² log ∫_{X_j} e^{-⟨x, A(x) x⟩/2}‖ ≤ ½ dim X_j (‖a_j⁻¹‖ ‖D²A‖ + ‖a_j⁻¹‖² ‖DA‖²)` at `x₀`.  Near
`x₀` the logarithm is `(dim X_j / 2) log 2π - ½ log det A(x)_j`
(`log_blochGaussianIntegral_eventuallyEq`, `norm_fderiv_fderiv_log_det_blochBlockMapL_le`). -/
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
  have heq : (fun x ↦ Real.log (blochGaussianIntegral ρ ψ₀ (A x : V →ₗ[ℝ] V) j)) =ᶠ[𝓝 x₀]
      fun x ↦ (finrank ℝ (ρ.blochBlock ψ₀ j) : ℝ) / 2 * Real.log (2 * Real.pi) -
        ((2⁻¹ : ℝ) • f) x :=
    log_blochGaussianIntegral_eventuallyEq hA.continuousAt hpos hu
  have h₁ : fderiv ℝ (fun x ↦ (finrank ℝ (ρ.blochBlock ψ₀ j) : ℝ) / 2 * Real.log (2 * Real.pi) -
      ((2⁻¹ : ℝ) • f) x) = -((2⁻¹ : ℝ) • fderiv ℝ f) := by
    ext1 x
    rw [fderiv_const_sub, fderiv_const_smul_field]
    rfl
  rw [heq.fderiv.fderiv_eq, h₁, fderiv_neg, fderiv_const_smul_field, norm_neg, Pi.smul_apply,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_two]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_log_det_blochBlockMapL_le hA hu)
    (by norm_num)

/-- **The second derivative of `log det` of the block of a coercive family**: if
`c ‖v‖² ≤ ⟪v, A(x₀) v⟫` with `c > 0` and the first two derivatives of `A` at `x₀` are at most `C`,
then `‖D² log det A(x)_j‖ ≤ dim X_j (c⁻¹ C + c⁻² C²)` at `x₀`
(`norm_fderiv_fderiv_log_det_blochBlockMapL_le`, `norm_ringInverse_blochBlockMapL_le`). -/
theorem norm_fderiv_fderiv_log_det_blochBlockMapL_le_of_coercive {A : E → V →L[ℝ] V} {x₀ : E}
    {c C : ℝ} (hA : ContDiffAt ℝ 2 A x₀) (hc : 0 < c) (hcoer : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, A x₀ v⟫)
    (h₁ : ‖fderiv ℝ A x₀‖ ≤ C) (h₂ : ‖fderiv ℝ (fderiv ℝ A) x₀‖ ≤ C) :
    ‖fderiv ℝ (fderiv ℝ fun x ↦
        Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A x : V →ₗ[ℝ] V) j))) x₀‖ ≤
      finrank ℝ (ρ.blochBlock ψ₀ j) * (c⁻¹ * C + c⁻¹ ^ 2 * C ^ 2) := by
  have hinv := norm_ringInverse_blochBlockMapL_le (ρ := ρ) (ψ₀ := ψ₀) (j := j) hc hcoer
  refine (norm_fderiv_fderiv_log_det_blochBlockMapL_le hA
    (isUnit_blochBlockMapL_of_forall_mul_sq_le_inner hc hcoer)).trans ?_
  gcongr

/-- **The second derivative of the logarithm of the Gaussian integral of the block of a coercive
family**: if the blocks are positive near `x₀`, `c ‖v‖² ≤ ⟪v, A(x₀) v⟫` with `c > 0` and the first
two derivatives of `A` at `x₀` are at most `C`, then
`‖D² log ∫_{X_j} e^{-⟨x, A(x) x⟩/2}‖ ≤ ½ dim X_j (c⁻¹ C + c⁻² C²)` at `x₀`
(`norm_fderiv_fderiv_log_blochGaussianIntegral_le`). -/
theorem norm_fderiv_fderiv_log_blochGaussianIntegral_le_of_coercive [MeasurableSpace V]
    [BorelSpace V] {A : E → V →L[ℝ] V} {x₀ : E} {c C : ℝ} (hA : ContDiffAt ℝ 2 A x₀)
    (hpos : ∀ᶠ x in 𝓝 x₀, (blochBlockMap ρ ρ ψ₀ (A x : V →ₗ[ℝ] V) j).IsPositive) (hc : 0 < c)
    (hcoer : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, A x₀ v⟫) (h₁ : ‖fderiv ℝ A x₀‖ ≤ C)
    (h₂ : ‖fderiv ℝ (fderiv ℝ A) x₀‖ ≤ C) :
    ‖fderiv ℝ (fderiv ℝ fun x ↦
        Real.log (blochGaussianIntegral ρ ψ₀ (A x : V →ₗ[ℝ] V) j)) x₀‖ ≤
      2⁻¹ * (finrank ℝ (ρ.blochBlock ψ₀ j) * (c⁻¹ * C + c⁻¹ ^ 2 * C ^ 2)) := by
  have hinv := norm_ringInverse_blochBlockMapL_le (ρ := ρ) (ψ₀ := ψ₀) (j := j) hc hcoer
  refine (norm_fderiv_fderiv_log_blochGaussianIntegral_le hA hpos
    (isUnit_blochBlockMapL_of_forall_mul_sq_le_inner hc hcoer)).trans ?_
  gcongr

end Representation
