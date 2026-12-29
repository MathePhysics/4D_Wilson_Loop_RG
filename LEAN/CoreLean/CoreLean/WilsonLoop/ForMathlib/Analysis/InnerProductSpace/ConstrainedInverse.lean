module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.BorderedInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.TransverseDeterminant

/-!
# Constrained covariance and perturbations of a block inverse

## Main definitions

* `LinearMap.constrainedCovariance T Q` is the covariance of precision `T` subject to `Q x = 0`.

## Main statements

* `LinearMap.toContinuousLinearMap_constrainedCovariance` identifies the covariance with the
  block `ContinuousLinearMap.schurCovariance` of the inverse of `[[T, Q*], [Q, 0]]`.
* `LinearMap.constrainedCovariance_eq_schurComplement` identifies the covariance for an
  onto constraint with the Schur complement along the range of its adjoint.
* `LinearMap.constrainedCovariance_eq_ringInverse_compress` identifies the covariance with
  the inverse of the compression of `T` to `ker Q`, extended by zero.
* `LinearMap.IsPositive.constrainedCovariance` and
  `LinearMap.IsPositive.isGreatest_inner_constrainedCovariance` give positivity and the
  dual variational formula.
* `LinearMap.blockFormInverse_sub` expands the constrained inverse for `T - K` exactly,
  with the covariance for `T - K` in the term with two factors of `K`. It is the case
  `P = Q*`, `R = 0` of `ContinuousLinearMap.schurInverse_sub`.

## Implementation notes

As in `LinearMap.averageCovariance`, the argument is the precision. The algebra only
requires invertibility of the indicated maps. In particular the perturbation need not be
positive or symmetric. The lift `T⁻¹ Q* (Q T⁻¹ Q*)⁻¹` is `LinearMap.constrainedMinimiser` over
the reals. We write it out in the resolvent identity to allow complex spaces as well.

## References

* Supplement `S-eq:pbg-propagators`, `S-prop:top-level` (c), `S-eq:top-expansion`.
* The Lagrange multiplier equations in `LinearMap.IsPositive.isLeast_inner_blockFormInverse`.
* The Schur complement formula in `LinearMap.schurComplement_range_of_injective`.
-/

@[expose] public section

open Function RCLike
open scoped InnerProductSpace Ring

noncomputable section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {T K : E →ₗ[𝕜] E} {Q : E →ₗ[𝕜] F}

/-- The constrained covariance `C_G = G - G Q* (Q G Q*)⁻¹ Q G` of Supplement
`S-eq:pbg-propagators`, with `G = T⁻¹` for the precision `T`. -/
def constrainedCovariance (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) : E →ₗ[𝕜] E :=
  T⁻¹ʳ - T⁻¹ʳ ∘ₗ Q.adjoint ∘ₗ T.blockFormInverse Q ∘ₗ Q ∘ₗ T⁻¹ʳ

/-- The constrained covariance is a block of the inverse of `[[T, Q*], [Q, 0]]`. -/
theorem toContinuousLinearMap_constrainedCovariance (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) :
    toContinuousLinearMap (T.constrainedCovariance Q) =
      (toContinuousLinearMap T).schurCovariance (toContinuousLinearMap Q)
        (toContinuousLinearMap Q.adjoint) 0 := by
  rw [ContinuousLinearMap.schurCovariance, ← toContinuousLinearMap_blockFormInverse,
    ← toContinuousLinearMap_ringInverse_eq_inverse]
  rfl

/-- For an onto constraint, `C_G` is the Schur complement of `G` along the range of `Q*`.
The formula holds even for a singular compression by `schurComplement_range_of_injective`. -/
theorem constrainedCovariance_eq_schurComplement (T : E →ₗ[𝕜] E) (hQ : Surjective Q) :
    T.constrainedCovariance Q = T⁻¹ʳ.schurComplement (range Q.adjoint) := by
  rw [schurComplement_range_of_injective _ (injective_adjoint_iff.mpr hQ), adjoint_adjoint]
  rfl

/-- The constrained covariance takes values in the kernel of the constraint. -/
theorem comp_constrainedCovariance (hS : IsUnit (T.averageCovariance Q)) :
    Q ∘ₗ T.constrainedCovariance Q = 0 := by
  apply toContinuousLinearMap.injective
  have h := ContinuousLinearMap.comp_schurCovariance
    (isInvertible_averageCovariance_toContinuousLinearMap hS)
  rwa [← toContinuousLinearMap_constrainedCovariance, ContinuousLinearMap.zero_comp] at h

/-- The constrained covariance annihilates the range of the adjoint constraint. -/
theorem constrainedCovariance_comp_adjoint (hS : IsUnit (T.averageCovariance Q)) :
    T.constrainedCovariance Q ∘ₗ Q.adjoint = 0 := by
  apply toContinuousLinearMap.injective
  have h := ContinuousLinearMap.schurCovariance_comp
    (isInvertible_averageCovariance_toContinuousLinearMap hS)
  rwa [← toContinuousLinearMap_constrainedCovariance, ContinuousLinearMap.comp_zero] at h

/-- Applying the precision recovers the source modulo the range of the adjoint of `Q`. -/
theorem self_constrainedCovariance_apply (hT : IsUnit T) (Q : E →ₗ[𝕜] F) (x : E) :
    T (T.constrainedCovariance Q x) = x - Q.adjoint (T.blockFormInverse Q (Q (T⁻¹ʳ x))) := by
  have h (y : E) : T (T⁻¹ʳ y) = y := by
    simpa using LinearMap.congr_fun (Ring.mul_inverse_cancel _ hT) y
  simp only [constrainedCovariance, LinearMap.sub_apply, comp_apply, map_sub, h]

/-- The constrained covariance is the inverse of the compression to `ker Q`, extended by
zero on its orthogonal complement (Supplement `S-prop:top-level` (c)). -/
theorem constrainedCovariance_eq_ringInverse_compress (hT : IsUnit T)
    (hS : IsUnit (T.averageCovariance Q)) :
    T.constrainedCovariance Q =
      Q.ker.subtype ∘ₗ (T.compress Q.ker)⁻¹ʳ ∘ₗ Q.ker.subtype.adjoint := by
  have hC (x : E) : T.constrainedCovariance Q x ∈ Q.ker :=
    LinearMap.congr_fun (comp_constrainedCovariance hS) x
  have hA (x : E) : T.compress Q.ker ⟨_, hC x⟩ = Q.ker.subtype.adjoint x := by
    apply ext_inner_left 𝕜
    intro y
    rw [inner_compress, adjoint_inner_right, Subtype.coe_mk, self_constrainedCovariance_apply hT,
      inner_sub_right, adjoint_inner_right, mem_ker.mp y.property, inner_zero_left, sub_zero]
    rfl
  have hs : Surjective (T.compress Q.ker) := fun y ↦
    ⟨⟨_, hC y⟩, (hA y).trans (Q.ker.adjoint_subtype_apply_coe y)⟩
  have hu := (Module.End.isUnit_iff _).2 ⟨injective_iff_surjective.mpr hs, hs⟩
  ext x
  rw [comp_apply, comp_apply, ← hA]
  exact congrArg Q.ker.subtype (LinearMap.congr_fun (Ring.inverse_mul_cancel _ hu) ⟨_, hC x⟩).symm

private theorem constrainedCovariance_of_not_isUnit (hS : ¬IsUnit (T.averageCovariance Q)) :
    T.constrainedCovariance Q = T⁻¹ʳ := by
  simp [constrainedCovariance, blockFormInverse, Ring.inverse_non_unit _ hS]

/-- The constrained covariance is symmetric if the precision is symmetric. -/
theorem IsSymmetric.constrainedCovariance (hT : T.IsSymmetric) (Q : E →ₗ[𝕜] F) :
    (T.constrainedCovariance Q).IsSymmetric := by
  by_cases hS : IsUnit (T.averageCovariance Q)
  · have hQ : Surjective Q :=
      Surjective.of_comp (g := T⁻¹ʳ ∘ₗ Q.adjoint) ((Module.End.isUnit_iff _).mp hS).2
    rw [constrainedCovariance_eq_schurComplement T hQ]
    exact hT.ringInverse.schurComplement
  · rw [constrainedCovariance_of_not_isUnit hS]
    exact hT.ringInverse

/-- The constrained covariance is positive if the precision is positive. -/
theorem IsPositive.constrainedCovariance (hT : T.IsPositive) (Q : E →ₗ[𝕜] F) :
    (T.constrainedCovariance Q).IsPositive := by
  by_cases hu : IsUnit T
  · by_cases hS : IsUnit (T.averageCovariance Q)
    · rw [constrainedCovariance_eq_ringInverse_compress hu hS]
      exact (hT.compress Q.ker).ringInverse.conj_adjoint _
    · rw [constrainedCovariance_of_not_isUnit hS]
      exact hT.ringInverse
  · simp [LinearMap.constrainedCovariance, Ring.inverse_non_unit _ hu, isPositive_zero]

/-- The dual quadratic functional on the kernel attains its maximum at the constrained
covariance applied to the source (Supplement `S-prop:top-level` (c)). The real part allows
complex inner product spaces. -/
theorem IsPositive.isGreatest_inner_constrainedCovariance (hT : T.IsPositive)
    (hu : IsUnit T) (hQ : Surjective Q) (x : E) :
    IsGreatest ((fun y ↦ 2 * re ⟪x, y⟫_𝕜 - re ⟪y, T y⟫_𝕜) '' (Q.ker : Set E))
      (re ⟪x, T.constrainedCovariance Q x⟫_𝕜) := by
  set z := T.constrainedCovariance Q x
  have hz : z ∈ Q.ker :=
    LinearMap.congr_fun (comp_constrainedCovariance (hT.isUnit_averageCovariance hu hQ)) x
  have h (y : E) (hy : y ∈ Q.ker) : ⟪T z, y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
    unfold z
    rw [self_constrainedCovariance_apply hu, inner_sub_left,
      adjoint_inner_left, mem_ker.mp hy, inner_zero_right, sub_zero]
  refine ⟨⟨z, hz, ?_⟩, ?_⟩
  · dsimp only
    rw [← hT.isSymmetric, h z hz]
    ring
  rintro _ ⟨y, hy, rfl⟩
  have hp := hT.re_inner_nonneg_right (y - z)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    ← hT.isSymmetric z y, ← hT.isSymmetric z z, h z hz, h y hy, map_sub, map_sub, map_sub,
    inner_re_symm y (T z), h y hy] at hp
  dsimp only
  linarith

/-- Exact second-order resolvent identity for the inverse of the average covariance
underlying Supplement `S-eq:top-expansion`.
The two outer maps are adjoints of one another when `T` is symmetric. -/
theorem blockFormInverse_sub (hT : IsUnit T) (hS : IsUnit (T.averageCovariance Q))
    (hU : IsUnit (T - K)) (hR : IsUnit ((T - K).averageCovariance Q)) :
    (T - K).blockFormInverse Q = T.blockFormInverse Q -
      (T.blockFormInverse Q ∘ₗ Q ∘ₗ T⁻¹ʳ) ∘ₗ K ∘ₗ (T⁻¹ʳ ∘ₗ Q.adjoint ∘ₗ T.blockFormInverse Q) -
      (T.blockFormInverse Q ∘ₗ Q ∘ₗ T⁻¹ʳ) ∘ₗ K ∘ₗ (T - K).constrainedCovariance Q ∘ₗ K ∘ₗ
        (T⁻¹ʳ ∘ₗ Q.adjoint ∘ₗ T.blockFormInverse Q) := by
  have h := ContinuousLinearMap.schurInverse_sub (K := toContinuousLinearMap K)
    (isInvertible_toContinuousLinearMap hT)
    (isInvertible_averageCovariance_toContinuousLinearMap hS)
    (by simpa only [map_sub] using isInvertible_toContinuousLinearMap hU)
    (by simpa only [map_sub] using isInvertible_averageCovariance_toContinuousLinearMap hR)
  rw [← map_sub, ContinuousLinearMap.schurLift, ContinuousLinearMap.schurColift,
    ← toContinuousLinearMap_constrainedCovariance, ← toContinuousLinearMap_blockFormInverse,
    ← toContinuousLinearMap_blockFormInverse, ← toContinuousLinearMap_ringInverse_eq_inverse] at h
  exact toContinuousLinearMap.injective h

end LinearMap
