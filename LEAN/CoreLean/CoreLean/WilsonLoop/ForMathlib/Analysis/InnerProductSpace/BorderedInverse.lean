module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.BorderedInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.InvertibleRestrictScalars

/-!
# The constrained minimum as a block of the inverse of a bordered operator

For linear maps `T : E → E`, `Q : E → F` of finite-dimensional inner product spaces the operators
of the minimum of `⟪x, T x⟫` under the constraint `Q x = y` are the blocks of the inverse of
`[[T, Q^*], [Q, 0]]`.  In the notation of `ContinuousLinearMap.inverse_bordered` at `P = Q^*`,
`R = 0`,

* `T.blockFormInverse Q = (Q T⁻¹ Q^*)⁻¹` is `schurInverse`,
* `T.constrainedMinimiser Q = T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹` is `schurLift`, and for `T` symmetric its
  adjoint is `schurColift`,
* `Δ.schurLift B`, the lift through `Q = B^*` for an injective `B`, is `schurLift`, for `Δ`
  invertible with an invertible compression to `(ran B)^⊥`.

The algebra and the derivatives in a parameter hold for the bordered operators in general; the
positivity and the variational formulas need the inner product.

## Main statements

* `LinearMap.toContinuousLinearMap_blockFormInverse`,
  `LinearMap.toContinuousLinearMap_constrainedMinimiser`,
  `LinearMap.toContinuousLinearMap_adjoint_constrainedMinimiser`,
  `LinearMap.toContinuousLinearMap_schurLift`: the identifications.
* `LinearMap.isInvertible_averageCovariance_toContinuousLinearMap`: the hypothesis of the
  statements on bordered operators on the Schur complement; that on `T` is
  `LinearMap.isInvertible_toContinuousLinearMap`.
* `LinearMap.schurLift_eq_comp_blockFormInverse`: `Δ.schurLift B = Δ⁻¹ B (B^* Δ⁻¹ B)⁻¹`.

## References

* Supplement `S-eq:pbg-propagators`, `S-eq:top-expansion`.
-/

@[expose] public section

open Function
open scoped InnerProductSpace Ring

noncomputable section

namespace LinearMap

local notation "clm" => LinearMap.toContinuousLinearMap

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {T : E →ₗ[𝕜] E} {Q : E →ₗ[𝕜] F}

/-- `Q T⁻¹ Q^*` is the Schur complement of `T` in `[[T, Q^*], [Q, 0]]`, up to sign. -/
theorem toContinuousLinearMap_averageCovariance (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) :
    clm (T.averageCovariance Q) = 0 + clm Q ∘L (clm T).inverse ∘L clm Q.adjoint := by
  rw [zero_add, ← toContinuousLinearMap_ringInverse_eq_inverse]
  rfl

/-- `(Q T⁻¹ Q^*)⁻¹` is the inverse of the Schur complement of `T` in `[[T, Q^*], [Q, 0]]`. -/
theorem toContinuousLinearMap_blockFormInverse (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) :
    clm (T.blockFormInverse Q) = (clm T).schurInverse (clm Q) (clm Q.adjoint) 0 := by
  rw [blockFormInverse, toContinuousLinearMap_ringInverse_eq_inverse,
    toContinuousLinearMap_averageCovariance]
  rfl

/-- The Schur complement of `T` in `[[T, Q^*], [Q, 0]]` is invertible if `Q T⁻¹ Q^*` is. -/
theorem isInvertible_averageCovariance_toContinuousLinearMap
    (hS : IsUnit (T.averageCovariance Q)) :
    (0 + clm Q ∘L (clm T).inverse ∘L clm Q.adjoint).IsInvertible := by
  rw [← toContinuousLinearMap_averageCovariance]
  exact isInvertible_toContinuousLinearMap hS

/-! ### The lift through the adjoint of an injective map -/

variable {Δ : E →ₗ[𝕜] E} {B : F →ₗ[𝕜] E}

/-- **The lift through `B^*` in terms of `Δ⁻¹`**: `Δ.schurLift B = Δ⁻¹ B (B^* Δ⁻¹ B)⁻¹` for `B`
injective and `Δ` invertible with an invertible compression to `(ran B)^⊥`.  The lift `a` is
defined through the inverse of that compression, for `Δ` not necessarily invertible.  Since `Δ a v`
is orthogonal to `(ran B)^⊥` it is `B w` for some `w`, and then `B^* Δ⁻¹ B w = B^* a v = v`. -/
theorem schurLift_eq_comp_blockFormInverse (hΔ : IsUnit Δ) (hB : Injective B)
    (hu : IsUnit (Δ.compress (range B)ᗮ)) :
    Δ.schurLift B = Δ⁻¹ʳ ∘ₗ B ∘ₗ Δ.blockFormInverse B.adjoint := by
  have h (v : F) : ∃ w, B w = Δ (Δ.schurLift B v) := by
    rw [← mem_range, ← (range B).orthogonal_orthogonal]
    exact (Submodule.mem_orthogonal _ _).2 fun u hu' ↦ inner_apply_schurLift_eq_zero hu hu' v
  have hinv (x : E) : Δ⁻¹ʳ (Δ x) = x := LinearMap.congr_fun (Ring.inverse_mul_cancel _ hΔ) x
  have hw {v w : F} (hw : B w = Δ (Δ.schurLift B v)) : Δ.averageCovariance B.adjoint w = v := by
    rw [averageCovariance, adjoint_adjoint, comp_apply, comp_apply, hw, hinv]
    exact LinearMap.congr_fun (adjoint_comp_schurLift hB) v
  have hs : Surjective (Δ.averageCovariance B.adjoint) := fun v ↦ (h v).imp fun _ ↦ hw
  have hS : IsUnit (Δ.averageCovariance B.adjoint) :=
    (Module.End.isUnit_iff _).2 ⟨injective_iff_surjective.2 hs, hs⟩
  ext v
  obtain ⟨w, hv⟩ := h v
  have hSv : Δ.blockFormInverse B.adjoint v = w := by
    rw [← hw hv]
    exact LinearMap.congr_fun (Ring.inverse_mul_cancel _ hS) w
  rw [comp_apply, comp_apply, hSv, hv, hinv]

/-- **The lift through the adjoint of an injective map is a block of the inverse of
`[[Δ, B], [B^*, 0]]`** (`LinearMap.schurLift_eq_comp_blockFormInverse`). -/
theorem toContinuousLinearMap_schurLift (hΔ : IsUnit Δ) (hB : Injective B)
    (hu : IsUnit (Δ.compress (range B)ᗮ)) :
    clm (Δ.schurLift B) = (clm Δ).schurLift (clm B.adjoint) (clm B) 0 := by
  have h := toContinuousLinearMap_blockFormInverse Δ B.adjoint
  rw [adjoint_adjoint] at h
  rw [schurLift_eq_comp_blockFormInverse hΔ hB hu, ContinuousLinearMap.schurLift, ← h,
    ← toContinuousLinearMap_ringInverse_eq_inverse]
  rfl

end RCLike

/-! ### The constrained minimiser -/

section Real

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T : E →ₗ[ℝ] E}

/-- The minimiser under the constraint `Q` is a block of the inverse of `[[T, Q^*], [Q, 0]]`. -/
theorem toContinuousLinearMap_constrainedMinimiser (T : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F) :
    clm (T.constrainedMinimiser Q) = (clm T).schurLift (clm Q) (clm Q.adjoint) 0 := by
  rw [ContinuousLinearMap.schurLift, ← toContinuousLinearMap_blockFormInverse,
    ← toContinuousLinearMap_ringInverse_eq_inverse]
  rfl

/-- For `T` symmetric the adjoint of the minimiser is the transposed lift. -/
theorem toContinuousLinearMap_adjoint_constrainedMinimiser (hT : T.IsSymmetric)
    (Q : E →ₗ[ℝ] F) : clm (T.constrainedMinimiser Q).adjoint =
      (clm T).schurColift (clm Q) (clm Q.adjoint) 0 := by
  rw [ContinuousLinearMap.schurColift, ← toContinuousLinearMap_blockFormInverse,
    ← toContinuousLinearMap_ringInverse_eq_inverse, constrainedMinimiser, adjoint_comp,
    adjoint_comp, adjoint_adjoint, hT.ringInverse.adjoint_eq, (hT.blockFormInverse _).adjoint_eq]
  rfl

end Real

end LinearMap
