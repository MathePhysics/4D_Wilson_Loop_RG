module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PseudoInverseBound

/-!
# The pseudo-inverse and isometries

The pseudo-inverse of `B T A` for isometric equivalences `A` and `B` is `A⁻¹ T⁺ B⁻¹`.

## Main statements

* `LinearMap.pinv_comp_linearIsometryEquiv`, `ContinuousLinearMap.pinv_comp_linearIsometryEquiv`.
-/

@[expose] public section

open LinearMap

variable {𝕜 E E' F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [NormedAddCommGroup F']
  [InnerProductSpace 𝕜 F'] [FiniteDimensional 𝕜 F']

omit [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 F'] in
/-- **The pseudo-inverse of a map read through isometries**: `(B T A)⁺ = A⁻¹ T⁺ B⁻¹`. -/
theorem LinearMap.pinv_comp_linearIsometryEquiv (T : E →ₗ[𝕜] F) (A : E' ≃ₗᵢ[𝕜] E)
    (B : F ≃ₗᵢ[𝕜] F') :
    (B.toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ A.toLinearEquiv.toLinearMap).pinv =
      A.symm.toLinearEquiv.toLinearMap ∘ₗ T.pinv ∘ₗ B.symm.toLinearEquiv.toLinearMap := by
  refine LinearMap.ext fun y ↦ ((eq_pinv_apply_iff _).2 ⟨?_, ?_⟩).symm
  · refine (Submodule.mem_orthogonal _ _).2 fun x hx ↦ ?_
    have hx' : A x ∈ ker T := by
      rw [LinearMap.mem_ker] at hx ⊢
      exact B.map_eq_zero_iff.1 hx
    have h := (Submodule.mem_orthogonal _ _).1 (T.pinv_apply_mem (B.symm y)) _ hx'
    rw [← A.inner_map_map]
    exact (congrArg (inner 𝕜 (A x)) (A.apply_symm_apply _)).trans h
  · refine (Submodule.eq_starProjection_of_mem_orthogonal' (z := B (B.symm y -
      (range T).starProjection (B.symm y))) ?_ ?_ ?_).symm
    · exact ⟨A.symm (T.pinv (B.symm y)), rfl⟩
    · refine (Submodule.mem_orthogonal _ _).2 ?_
      rintro _ ⟨x, rfl⟩
      have h := (Submodule.mem_orthogonal _ _).1
        ((range T).sub_starProjection_mem_orthogonal (B.symm y)) (T (A x)) ⟨_, rfl⟩
      rwa [show (B.toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ A.toLinearEquiv.toLinearMap) x =
        B (T (A x)) from rfl, B.inner_map_map]
    · rw [← T.apply_pinv_apply]
      change y = B (T (A (A.symm (T.pinv (B.symm y))))) + _
      rw [A.apply_symm_apply, ← map_add, add_sub_cancel, B.apply_symm_apply]

/-- **The pseudo-inverse of a map read through isometries**: `(B T A)⁺ = A⁻¹ T⁺ B⁻¹`. -/
theorem ContinuousLinearMap.pinv_comp_linearIsometryEquiv (T : E →L[𝕜] F) (A : E' ≃ₗᵢ[𝕜] E)
    (B : F ≃ₗᵢ[𝕜] F') :
    ((B : F →L[𝕜] F') ∘L T ∘L (A : E' →L[𝕜] E)).pinv =
      (A.symm : E →L[𝕜] E') ∘L T.pinv ∘L (B.symm : F' →L[𝕜] F) :=
  ContinuousLinearMap.coe_injective (LinearMap.pinv_comp_linearIsometryEquiv (T : E →ₗ[𝕜] F) A B)
