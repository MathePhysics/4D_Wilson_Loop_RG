module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PositiveInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SchurComplementOperator

/-!
# The Schur complement of a positive operator as a minimum over cosets

For a positive operator `A` of a finite-dimensional inner product space over `𝕜 = ℝ` or `ℂ` and a
subspace `K` on which the compression `A|_K` is invertible, the form of the Schur complement
`A_S = A - A ι_K (A|_K)⁻¹ ι_K^* A` (`LinearMap.schurComplement`) is the minimum of the form of `A`
over the cosets of `K`:

`⟪z, A_S z⟫ = min {⟪x, A x⟫ | x ∈ z + K}`.

## Main statements

* `LinearMap.IsSymmetric.inner_eq_inner_schurComplement_add`: completing the square,
  `⟪x, A x⟫ = ⟪x, A_S x⟫ + ⟪u, (A|_K)⁻¹ u⟫` with `u = ι_K^* A x`, for `A` symmetric.
* `LinearMap.IsPositive.isUnit_compress`: the compressions of a positive definite operator are
  invertible.
* `LinearMap.IsPositive.isLeast_re_inner_schurComplement`: the minimum, attained at
  `z - ι_K (A|_K)⁻¹ ι_K^* A z`.

## Implementation notes

The values of the forms are real, and the minimum is that of their real parts, so that the
statement covers complex spaces.  The minimum over the points of `Kᗮ` is the hypothesis of the
determinant formula `LinearMap.IsPositive.det_eq_det_compress_mul_det_of_isLeast`.
-/

@[expose] public section

open RCLike
open scoped InnerProductSpace Ring

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {A : E →ₗ[𝕜] E} {K : Submodule 𝕜 E}

/-- **Completing the square along a subspace**: for `A` symmetric,
`⟪x, A x⟫ = ⟪x, A_S x⟫ + ⟪u, (A|_K)⁻¹ u⟫` with `A_S` the Schur complement of `A|_K` and
`u = ι_K^* A x`. -/
theorem IsSymmetric.inner_eq_inner_schurComplement_add (hA : A.IsSymmetric) (x : E) :
    ⟪x, A x⟫_𝕜 = ⟪x, A.schurComplement K x⟫_𝕜 +
      ⟪K.subtype.adjoint (A x), (A.compress K)⁻¹ʳ (K.subtype.adjoint (A x))⟫_𝕜 := by
  rw [schurComplement_apply, inner_sub_right, adjoint_inner_left, Submodule.subtype_apply,
    hA x, sub_add_cancel]

/-- The compressions of a positive invertible operator are invertible: it is positive definite. -/
theorem IsPositive.isUnit_compress (hA : A.IsPositive) (hu : IsUnit A) (K : Submodule 𝕜 E) :
    IsUnit (A.compress K) :=
  isUnit_of_forall_inner_self_pos fun x hx ↦ by
    rw [inner_compress]
    exact hA.inner_self_pos_of_isUnit hu fun h ↦ hx (Subtype.ext h)

/-- **The Schur complement of a positive operator is its minimum over the cosets of the
subspace**: `⟪z, A_S z⟫ = min {⟪x, A x⟫ | x ∈ z + K}`, for `A` positive with `A|_K` invertible.
The minimum is attained at `z - ι_K (A|_K)⁻¹ ι_K^* A z`. -/
theorem IsPositive.isLeast_re_inner_schurComplement (hA : A.IsPositive)
    (hu : IsUnit (A.compress K)) (z : E) :
    IsLeast ((fun x ↦ re ⟪x, A x⟫_𝕜) '' {x | x - z ∈ K}) (re ⟪z, A.schurComplement K z⟫_𝕜) := by
  -- the form of `A_S` is constant on the cosets of `K`
  have hS (x : E) (hx : x - z ∈ K) :
      ⟪x, A.schurComplement K x⟫_𝕜 = ⟪z, A.schurComplement K z⟫_𝕜 := by
    have hK : A.schurComplement K (x - z) = 0 :=
      LinearMap.congr_fun (schurComplement_comp_subtype hu) ⟨x - z, hx⟩
    simpa using hA.isSymmetric.schurComplement.inner_add_apply_add_of_apply_eq_zero hK z
  refine ⟨⟨z - ((A.compress K)⁻¹ʳ (K.subtype.adjoint (A z)) : K), ?_, ?_⟩, ?_⟩
  · simp
  · have h0 : K.subtype.adjoint
        (A (z - ((A.compress K)⁻¹ʳ (K.subtype.adjoint (A z)) : K))) = 0 := by
      rw [map_sub, ← schurComplement_apply]
      exact LinearMap.congr_fun (adjoint_subtype_comp_schurComplement hu) z
    dsimp only
    rw [hA.isSymmetric.inner_eq_inner_schurComplement_add (K := K), h0, inner_zero_left, add_zero,
      hS _ (by simp)]
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hA.isSymmetric.inner_eq_inner_schurComplement_add (K := K) x, hS x hx, map_add]
    exact le_add_of_nonneg_right ((hA.compress K).ringInverse.re_inner_nonneg_right _)

end LinearMap
