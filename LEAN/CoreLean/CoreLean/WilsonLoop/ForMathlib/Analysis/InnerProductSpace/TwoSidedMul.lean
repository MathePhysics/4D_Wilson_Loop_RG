module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The norm of the two-sided multiplication by operators

For continuous linear maps `A` and `B` of Hilbert spaces the map `Z ↦ A Z B` has the norm
`‖A‖ ‖B‖`.  The upper bound holds in every normed algebra; here is the lower one, which the maps `Z`
of rank one give.  For a unit `u` and the conjugation `Z ↦ u Z u⁻¹` it bounds the condition number
`‖u‖ ‖u⁻¹‖`, so that the conjugations by `u` and by `u⁻¹` have the same norm.

## Main results

* `ContinuousLinearMap.norm_mul_norm_le_of_forall_norm_comp_le`: `‖A‖ ‖B‖ ≤ K` if
  `‖A Z B‖ ≤ K ‖Z‖` for every `Z`.
* `Matrix.l2_opNorm_mul_l2_opNorm_le_of_forall`: the same for square matrices with the operator
  norm.
* `Matrix.l2_opNorm_mulLeftRight` gives the exact norm of two-sided multiplication.
-/

public section

open InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F G H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **The norm of `Z ↦ A Z B` is at least `‖A‖ ‖B‖`**, for the maps between Hilbert spaces. -/
theorem norm_mul_norm_le_of_forall_norm_comp_le {A : F →L[𝕜] G} {B : E →L[𝕜] H} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ Z : H →L[𝕜] F, ‖A ∘L Z ∘L B‖ ≤ K * ‖Z‖) : ‖A‖ * ‖B‖ ≤ K := by
  have h₁ (x : F) (y : H) : ‖A x‖ * ‖adjoint B y‖ ≤ K * (‖x‖ * ‖y‖) := by
    have := h (rankOne 𝕜 x y)
    rwa [rankOne_comp, comp_rankOne, norm_rankOne, norm_rankOne] at this
  have h₂ (x : F) : ‖A x‖ * ‖B‖ ≤ K * ‖x‖ := by
    have := opNorm_le_bound ((‖A x‖ : 𝕜) • adjoint B) (M := K * ‖x‖) (by positivity) fun y ↦ by
      rw [smul_apply, norm_smul, RCLike.norm_ofReal, abs_norm, mul_assoc]
      exact h₁ x y
    rwa [norm_smul, RCLike.norm_ofReal, abs_norm, LinearIsometryEquiv.norm_map] at this
  have := opNorm_le_bound ((‖B‖ : 𝕜) • A) hK fun x ↦ by
    rw [smul_apply, norm_smul, RCLike.norm_ofReal, abs_norm, mul_comm]
    exact h₂ x
  rwa [norm_smul, RCLike.norm_ofReal, abs_norm, mul_comm] at this

end ContinuousLinearMap

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **The norm of `Z ↦ A Z B` is at least `‖A‖ ‖B‖`**, for square matrices with the operator
norm. -/
theorem l2_opNorm_mul_l2_opNorm_le_of_forall {A B : Matrix n n 𝕜} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ Z : Matrix n n 𝕜, ‖A * Z * B‖ ≤ K * ‖Z‖) : ‖A‖ * ‖B‖ ≤ K := by
  refine ContinuousLinearMap.norm_mul_norm_le_of_forall_norm_comp_le (𝕜 := 𝕜)
    (A := toEuclideanCLM (n := n) (𝕜 := 𝕜) A) (B := toEuclideanCLM (n := n) (𝕜 := 𝕜) B) hK
    fun Z ↦ ?_
  obtain ⟨Z, rfl⟩ := (toEuclideanCLM (n := n) (𝕜 := 𝕜)).surjective Z
  have := h Z
  rwa [← l2_opNorm_toEuclideanCLM, map_mul, map_mul, mul_assoc, ← l2_opNorm_toEuclideanCLM Z]
    at this

/-- The operator norm of two-sided multiplication on square matrices with the Euclidean
operator norm. -/
theorem l2_opNorm_mulLeftRight (A B : Matrix n n 𝕜) :
    ‖ContinuousLinearMap.mulLeftRight 𝕜 (Matrix n n 𝕜) A B‖ = ‖A‖ * ‖B‖ :=
  le_antisymm (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le _ _ _ _)
    (l2_opNorm_mul_l2_opNorm_le_of_forall (norm_nonneg _) fun Z ↦
      (ContinuousLinearMap.mulLeftRight 𝕜 (Matrix n n 𝕜) A B).le_opNorm Z)

end Matrix
