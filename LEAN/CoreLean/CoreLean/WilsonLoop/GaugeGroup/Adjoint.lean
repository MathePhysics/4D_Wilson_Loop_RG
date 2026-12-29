module

public import CoreLean.OpNorm
public import CoreLean.RelativeAverageLinear

/-!
# The norm of the adjoint action

The adjoint action `Ad_W X = W X W⁻¹` of an invertible matrix `W` is upstream's
`CoreLean.RelativeAverage.AdL W`, a continuous linear map on `M_N(ℂ)`.  For unitary `W` it is an
isometry for the operator norm (`lem:norms`(ii), `CoreLean.opNorm_unitary_mul`), so its operator
norm is at most `1`.  This is the bound `‖Ad_{u}⁻¹‖ ≤ 1` behind the inverse of `L q_c` in
`lem:unit-average-bond`(i) of the Core.

## Main statements

* `CoreLean.RelativeAverage.norm_AdL_apply`: `‖Ad_W X‖ = ‖X‖` for unitary `W`.
* `CoreLean.RelativeAverage.norm_AdL_le_one`: `‖Ad_W‖ ≤ 1` for unitary `W`.
* `CoreLean.RelativeAverage.norm_AdL_le_one_of_mem`: the same for `W` in a gauge group.

## Implementation notes

`norm_AdL_apply` is the form for the continuous linear map `AdL W` of upstream's
`CoreLean.SupportCont.opNorm_Ad_unitary` (`‖Ad_W X‖ = ‖X‖`).  Both are one line from
`CoreLean.opNorm_unitary_mul` (`OpNorm.lean`, from Mathlib's `CStarRing.norm_mem_unitary_mul` and
`CStarRing.norm_mul_mem_unitary`).  Upstream's lemma is not used here because its file
(`SupportContinuation.lean`) imports the block partition and the Hessian bounds, while this file
needs only `CoreLean.OpNorm`; Mathlib has no lemma for the value of the inverse of a unit with a
unitary value, hence `coe_inv_eq_star_of_mem_unitaryGroup`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RelativeAverage

open Matrix

open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-- The inverse of a unitary invertible matrix is its adjoint. -/
theorem coe_inv_eq_star_of_mem_unitaryGroup {W : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hW : (W : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ) :
    ((W⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = star (W : Matrix _ _ ℂ) :=
  Units.inv_eq_of_mul_eq_one_right (mem_unitaryGroup_iff.1 hW)

/-- `‖Ad_W X‖ = ‖X‖` for unitary `W` (`lem:norms`(ii)); upstream's
`CoreLean.SupportCont.opNorm_Ad_unitary` for `AdL`. -/
theorem norm_AdL_apply {W : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hW : (W : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ)
    (X : Matrix (Fin N) (Fin N) ℂ) : ‖AdL W X‖ = ‖X‖ := by
  rw [AdL_apply, Ad, coe_inv_eq_star_of_mem_unitaryGroup hW,
    opNorm_unitary_mul _ _ _ hW (Unitary.star_mem hW)]

/-- `‖Ad_W‖ ≤ 1` for unitary `W`: `Ad_W` is an isometry of `M_N(ℂ)` with its operator norm. -/
theorem norm_AdL_le_one {W : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hW : (W : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ) : ‖AdL W‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ by rw [norm_AdL_apply hW, one_mul]

/-- `‖Ad_W‖ ≤ 1` for `W` in a gauge group, whose elements are unitary. -/
theorem norm_AdL_le_one_of_mem (G : GaugeGroup N) {W : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hW : W ∈ G.carrier) : ‖AdL W‖ ≤ 1 :=
  norm_AdL_le_one (G.unitary W hW)

end CoreLean.RelativeAverage
