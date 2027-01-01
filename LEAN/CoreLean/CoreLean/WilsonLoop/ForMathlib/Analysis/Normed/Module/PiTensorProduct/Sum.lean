module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.Isometry
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The projective norm and tensor products over a sum of index types

Mathlib's `PiTensorProduct.tmulEquivDep` joins a tensor over `ι` and a tensor over `ι₂` to a
tensor over `ι ⊕ ι₂`. The projective seminorm of the result is at most the product of the
projective seminorms. A Mathlib candidate, next to `PiTensorProduct.tmulEquivDep`.

## Main statements

* `PiTensorProduct.norm_tmulEquivDep_tmul_le`: `‖x ⊗ y‖ ≤ ‖x‖ ‖y‖` over a sum of index types.

## References

[WL] `eq:projective-norm`, and the remark that a product of insertions is bounded by the product
of the norms.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

/-- **Joining two tensors does not increase the product of their projective seminorms**
([WL] `eq:projective-norm`). -/
theorem norm_tmulEquivDep_tmul_le {𝕜 ι ι₂ : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
    [Fintype ι₂] (E : ι ⊕ ι₂ → Type*) [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] (x : ⨂[𝕜] i, E (.inl i)) (y : ⨂[𝕜] j, E (.inr j)) :
    ‖tmulEquivDep 𝕜 E (x ⊗ₜ[𝕜] y)‖ ≤ ‖x‖ * ‖y‖ := by
  refine norm_apply_le_of_forall_tprod
    ((tmulEquivDep 𝕜 E).toLinearMap ∘ₗ TensorProduct.mk 𝕜 _ _ x) (norm_nonneg x) (fun b ↦ ?_) y
  rw [mul_comm]
  refine norm_apply_le_of_forall_tprod
    ((tmulEquivDep 𝕜 E).toLinearMap ∘ₗ (TensorProduct.mk 𝕜 _ _).flip (tprod 𝕜 b))
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (fun a ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_coe, tmulEquivDep_apply]
  refine (projectiveSeminorm_tprod_le _).trans_eq ?_
  rw [Fintype.prod_sum_type, mul_comm]

end PiTensorProduct
