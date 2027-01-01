module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.Isometry
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.UnitsConj

/-!
# The projective tensor product of a single factor

Over an index type with at most one element `i₀`, the tensor product `⨂_i E_i` is `E_{i₀}`
(Mathlib's `PiTensorProduct.subsingletonEquiv`).  This file shows that this identification is an
isometry for the projective norm, and that it carries the factorwise conjugation by units to the
conjugation of the one factor.  A Mathlib candidate.

## Main statements

* `PiTensorProduct.norm_subsingletonEquiv`: `‖subsingletonEquiv i₀ x‖ = ‖x‖`.
* `PiTensorProduct.norm_tprod_of_subsingleton`: `‖⨂ₜ m‖ = ‖m i₀‖`.
* `PiTensorProduct.subsingletonEquiv_unitsConjL`: the factorwise conjugation
  (`PiTensorProduct.unitsConjL`) of a tensor over one factor is the conjugation of that factor,
  `l_{i₀} x r_{i₀}⁻¹`.

## Implementation notes

The bound `‖subsingletonEquiv i₀ x‖ ≤ ‖x‖` is the universal property of the projective norm
(`PiTensorProduct.norm_apply_le_of_forall_tprod`), since the product `Π_i ‖m i‖` has the one
factor `‖m i₀‖`; the converse bound is `PiTensorProduct.projectiveSeminorm_tprod_le` at the pure
tensor `(subsingletonEquiv i₀).symm y`.  A linear equivalence alone is not an isometry.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `eq:projective-norm`; `sec:small-field-map`, "The
  flat parts": the insertion of a group with one interval is a tensor with one factor.
-/

@[expose] public section

open scoped TensorProduct

namespace PiTensorProduct

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι] [Subsingleton ι]
  (i₀ : ι)

section Norm

variable {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- Over an index type with at most one element `i₀`, a product over the index type is the
factor at `i₀`. -/
theorem prod_norm_eq_of_subsingleton (m : ∀ i, E i) : ∏ i, ‖m i‖ = ‖m i₀‖ := by
  rw [Fintype.prod_eq_single i₀ fun i hi ↦ absurd (Subsingleton.elim i i₀) hi]

/-- **The tensor product of one factor is isometric to that factor**:
`‖subsingletonEquiv i₀ x‖ = ‖x‖` for the projective norm. -/
theorem norm_subsingletonEquiv (x : ⨂[𝕜] i, E i) : ‖subsingletonEquiv i₀ x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · simpa using norm_apply_le_of_forall_tprod
      (subsingletonEquiv (R := 𝕜) (s := E) i₀).toLinearMap zero_le_one (fun m ↦ by
        rw [LinearEquiv.coe_toLinearMap, subsingletonEquiv_apply_tprod, one_mul,
          prod_norm_eq_of_subsingleton i₀]) x
  · conv_lhs => rw [← (subsingletonEquiv i₀).symm_apply_apply x]
    rw [subsingletonEquiv_symm_apply]
    refine (projectiveSeminorm_tprod_le _).trans_eq ?_
    rw [prod_norm_eq_of_subsingleton i₀, Function.update_self]

/-- **The norm of a pure tensor of one factor** is the norm of the factor:
`‖⨂ₜ m‖ = ‖m i₀‖`. -/
theorem norm_tprod_of_subsingleton (m : ∀ i, E i) : ‖⨂ₜ[𝕜] i, m i‖ = ‖m i₀‖ := by
  rw [← norm_subsingletonEquiv i₀, subsingletonEquiv_apply_tprod]

end Norm

section UnitsConj

variable {A : ι → Type*} [∀ i, SeminormedRing (A i)] [∀ i, NormedAlgebra 𝕜 (A i)]

/-- **The factorwise conjugation of a tensor of one factor** is the conjugation of the factor:
`subsingletonEquiv i₀ (unitsConjL l r x) = l_{i₀} (subsingletonEquiv i₀ x) r_{i₀}⁻¹`. -/
theorem subsingletonEquiv_unitsConjL (l r : ∀ i, (A i)ˣ) (x : ⨂[𝕜] i, A i) :
    subsingletonEquiv i₀ (unitsConjL 𝕜 l r x) =
      (l i₀ : A i₀) * subsingletonEquiv i₀ x * ↑(r i₀)⁻¹ := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c m =>
    simp only [map_smul, unitsConjL_tprod, subsingletonEquiv_apply_tprod, mul_smul_comm,
      smul_mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]

end UnitsConj

end PiTensorProduct
