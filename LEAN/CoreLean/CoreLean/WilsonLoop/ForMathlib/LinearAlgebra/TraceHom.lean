module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# The trace of the two-sided composition on a space of linear maps

For endomorphisms `P` of `N` and `Q` of `M`, the endomorphism `X ↦ P ∘ X ∘ Q` of the space of
linear maps `M →ₗ[R] N` has the trace `Tr P · Tr Q` (`LinearMap.trace_llcomp_comp_lcomp`).
Through the identification `Dual M ⊗ N ≃ (M →ₗ N)` (`dualTensorHomEquiv`) the map is
`Qᵀ ⊗ P`, so that this is the multiplicativity of the trace on tensor products
(`LinearMap.trace_tensorProduct'`) together with `Tr Qᵀ = Tr Q` (`LinearMap.trace_transpose'`).
For `G` acting on `M` and `N` it computes the character of `Hom(M, N)`, `χ(g⁻¹) χ'(g)`
(Mathlib's `Representation.char_linHom`); with arbitrary `P` and `Q` it turns a product of two
traces into one trace, which is how the averages of products of characters are computed in
`ForMathlib/RepresentationTheory/CharacterConvolution.lean`.

## Main statements

* `LinearMap.trace_llcomp_comp_lcomp`: `Tr (X ↦ P ∘ X ∘ Q) = Tr P · Tr Q`.

## Implementation notes

`Matrix.trace_mulLeft_comp_mulRight` (`ForMathlib/LinearAlgebra/Trace.lean`) is the square-matrix
case, proved there in coordinates.  A Mathlib candidate, next to `LinearMap.trace_tensorProduct'`.
-/

open TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

omit [Module.Free R N] [Module.Finite R N] in
/-- On `M →ₗ N ≃ Dual M ⊗ N`, the two-sided composition `X ↦ P ∘ X ∘ Q` is `Qᵀ ⊗ P`. -/
theorem llcomp_comp_lcomp_eq_conj (P : N →ₗ[R] N) (Q : M →ₗ[R] M) :
    llcomp R M N N P ∘ₗ lcomp R N Q =
      (dualTensorHomEquiv R M N).conj (map (Module.Dual.transpose (R := R) Q) P) := by
  rw [LinearEquiv.conj_apply, LinearEquiv.eq_comp_toLinearMap_symm]
  ext f n m
  simp [dualTensorHomEquiv, Module.Dual.transpose_apply]

/-- **The trace of `X ↦ P ∘ X ∘ Q` on `M →ₗ N` is `Tr P · Tr Q`.** -/
theorem trace_llcomp_comp_lcomp (P : N →ₗ[R] N) (Q : M →ₗ[R] M) :
    trace R (M →ₗ[R] N) (llcomp R M N N P ∘ₗ lcomp R N Q) = trace R N P * trace R M Q := by
  rw [llcomp_comp_lcomp_eq_conj, trace_conj', trace_tensorProduct', trace_transpose', mul_comm]

end LinearMap
