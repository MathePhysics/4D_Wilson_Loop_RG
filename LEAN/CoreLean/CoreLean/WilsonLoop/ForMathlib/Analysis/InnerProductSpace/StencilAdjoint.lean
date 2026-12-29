module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Stencil

/-!
# Summation by parts for stencils

A stencil `T = stencilOp v A` on the fields `ι × G → E` of a finite additive group `G`, with values
in an inner product space, is transposed by summation by parts: if the coefficients `A(p, i', i)`
have the adjoints `A'(p, i, i')`, then `Σ_b ⟪T f b, g b⟫ = Σ_a ⟪f a, T' g a⟫` with the stencil
`T' = stencilOp (-v) A'` of the opposite shifts and the adjoint coefficients
(`sum_inner_stencilOp_apply`).  So the adjoint of a stencil on the `ℓ²` fields is again a stencil;
for real scalar coefficients it is the stencil of the opposite shifts and the transposed
coefficients (`sum_inner_scalarStencilOp_apply`).  For instance the adjoint of the forward
difference `λ ↦ λ(· + e_μ) - λ` is the backward difference `A ↦ Σ_μ (A_μ(· - e_μ) - A_μ)`.

## Main statements

* `sum_inner_stencilOp_apply`: summation by parts for a stencil with adjoint coefficients.
* `sum_inner_scalarStencilOp_apply`: the same for real scalar coefficients.

## Implementation notes

Goes with `stencilOp` (`RepresentationTheory/Stencil.lean`).  The summation by parts itself is a
reindexing of a sum over the group (`Equiv.sum_comp` along a translation), so the file has no
Mathlib home of its own before `stencilOp` has one.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

variable {𝕜 G P ι ι' E F : Type*} [RCLike 𝕜] [AddCommGroup G] [Fintype G] [Fintype P] [Fintype ι]
  [Fintype ι']

/-- **Summation by parts for a stencil**: if the coefficients `A(p, i', i)` of a stencil on the
fields of a finite additive group have the adjoints `A'(p, i, i')`, then
`Σ_b ⟪stencilOp v A f b, g b⟫ = Σ_a ⟪f a, stencilOp (-v) A' g a⟫`: the transpose of the stencil
is the stencil of the opposite shifts and the adjoint coefficients. -/
theorem sum_inner_stencilOp_apply [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {A : P → ι' → ι → E →ₗ[𝕜] F}
    {A' : P → ι → ι' → F →ₗ[𝕜] E} (hA : ∀ p i' i x y, ⟪A p i' i x, y⟫_𝕜 = ⟪x, A' p i i' y⟫_𝕜)
    (v : P → G) (f : ι × G → E) (g : ι' × G → F) :
    ∑ b, ⟪stencilOp v A f b, g b⟫_𝕜 = ∑ a, ⟪f a, stencilOp (-v) A' g a⟫_𝕜 := by
  simp only [stencilOp_apply, sum_inner, inner_sum, hA, Fintype.sum_prod_type, Pi.neg_apply]
  simp only [← Fintype.sum_prod_type']
  -- reindex the shifted sites: `(i', x, p, i) ↦ (i, x + v p, p, i')`
  exact Fintype.sum_equiv
    { toFun := fun t ↦ (t.2.2.2, t.2.1 + v t.2.2.1, t.2.2.1, t.1)
      invFun := fun s ↦ (s.2.2.2, s.2.1 - v s.2.2.1, s.2.2.1, s.1)
      left_inv := fun t ↦ by simp
      right_inv := fun s ↦ by simp } _ _ fun t ↦ by simp

/-- **Summation by parts for a stencil with real scalar coefficients**:
`Σ_b ⟪T f b, g b⟫ = Σ_a ⟪f a, T' g a⟫` for `T = scalarStencilOp ℝ v c` and the stencil
`T' = scalarStencilOp ℝ (-v) cᵀ` of the opposite shifts and the transposed coefficients
`cᵀ(p, i, i') = c(p, i', i)` (`sum_inner_stencilOp_apply`). -/
theorem sum_inner_scalarStencilOp_apply [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : P → G) (c : P → ι' → ι → ℝ) (f : ι × G → E) (g : ι' × G → E) :
    ∑ b, ⟪scalarStencilOp ℝ v c f b, g b⟫_ℝ =
      ∑ a, ⟪f a, scalarStencilOp ℝ (-v) (fun p i i' ↦ c p i' i) g a⟫_ℝ :=
  sum_inner_stencilOp_apply (fun p i' i x y ↦ by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
      real_inner_smul_right]) v f g
