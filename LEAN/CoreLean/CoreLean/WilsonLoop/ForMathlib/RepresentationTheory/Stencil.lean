module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.Pi

/-!
# Stencils — finite difference operators on the functions on a group

A *stencil* on the fields `ι × G → V` with components `ι`, on an additive group `G`, is an operator
`(T f)(i', x) = Σ_p Σ_i A(p, i', i) f(i, x + v_p)`, given by finitely many shifts `v_p ∈ G` and
coefficients `A(p, i', i) : V → W` (`stencilOp`): a finite sum of the pull-backs
`f ↦ f(i, · + v_p)` (`LinearMap.funLeft`) followed by pointwise linear maps.  Stencils commute
with the translations of `G` and compose (`stencilOp_comp`), with the sums of the shifts.

The finite difference operators of a lattice gauge theory at the trivial configuration (the
differentials, the Hessian `∂^T ∂`) are stencils on the torus `G = (ℤ/N)^d`, with scalar
coefficients (`scalarStencilOp`).  An operator from the fields of one torus to those of a coarser
one, such as a block average `(Q f)(y) = Σ_p A_p f(L y + v_p)`, is not a stencil: it is a stencil
on the fine torus followed by the decimation `f ↦ f ∘ (y ↦ L y)` (a `LinearMap.funLeft` along an
additive map).

## Main definitions

* `stencilOp v A`: the stencil with the shifts `v` and the coefficients `A`.
* `scalarStencilOp R v c`: the stencil with the scalar coefficients `A(p, i', i) = c(p, i', i) • 1`.

## Main statements

* `stencilOp_apply`, `scalarStencilOp_apply`: the formulas.
* `stencilOp_comp`, `scalarStencilOp_comp`: the composite of two stencils is the stencil of the
  sums of the shifts.
* `scalarStencilOp_apply_mem`: a scalar stencil preserves the submodules of values.
-/

@[expose] public section

open Finset

variable {R G P Q ι ι' ι'' V W U : Type*} [Semiring R] [Fintype P] [Fintype Q] [Fintype ι]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid U] [Module R U]

section Add

variable [Add G]

/-- **A stencil** on the fields `ι × G → V`: the operator
`(T f)(i', x) = Σ_p Σ_i A(p, i', i) f(i, x + v_p)`, with the shifts `v_p ∈ G` and the coefficients
`A(p, i', i) : V → W`, indexed by a finite type `P`: the sum over `p` and `i` of the pull-back
along `(i', x) ↦ (i, x + v_p)` (`LinearMap.funLeft`) followed by the pointwise maps
`A(p, i', i)`. -/
def stencilOp (v : P → G) (A : P → ι' → ι → V →ₗ[R] W) : (ι × G → V) →ₗ[R] (ι' × G → W) :=
  ∑ p, ∑ i, LinearMap.pi (fun b : ι' × G ↦ A p b.1 i ∘ₗ LinearMap.proj b) ∘ₗ
    LinearMap.funLeft R V fun b : ι' × G ↦ (i, b.2 + v p)

@[simp]
theorem stencilOp_apply (v : P → G) (A : P → ι' → ι → V →ₗ[R] W) (f : ι × G → V) (b : ι' × G) :
    stencilOp v A f b = ∑ p, ∑ i, A p b.1 i (f (i, b.2 + v p)) := by
  simp [stencilOp, LinearMap.funLeft_apply]

end Add

/-- **Stencils compose**: the composite is the stencil of the sums of the shifts, with the
products of the coefficients summed over the intermediate components. -/
theorem stencilOp_comp [AddSemigroup G] [Fintype ι'] (v : P → G) (A : P → ι' → ι → V →ₗ[R] W)
    (w : Q → G) (B : Q → ι'' → ι' → W →ₗ[R] U) :
    stencilOp w B ∘ₗ stencilOp v A =
      stencilOp (fun q : Q × P ↦ w q.1 + v q.2) fun q i'' i ↦ ∑ i', B q.1 i'' i' ∘ₗ A q.2 i' i := by
  refine LinearMap.ext fun f ↦ funext fun b ↦ ?_
  simp only [LinearMap.comp_apply, stencilOp_apply, map_sum, Fintype.sum_prod_type,
    LinearMap.sum_apply, add_assoc]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm

/-! ### Stencils with scalar coefficients -/

section Scalar

variable {S : Type*} [Semiring S] [Module S V] [SMulCommClass R S V]

variable (R) in
/-- **A stencil with scalar coefficients**, `A(p, i', i) = c(p, i', i) • 1`:
`(T f)(i', x) = Σ_p Σ_i c(p, i', i) f(i, x + v_p)`.  The finite difference operators of a lattice
at the trivial configuration are of this kind, with the same coefficients on all the spaces of
values. -/
def scalarStencilOp [Add G] (v : P → G) (c : P → ι' → ι → S) : (ι × G → V) →ₗ[R] (ι' × G → V) :=
  stencilOp v fun p i' i ↦ c p i' i • LinearMap.id

/-- A scalar stencil is the stencil of the coefficients `c(p, i', i) • 1`. -/
theorem scalarStencilOp_eq_stencilOp [Add G] (v : P → G) (c : P → ι' → ι → S) :
    (scalarStencilOp R v c : (ι × G → V) →ₗ[R] (ι' × G → V)) =
      stencilOp v fun p i' i ↦ c p i' i • LinearMap.id :=
  rfl

@[simp]
theorem scalarStencilOp_apply [Add G] (v : P → G) (c : P → ι' → ι → S) (f : ι × G → V)
    (b : ι' × G) :
    scalarStencilOp R v c f b = ∑ p, ∑ i, c p b.1 i • f (i, b.2 + v p) := by
  simp [scalarStencilOp]

/-- **Scalar stencils compose**, with the sums of the shifts and the products of the
coefficients. -/
theorem scalarStencilOp_comp [AddSemigroup G] [Fintype ι'] (v : P → G) (c : P → ι' → ι → S)
    (w : Q → G) (c' : Q → ι'' → ι' → S) :
    (scalarStencilOp R w c' : (ι' × G → V) →ₗ[R] _) ∘ₗ scalarStencilOp R v c =
      scalarStencilOp R (fun q : Q × P ↦ w q.1 + v q.2) fun q i'' i ↦
        ∑ i', c' q.1 i'' i' * c q.2 i' i := by
  unfold scalarStencilOp
  rw [stencilOp_comp]
  congr
  funext q i'' i
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i' _ ↦ by
    rw [LinearMap.smul_comp, LinearMap.id_comp, mul_smul]

/-- **A scalar stencil preserves a submodule of values.** -/
theorem scalarStencilOp_apply_mem [Add G] (v : P → G) (c : P → ι' → ι → S) {M : Submodule S V}
    {f : ι × G → V} (hf : ∀ a, f a ∈ M) (b : ι' × G) :
    scalarStencilOp R v c f b ∈ M := by
  rw [scalarStencilOp_apply]
  exact sum_mem fun p _ ↦ sum_mem fun i _ ↦ M.smul_mem _ (hf _)

end Scalar
