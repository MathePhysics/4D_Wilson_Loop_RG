module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Complexification
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSesq

/-!
# The complexification of a real inner product space as a complex inner product space

Let `E` be a real form of a complex vector space `V` (`RealForm`), `E` a real inner product
space.  The sesquilinear extension `b = RealForm.sesqExtend e (innerₗ E)` of the inner product of
`E` is a complex inner product on `V`: it is conjugate symmetric
(`RealForm.conj_sesqExtend_inner`) and positive definite (`RealForm.sesqExtend_inner_self`).
`V` carries no norm of its own in the applications (the `𝔤^c`-valued functions on a cell), so the
inner product space is put on a copy of `V`, `RealForm.WithInner e`, with `⟪x, y⟫ = b(y, x)`
(Mathlib's inner product is conjugate linear in the first argument, `RealForm.sesqExtend` in the
second).  It restricts to the inner product of `E` (`RealForm.inner_toWithInner_incl_incl`).

On it the adjoint `RealForm.adjoint` of a complex linear map is `LinearMap.adjoint`
(`RealForm.linearMap_adjoint_arrowCongr`), so the self-adjoint operators of `RealForm.adjoint`
are the symmetric ones (`RealForm.isSymmetric_conj_iff`), and the theory of complex inner product
spaces applies to the complexified fields and their Bloch fibres.  Positive definiteness is
compared in `Complex/RealFormPosDef.lean`.

## Main definitions

* `RealForm.WithInner e`: the copy of `V` with the inner product of `e`, a structure with one
  field `RealForm.WithInner.ofInner`.
* `RealForm.toWithInner e : V ≃ₗ[ℂ] e.WithInner`: the identification.
* `RealForm.innerCore e`: the inner product `⟪x, y⟫ = b(y, x)`, an `InnerProductSpace.Core`.

## Main statements

* `RealForm.inner_toWithInner`, `RealForm.inner_def`: `⟪x, y⟫ = b(y, x)`;
  `RealForm.inner_toWithInner_incl_incl`: on `E` it is the inner product of `E`;
  `RealForm.norm_toWithInner_sq`: `‖x‖² = ‖Re x‖² + ‖Im x‖²`, so the inclusion of `E` is
  isometric (`RealForm.norm_toWithInner_incl`) and the parts are bounded by the norm
  (`RealForm.norm_reHom_le`, `RealForm.norm_imHom_le`).
* `RealForm.linearMap_adjoint_arrowCongr`, `RealForm.linearMap_adjoint_conj`: `RealForm.adjoint`
  is the adjoint of the inner product spaces.
* `RealForm.isSymmetric_conj_iff`: the self-adjoint operators are the symmetric ones.

## Implementation notes

`WithInner` is a one-field structure, as `WithLp` is, so that the inner product of `V` cannot be
confused with a norm or an inner product which `V` may carry for another reason; its additive
group and its module are those of `V`, transported along the equivalence (`Equiv.addCommGroup`,
`AddEquiv.module`), as for `WithLp`.  The
normed group is that of `InnerProductSpace.Core.toNormedAddCommGroup` and the inner product space
that of `InnerProductSpace.ofCore`.  Maps of `V` are transported by `LinearEquiv.arrowCongr` and
`LinearEquiv.conj` along `toWithInner`; the latter is an algebra equivalence, so it commutes with
`Ring.inverse` (`map_ringInverse`).

Upstream's `SpectralTheorem.Complexification` (in `LEAN/Libraries/SpectralTheorem`, not importable
from `CoreLean`) puts the same inner product on the concrete complexification `E ⊕ iE`; the names
`inner_def` and `norm_toWithInner_sq` follow its `inner_def` and `norm_sq_eq`.  Mathlib has inner
products on the tensor products `E ⊗[𝕜] F` of inner product spaces over the same field `𝕜`
(`Mathlib/Analysis/InnerProductSpace/TensorProduct.lean`), not on the complexification
`ℂ ⊗[ℝ] E` of a real one.

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"): the fibres of the operators
  at `U = 1` act on the complexified fields of a cell, with their inner product.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace RealForm

variable {E E' V V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] (e : RealForm E V) (e' : RealForm E' V')

/-- **The complexification with its inner product**: a copy of `V`, on which the sesquilinear
extension of the inner product of the real form `E` is the inner product. -/
@[ext]
structure WithInner (e : RealForm E V) where
  /-- The element of `V` as an element of `e.WithInner`. -/
  toInner ::
  /-- The element of `e.WithInner` as an element of `V`. -/
  ofInner : V

/-- The equivalence of `e.WithInner` with `V`. -/
def withInnerEquiv : e.WithInner ≃ V where
  toFun := WithInner.ofInner
  invFun := WithInner.toInner
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup e.WithInner := e.withInnerEquiv.addCommGroup

/-- The equivalence of `e.WithInner` with `V`, as a group isomorphism. -/
def withInnerAddEquiv : e.WithInner ≃+ V where
  __ := e.withInnerEquiv
  map_add' _ _ := rfl

instance : Module ℂ e.WithInner := e.withInnerAddEquiv.module ℂ

/-- **The identification `V ≃ₗ[ℂ] e.WithInner`.** -/
def toWithInner : V ≃ₗ[ℂ] e.WithInner where
  __ := e.withInnerAddEquiv.symm
  map_smul' _ _ := rfl

@[simp]
theorem toWithInner_apply (x : V) : e.toWithInner x = WithInner.toInner x :=
  rfl

@[simp]
theorem toWithInner_symm_apply (x : e.WithInner) : e.toWithInner.symm x = x.ofInner :=
  rfl

/-- **The inner product of the complexification**: `⟪x, y⟫ = b(y, x)` for the sesquilinear
extension `b` of the inner product of `E`, conjugate linear in `x`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℂ e.WithInner where
  inner x y := e.sesqExtend (innerₗ E) y.ofInner x.ofInner
  conj_inner_symm x y := e.conj_sesqExtend_inner _ _
  re_inner_nonneg x := by
    simp only [sesqExtend_inner_self, RCLike.re_to_complex, Complex.ofReal_re]
    positivity
  add_left x y z := map_add (e.sesqExtend (innerₗ E) z.ofInner) x.ofInner y.ofInner
  smul_left x y r := (e.sesqExtend (innerₗ E) y.ofInner).map_smulₛₗ r x.ofInner
  definite x hx := e.toWithInner.symm.injective <| by
    rwa [map_zero, toWithInner_symm_apply, ← e.sesqExtend_inner_self_eq_zero]

instance : NormedAddCommGroup e.WithInner :=
  e.innerCore.toNormedAddCommGroup

instance : InnerProductSpace ℂ e.WithInner :=
  InnerProductSpace.ofCore e.innerCore.toCore

/-- **The inner product of the complexification** is the sesquilinear extension of that of `E`:
`⟪x, y⟫ = b(y, x)`. -/
theorem inner_def (x y : e.WithInner) :
    ⟪x, y⟫_ℂ = e.sesqExtend (innerₗ E) y.ofInner x.ofInner :=
  rfl

@[simp]
theorem inner_toWithInner (x y : V) :
    ⟪e.toWithInner x, e.toWithInner y⟫_ℂ = e.sesqExtend (innerₗ E) y x :=
  rfl

/-- **The inner product of the complexification restricts to that of `E`.** -/
@[simp]
theorem inner_toWithInner_incl_incl (a c : E) :
    ⟪e.toWithInner (e.incl a), e.toWithInner (e.incl c)⟫_ℂ = (⟪a, c⟫_ℝ : ℂ) := by
  rw [inner_toWithInner, sesqExtend_incl_incl, innerₗ_apply_apply, real_inner_comm]

/-- **The norm of the complexification**: `‖x‖² = ‖Re x‖² + ‖Im x‖²`. -/
theorem norm_toWithInner_sq (x : V) :
    ‖e.toWithInner x‖ ^ 2 = ‖e.reHom x‖ ^ 2 + ‖e.imHom x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_toWithInner, sesqExtend_inner_self,
    RCLike.re_to_complex, Complex.ofReal_re]

/-- **The inclusion of `E` is isometric.** -/
theorem norm_toWithInner_incl (x : E) : ‖e.toWithInner (e.incl x)‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    e.inner_toWithInner_incl_incl, real_inner_self_eq_norm_sq]
  exact Complex.ofReal_re _

/-- The real part is bounded by the norm: `‖Re v‖ ≤ ‖v‖`. -/
theorem norm_reHom_le (v : V) : ‖e.reHom v‖ ≤ ‖e.toWithInner v‖ :=
  le_of_sq_le_sq (by rw [e.norm_toWithInner_sq]; exact le_add_of_nonneg_right (sq_nonneg _))
    (norm_nonneg _)

/-- The imaginary part is bounded by the norm: `‖Im v‖ ≤ ‖v‖`. -/
theorem norm_imHom_le (v : V) : ‖e.imHom v‖ ≤ ‖e.toWithInner v‖ :=
  le_of_sq_le_sq (by rw [e.norm_toWithInner_sq]; exact le_add_of_nonneg_left (sq_nonneg _))
    (norm_nonneg _)

/-- The form of a transported operator is the extended form of the operator. -/
theorem inner_conj_apply (A : Module.End ℂ V) (v : V) :
    ⟪e.toWithInner v, e.toWithInner.conj A (e.toWithInner v)⟫_ℂ =
      e.sesqExtend (innerₗ E) (A v) v :=
  rfl

instance [FiniteDimensional ℝ E] : FiniteDimensional ℂ e.WithInner :=
  have := e.finiteDimensional_complex
  e.toWithInner.finiteDimensional

instance [FiniteDimensional ℝ E] : CompleteSpace e.WithInner :=
  FiniteDimensional.completeSpace ℂ _

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **`RealForm.adjoint` is the adjoint of the complex inner product spaces**: transported to
`WithInner`, the adjoint `RealForm.adjoint e e' T` of the extended inner products is
`LinearMap.adjoint` (`RealForm.isAdjointPair_adjoint`). -/
theorem linearMap_adjoint_arrowCongr (T : V →ₗ[ℂ] V') :
    LinearMap.adjoint (e.toWithInner.arrowCongr e'.toWithInner T) =
      e'.toWithInner.arrowCongr e.toWithInner (e.adjoint e' T) := by
  refine ((LinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  exact (e.isAdjointPair_adjoint e' T y.ofInner x.ofInner).symm

/-- `RealForm.adjoint` of an operator, transported along `LinearEquiv.conj`. -/
theorem linearMap_adjoint_conj (A : Module.End ℂ V) :
    LinearMap.adjoint (e.toWithInner.conj A) = e.toWithInner.conj (e.adjoint e A) :=
  e.linearMap_adjoint_arrowCongr e A

/-- **An operator is self-adjoint for the extended inner product exactly when it is symmetric**
in the complex inner product space. -/
theorem isSymmetric_conj_iff {A : Module.End ℂ V} :
    (e.toWithInner.conj A).IsSymmetric ↔ e.adjoint e A = A := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, IsSelfAdjoint, LinearMap.star_eq_adjoint,
    linearMap_adjoint_conj, e.toWithInner.conj.injective.eq_iff]

end RealForm
