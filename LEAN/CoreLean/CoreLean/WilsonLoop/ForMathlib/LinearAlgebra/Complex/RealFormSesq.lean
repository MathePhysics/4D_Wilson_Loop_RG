module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMap
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.SesquilinearForm.PiSum

/-!
# The sesquilinear extension of a real bilinear form along a real form

Let `E` be a real form of a complex vector space `V` (`RealForm`), `V = E ⊕ iE`.  A real bilinear
form `β` on `E` extends uniquely to a form `b` on `V` which is linear in the first argument and
conjugate linear in the second (`RealForm.sesqExtend`),

`b(a + ib, c + id) = β(a, c) + β(b, d) + i (β(b, c) - β(a, d))`,

the form `B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` of Mathlib's adjoint pairs (`LinearMap.IsAdjointPair`).  Two such
forms which agree on `E × E` are equal (`RealForm.sesq_ext`), so the complex linear extensions of
real maps `f`, `g` which are adjoint for `β`, `β'` are adjoint for the extended forms
(`RealForm.isAdjointPair_extendHom`).

For the inner product of a real inner product space `E` the extension is positive definite
(`RealForm.sesqExtend_inner_self`), and for finite-dimensional `E`, `E'` every complex linear map
`T : V → V'` has an adjoint for the extended inner products (`RealForm.adjoint`): writing
`T = f̃ + i g̃` with real maps `f`, `g` (`RealForm.extendHom_re_add_I_smul_extendHom_im`), it is
`f̃ᵀ - i g̃ᵀ`.  It is the only map adjoint to `T` (`RealForm.eq_adjoint_of_isAdjointPair`), and the
adjoint of the extension of a real map is the extension of its adjoint
(`RealForm.adjoint_extendHom`).  On the `𝔤^c`-valued fields of a lattice, with the real form of the
`𝔤`-valued fields, this is the conjugate transpose of the operators and of their Bloch fibres
(Supplement `S-sec:symbols`, "Symbols").

## Main definitions

* `RealForm.sesqExtend e β`: the sesquilinear extension of a real bilinear form `β`.
* `RealForm.reHom e`, `RealForm.imHom e`: the real and imaginary parts `V →ₗ[ℝ] E`.
* `RealForm.adjoint e e' T`: the adjoint of a complex linear map for the extended inner products;
  `RealForm.adjointₛₗ e e'`, the same as a conjugate linear map.

## Main statements

* `RealForm.sesqExtend_incl_incl`: `b(a, c) = β(a, c)` on `E`; `RealForm.sesq_ext`: uniqueness.
* `RealForm.isAdjointPair_extendHom`: extensions of adjoint real maps are adjoint.
* `RealForm.sesqExtend_inner_self`, `RealForm.sesqExtend_inner_self_eq_zero`: the extended inner
  product is positive definite.
* `RealForm.conj_sesqExtend_inner`: it is conjugate symmetric.
* `RealForm.isAdjointPair_adjoint`, `RealForm.eq_adjoint_of_isAdjointPair`,
  `RealForm.adjoint_extendHom`, `RealForm.extendHom_adjoint_continuousLinearMap`,
  `RealForm.adjoint_add`, `RealForm.adjoint_smul`.
* `RealForm.adjoint_adjoint`, `RealForm.adjoint_id`, `RealForm.adjoint_comp`: the adjoint is an
  involution reversing composition; `RealForm.isUnit_adjoint_iff`, `RealForm.adjoint_ringInverse`:
  it commutes with the inverse.
* `RealForm.ker_adjoint_comp_self`: `T*T` and `T` have the same kernel;
  `RealForm.sesqExtend_adjoint_comp_self_apply`: `b(x, T^*T x) = ‖T x‖²`;
  `RealForm.sesqExtend_inner_eq_zero_of_mem_range_adjoint`: `ker Q ⊥ ran Q^*`;
  `RealForm.eq_zero_of_adjoint_comp_self_apply_mem_range_adjoint`: `Qx = 0` and
  `T^*Tx ∈ ran Q^*` give `Tx = 0`;
  `RealForm.ker_adjoint_comp_self_add_add`: the Gram operator `Σ_i T_i^*T_i` of three maps has
  their joint kernel;
  `RealForm.injective_adjoint_of_surjective`: the adjoint of a surjective map is injective.
* `RealForm.sesqExtend_piLp_inner`: on the functions with values in a real form, the extension of
  the inner product of `PiLp 2` is the sum over the points of the extended inner product
  (`LinearMap.piSum`).

## Implementation notes

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RealForm

variable {E E' V V' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (e : RealForm E V)
  (e' : RealForm E' V')

/-! ### The real and imaginary parts -/

/-- **The real part** `a + ib ↦ a` of a real form. -/
def reHom : V →ₗ[ℝ] E :=
  LinearMap.fst ℝ E E ∘ₗ e.equiv.symm.toLinearMap

/-- **The imaginary part** `a + ib ↦ b` of a real form. -/
def imHom : V →ₗ[ℝ] E :=
  LinearMap.snd ℝ E E ∘ₗ e.equiv.symm.toLinearMap

@[simp]
theorem reHom_equiv (a b : E) : e.reHom (e.equiv (a, b)) = a := by
  simp [reHom]

@[simp]
theorem imHom_equiv (a b : E) : e.imHom (e.equiv (a, b)) = b := by
  simp [imHom]

/-- `v = ℜv + i ℑv`. -/
theorem incl_reHom_add_I_smul_incl_imHom (v : V) :
    e.incl (e.reHom v) + Complex.I • e.incl (e.imHom v) = v := by
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.surjective v
  rw [reHom_equiv, imHom_equiv, e.equiv_apply]

/-! ### Sesquilinear forms -/

/-- **A sesquilinear form on `V × V'` is determined by its values on the real forms `E × E'`.** -/
theorem sesq_ext {B B' : V →ₗ[ℂ] V' →ₗ⋆[ℂ] ℂ}
    (h : ∀ a c, B (e.incl a) (e'.incl c) = B' (e.incl a) (e'.incl c)) : B = B' := by
  refine e.ext_incl fun a ↦ LinearMap.ext fun v ↦ ?_
  rw [← e'.incl_reHom_add_I_smul_incl_imHom v, map_add, map_add, LinearMap.map_smulₛₗ,
    LinearMap.map_smulₛₗ, h, h]

/-- **The conjugate linear extension of a real linear form**: `a + ib ↦ f(a) - i f(b)`. -/
def extendConj (f : E →ₗ[ℝ] ℝ) : V →ₗ⋆[ℂ] ℂ :=
  (starLinearEquiv ℂ (A := ℂ)).toLinearMap.comp
    (e.extendLinear (Complex.ofRealCLM.toLinearMap ∘ₗ f))

theorem extendConj_incl (f : E →ₗ[ℝ] ℝ) (a : E) : e.extendConj f (e.incl a) = f a := by
  simp [extendConj]

/-- `f̄(a + ib) = f(a) - i f(b)`. -/
theorem extendConj_apply (f : E →ₗ[ℝ] ℝ) (v : V) :
    e.extendConj f v = (f (e.reHom v) : ℂ) - Complex.I * f (e.imHom v) := by
  conv_lhs => rw [← e.incl_reHom_add_I_smul_incl_imHom v]
  rw [map_add, LinearMap.map_smulₛₗ, extendConj_incl, extendConj_incl, Complex.conj_I, smul_eq_mul,
    neg_mul, sub_eq_add_neg]

/-- **The sesquilinear extension of a real bilinear form** `β` on a real form `E` of `V`: the form
`b` on `V`, linear in the first and conjugate linear in the second argument, with
`b(a, c) = β(a, c)` on `E` (`sesqExtend_incl_incl`), unique as such (`sesq_ext`). -/
def sesqExtend (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ :=
  e.extendLinear
    { toFun := fun a ↦ e.extendConj (β a)
      map_add' := fun a a' ↦ LinearMap.ext fun v ↦ by
        simp only [extendConj_apply, map_add, LinearMap.add_apply, Complex.ofReal_add]
        ring
      map_smul' := fun r a ↦ LinearMap.ext fun v ↦ by
        simp only [extendConj_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
        ring }

theorem sesqExtend_incl (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a : E) :
    e.sesqExtend β (e.incl a) = e.extendConj (β a) :=
  e.extendLinear_incl _ a

/-- `b(a, c) = β(a, c)` on the real form. -/
@[simp]
theorem sesqExtend_incl_incl (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a c : E) :
    e.sesqExtend β (e.incl a) (e.incl c) = β a c := by
  rw [sesqExtend_incl, extendConj_incl]

/-- `b(a + ib, c + id) = β(a, c) + β(b, d) + i (β(b, c) - β(a, d))`. -/
theorem sesqExtend_apply (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y : V) :
    e.sesqExtend β x y = ((β (e.reHom x) (e.reHom y) + β (e.imHom x) (e.imHom y) : ℝ) : ℂ) +
      Complex.I * (β (e.imHom x) (e.reHom y) - β (e.reHom x) (e.imHom y) : ℝ) := by
  conv_lhs => rw [← e.incl_reHom_add_I_smul_incl_imHom x]
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, sesqExtend_incl,
    sesqExtend_incl, extendConj_apply, extendConj_apply, smul_eq_mul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The extensions of adjoint real maps are adjoint for the extended forms**: if
`β'(f a, c) = β(a, g c)`, then `b'(f̃ x, y) = b(x, g̃ y)`. -/
theorem isAdjointPair_extendHom {β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {β' : E' →ₗ[ℝ] E' →ₗ[ℝ] ℝ}
    {f : E →ₗ[ℝ] E'} {g : E' →ₗ[ℝ] E} (h : ∀ a c, β' (f a) c = β a (g c)) :
    LinearMap.IsAdjointPair (e.sesqExtend β) (e'.sesqExtend β') (e.extendHom e' f)
      (e'.extendHom e g) := by
  refine LinearMap.isAdjointPair_iff_comp_eq_compl₂.2 (e.sesq_ext e' fun a c ↦ ?_)
  simp [h]

/-! ### The extended inner product and the adjoint -/

section Inner

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E']
  [InnerProductSpace ℝ E'] (e : RealForm E V) (e' : RealForm E' V')

/-- **The extended inner product is positive**: `b(a + ib, a + ib) = |a|² + |b|²`. -/
theorem sesqExtend_inner_self (v : V) :
    e.sesqExtend (innerₗ E) v v = (‖e.reHom v‖ ^ 2 + ‖e.imHom v‖ ^ 2 : ℝ) := by
  rw [sesqExtend_apply, innerₗ_apply_apply, innerₗ_apply_apply, innerₗ_apply_apply,
    innerₗ_apply_apply, real_inner_comm (e.reHom v) (e.imHom v), sub_self, Complex.ofReal_zero,
    mul_zero, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- **The extended inner product is definite.** -/
theorem sesqExtend_inner_self_eq_zero {v : V} : e.sesqExtend (innerₗ E) v v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [sesqExtend_inner_self, Complex.ofReal_eq_zero] at h
  have h₁ : ‖e.reHom v‖ = 0 := by nlinarith [sq_nonneg ‖e.reHom v‖, sq_nonneg ‖e.imHom v‖]
  have h₂ : ‖e.imHom v‖ = 0 := by nlinarith [sq_nonneg ‖e.reHom v‖, sq_nonneg ‖e.imHom v‖]
  rw [← e.incl_reHom_add_I_smul_incl_imHom v, norm_eq_zero.1 h₁, norm_eq_zero.1 h₂]
  simp

/-- **The extended inner product is conjugate symmetric**: `b(x, y) = conj b(y, x)`. -/
theorem conj_sesqExtend_inner (x y : V) :
    conj (e.sesqExtend (innerₗ E) y x) = e.sesqExtend (innerₗ E) x y := by
  simp only [sesqExtend_apply, innerₗ_apply_apply, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, real_inner_comm (e.reHom x), real_inner_comm (e.imHom x)]
  push_cast
  ring

/-- **A complex linear map is `f̃ + i g̃`** for its real and imaginary parts `f = ℜ ∘ T ∘ incl`,
`g = ℑ ∘ T ∘ incl`. -/
theorem extendHom_re_add_I_smul_extendHom_im (T : V →ₗ[ℂ] V') :
    e.extendHom e' (e'.reHom ∘ₗ T.restrictScalars ℝ ∘ₗ e.incl) +
      Complex.I • e.extendHom e' (e'.imHom ∘ₗ T.restrictScalars ℝ ∘ₗ e.incl) = T :=
  e.ext_incl fun a ↦ by
    simp [e'.incl_reHom_add_I_smul_incl_imHom]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **The adjoint of a complex linear map between complexifications of real inner product
spaces**: for `T = f̃ + i g̃` (`extendHom_re_add_I_smul_extendHom_im`), the map `f̃ᵀ - i g̃ᵀ`,
adjoint to `T` for the extended inner products (`isAdjointPair_adjoint`), and the only such map
(`eq_adjoint_of_isAdjointPair`).  On the `𝔤^c`-valued fields of a lattice it is the conjugate
transpose. -/
def adjoint (T : V →ₗ[ℂ] V') : V' →ₗ[ℂ] V :=
  e'.extendHom e (e'.reHom ∘ₗ T.restrictScalars ℝ ∘ₗ e.incl).adjoint -
    Complex.I • e'.extendHom e (e'.imHom ∘ₗ T.restrictScalars ℝ ∘ₗ e.incl).adjoint

/-- **The adjoint is adjoint**: `b'(T x, y) = b(x, T* y)` for the extended inner products. -/
theorem isAdjointPair_adjoint (T : V →ₗ[ℂ] V') :
    LinearMap.IsAdjointPair (e.sesqExtend (innerₗ E)) (e'.sesqExtend (innerₗ E')) T
      (e.adjoint e' T) := by
  set f := e'.reHom ∘ₗ T.restrictScalars ℝ ∘ₗ e.incl
  set g := e'.imHom ∘ₗ T.restrictScalars ℝ ∘ₗ e.incl
  have hf := e.isAdjointPair_extendHom e' (β := innerₗ E) (β' := innerₗ E') (f := f)
    (g := f.adjoint) fun a c ↦ by simp [LinearMap.adjoint_inner_right]
  have hg := e.isAdjointPair_extendHom e' (β := innerₗ E) (β' := innerₗ E') (f := g)
    (g := g.adjoint) fun a c ↦ by simp [LinearMap.adjoint_inner_right]
  intro x y
  conv_lhs => rw [← e.extendHom_re_add_I_smul_extendHom_im e' T]
  rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, hf x y, hg x y, adjoint, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, LinearMap.map_smulₛₗ, Complex.conj_I, smul_eq_mul, smul_eq_mul]
  ring

/-- **The adjoint is unique**: a map `T'` adjoint to `T` for the extended inner products is
`RealForm.adjoint e e' T` (the extended inner product being definite). -/
theorem eq_adjoint_of_isAdjointPair {T : V →ₗ[ℂ] V'} {T' : V' →ₗ[ℂ] V}
    (h : LinearMap.IsAdjointPair (e.sesqExtend (innerₗ E)) (e'.sesqExtend (innerₗ E')) T T') :
    T' = e.adjoint e' T := by
  refine LinearMap.ext fun y ↦ ?_
  have hx (x : V) : e.sesqExtend (innerₗ E) x (T' y - e.adjoint e' T y) = 0 := by
    rw [map_sub, ← h x y, ← e.isAdjointPair_adjoint e' T x y, sub_self]
  exact sub_eq_zero.1 ((e.sesqExtend_inner_self_eq_zero).1 (hx _))

/-- **The adjoint of the extension of a real map is the extension of its adjoint.** -/
theorem adjoint_extendHom (f : E →ₗ[ℝ] E') :
    e.adjoint e' (e.extendHom e' f) = e'.extendHom e f.adjoint :=
  (e.eq_adjoint_of_isAdjointPair e' (e.isAdjointPair_extendHom e' fun a c ↦ by
    simp [LinearMap.adjoint_inner_right])).symm

/-- **The extension of `Q A Q^*` is `Q A Q^*` of the extensions** (`RealForm.adjoint_extendHom`,
`RealForm.extendHom_comp`). -/
theorem extend_comp_comp_adjoint (A : Module.End ℝ E) (Q : E →ₗ[ℝ] E') :
    e'.extend (Q ∘ₗ A ∘ₗ Q.adjoint) =
      e.extendHom e' Q ∘ₗ e.extend A ∘ₗ e.adjoint e' (e.extendHom e' Q) := by
  rw [adjoint_extendHom, ← extendHom_self e, ← extendHom_comp, ← extendHom_comp, extendHom_self]

/-- **The extension of the transpose of a continuous linear map is the adjoint of its
extension** (`adjoint_extendHom`). -/
theorem extendHom_adjoint_continuousLinearMap (f : E →L[ℝ] E') :
    e'.extendHom e (ContinuousLinearMap.adjoint f : E' →ₗ[ℝ] E) =
      e.adjoint e' (e.extendHom e' (f : E →ₗ[ℝ] E')) := by
  rw [adjoint_extendHom, ContinuousLinearMap.adjoint_toLinearMap]

/-- **The adjoint is additive.** -/
@[simp]
theorem adjoint_add (T S : V →ₗ[ℂ] V') :
    e.adjoint e' (T + S) = e.adjoint e' T + e.adjoint e' S :=
  (e.eq_adjoint_of_isAdjointPair e' fun x y ↦ by
    rw [LinearMap.add_apply, map_add, LinearMap.add_apply, e.isAdjointPair_adjoint e' T x y,
      e.isAdjointPair_adjoint e' S x y, LinearMap.add_apply, map_add]).symm

/-- **The adjoint is conjugate homogeneous**: `(c T)^* = c̄ T^*`. -/
@[simp]
theorem adjoint_smul (c : ℂ) (T : V →ₗ[ℂ] V') :
    e.adjoint e' (c • T) = conj c • e.adjoint e' T :=
  (e.eq_adjoint_of_isAdjointPair e' fun x y ↦ by
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, e.isAdjointPair_adjoint e' T x y,
      LinearMap.smul_apply, LinearMap.map_smulₛₗ, Complex.conj_conj]).symm

/-- **The adjoint is conjugate linear** (`adjoint_add`, `adjoint_smul`): `RealForm.adjoint` as a
semilinear map for the complex conjugation.  So it is continuous for the module topologies of the
spaces of linear maps (`IsModuleTopology.continuous_of_linearMapₛₗ`). -/
@[simps]
def adjointₛₗ : (V →ₗ[ℂ] V') →ₗ⋆[ℂ] (V' →ₗ[ℂ] V) where
  toFun := e.adjoint e'
  map_add' := e.adjoint_add e'
  map_smul' := e.adjoint_smul e'

@[simp]
theorem adjoint_zero : e.adjoint e' (0 : V →ₗ[ℂ] V') = 0 :=
  map_zero (e.adjointₛₗ e')

/-- **The adjoint of the adjoint is the map**: `b(T^* y, x) = conj b'(T x, y) = b'(y, T x)`. -/
@[simp]
theorem adjoint_adjoint (T : V →ₗ[ℂ] V') : e'.adjoint e (e.adjoint e' T) = T :=
  (e'.eq_adjoint_of_isAdjointPair e fun y x ↦ by
    rw [← e.conj_sesqExtend_inner, ← e.isAdjointPair_adjoint e' T x y,
      e'.conj_sesqExtend_inner]).symm

@[simp]
theorem adjoint_id : e.adjoint e (LinearMap.id : V →ₗ[ℂ] V) = LinearMap.id :=
  (e.eq_adjoint_of_isAdjointPair e fun _ _ ↦ rfl).symm

/-- **The adjoint reverses composition**: `(S T)^* = T^* S^*`. -/
theorem adjoint_comp {E'' V'' : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
    [FiniteDimensional ℝ E''] [AddCommGroup V''] [Module ℂ V''] (e'' : RealForm E'' V'')
    (S : V' →ₗ[ℂ] V'') (T : V →ₗ[ℂ] V') :
    e.adjoint e'' (S ∘ₗ T) = e.adjoint e' T ∘ₗ e'.adjoint e'' S :=
  (e.eq_adjoint_of_isAdjointPair e'' fun x z ↦ by
    rw [LinearMap.comp_apply, e'.isAdjointPair_adjoint e'' S, e.isAdjointPair_adjoint e' T,
      LinearMap.comp_apply]).symm

/-- **The adjoints of an invertible operator and of its inverse are inverse**: `A^* (A⁻¹)^* = 1`
(`adjoint_comp`). -/
theorem adjoint_mul_adjoint_inv (u : (Module.End ℂ V)ˣ) :
    e.adjoint e ↑u * e.adjoint e ↑u⁻¹ = 1 := by
  rw [Module.End.mul_eq_comp, ← adjoint_comp, ← Module.End.mul_eq_comp, Units.inv_mul,
    Module.End.one_eq_id, adjoint_id]

/-- **The adjoints of an invertible operator and of its inverse are inverse**: `(A⁻¹)^* A^* = 1`
(`adjoint_comp`). -/
theorem adjoint_inv_mul_adjoint (u : (Module.End ℂ V)ˣ) :
    e.adjoint e ↑u⁻¹ * e.adjoint e ↑u = 1 := by
  simpa using e.adjoint_mul_adjoint_inv u⁻¹

/-- **An operator is invertible exactly when its adjoint is.** -/
@[simp]
theorem isUnit_adjoint_iff {A : Module.End ℂ V} : IsUnit (e.adjoint e A) ↔ IsUnit A := by
  have key (B : Module.End ℂ V) : IsUnit B → IsUnit (e.adjoint e B) := by
    rintro ⟨u, rfl⟩
    exact ⟨⟨_, _, e.adjoint_mul_adjoint_inv u, e.adjoint_inv_mul_adjoint u⟩, rfl⟩
  exact ⟨fun h ↦ by simpa using key _ h, key A⟩

/-- **The adjoint commutes with the inverse**: `(A⁻¹)^* = (A^*)⁻¹`, both `0` when `A` is not
invertible (`Ring.inverse`). -/
theorem adjoint_ringInverse (A : Module.End ℂ V) :
    e.adjoint e (Ring.inverse A) = Ring.inverse (e.adjoint e A) := by
  by_cases hA : IsUnit A
  · obtain ⟨u, rfl⟩ := hA
    rw [Ring.inverse_unit]
    exact (Ring.inverse_unit ⟨_, _, e.adjoint_mul_adjoint_inv u,
      e.adjoint_inv_mul_adjoint u⟩).symm
  · rw [Ring.inverse_non_unit _ hA, Ring.inverse_non_unit _ (mt e.isUnit_adjoint_iff.1 hA),
      adjoint_zero]

/-- **`T*T` has the kernel of `T`**: `b'(T x, T x) = b(x, T*T x)` and the extended inner product
is definite (`sesqExtend_inner_self_eq_zero`). -/
theorem ker_adjoint_comp_self (T : V →ₗ[ℂ] V') :
    LinearMap.ker (e.adjoint e' T ∘ₗ T) = LinearMap.ker T := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ by simp_all
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at hx
  rw [LinearMap.mem_ker, ← e'.sesqExtend_inner_self_eq_zero, e.isAdjointPair_adjoint e' T, hx,
    map_zero]

variable {e e'} in
/-- **The adjoint of a surjective map is injective**: if `T^* (T x) = 0` then
`b'(T x, T x) = b(x, T^* T x) = 0` (`isAdjointPair_adjoint`), so `T x = 0`
(`sesqExtend_inner_self_eq_zero`). -/
theorem injective_adjoint_of_surjective {T : V →ₗ[ℂ] V'} (hT : Function.Surjective T) :
    Function.Injective (e.adjoint e' T) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := hT y
  have h := e.isAdjointPair_adjoint e' T x (T x)
  rw [hy, map_zero] at h
  exact e'.sesqExtend_inner_self_eq_zero.1 h

variable {E₁ E₂ E₃ V₁ V₂ V₃ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃]
  [FiniteDimensional ℝ E₃] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup V₃] [Module ℂ V₃] (e₁ : RealForm E₁ V₁) (e₂ : RealForm E₂ V₂)
  (e₃ : RealForm E₃ V₃)

/-- **`b(x, T^*T x)` is the squared norm of `T x`**: `b'(T x, T x) = |ℜ T x|² + |ℑ T x|²`
(`isAdjointPair_adjoint`, `sesqExtend_inner_self`). -/
theorem sesqExtend_adjoint_comp_self_apply (T : V →ₗ[ℂ] V₁) (x : V) :
    e.sesqExtend (innerₗ E) x (e.adjoint e₁ T (T x)) =
      (‖e₁.reHom (T x)‖ ^ 2 + ‖e₁.imHom (T x)‖ ^ 2 : ℝ) := by
  rw [← e.isAdjointPair_adjoint e₁ T, sesqExtend_inner_self]

variable {e e₁} in
/-- **A vector of `ker Q` is orthogonal to the range of `Q^*`**: `b(x, Q^*w) = b₁(Qx, w) = 0`
(`isAdjointPair_adjoint`). -/
theorem sesqExtend_inner_eq_zero_of_mem_range_adjoint {Q : V →ₗ[ℂ] V₁} {x y : V} (hx : Q x = 0)
    (hy : y ∈ LinearMap.range (e.adjoint e₁ Q)) : e.sesqExtend (innerₗ E) x y = 0 := by
  obtain ⟨w, rfl⟩ := hy
  rw [← e.isAdjointPair_adjoint e₁ Q, hx, map_zero, LinearMap.zero_apply]

variable {e e₁ e₂} in
/-- **A vector of `ker Q` with `T^*T x` in the range of `Q^*` is in `ker T`**: the normal equations
of the least squares problem "minimise `‖Tx‖` on `ker Q`" have no nonzero solution of value `0`.
`‖Tx‖² = b(x, T^*T x)` vanishes since `x ∈ ker Q` is orthogonal to the range of `Q^*`
(`sesqExtend_inner_eq_zero_of_mem_range_adjoint`). -/
theorem eq_zero_of_adjoint_comp_self_apply_mem_range_adjoint {Q : V →ₗ[ℂ] V₁}
    {T : V →ₗ[ℂ] V₂} {x : V} (hx : Q x = 0)
    (hT : e.adjoint e₂ T (T x) ∈ LinearMap.range (e.adjoint e₁ Q)) : T x = 0 :=
  e₂.sesqExtend_inner_self_eq_zero.1 <| by
    rw [e.isAdjointPair_adjoint e₂ T, sesqExtend_inner_eq_zero_of_mem_range_adjoint hx hT]

/-- **`T₁^*T₁ + T₂^*T₂ + T₃^*T₃` has the joint kernel of the `T_i`** (the normal equations of the
system `T₁x = T₂x = T₃x = 0`): `b(x, Σ_i T_i^*T_i x) = Σ_i ‖T_i x‖²`
(`sesqExtend_adjoint_comp_self_apply`) vanishes only if every term does
(`sesqExtend_inner_self_eq_zero`). -/
theorem ker_adjoint_comp_self_add_add (T₁ : V →ₗ[ℂ] V₁) (T₂ : V →ₗ[ℂ] V₂) (T₃ : V →ₗ[ℂ] V₃) :
    LinearMap.ker (e.adjoint e₁ T₁ ∘ₗ T₁ + e.adjoint e₂ T₂ ∘ₗ T₂ + e.adjoint e₃ T₃ ∘ₗ T₃) =
      LinearMap.ker T₁ ⊓ LinearMap.ker T₂ ⊓ LinearMap.ker T₃ := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ by
    simp_all [Submodule.mem_inf, LinearMap.mem_ker]
  rw [LinearMap.mem_ker] at hx
  have h := congrArg (e.sesqExtend (innerₗ E) x) hx
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_zero,
    sesqExtend_adjoint_comp_self_apply, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at h
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
    ⟨LinearMap.mem_ker.2 (e₁.sesqExtend_inner_self_eq_zero.1 ?_),
      LinearMap.mem_ker.2 (e₂.sesqExtend_inner_self_eq_zero.1 ?_)⟩,
    LinearMap.mem_ker.2 (e₃.sesqExtend_inner_self_eq_zero.1 ?_)⟩ <;>
  rw [sesqExtend_inner_self, Complex.ofReal_eq_zero] <;>
  nlinarith [sq_nonneg ‖e₁.reHom (T₁ x)‖, sq_nonneg ‖e₁.imHom (T₁ x)‖,
    sq_nonneg ‖e₂.reHom (T₂ x)‖, sq_nonneg ‖e₂.imHom (T₂ x)‖,
    sq_nonneg ‖e₃.reHom (T₃ x)‖, sq_nonneg ‖e₃.imHom (T₃ x)‖]

end Inner

/-- **The extended inner product of the `ℓ²` functions is the sum of the pointwise ones**: for a
real form `e₀` of `V₀`, on the functions `X → V₀` with the real form `PiLp 2 (X → E₀)`
(`RealForm.piLp`), the extension of the inner product is `(f, g) ↦ Σ_x b₀(f x, g x)`, `b₀` the
extended inner product of `E₀` (`LinearMap.piSum`). -/
theorem sesqExtend_piLp_inner {E₀ V₀ X : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [AddCommGroup V₀] [Module ℂ V₀] [Fintype X] (e₀ : RealForm E₀ V₀) :
    (RealForm.piLp (fun _ : X ↦ e₀) 2).sesqExtend (innerₗ (PiLp 2 fun _ : X ↦ E₀)) =
      LinearMap.piSum X (e₀.sesqExtend (innerₗ E₀)) :=
  sesq_ext (piLp (fun _ : X ↦ e₀) 2) (piLp (fun _ : X ↦ e₀) 2) fun f g ↦ by
    simp [PiLp.inner_apply]

end RealForm
