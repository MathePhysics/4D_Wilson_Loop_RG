module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealForm
public import CoreLean.WilsonLoop.ForMathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# The complex linear extension of a real linear map along a real form

Let `E` be a real form of a complex vector space `V` (`RealForm`), so that `V = E ⊕ iE`.  Then `V`
is the complexification `ℂ ⊗[ℝ] E` of `E` (`RealForm.tensorEquiv`, `z ⊗ a ↦ z a`): the inclusion
`E → V` is a base change of `E` to `ℂ` in the sense of Mathlib (`RealForm.isBaseChange`), and the
extensions below are those of `IsBaseChange`.  Every real linear map `f : E → W` into a complex
vector space has a unique complex linear extension `f̃ : V → W`, `f̃ (a + i b) = f a + i f b`
(`RealForm.extendLinear`, `IsBaseChange.lift`), and extension and restriction to `E` are inverse
complex linear equivalences (`RealForm.extendLinearEquiv`, `IsBaseChange.liftEquiv`).

An endomorphism `S` of `E` extends to the endomorphism `S̃ (a + i b) = S a + i S b` of `V`
(`RealForm.extend`, `IsBaseChange.endHom`), the base change `ℂ ⊗ S` of `S`
(`RealForm.extend_eq_conj_baseChange`).  `S ↦ S̃` is a homomorphism of real algebras
(`RealForm.extendAlgHom`, `IsBaseChange.endAlgHom`), and the trace of `S̃` is the trace of `S`
(`RealForm.trace_extend`, `IsBaseChange.trace_endHom`).  For the fields of a torus with values in
a compact Lie algebra `𝔤` and their complexification, `S̃` is the operator on the complex fields
whose Bloch fibres are the symbols of `S` (Supplement `S-sec:symbols`, "Symbols").  On the
self-adjoint elements of a complex star module the extension is `LinearMap.extendSelfAdjoint`
(`LinearMap.extendSelfAdjoint_eq_extendLinear`, in `ForMathlib/LinearAlgebra/Complex/Trace.lean`).

## Main definitions

* `RealForm.tensorEquiv e`: `ℂ ⊗[ℝ] E ≃ₗ[ℂ] V`, `z ⊗ a ↦ z a`.
* `RealForm.extendLinear e f`: the complex linear extension `V →ₗ[ℂ] W` of `f : E →ₗ[ℝ] W`.
* `RealForm.extendLinearEquiv e`: `(E →ₗ[ℝ] W) ≃ₗ[ℂ] (V →ₗ[ℂ] W)`, with inverse the restriction.
* `RealForm.extend e S`: the complex linear extension of an endomorphism `S` of `E`.
* `RealForm.extendAlgHom e`: the extension as a homomorphism of real algebras.

## Main statements

* `RealForm.isBaseChange`: `IsBaseChange ℂ e.incl`; `RealForm.isBaseChange_equiv`: its
  equivalence is `tensorEquiv`.
* `RealForm.extendLinear_incl`, `RealForm.extendLinear_equiv`: `f̃ (a + i b) = f a + i f b`.
* `RealForm.ext_incl`, `RealForm.eq_extendLinear_of_incl`: a complex linear map on `V` is
  determined by its values on `E`.
* `RealForm.extend_eq_conj_baseChange`: `S̃` is `ℂ ⊗ S` read through `tensorEquiv`.
* `RealForm.trace_extend`: `Tr_ℂ S̃ = Tr_ℝ S`.

## Implementation notes

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.
-/

@[expose] public section

open Module TensorProduct

namespace RealForm

variable {E V W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (e : RealForm E V)

/-- `i (a + i b) = -b + i a`. -/
theorem I_smul_equiv (a b : E) : Complex.I • e.equiv (a, b) = e.equiv (-b, a) := by
  rw [e.equiv_apply, e.equiv_apply, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
    add_comm]

/-- `c (a + ib) = (ℜc a - ℑc b) + i (ℜc b + ℑc a)`. -/
theorem smul_equiv (c : ℂ) (a b : E) :
    c • e.equiv (a, b) = e.equiv (c.re • a - c.im • b, c.re • b + c.im • a) := by
  conv_lhs => rw [← Complex.re_add_im c]
  simp only [equiv_apply, map_sub, map_add, map_smul, ← Complex.coe_smul]
  match_scalars
  · ring
  · linear_combination (c.im : ℂ) * Complex.I_sq

/-- `z a = ℜz a + i ℑz a` for `a ∈ E`. -/
theorem smul_incl (z : ℂ) (a : E) : z • e.incl a = e.equiv (z.re • a, z.im • a) := by
  rw [e.equiv_apply, map_smul, map_smul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul,
    ← add_smul, mul_comm, Complex.re_add_im]

/-! ### The complexification -/

/-- The inverse `a + i b ↦ 1 ⊗ a + i ⊗ b` of `tensorEquiv`. -/
noncomputable def tensorInv : V →ₗ[ℝ] ℂ ⊗[ℝ] E :=
  ((TensorProduct.mk ℝ ℂ E 1).coprod (TensorProduct.mk ℝ ℂ E Complex.I)) ∘ₗ
    e.equiv.symm.toLinearMap

/-- **A real form is a complexification**: `ℂ ⊗[ℝ] E ≃ₗ[ℂ] V`, `z ⊗ a ↦ z a`
(`tensorEquiv_tmul`). -/
noncomputable def tensorEquiv : ℂ ⊗[ℝ] E ≃ₗ[ℂ] V :=
  { LinearMap.liftBaseChange ℂ e.incl with
    invFun := e.tensorInv
    left_inv := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul z a =>
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.liftBaseChange_tmul,
          tensorInv, smul_incl, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearEquiv.symm_apply_apply, LinearMap.coprod_apply, TensorProduct.mk_apply,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
        congr 1
        rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
      | add x y hx hy => simp_all
    right_inv := fun v ↦ by
      obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.surjective v
      simp only [tensorInv, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.symm_apply_apply, LinearMap.coprod_apply, TensorProduct.mk_apply,
        AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, map_add, LinearMap.liftBaseChange_tmul,
        one_smul]
      exact (e.equiv_apply a b).symm }

@[simp]
theorem tensorEquiv_tmul (z : ℂ) (a : E) : e.tensorEquiv (z ⊗ₜ a) = z • e.incl a :=
  LinearMap.liftBaseChange_tmul ℂ e.incl z a

theorem tensorEquiv_one_tmul (a : E) : e.tensorEquiv (1 ⊗ₜ a) = e.incl a := by
  simp

@[simp]
theorem tensorEquiv_symm_incl (a : E) : e.tensorEquiv.symm (e.incl a) = 1 ⊗ₜ a := by
  rw [LinearEquiv.symm_apply_eq, tensorEquiv_one_tmul]

/-- **A real form is a base change**: `incl : E → V` is a base change of `E` to `ℂ`
(`IsBaseChange ℂ e.incl`), through `tensorEquiv`. -/
theorem isBaseChange : IsBaseChange ℂ e.incl :=
  IsBaseChange.of_equiv e.tensorEquiv fun a ↦ e.tensorEquiv_one_tmul a

@[simp]
theorem isBaseChange_equiv : e.isBaseChange.equiv = e.tensorEquiv := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.curry_injective
  ext a
  simp [IsBaseChange.equiv_tmul]

/-! ### The extension of a real linear map -/

/-- **The complex linear extension** `f̃ (a + i b) = f a + i f b` of a real linear map `f : E → W`
into a complex vector space (`extendLinear_equiv`): the lift `IsBaseChange.lift` of `f` along the
base change `isBaseChange`, the unique complex linear map which extends `f`
(`eq_extendLinear_of_incl`). -/
noncomputable def extendLinear (f : E →ₗ[ℝ] W) : V →ₗ[ℂ] W :=
  e.isBaseChange.lift f

/-- **`f̃` extends `f`**: `f̃ (incl a) = f a`. -/
@[simp]
theorem extendLinear_incl (f : E →ₗ[ℝ] W) (a : E) : e.extendLinear f (e.incl a) = f a :=
  e.isBaseChange.lift_eq f a

/-- `f̃ (a + i b) = f a + i f b`. -/
theorem extendLinear_equiv (f : E →ₗ[ℝ] W) (a b : E) :
    e.extendLinear f (e.equiv (a, b)) = f a + Complex.I • f b := by
  rw [e.equiv_apply, map_add, map_smul, extendLinear_incl, extendLinear_incl]

/-- **A complex linear map on `V` is determined by its values on the real form `E`.** -/
theorem ext_incl {T T' : V →ₗ[ℂ] W} (h : ∀ a, T (e.incl a) = T' (e.incl a)) : T = T' :=
  e.isBaseChange.algHom_ext T T' h

/-- **The complex linear extension is unique**: a complex linear map `T` with `T (incl a) = f a`
for all `a` is `f̃`. -/
theorem eq_extendLinear_of_incl {f : E →ₗ[ℝ] W} {T : V →ₗ[ℂ] W} (h : ∀ a, T (e.incl a) = f a) :
    T = e.extendLinear f :=
  e.ext_incl fun a ↦ by rw [h, extendLinear_incl]

/-- A complex linear map `T` of `V` is the extension of its restriction to the real form `E`. -/
@[simp]
theorem extendLinear_restrictScalars_comp_incl (T : V →ₗ[ℂ] W) :
    e.extendLinear (T.restrictScalars ℝ ∘ₗ e.incl) = T :=
  (e.eq_extendLinear_of_incl fun _ ↦ rfl).symm

/-- **Complex linear maps on `V` are the real linear maps on `E`**: the extension
`(E →ₗ[ℝ] W) ≃ₗ[ℂ] (V →ₗ[ℂ] W)`, `f ↦ f̃`, with inverse the restriction `T ↦ T ∘ incl`
(`IsBaseChange.liftEquiv`). -/
noncomputable def extendLinearEquiv : (E →ₗ[ℝ] W) ≃ₗ[ℂ] (V →ₗ[ℂ] W) :=
  e.isBaseChange.liftEquiv

@[simp]
theorem extendLinearEquiv_apply (f : E →ₗ[ℝ] W) : e.extendLinearEquiv f = e.extendLinear f :=
  e.isBaseChange.liftEquiv_apply f

@[simp]
theorem extendLinearEquiv_symm_apply (T : V →ₗ[ℂ] W) :
    e.extendLinearEquiv.symm T = T.restrictScalars ℝ ∘ₗ e.incl :=
  e.isBaseChange.liftEquiv_symm_apply T

/-! ### The extension of an endomorphism -/

/-- **The complex linear extension** `S̃ (a + i b) = S a + i S b` of a real linear map `S` of a real
form `E` of `V` (`extend_equiv`): the base change `IsBaseChange.endHom` of `S` along
`isBaseChange`, the extension of `incl ∘ S` (`extend_eq_extendLinear`), the unique complex linear
map which extends `S` (`eq_extend_of_incl`), and `ℂ ⊗ S` read through `tensorEquiv`
(`extend_eq_conj_baseChange`). -/
noncomputable def extend (S : E →ₗ[ℝ] E) : V →ₗ[ℂ] V :=
  e.isBaseChange.endHom S

/-- **`S̃` extends `S`**: `S̃ (incl a) = incl (S a)`. -/
@[simp]
theorem extend_incl (S : E →ₗ[ℝ] E) (a : E) : e.extend S (e.incl a) = e.incl (S a) :=
  e.isBaseChange.endHom_comp_apply S a

/-- **The complex linear extension is unique**: a complex linear map `T` with
`T (incl a) = incl (S a)` for all `a` is `S̃`. -/
theorem eq_extend_of_incl {S : E →ₗ[ℝ] E} {T : V →ₗ[ℂ] V} (h : ∀ a, T (e.incl a) = e.incl (S a)) :
    T = e.extend S :=
  e.ext_incl fun a ↦ by rw [h, extend_incl]

/-- `S̃` is the extension of `incl ∘ S`. -/
theorem extend_eq_extendLinear (S : E →ₗ[ℝ] E) : e.extend S = e.extendLinear (e.incl ∘ₗ S) :=
  e.eq_extendLinear_of_incl fun a ↦ extend_incl e S a

/-- `S̃ (a + i b) = S a + i S b`. -/
@[simp]
theorem extend_equiv (S : E →ₗ[ℝ] E) (a b : E) :
    e.extend S (e.equiv (a, b)) = e.equiv (S a, S b) := by
  rw [e.equiv_apply, map_add, map_smul, extend_incl, extend_incl, e.equiv_apply]

/-- **`S̃` is the base change `ℂ ⊗ S`**, read through `tensorEquiv`. -/
theorem extend_eq_conj_baseChange (S : E →ₗ[ℝ] E) :
    e.extend S = e.tensorEquiv.conj (S.baseChange ℂ) :=
  (e.eq_extend_of_incl fun a ↦ by simp [LinearEquiv.conj_apply]).symm

/-- **The complex linear extension as a homomorphism of real algebras**
`Module.End ℝ E →ₐ[ℝ] Module.End ℂ V`, `S ↦ S̃` (`IsBaseChange.endAlgHom`). -/
noncomputable def extendAlgHom : Module.End ℝ E →ₐ[ℝ] Module.End ℂ V :=
  e.isBaseChange.endAlgHom

@[simp]
theorem extendAlgHom_apply (S : E →ₗ[ℝ] E) : e.extendAlgHom S = e.extend S :=
  rfl

@[simp]
theorem extend_id : e.extend (LinearMap.id : E →ₗ[ℝ] E) = LinearMap.id :=
  e.extendAlgHom.map_one

theorem extend_comp (S S' : E →ₗ[ℝ] E) : e.extend (S ∘ₗ S') = e.extend S ∘ₗ e.extend S' :=
  e.extendAlgHom.map_mul S S'

theorem extend_add (S S' : E →ₗ[ℝ] E) : e.extend (S + S') = e.extend S + e.extend S' :=
  e.extendAlgHom.map_add S S'

theorem extend_smul (c : ℝ) (S : E →ₗ[ℝ] E) : e.extend (c • S) = (c : ℂ) • e.extend S := by
  rw [← extendAlgHom_apply, map_smul, Complex.coe_smul, extendAlgHom_apply]

include e in
/-- A real form of a finite-dimensional complex vector space is finite-dimensional. -/
theorem finite_real [FiniteDimensional ℂ V] : Module.Finite ℝ E :=
  Module.Finite.of_injective e.incl e.incl_injective

/-- **The trace of the complex linear extension is the real trace**: `Tr_ℂ S̃ = Tr_ℝ S`, the trace
of a base change (`IsBaseChange.trace_endHom`). -/
theorem trace_extend [FiniteDimensional ℂ V] (S : E →ₗ[ℝ] E) :
    LinearMap.trace ℂ V (e.extend S) = LinearMap.trace ℝ E S := by
  have := e.finite_real
  rw [extend, e.isBaseChange.trace_endHom, Complex.coe_algebraMap]

end RealForm
