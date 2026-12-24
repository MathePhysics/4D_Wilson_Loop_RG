module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Complex
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.ExtendSelfAdjoint
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Module
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# The trace of a complex-linear map on a real form, and on the self-adjoint elements

Let `E` be a real form of a finite-dimensional complex space `V` (`RealForm`), so that
`V = E ⊕ iE`.  If a complex-linear map
`T` of `V` extends a real linear map `S` of `E`, then `Tr_ℂ T = Tr_ℝ S`.  For a complex star
module `V` the self-adjoint elements are a real form, and a complex-linear map `T` which commutes
with `star` maps them to themselves, so that `Tr_ℂ T = Tr_ℝ (T|_{selfAdjoint V})`: for instance
the Killing form of the real Lie algebra `𝔰𝔲(N)` from that of `𝔤𝔩(N, ℂ)`, or the trace of a
complex linear map of `𝔤^c` which preserves `𝔤` (Core `lem:jacobian-factor`(iv)).

## Main definitions

* `ComplexStarModule.decomposeProdSelfAdjoint`: `V ≃ₗ[ℝ] selfAdjoint V × selfAdjoint V`,
  `v ↦ (ℜ v, ℑ v)`, with inverse `(a, b) ↦ a + i b`.
* `ComplexStarModule.selfAdjointRealForm`: the self-adjoint elements as a real form of `V`;
  the extension along it is `LinearMap.extendSelfAdjoint`
  (`LinearMap.extendSelfAdjoint_eq_extendLinear`).

## Main statements

* `LinearMap.map_realPart_of_map_star`, `LinearMap.map_imaginaryPart_of_map_star`: a
  complex-linear map which commutes with `star` commutes with `ℜ` and `ℑ` (Mathlib's
  `map_realPart` is for bundled star-linear maps).
* `LinearMap.trace_eq_ofReal_trace_of_realForm`: **the trace on a real form**: if `E` is a real
  form of `V` and the complex linear map `T` extends the real linear map `S` of `E`, then
  `Tr_ℂ T = Tr_ℝ S` (`RealForm.trace_extend`, the trace of a base change); and
  `LinearMap.trace_restrictScalars_eq_two_mul_trace_of_realForm`: `Tr_ℝ T = 2 Tr_ℝ S`.
* `LinearMap.trace_restrictScalars_eq_two_mul_trace_restrict_selfAdjoint`,
  `LinearMap.trace_eq_trace_restrict_selfAdjoint`: for `T` commuting with `star`,
  `Tr_ℝ T = 2 Tr_ℝ (T|_{selfAdjoint V})` and `Tr_ℂ T = Tr_ℝ (T|_{selfAdjoint V})`, the
  self-adjoint elements being a real form (`LinearMap.map_selfAdjointRealForm_incl`); so `Tr_ℂ T`
  is real (`LinearMap.im_trace_eq_zero_of_map_star`).
* `LinearMap.re_trace_eq_trace_restrict_selfAdjoint`: `Re Tr_ℂ T = Tr_ℝ (T|_{selfAdjoint V})`.
* `LinearMap.re_trace_eq_trace_restrict_of_le`: the same with a real subspace `W` of
  `selfAdjoint V` into which `T` maps every self-adjoint element.
* `Matrix.IsHermitian.im_trace`, `Matrix.IsHermitian.im_trace_mul`: the trace of a complex
  Hermitian matrix, and that of a product of two, is real.
-/

open scoped ComplexStarModule

open Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]
  [AddCommGroup W] [Module ℂ W] [StarAddMonoid W] [StarModule ℂ W]

namespace ComplexStarModule

variable (V) in
/-- **The decomposition `v = ℜ v + i ℑ v`** as a real linear equivalence
`V ≃ₗ[ℝ] selfAdjoint V × selfAdjoint V` (with the self-adjoint elements as the submodule
`selfAdjoint.submodule ℝ V`).  It is Mathlib's `StarModule.decomposeProdAdjoint`
(`v ↦ (ℜ v, i ℑ v)`, onto the self-adjoint and skew-adjoint parts) followed by the division of
the skew-adjoint part by `i` (`skewAdjoint.negISMul`). -/
noncomputable def decomposeProdSelfAdjoint :
    V ≃ₗ[ℝ] selfAdjoint.submodule ℝ V × selfAdjoint.submodule ℝ V where
  toFun v := (ℜ v, ℑ v)
  map_add' v w := Prod.ext (map_add realPart v w) (map_add imaginaryPart v w)
  map_smul' r v := Prod.ext (map_smul realPart r v) (map_smul imaginaryPart r v)
  invFun p := (p.1 : V) + Complex.I • (p.2 : V)
  left_inv := realPart_add_I_smul_imaginaryPart
  right_inv p := Prod.ext (Subtype.ext (p.1.2.coe_realPart_add_I_smul p.2.2))
    (Subtype.ext (p.1.2.coe_imaginaryPart_add_I_smul p.2.2))

@[simp]
theorem coe_decomposeProdSelfAdjoint_apply_fst (v : V) :
    ((decomposeProdSelfAdjoint V v).1 : V) = ℜ v :=
  rfl

@[simp]
theorem coe_decomposeProdSelfAdjoint_apply_snd (v : V) :
    ((decomposeProdSelfAdjoint V v).2 : V) = ℑ v :=
  rfl

@[simp]
theorem decomposeProdSelfAdjoint_symm_apply
    (p : selfAdjoint.submodule ℝ V × selfAdjoint.submodule ℝ V) :
    (decomposeProdSelfAdjoint V).symm p = (p.1 : V) + Complex.I • (p.2 : V) :=
  rfl

end ComplexStarModule

namespace LinearMap

variable (T : V →ₗ[ℂ] W) (hT : ∀ v, T (star v) = star (T v))
include hT

/-- A complex-linear map which commutes with `star` commutes with the real part. -/
theorem map_realPart_of_map_star (v : V) : T (ℜ v : V) = (ℜ (T v) : W) := by
  simp [realPart_apply_coe, ← Complex.coe_smul, hT]

/-- A complex-linear map which commutes with `star` commutes with the imaginary part. -/
theorem map_imaginaryPart_of_map_star (v : V) : T (ℑ v : V) = (ℑ (T v) : W) := by
  simp [imaginaryPart_apply_coe, ← Complex.coe_smul, hT]

omit [StarModule ℂ V] [StarModule ℂ W] in
/-- A complex-linear map which commutes with `star` maps self-adjoint elements to self-adjoint
elements. -/
theorem isSelfAdjoint_apply_of_map_star {v : V} (hv : IsSelfAdjoint v) : IsSelfAdjoint (T v) := by
  rw [IsSelfAdjoint, ← hT, hv.star_eq]

end LinearMap

/-! ### The self-adjoint elements as a real form -/

namespace ComplexStarModule

variable (V) in
/-- **The self-adjoint elements are a real form** of a complex star module: `(a, b) ↦ a + i b`
(`decomposeProdSelfAdjoint`). -/
noncomputable def selfAdjointRealForm : RealForm (selfAdjoint.submodule ℝ V) V where
  equiv := (decomposeProdSelfAdjoint V).symm
  equiv_apply_eq_add_I_smul a b := by simp

@[simp]
theorem selfAdjointRealForm_incl_apply (a : selfAdjoint.submodule ℝ V) :
    (selfAdjointRealForm V).incl a = a := by
  simp [RealForm.incl_apply, selfAdjointRealForm]

end ComplexStarModule

namespace LinearMap

open ComplexStarModule in
/-- A complex-linear map which commutes with `star` extends its restriction to the self-adjoint
elements, along the real form `selfAdjointRealForm`. -/
theorem map_selfAdjointRealForm_incl (T : V →ₗ[ℂ] V) (hT : ∀ v, T (star v) = star (T v))
    (a : selfAdjoint.submodule ℝ V) :
    T ((selfAdjointRealForm V).incl a) = (selfAdjointRealForm V).incl
      ((T.restrictScalars ℝ).restrict (fun _ hv ↦ T.isSelfAdjoint_apply_of_map_star hT hv) a) := by
  simp only [selfAdjointRealForm_incl_apply]
  rfl

open ComplexStarModule in
/-- **The extension from the self-adjoint elements is the extension along their real form**:
`f.extendSelfAdjoint` is `RealForm.extendLinear` of `f` along `selfAdjointRealForm`. -/
theorem extendSelfAdjoint_eq_extendLinear {U : Type*} [AddCommGroup U] [Module ℂ U]
    (f : selfAdjoint V →ₗ[ℝ] U) :
    f.extendSelfAdjoint = (selfAdjointRealForm V).extendLinear f :=
  (selfAdjointRealForm V).eq_extendLinear_of_incl fun a ↦ by
    rw [selfAdjointRealForm_incl_apply]
    exact f.extendSelfAdjoint_apply_coe a

end LinearMap

/-! ### The trace on a real form -/

namespace LinearMap

section RealForm

omit [StarAddMonoid V] [StarModule ℂ V]

variable [FiniteDimensional ℂ V] {E : Type*} [AddCommGroup E] [Module ℝ E] (e : RealForm E V)
  (T : V →ₗ[ℂ] V) (S : E →ₗ[ℝ] E) (hTS : ∀ x, T (e.incl x) = e.incl (S x))
include hTS

/-- **The trace of a complex linear extension is the real trace**: for a real form `E` of the
complex space `V` and a complex linear map `T` which extends the real linear map `S` of `E`
(`T (incl x) = incl (S x)`), `Tr_ℂ T = Tr_ℝ S`: `T` is the base change of `S`
(`RealForm.eq_extend_of_incl`, `RealForm.trace_extend`). -/
theorem trace_eq_ofReal_trace_of_realForm : trace ℂ V T = trace ℝ E S := by
  rw [e.eq_extend_of_incl hTS, e.trace_extend]

/-- **The real trace of the complex linear extension of `S` is twice the trace of `S`**: for a
real form `E` of `V` and a complex linear map `T` which extends the real linear map `S` of `E`,
`Tr_ℝ T = 2 Re Tr_ℂ T = 2 Tr_ℝ S`. -/
theorem trace_restrictScalars_eq_two_mul_trace_of_realForm :
    trace ℝ V (T.restrictScalars ℝ) = 2 * trace ℝ E S := by
  rw [trace_restrictScalars, Algebra.trace_complex_apply,
    trace_eq_ofReal_trace_of_realForm e T S hTS, Complex.ofReal_re]

end RealForm

variable [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) (hT : ∀ v, T (star v) = star (T v))
include hT

/-- **The real trace of a complex-linear map which commutes with `star` is twice the trace of
its restriction to the self-adjoint elements**, by `v = ℜ v + i ℑ v`
(`trace_restrictScalars_eq_two_mul_trace_of_realForm`). -/
theorem trace_restrictScalars_eq_two_mul_trace_restrict_selfAdjoint :
    trace ℝ V (T.restrictScalars ℝ) =
      2 * trace ℝ (selfAdjoint.submodule ℝ V)
        ((T.restrictScalars ℝ).restrict fun _ hv ↦ T.isSelfAdjoint_apply_of_map_star hT hv) :=
  trace_restrictScalars_eq_two_mul_trace_of_realForm _ T _ (T.map_selfAdjointRealForm_incl hT)

/-- **The trace of a complex-linear map which commutes with `star` is the trace of its restriction
to the self-adjoint elements**: `Tr_ℂ T = Tr_ℝ (T|_{selfAdjoint V})`
(`trace_eq_ofReal_trace_of_realForm`). -/
theorem trace_eq_trace_restrict_selfAdjoint :
    trace ℂ V T =
      trace ℝ (selfAdjoint.submodule ℝ V)
        ((T.restrictScalars ℝ).restrict fun _ hv ↦ T.isSelfAdjoint_apply_of_map_star hT hv) :=
  trace_eq_ofReal_trace_of_realForm _ T _ (T.map_selfAdjointRealForm_incl hT)

/-- **The real part of the trace of a complex-linear map which commutes with `star` is the trace
of its restriction to the self-adjoint elements**: `Re Tr_ℂ T = Tr_ℝ (T|_{selfAdjoint V})`. -/
theorem re_trace_eq_trace_restrict_selfAdjoint :
    (trace ℂ V T).re =
      trace ℝ (selfAdjoint.submodule ℝ V)
        ((T.restrictScalars ℝ).restrict fun _ hv ↦ T.isSelfAdjoint_apply_of_map_star hT hv) := by
  rw [T.trace_eq_trace_restrict_selfAdjoint hT, Complex.ofReal_re]

/-- **The trace of a complex-linear map which commutes with `star` is real.** -/
theorem im_trace_eq_zero_of_map_star : (trace ℂ V T).im = 0 := by
  rw [T.trace_eq_trace_restrict_selfAdjoint hT, Complex.ofReal_im]

/-- **`Re Tr_ℂ T = Tr_ℝ (T|_W)`** for a real subspace `W` of self-adjoint elements into which `T`
maps every self-adjoint element, when `T` commutes with `star`.  For `W = selfAdjoint V` this is
`re_trace_eq_trace_restrict_selfAdjoint`. -/
theorem re_trace_eq_trace_restrict_of_le {W : Submodule ℝ V}
    (hW : W ≤ selfAdjoint.submodule ℝ V) (hTW : ∀ v, IsSelfAdjoint v → T v ∈ W) :
    (trace ℂ V T).re = trace ℝ W ((T.restrictScalars ℝ).restrict fun v hv ↦ hTW v (hW hv)) := by
  rw [re_trace_eq_trace_restrict_selfAdjoint T hT]
  exact (trace_restrict_eq_trace_restrict_of_le hW (T.restrictScalars ℝ)
    fun v hv ↦ hTW v hv).symm

end LinearMap

namespace Matrix

/-- **The trace of a complex Hermitian matrix is real.** -/
theorem IsHermitian.im_trace {n : Type*} [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.trace.im = 0 :=
  Complex.conj_eq_iff_im.1 hA.isSelfAdjoint_trace

/-- **The trace of a product of two complex Hermitian matrices is real**: its conjugate is
`Tr (AB)ᴴ = Tr (BA) = Tr (AB)`. -/
theorem IsHermitian.im_trace_mul {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  refine Complex.conj_eq_iff_im.1 ?_
  change star _ = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]

end Matrix
