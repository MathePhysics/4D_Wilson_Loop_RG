import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Module
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Trace

/-!
# The trace of a complex-linear map on the self-adjoint elements

Let `V` be a finite-dimensional complex star module and `T` a complex-linear map of `V` which
commutes with `star`.  Then `T` maps the real subspace `selfAdjoint V` to itself, and the real
part of the complex trace of `T` is the real trace of its restriction:
`Re Tr_ℂ T = Tr_ℝ (T|_{selfAdjoint V})`.  This is the trace on a real form: for instance the
Killing form of the real Lie algebra `𝔰𝔲(N)` from that of `𝔤𝔩(N, ℂ)`.

## Main definitions

* `ComplexStarModule.decomposeProdSelfAdjoint`: `V ≃ₗ[ℝ] selfAdjoint V × selfAdjoint V`,
  `v ↦ (ℜ v, ℑ v)`, with inverse `(a, b) ↦ a + i b`.

## Main statements

* `LinearMap.map_realPart_of_map_star`, `LinearMap.map_imaginaryPart_of_map_star`: a
  complex-linear map which commutes with `star` commutes with `ℜ` and `ℑ` (Mathlib's
  `map_realPart` is for bundled star-linear maps).
* `LinearMap.trace_restrictScalars_eq_two_mul_trace_restrict_selfAdjoint`:
  `Tr_ℝ T = 2 Tr_ℝ (T|_{selfAdjoint V})`.
* `LinearMap.re_trace_eq_trace_restrict_selfAdjoint`: `Re Tr_ℂ T = Tr_ℝ (T|_{selfAdjoint V})`.
* `LinearMap.re_trace_eq_trace_restrict_of_le`: the same with a real subspace `W` of
  `selfAdjoint V` into which `T` maps every self-adjoint element.
* `Matrix.IsHermitian.im_trace`: the trace of a complex Hermitian matrix is real.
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

namespace LinearMap

variable [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) (hT : ∀ v, T (star v) = star (T v))
include hT

/-- **The real trace of a complex-linear map which commutes with `star` is twice the trace of
its restriction to the self-adjoint elements**, by `v = ℜ v + i ℑ v`. -/
theorem trace_restrictScalars_eq_two_mul_trace_restrict_selfAdjoint :
    trace ℝ V (T.restrictScalars ℝ) =
      2 * trace ℝ (selfAdjoint.submodule ℝ V)
        ((T.restrictScalars ℝ).restrict fun _ hv ↦ T.isSelfAdjoint_apply_of_map_star hT hv) := by
  set S := (T.restrictScalars ℝ).restrict (p := selfAdjoint.submodule ℝ V)
    (q := selfAdjoint.submodule ℝ V) fun _ hv ↦ T.isSelfAdjoint_apply_of_map_star hT hv
  have h : (ComplexStarModule.decomposeProdSelfAdjoint V).conj (T.restrictScalars ℝ) =
      S.prodMap S := by
    refine LinearMap.ext fun p ↦ ?_
    have ha := T.isSelfAdjoint_apply_of_map_star hT p.1.2
    have hb := T.isSelfAdjoint_apply_of_map_star hT p.2.2
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ComplexStarModule.decomposeProdSelfAdjoint_symm_apply, restrictScalars_apply]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [ComplexStarModule.coe_decomposeProdSelfAdjoint_apply_fst, map_add, map_smul]
      exact ha.coe_realPart_add_I_smul hb
    · rw [ComplexStarModule.coe_decomposeProdSelfAdjoint_apply_snd, map_add, map_smul]
      exact ha.coe_imaginaryPart_add_I_smul hb
  rw [← trace_conj' (T.restrictScalars ℝ) (ComplexStarModule.decomposeProdSelfAdjoint V), h,
    trace_prodMap', two_mul]

/-- **The real part of the trace of a complex-linear map which commutes with `star` is the trace
of its restriction to the self-adjoint elements**: `Re Tr_ℂ T = Tr_ℝ (T|_{selfAdjoint V})`. -/
theorem re_trace_eq_trace_restrict_selfAdjoint :
    (trace ℂ V T).re =
      trace ℝ (selfAdjoint.submodule ℝ V)
        ((T.restrictScalars ℝ).restrict fun _ hv ↦ T.isSelfAdjoint_apply_of_map_star hT hv) := by
  have h := T.trace_restrictScalars_eq_two_mul_trace_restrict_selfAdjoint hT
  rw [trace_restrictScalars, Algebra.trace_complex_apply] at h
  linarith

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

end Matrix
