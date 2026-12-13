import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Trace

/-!
# The complex linear extension of a real linear map along a real form

Let `E` be a real form of a complex vector space `V` (`RealForm`), so that `V = E ⊕ iE`.  Every
real linear map `S` of `E` has a unique complex linear extension `S̃` to `V`,
`S̃ (a + i b) = S a + i S b` (`RealForm.extend`).  The extension is a homomorphism of real algebras
`Module.End ℝ E → Module.End ℂ V` (`RealForm.extendAlgHom`), and it preserves the trace:
`Tr_ℂ S̃ = Tr_ℝ S` (`RealForm.trace_extend`).  For the fields of a torus with values in a compact
Lie algebra `𝔤` and their complexification, `S̃` is the operator on the complex fields whose Bloch
fibres are the symbols of `S` (Supplement `S-sec:symbols`, "Symbols").

## Main definitions

* `RealForm.extend e S`: the complex linear extension of `S`.
* `RealForm.extendAlgHom e`: the extension as a homomorphism of real algebras.

## Main statements

* `RealForm.extend_incl`, `RealForm.extend_equiv`: `S̃ (a + i b) = S a + i S b`.
* `RealForm.eq_extend_of_incl`: a complex linear map which extends `S` is `S̃`.
* `RealForm.trace_extend`: `Tr_ℂ S̃ = Tr_ℝ S`.
-/

open Module

namespace RealForm

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V]
  (e : RealForm E V)

/-- `i (a + i b) = -b + i a`. -/
theorem I_smul_equiv (a b : E) : Complex.I • e.equiv (a, b) = e.equiv (-b, a) := by
  rw [e.equiv_apply, e.equiv_apply, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
    add_comm]

/-- **The complex linear extension** `S̃ (a + i b) = S a + i S b` of a real linear map `S` of a real
form `E` of `V` (`extend_equiv`); it is the unique complex linear map which extends `S`
(`eq_extend_of_incl`). -/
noncomputable def extend (S : E →ₗ[ℝ] E) : V →ₗ[ℂ] V :=
  let T : V →ₗ[ℝ] V := e.equiv.toLinearMap ∘ₗ S.prodMap S ∘ₗ e.equiv.symm.toLinearMap
  have hI (v : V) : T (Complex.I • v) = Complex.I • T v := by
    obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.surjective v
    simp only [T, I_smul_equiv, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, map_neg]
  have hc (c : ℂ) (v : V) : c • v = c.re • v + c.im • (Complex.I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  { toFun := T
    map_add' := T.map_add
    map_smul' := fun c v ↦ by
      rw [RingHom.id_apply, hc, hc c (T v), map_add, map_smul, map_smul, hI] }

/-- `S̃ (a + i b) = S a + i S b`. -/
@[simp]
theorem extend_equiv (S : E →ₗ[ℝ] E) (a b : E) : e.extend S (e.equiv (a, b)) = e.equiv (S a, S b) :=
  congrArg e.equiv (by simp)

/-- **`S̃` extends `S`**: `S̃ (incl a) = incl (S a)`. -/
@[simp]
theorem extend_incl (S : E →ₗ[ℝ] E) (a : E) : e.extend S (e.incl a) = e.incl (S a) := by
  rw [incl_apply, extend_equiv, map_zero, incl_apply]

/-- **The complex linear extension is unique**: a complex linear map `T` with
`T (incl a) = incl (S a)` for all `a` is `S̃`. -/
theorem eq_extend_of_incl {S : E →ₗ[ℝ] E} {T : V →ₗ[ℂ] V} (h : ∀ a, T (e.incl a) = e.incl (S a)) :
    T = e.extend S := by
  ext v
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.surjective v
  rw [extend_equiv, e.equiv_apply, e.equiv_apply, map_add, map_smul, h, h]

@[simp]
theorem extend_id : e.extend (LinearMap.id : E →ₗ[ℝ] E) = LinearMap.id :=
  (e.eq_extend_of_incl fun _ ↦ rfl).symm

theorem extend_comp (S S' : E →ₗ[ℝ] E) : e.extend (S ∘ₗ S') = e.extend S ∘ₗ e.extend S' :=
  (e.eq_extend_of_incl fun _ ↦ by simp).symm

theorem extend_add (S S' : E →ₗ[ℝ] E) : e.extend (S + S') = e.extend S + e.extend S' :=
  (e.eq_extend_of_incl fun _ ↦ by simp).symm

theorem extend_smul (c : ℝ) (S : E →ₗ[ℝ] E) : e.extend (c • S) = (c : ℂ) • e.extend S :=
  (e.eq_extend_of_incl fun _ ↦ by simp [Complex.coe_smul]).symm

/-- **The complex linear extension as a homomorphism of real algebras**
`Module.End ℝ E →ₐ[ℝ] Module.End ℂ V`, `S ↦ S̃`. -/
noncomputable def extendAlgHom : Module.End ℝ E →ₐ[ℝ] Module.End ℂ V where
  toFun := e.extend
  map_one' := e.extend_id
  map_mul' := e.extend_comp
  map_zero' := (e.eq_extend_of_incl fun _ ↦ by simp).symm
  map_add' := e.extend_add
  commutes' c := by
    change e.extend (c • 1) = algebraMap ℝ (Module.End ℂ V) c
    rw [e.extend_smul, Module.End.one_eq_id, e.extend_id, Algebra.algebraMap_eq_smul_one,
      Complex.coe_smul, Module.End.one_eq_id]

@[simp]
theorem extendAlgHom_apply (S : E →ₗ[ℝ] E) : e.extendAlgHom S = e.extend S :=
  rfl

/-- **The trace of the complex linear extension is the real trace**: `Tr_ℂ S̃ = Tr_ℝ S`
(`LinearMap.trace_eq_ofReal_trace_of_realForm`). -/
theorem trace_extend [FiniteDimensional ℂ V] (S : E →ₗ[ℝ] E) :
    LinearMap.trace ℂ V (e.extend S) = LinearMap.trace ℝ E S :=
  LinearMap.trace_eq_ofReal_trace_of_realForm e _ S (e.extend_incl S)

end RealForm
