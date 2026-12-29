module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Prod

/-!
# Real forms of a complex vector space

A *real form* of a complex vector space `V` is a real vector space `E` together with a real linear
equivalence `E × E ≃ V`, `(a, b) ↦ a + i b`: `V = E ⊕ iE`, with `E` embedded as a real subspace
(`RealForm.incl`).  Examples are the self-adjoint elements of a complex star module
(`ComplexStarModule.selfAdjointRealForm`, in `ForMathlib/LinearAlgebra/Complex/Trace.lean`) and a
compact Lie algebra `𝔤` in its complexification `𝔤^c` (`CoreLean.GaugeGroup.LieSpace.realForm`).

A complex linear map `T` of `V` *extends* a real linear map `S` of `E` if
`T (incl x) = incl (S x)`; then `Tr_ℂ T = Tr_ℝ S` (`LinearMap.trace_eq_ofReal_trace_of_realForm`).

## Main definitions

* `RealForm E V`: a real form `E` of the complex vector space `V`.
* `RealForm.incl`: the inclusion `E →ₗ[ℝ] V`, `a ↦ a + i 0`.

## Main statements

* `RealForm.equiv_apply`: `e (a, b) = incl a + i incl b`.
* `RealForm.incl_injective`: the inclusion is injective.
-/

@[expose] public section

/-- **A real form of a complex vector space** `V`: a real vector space `E` with a real linear
equivalence `E × E ≃ₗ[ℝ] V` which is `(a, b) ↦ a + i b` for the inclusion `a ↦ (a, 0)` of `E`,
so that `V = E ⊕ iE`. -/
structure RealForm (E V : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V] where
  /-- The real linear equivalence `E × E ≃ V`, `(a, b) ↦ a + i b`. -/
  equiv : (E × E) ≃ₗ[ℝ] V
  /-- The equivalence is `(a, b) ↦ a + i b`. -/
  equiv_apply_eq_add_I_smul : ∀ a b, equiv (a, b) = equiv (a, 0) + Complex.I • equiv (b, 0)

namespace RealForm

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V]
  (e : RealForm E V)

/-- **The inclusion `E → V`** of a real form, `a ↦ a + i 0`. -/
def incl : E →ₗ[ℝ] V :=
  e.equiv.toLinearMap ∘ₗ LinearMap.inl ℝ E E

theorem incl_apply (a : E) : e.incl a = e.equiv (a, 0) :=
  rfl

/-- `e (a, b) = a + i b`, through the inclusion `incl`. -/
theorem equiv_apply (a b : E) : e.equiv (a, b) = e.incl a + Complex.I • e.incl b :=
  e.equiv_apply_eq_add_I_smul a b

theorem incl_injective : Function.Injective e.incl :=
  e.equiv.injective.comp LinearMap.inl_injective

end RealForm
