module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMap
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPi

/-!
# Complex extensions of maps between real forms of function spaces

A real linear map `T` between the `ℓᵖ` functions `X → E` and `X' → E'` with values in real forms
`E`, `E'` of `V`, `V'` extends to a complex linear map `T̃` of the complex functions `X → V`,
`X' → V'` (`RealForm.piLp`, `RealForm.extendHom`).  If the value of `T a` at a point `x'` is given
by a kernel, `Σ_k M_k (a (σ k))`, the value of `T̃ g` at `x'` is given by the extended kernel,
`Σ_k M̃_k (g (σ k))` (`RealForm.piLp_extendHom_apply_eq_sum`).  This computes the extensions of
stencils, whose kernels are their coefficients.

A real form through a linear equivalence `f` (`RealForm.ofLinearEquiv`), such as `RealForm.piLp`
through `WithLp.linearEquiv`, has the same complex space, and a map from it extends as the map
composed with `f⁻¹` does from the original real form
(`RealForm.ofLinearEquiv_extendHom`): the derivative of a map of the plain functions
with values in `ℓᵖ` and the operator of the `ℓᵖ` functions it reads have the same extension.

## Main statements

* `RealForm.piLp_extendHom_apply_eq_sum`: the extension of a map with a kernel at a point.
* `RealForm.ofLinearEquiv_extendHom`, `RealForm.piLp_extendHom`: extensions through a linear
  equivalence.

## Implementation notes

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.
-/

@[expose] public section

open scoped ENNReal

namespace RealForm

section OfLinearEquiv

variable {E₀ E E' V V' : Type*} [AddCommGroup E₀] [Module ℝ E₀] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup E'] [Module ℝ E'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- **Extensions through a real form given by a linear equivalence**: a map `g` from the real
form `e.ofLinearEquiv f` extends as `g ∘ f⁻¹` does from `e`, the two real forms having the same
complex space and `incl ∘ f` as inclusion. -/
theorem ofLinearEquiv_extendHom (e : RealForm E V) (e' : RealForm E' V') (f : E₀ ≃ₗ[ℝ] E)
    (g : E₀ →ₗ[ℝ] E') :
    (e.ofLinearEquiv f).extendHom e' g = e.extendHom e' (g ∘ₗ f.symm.toLinearMap) :=
  ((e.ofLinearEquiv f).eq_extendHom_of_incl e' fun a ↦ by simp).symm

/-- **The `ℓᵖ` and the plain functions extend alike**: a map `g` of the `ℓᵖ` functions extends
from `RealForm.piLp` as `g` read on the plain functions through `WithLp.linearEquiv` does from
`RealForm.pi` (`RealForm.ofLinearEquiv_extendHom`). -/
theorem piLp_extendHom {X : Type*} {F : X → Type*} [∀ x, AddCommGroup (F x)]
    [∀ x, Module ℝ (F x)] {W : X → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    (e : ∀ x, RealForm (F x) (W x)) (e' : RealForm E' V') (p : ℝ≥0∞)
    (g : WithLp p (∀ x, F x) →ₗ[ℝ] E') :
    (piLp e p).extendHom e' g =
      (pi e).extendHom e' (g ∘ₗ (WithLp.linearEquiv p ℝ (∀ x, F x)).symm.toLinearMap) :=
  ofLinearEquiv_extendHom _ _ _ _

end OfLinearEquiv

variable {X X' ι E E' V V' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (e : RealForm E V)
  (e' : RealForm E' V')

/-- **The extension of a map between `ℓᵖ` functions with a kernel at a point**: if the value of
`T a` at `x'` is `Σ_k M_k (a (σ k))` for every real function `a`, the value of the complex
extension `T̃ g` at `x'` is `Σ_k M̃_k (g (σ k))` for every complex function `g`. -/
theorem piLp_extendHom_apply_eq_sum [Fintype ι] {p p' : ℝ≥0∞}
    {T : WithLp p (X → E) →ₗ[ℝ] WithLp p' (X' → E')} {x' : X'} (σ : ι → X) (M : ι → E →ₗ[ℝ] E')
    (hT : ∀ a, (T a).ofLp x' = ∑ k, M k (a.ofLp (σ k))) (g : X → V) :
    (piLp (fun _ : X ↦ e) p).extendHom (piLp (fun _ : X' ↦ e') p') T g x' =
      ∑ k, e.extendHom e' (M k) (g (σ k)) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (piLp (fun _ : X ↦ e) p).equiv.surjective g
  rw [extendHom_equiv]
  simp only [equiv_apply, Pi.add_apply, Pi.smul_apply, piLp_incl_apply, hT, map_add, map_smul,
    extendHom_incl, map_sum, Finset.smul_sum, Finset.sum_add_distrib]

end RealForm
