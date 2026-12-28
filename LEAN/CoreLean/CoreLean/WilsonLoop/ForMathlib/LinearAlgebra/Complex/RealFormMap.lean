module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend

/-!
# The complex linear extension of a real linear map between real forms

Let `E` and `E'` be real forms of complex vector spaces `V` and `V'` (`RealForm`).  A real linear
map `f : E → E'` has a unique complex linear extension `f̃ : V → V'`,
`f̃ (a + i b) = f a + i f b` (`RealForm.extendHom`): Mathlib's base change of linear maps
`IsBaseChange.linearMapLeftRightHom` along `RealForm.isBaseChange`.  The extension is compatible
with composition and identities, and for `E' = E` it is `RealForm.extend`.  The operators of the
levels of the chain map between different spaces of fields (the `0`- and `1`-forms of the
lattices of the tower), and their extensions to the `𝔤^c`-valued fields are of this kind.

## Main definitions

* `RealForm.extendHom e e' f`: the complex linear extension `V →ₗ[ℂ] V'` of `f : E →ₗ[ℝ] E'`.

## Main statements

* `RealForm.extendHom_incl`, `RealForm.extendHom_equiv`: `f̃ (a + i b) = f a + i f b`;
  `RealForm.eq_extendHom_of_incl`: the extension is unique.
* `RealForm.extendHom_self`: for `E' = E` it is `RealForm.extend`.
* `RealForm.extendHom_comp`, `RealForm.extendHom_id`: it is functorial.
* `RealForm.extendHom_injective`, `RealForm.extend_injective`: it preserves injectivity.

## Implementation notes

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.
-/

@[expose] public section

namespace RealForm

variable {E E' E'' V V' V'' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup E''] [Module ℝ E''] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V''] (e : RealForm E V) (e' : RealForm E' V')
  (e'' : RealForm E'' V'')

/-- **The complex linear extension of a real linear map between real forms**
`f̃ (a + i b) = f a + i f b` (`extendHom_equiv`), as a real linear map `f ↦ f̃`: the base change
`IsBaseChange.linearMapLeftRightHom` of linear maps, the unique complex linear map which extends
`f` (`eq_extendHom_of_incl`). -/
noncomputable def extendHom : (E →ₗ[ℝ] E') →ₗ[ℝ] V →ₗ[ℂ] V' :=
  e.isBaseChange.linearMapLeftRightHom e'.incl

/-- **`f̃` extends `f`**: `f̃ (incl a) = incl (f a)`. -/
@[simp]
theorem extendHom_incl (f : E →ₗ[ℝ] E') (a : E) : e.extendHom e' f (e.incl a) = e'.incl (f a) :=
  e.isBaseChange.linearMapLeftRightHom_comp_apply e'.incl f a

/-- `f̃ (a + i b) = f a + i f b`. -/
theorem extendHom_equiv (f : E →ₗ[ℝ] E') (a b : E) :
    e.extendHom e' f (e.equiv (a, b)) = e'.equiv (f a, f b) := by
  rw [e.equiv_apply, map_add, map_smul, extendHom_incl, extendHom_incl, e'.equiv_apply]

/-- **The complex linear extension is unique**: a complex linear map `T` with
`T (incl a) = incl (f a)` for all `a` is `f̃`. -/
theorem eq_extendHom_of_incl {f : E →ₗ[ℝ] E'} {T : V →ₗ[ℂ] V'}
    (h : ∀ a, T (e.incl a) = e'.incl (f a)) : T = e.extendHom e' f :=
  e.ext_incl fun a ↦ by rw [h, extendHom_incl]

/-- `f̃` is the extension `extendLinear` of `incl ∘ f`. -/
theorem extendHom_eq_extendLinear (f : E →ₗ[ℝ] E') :
    e.extendHom e' f = e.extendLinear (e'.incl ∘ₗ f) :=
  e.eq_extendLinear_of_incl fun a ↦ extendHom_incl e e' f a

/-- For an endomorphism the extension is `RealForm.extend`. -/
@[simp]
theorem extendHom_self (f : E →ₗ[ℝ] E) : e.extendHom e f = e.extend f :=
  e.eq_extend_of_incl fun a ↦ extendHom_incl e e f a

@[simp]
theorem extendHom_id : e.extendHom e LinearMap.id = LinearMap.id :=
  (e.eq_extendHom_of_incl e fun _ ↦ rfl).symm

/-- **The extension of an injective map is injective**: `f̃ (a + i b) = f a + i f b`
(`extendHom_equiv`). -/
theorem extendHom_injective {f : E →ₗ[ℝ] E'} (hf : Function.Injective f) :
    Function.Injective (e.extendHom e' f) := by
  intro v w h
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.surjective v
  obtain ⟨⟨c, d⟩, rfl⟩ := e.equiv.surjective w
  rw [extendHom_equiv, extendHom_equiv] at h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (e'.equiv.injective h)
  rw [hf h₁, hf h₂]

/-- **The extension of an injective endomorphism is injective** (`extendHom_injective`). -/
theorem extend_injective {f : E →ₗ[ℝ] E} (hf : Function.Injective f) :
    Function.Injective (e.extend f) := by
  simpa using e.extendHom_injective e hf

/-- **The extension is functorial**: `(g ∘ f)~ = g̃ ∘ f̃`. -/
theorem extendHom_comp (g : E' →ₗ[ℝ] E'') (f : E →ₗ[ℝ] E') :
    e.extendHom e'' (g ∘ₗ f) = e'.extendHom e'' g ∘ₗ e.extendHom e' f :=
  (e.eq_extendHom_of_incl e'' fun a ↦ by simp).symm

end RealForm
