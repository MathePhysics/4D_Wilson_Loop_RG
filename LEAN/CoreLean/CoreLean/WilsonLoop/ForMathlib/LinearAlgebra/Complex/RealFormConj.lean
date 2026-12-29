module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSesq

/-!
# The conjugation of a real form

Let `E` be a real form of a complex vector space `V` (`RealForm`), `V = E ⊕ iE`.  The conjugation
`a + ib ↦ a - ib` (`RealForm.conjₛₗ`) is a conjugate linear involution of `V` fixing `E`.  On the
functions with values in real forms it is the pointwise conjugation
(`RealForm.pi_conjₛₗ_apply`, `RealForm.piLp_conjₛₗ_apply`).

Conjugating the argument of a conjugate linear map gives a complex linear one: for a complex
linear `T : V → (V₁ →ₗ[ℂ] W₁)` with values in maps between complexifications of real inner product
spaces, the map `u ↦ T(ū)^*` (`RealForm.conjAdjoint`) is complex linear, and so is
`(u, u') ↦ T(ū, ū')^*` for complex bilinear `T` (`RealForm.conjAdjoint₂`).  They are the
derivatives at the complex fields of the transposes of a family of maps
(`complexDerivMap_adjoint`, `complexDeriv₂Map_adjoint`).

## Main definitions

* `RealForm.conjₛₗ e`: the conjugation `a + ib ↦ a - ib`, a conjugate linear map `V →ₗ⋆[ℂ] V`.
* `RealForm.conjAdjoint ez e e' T`: `u ↦ T(ū)^*`; `RealForm.conjAdjointₛₗ ez e e'`: the same as a
  conjugate linear map of `T`; `RealForm.conjAdjoint₂ ez e e' T`: `(u, u') ↦ T(ū, ū')^*`.

## Main statements

* `RealForm.conjₛₗ_equiv`, `RealForm.conjₛₗ_incl`, `RealForm.conjₛₗ_conjₛₗ`,
  `RealForm.pi_conjₛₗ_apply`.

## Implementation notes

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.
-/

@[expose] public section

noncomputable section

namespace RealForm

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V]
  (e : RealForm E V)

/-! ### The conjugation -/

/-- **The conjugation of a real form** `a + ib ↦ a - ib`, conjugate linear. -/
def conjₛₗ : V →ₗ⋆[ℂ] V where
  toFun v := e.equiv (e.reHom v, -e.imHom v)
  map_add' v w := by
    simp only [map_add, neg_add, ← Prod.mk_add_mk]
  map_smul' c v := by
    obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.surjective v
    simp only [smul_equiv, reHom_equiv, imHom_equiv, Complex.conj_re, Complex.conj_im,
      neg_smul, smul_neg, sub_neg_eq_add, neg_add_rev]
    congr 2 <;> abel

/-- `conj (a + ib) = a - ib`. -/
theorem conjₛₗ_equiv (a b : E) : e.conjₛₗ (e.equiv (a, b)) = e.equiv (a, -b) := by
  simp [conjₛₗ]

/-- `conj (a + ib) = a - ib`, through the inclusion. -/
theorem conjₛₗ_apply (v : V) :
    e.conjₛₗ v = e.incl (e.reHom v) - Complex.I • e.incl (e.imHom v) := by
  rw [conjₛₗ, LinearMap.coe_mk, AddHom.coe_mk, equiv_apply, map_neg, smul_neg, sub_eq_add_neg]

/-- **The conjugation fixes the real form.** -/
@[simp]
theorem conjₛₗ_incl (a : E) : e.conjₛₗ (e.incl a) = e.incl a := by
  rw [incl_apply, conjₛₗ_equiv, neg_zero]

/-- **The conjugation is an involution.** -/
@[simp]
theorem conjₛₗ_conjₛₗ (v : V) : e.conjₛₗ (e.conjₛₗ v) = v := by
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.surjective v
  rw [conjₛₗ_equiv, conjₛₗ_equiv, neg_neg]

/-- `conj (i v) = -i conj v`. -/
theorem conjₛₗ_I_smul (v : V) : e.conjₛₗ (Complex.I • v) = -(Complex.I • e.conjₛₗ v) := by
  rw [LinearMap.map_smulₛₗ, Complex.conj_I, neg_smul]

section Pi

variable {X : Type*} {E : X → Type*} {V : X → Type*} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  (e : ∀ x, RealForm (E x) (V x))

/-- **On the functions with values in real forms the conjugation is pointwise.** -/
@[simp]
theorem pi_conjₛₗ_apply (f : ∀ x, V x) (x : X) : (pi e).conjₛₗ f x = (e x).conjₛₗ (f x) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (pi e).equiv.surjective f
  rw [conjₛₗ_equiv]
  exact (conjₛₗ_equiv (e x) (a x) (b x)).symm

/-- **On the `ℓᵖ` functions with values in real forms the conjugation is pointwise.** -/
@[simp]
theorem piLp_conjₛₗ_apply (p : ENNReal) (f : ∀ x, V x) (x : X) :
    (piLp e p).conjₛₗ f x = (e x).conjₛₗ (f x) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (piLp e p).equiv.surjective f
  rw [conjₛₗ_equiv]
  exact (conjₛₗ_equiv (e x) (a.ofLp x) (b.ofLp x)).symm

end Pi

/-! ### The adjoints at the conjugate arguments -/

section Adjoint

variable {E₁ E₂ V₁ V₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (e₁ : RealForm E₁ V₁) (e₂ : RealForm E₂ V₂)

/-- **The adjoint at the conjugate argument** `u ↦ T(ū)^*`, complex linear for complex linear `T`:
the derivative at the complex fields of the transposes of a family of maps
(`complexDerivMap_adjoint`). -/
def conjAdjoint (T : V →ₗ[ℂ] V₁ →ₗ[ℂ] V₂) : V →ₗ[ℂ] V₂ →ₗ[ℂ] V₁ :=
  ((e₁.adjointₛₗ e₂).comp T).comp e.conjₛₗ

@[simp]
theorem conjAdjoint_apply (T : V →ₗ[ℂ] V₁ →ₗ[ℂ] V₂) (u : V) :
    e.conjAdjoint e₁ e₂ T u = e₁.adjoint e₂ (T (e.conjₛₗ u)) :=
  rfl

/-- **`T ↦ (u ↦ T(ū)^*)` is conjugate linear** (`conjAdjoint`). -/
@[simps!]
def conjAdjointₛₗ : (V →ₗ[ℂ] V₁ →ₗ[ℂ] V₂) →ₗ⋆[ℂ] (V →ₗ[ℂ] V₂ →ₗ[ℂ] V₁) where
  toFun := e.conjAdjoint e₁ e₂
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

/-- **The adjoint at the conjugate arguments** `(u, u') ↦ T(ū, ū')^*`, complex bilinear for
complex bilinear `T`: the second derivative at the complex fields of the transposes of a family
of maps (`complexDeriv₂Map_adjoint`). -/
def conjAdjoint₂ (T : V →ₗ[ℂ] V →ₗ[ℂ] V₁ →ₗ[ℂ] V₂) : V →ₗ[ℂ] V →ₗ[ℂ] V₂ →ₗ[ℂ] V₁ :=
  ((e.conjAdjointₛₗ e₁ e₂).comp T).comp e.conjₛₗ

@[simp]
theorem conjAdjoint₂_apply (T : V →ₗ[ℂ] V →ₗ[ℂ] V₁ →ₗ[ℂ] V₂) (u u' : V) :
    e.conjAdjoint₂ e₁ e₂ T u u' = e₁.adjoint e₂ (T (e.conjₛₗ u) (e.conjₛₗ u')) :=
  rfl

end Adjoint

end RealForm
