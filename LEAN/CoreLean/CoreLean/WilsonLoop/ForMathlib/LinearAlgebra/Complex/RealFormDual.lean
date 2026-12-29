module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormConj
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormInner
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Complex linear forms on the complexification of a real inner product space

Let `E` be a real form of `V` and `X = RealForm.WithInner e` the complexification of the real inner
product space `E`. The inner product of `E` extends to `X` in two ways, as an inner product and as a
complex bilinear form, which differ by the conjugation. The gradient of a holomorphic function is
the vector which represents its derivative by the bilinear form: it depends holomorphically on the
point, and it is real at the real points when the function is real there.

## Main definitions

* `RealForm.inclₗᵢ e : E →ₗᵢ[ℝ] e.WithInner`: the inclusion of the real form, an isometry.
* `RealForm.conjₗᵢ e : e.WithInner ≃ₗᵢ⋆[ℂ] e.WithInner`: the conjugation, an isometry.
* `RealForm.dualVector e`: the complex linear isometry of the dual of `e.WithInner` onto
  `e.WithInner` which represents a linear form by the bilinear extension of the inner product.

## Main statements

* `RealForm.inner_inclₗᵢ_dualVector`: `⟪a, dualVector L⟫ = L a` for `a` in the real form.
* `RealForm.exists_inclₗᵢ_eq_of_im_inner_eq_zero`: a vector whose inner products with the real
  vectors are real is real.
* `RealForm.exists_inclₗᵢ_eq_dualVector`: a form which is real on the real form is represented by a
  real vector.

## References

Core, `prop:free-data`, "The gradient" (the space `𝒮^c` and the holomorphic gradient `𝒢`).
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace RealForm

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup V] [Module ℂ V]
  (e : RealForm E V)

/-- **The inclusion of the real form into the complexification** is an isometry. -/
def inclₗᵢ : E →ₗᵢ[ℝ] e.WithInner where
  toLinearMap := e.toWithInner.toLinearMap.restrictScalars ℝ ∘ₗ e.incl
  norm_map' a := by
    have h := e.norm_toWithInner_sq (e.incl a)
    rw [e.incl_apply, e.reHom_equiv, e.imHom_equiv, norm_zero, zero_pow two_ne_zero, add_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem inclₗᵢ_apply (a : E) : e.inclₗᵢ a = e.toWithInner (e.incl a) :=
  rfl

/-- The inner product of the complexification extends that of the real form. -/
@[simp]
theorem inner_inclₗᵢ_inclₗᵢ (a b : E) : ⟪e.inclₗᵢ a, e.inclₗᵢ b⟫_ℂ = (⟪a, b⟫_ℝ : ℂ) :=
  e.inner_toWithInner_incl_incl a b

/-- Every vector of the complexification is `a + ib` with `a`, `b` in the real form. -/
theorem exists_inclₗᵢ_add_I_smul (x : e.WithInner) :
    ∃ a b : E, x = e.inclₗᵢ a + Complex.I • e.inclₗᵢ b :=
  ⟨e.reHom x.ofInner, e.imHom x.ofInner,
    congrArg e.toWithInner (e.incl_reHom_add_I_smul_incl_imHom x.ofInner).symm⟩

/-- Two complex linear maps on the complexification which agree on the real form are equal. -/
theorem ext_inclₗᵢ {F : Type*} [AddCommGroup F] [Module ℂ F] {f g : e.WithInner →ₗ[ℂ] F}
    (h : ∀ a, f (e.inclₗᵢ a) = g (e.inclₗᵢ a)) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨a, b, rfl⟩ := e.exists_inclₗᵢ_add_I_smul x
  simp only [map_add, map_smul, h]

/-- A vector of the complexification is real when its inner products with the real vectors are. -/
theorem exists_inclₗᵢ_eq_of_im_inner_eq_zero {x : e.WithInner}
    (h : ∀ a, (⟪e.inclₗᵢ a, x⟫_ℂ).im = 0) : ∃ b, e.inclₗᵢ b = x := by
  obtain ⟨b, c, rfl⟩ := e.exists_inclₗᵢ_add_I_smul x
  have hc := h c
  rw [inner_add_right, inner_smul_right, inner_inclₗᵢ_inclₗᵢ, inner_inclₗᵢ_inclₗᵢ] at hc
  have hc₀ : c = 0 := by simpa [← Complex.ofReal_pow] using hc
  exact ⟨b, by rw [hc₀, map_zero, smul_zero, add_zero]⟩

/-- **The conjugation `a + ib ↦ a - ib` of the complexification** is an isometry. -/
def conjₗᵢ : e.WithInner ≃ₗᵢ⋆[ℂ] e.WithInner where
  toLinearEquiv := LinearEquiv.ofInvolutive
    ((e.toWithInner.toLinearMap.comp e.conjₛₗ).comp e.toWithInner.symm.toLinearMap)
    fun x ↦ congrArg e.toWithInner (e.conjₛₗ_conjₛₗ x.ofInner)
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    refine (e.norm_toWithInner_sq (e.conjₛₗ x.ofInner)).trans
      (Eq.trans ?_ (e.norm_toWithInner_sq x.ofInner).symm)
    obtain ⟨⟨a, b⟩, h⟩ := e.equiv.surjective x.ofInner
    rw [← h, conjₛₗ_equiv]
    simp

@[simp]
theorem conjₗᵢ_inclₗᵢ (a : E) : e.conjₗᵢ (e.inclₗᵢ a) = e.inclₗᵢ a :=
  congrArg e.toWithInner (e.conjₛₗ_incl a)

/-- The conjugation is antiunitary, at a real vector. -/
theorem inner_inclₗᵢ_conjₗᵢ (a : E) (x : e.WithInner) :
    ⟪e.inclₗᵢ a, e.conjₗᵢ x⟫_ℂ = ⟪x, e.inclₗᵢ a⟫_ℂ := by
  obtain ⟨b, c, rfl⟩ := e.exists_inclₗᵢ_add_I_smul x
  simp only [map_add, LinearIsometryEquiv.map_smulₛₗ, conjₗᵢ_inclₗᵢ, inner_add_right,
    inner_add_left, inner_smul_right, inner_smul_left, inner_inclₗᵢ_inclₗᵢ, real_inner_comm a]

variable [FiniteDimensional ℝ E]

/-- **The vector which represents a complex linear form by the bilinear extension of the inner
product of `E`**: the Riesz vector followed by the conjugation, so it is complex linear in the form,
and an isometry. -/
def dualVector : StrongDual ℂ e.WithInner ≃ₗᵢ[ℂ] e.WithInner :=
  (InnerProductSpace.toDual ℂ e.WithInner).symm.trans e.conjₗᵢ

/-- `⟪a, dualVector L⟫ = L a` for `a` in the real form. -/
@[simp]
theorem inner_inclₗᵢ_dualVector (a : E) (L : StrongDual ℂ e.WithInner) :
    ⟪e.inclₗᵢ a, e.dualVector L⟫_ℂ = L (e.inclₗᵢ a) :=
  (e.inner_inclₗᵢ_conjₗᵢ a _).trans InnerProductSpace.toDual_symm_apply

/-- **A linear form which is real on the real form is represented by a real vector.** -/
theorem exists_inclₗᵢ_eq_dualVector {L : StrongDual ℂ e.WithInner}
    (h : ∀ a, (L (e.inclₗᵢ a)).im = 0) : ∃ b, e.inclₗᵢ b = e.dualVector L :=
  e.exists_inclₗᵢ_eq_of_im_inner_eq_zero fun a ↦ by rw [inner_inclₗᵢ_dualVector, h]

end RealForm
