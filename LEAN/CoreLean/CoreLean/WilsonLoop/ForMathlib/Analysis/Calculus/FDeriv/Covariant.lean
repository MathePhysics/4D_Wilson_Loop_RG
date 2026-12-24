module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivGerm
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ContinuousLinearEquiv

@[expose] public section

/-!
# The derivatives of a covariant family of operators

Let `τ` and `ρ` be representations of a group on finite-dimensional normed spaces `E` and `V`, and
`A : E → (V →L V)` a family of operators covariant near a point `x₀`:
`A(τ_g x) = ρ(g) A(x) ρ(g)⁻¹` for `x` near `x₀`.  Then its first and second derivatives are
covariant: `DA(τ_g x₀)[τ_g x] = ρ(g) DA(x₀)[x] ρ(g)⁻¹`, and the same for `D²A`
(`Representation.fderiv_apply_of_covariant`, `Representation.fderiv_fderiv_apply_of_covariant`).
No differentiability is needed: these are the covariance of the derivatives of maps intertwined on
germs (`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp`), for the operators
`τ_g` and the conjugation by `ρ(g)` as continuous linear equivalences
(`Representation.toContinuousLinearEquiv`).  At `x₀ = 0` it is the covariance of the first and
second order terms of a covariant family, as used for the one-loop integrands of Supplement
`S-sec:symbols`.

## Main statements

* `Representation.fderiv_apply_of_covariant`: the first derivative is covariant.
* `Representation.fderiv_fderiv_apply_of_covariant`: the second derivative is covariant.
-/

open scoped Topology

namespace Representation

variable {𝕜 G E V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Group G]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] {τ : Representation 𝕜 G E}
  {ρ : Representation 𝕜 G V} {A : E → V →L[𝕜] V} {g : G} {x₀ : E}

/-- A family covariant near `x₀`, `A(τ_g x) = ρ(g) A(x) ρ(g)⁻¹`, is `A ∘ τ_g = c_g ∘ A` near `x₀`
for the conjugation `c_g` by `ρ(g)` as a continuous linear equivalence. -/
theorem comp_toContinuousLinearEquiv_eventuallyEq
    (hA : ∀ᶠ x in 𝓝 x₀, (A (τ g x) : V →ₗ[𝕜] V) = ρ.linHom ρ g (A x)) :
    A ∘ τ.toContinuousLinearEquiv g =ᶠ[𝓝 x₀]
      (ρ.toContinuousLinearEquiv g).arrowCongr (ρ.toContinuousLinearEquiv g) ∘ A :=
  hA.mono fun x hx ↦ ContinuousLinearMap.coe_injective <| by
    rw [Function.comp_apply, Function.comp_apply, toContinuousLinearEquiv_apply, hx]
    ext v
    simp [linHom_apply, ContinuousLinearEquiv.arrowCongr_apply]

/-- **The first derivative of a covariant family is covariant**: if
`A(τ_g x) = ρ(g) A(x) ρ(g)⁻¹` near `x₀`, then `DA(τ_g x₀)[τ_g x] = ρ(g) DA(x₀)[x] ρ(g)⁻¹`.  No
differentiability is needed. -/
theorem fderiv_apply_of_covariant
    (hA : ∀ᶠ x in 𝓝 x₀, (A (τ g x) : V →ₗ[𝕜] V) = ρ.linHom ρ g (A x)) (x : E) :
    (fderiv 𝕜 A (τ g x₀) (τ g x) : V →ₗ[𝕜] V) = ρ.linHom ρ g (fderiv 𝕜 A x₀ x) := by
  have h := ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp _ _
    (comp_toContinuousLinearEquiv_eventuallyEq hA) x
  rw [toContinuousLinearEquiv_apply, toContinuousLinearEquiv_apply] at h
  rw [h]
  ext v
  simp [linHom_apply, ContinuousLinearEquiv.arrowCongr_apply]

/-- **The second derivative of a covariant family is covariant**: if
`A(τ_g x) = ρ(g) A(x) ρ(g)⁻¹` near `x₀`, then
`D²A(τ_g x₀)[τ_g x, τ_g y] = ρ(g) D²A(x₀)[x, y] ρ(g)⁻¹`.  No differentiability is needed. -/
theorem fderiv_fderiv_apply_of_covariant
    (hA : ∀ᶠ x in 𝓝 x₀, (A (τ g x) : V →ₗ[𝕜] V) = ρ.linHom ρ g (A x)) (x y : E) :
    (fderiv 𝕜 (fderiv 𝕜 A) (τ g x₀) (τ g x) (τ g y) : V →ₗ[𝕜] V) =
      ρ.linHom ρ g (fderiv 𝕜 (fderiv 𝕜 A) x₀ x y) := by
  have h := ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp _ _
    (comp_toContinuousLinearEquiv_eventuallyEq hA) x y
  rw [toContinuousLinearEquiv_apply, toContinuousLinearEquiv_apply,
    toContinuousLinearEquiv_apply] at h
  rw [h]
  ext v
  simp [linHom_apply, ContinuousLinearEquiv.arrowCongr_apply]

end Representation
