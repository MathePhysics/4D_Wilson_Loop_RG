module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Covariant

/-!
# The derivatives of an equivariant map

Let `τ` and `ζ` be representations of a group on finite-dimensional normed spaces `F` and `Z`,
and `Φ : F → Z` a map equivariant near a point `x₀`: `Φ(τ_g x) = ζ(g) Φ(x)` for `x` near `x₀`
(`Representation.IsEquivariantNear`).  Then its first and second derivatives are equivariant:
`DΦ(τ_g x₀)[τ_g X] = ζ(g) DΦ(x₀)[X]`, and the same for `D²Φ`
(`Representation.IsEquivariantNear.fderiv_apply`,
`Representation.IsEquivariantNear.fderiv_fderiv_apply`).  No differentiability is needed: these
are the derivatives of maps intertwined on germs
(`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp`).

A family of maps `A : F → (V →L W)` covariant near `x₀` (`Representation.IsCovariantNear`) is the
same as the family of the underlying linear maps equivariant under the conjugation
`S ↦ σ(g) S ρ(g)⁻¹` (`Representation.linHom`): `Representation.isCovariantNear_iff`.

## Main definitions

* `Representation.IsEquivariantNear τ ζ Φ x₀`: `Φ(τ_g x) = ζ(g) Φ(x)` for every `g` and every `x`
  near `x₀`.

## Main statements

* `Representation.isCovariantNear_iff`: covariant families are the equivariant ones for `linHom`.
* `Representation.IsEquivariantNear.fderiv_apply`,
  `Representation.IsEquivariantNear.fderiv_fderiv_apply`: the derivatives are equivariant.
-/

@[expose] public section

open scoped Topology

namespace Representation

variable {𝕜 G F Z : Type*} [NontriviallyNormedField 𝕜] [Group G]

section Def

variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [AddCommGroup Z] [Module 𝕜 Z]

variable (τ : Representation 𝕜 G F) (ζ : Representation 𝕜 G Z) (Φ : F → Z) (x₀ : F) in
/-- **A map equivariant near `x₀`**: `Φ(τ_g x) = ζ(g) Φ(x)` for every `g` and every `x` near
`x₀`, the germ at `x₀` of the equivariance of `Φ`. -/
def IsEquivariantNear : Prop :=
  ∀ g, ∀ᶠ x in 𝓝 x₀, Φ (τ g x) = ζ g (Φ x)

end Def

variable [CompleteSpace 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [FiniteDimensional 𝕜 Z] {τ : Representation 𝕜 G F}
  {ζ : Representation 𝕜 G Z} {Φ : F → Z} {x₀ : F}

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
/-- **Covariant families are the equivariant ones for the conjugation**: `A(τ_g x) =
σ(g) A(x) ρ(g)⁻¹` near `x₀` says that the underlying linear maps are equivariant under
`ρ.linHom σ`. -/
theorem isCovariantNear_iff {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] {ρ : Representation 𝕜 G V}
    {σ : Representation 𝕜 G W} {A : F → V →L[𝕜] W} :
    τ.IsCovariantNear ρ σ A x₀ ↔
      τ.IsEquivariantNear (ρ.linHom σ) (fun x ↦ (A x : V →ₗ[𝕜] W)) x₀ :=
  Iff.rfl

/-- An equivariant map is intertwined on germs by the operators `τ_g` and `ζ(g)` as continuous
linear equivalences. -/
theorem IsEquivariantNear.comp_toContinuousLinearEquiv_eventuallyEq
    (h : τ.IsEquivariantNear ζ Φ x₀) (g : G) :
    Φ ∘ τ.toContinuousLinearEquiv g =ᶠ[𝓝 x₀] ζ.toContinuousLinearEquiv g ∘ Φ :=
  (h g).mono fun x hx ↦ by simpa [toContinuousLinearEquiv_apply] using hx

/-- **The derivative of an equivariant map is equivariant**: `DΦ(τ_g x₀)[τ_g X] = ζ(g) DΦ(x₀)[X]`
(no differentiability is needed). -/
theorem IsEquivariantNear.fderiv_apply (h : τ.IsEquivariantNear ζ Φ x₀) (g : G) (X : F) :
    fderiv 𝕜 Φ (τ g x₀) (τ g X) = ζ g (fderiv 𝕜 Φ x₀ X) := by
  simpa [toContinuousLinearEquiv_apply] using
    ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp _ _
      (h.comp_toContinuousLinearEquiv_eventuallyEq g) X

/-- **The second derivative of an equivariant map is equivariant**:
`D²Φ(τ_g x₀)[τ_g X, τ_g Y] = ζ(g) D²Φ(x₀)[X, Y]`. -/
theorem IsEquivariantNear.fderiv_fderiv_apply (h : τ.IsEquivariantNear ζ Φ x₀) (g : G)
    (X Y : F) :
    fderiv 𝕜 (fderiv 𝕜 Φ) (τ g x₀) (τ g X) (τ g Y) = ζ g (fderiv 𝕜 (fderiv 𝕜 Φ) x₀ X Y) := by
  simpa [toContinuousLinearEquiv_apply] using
    ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp _ _
      (h.comp_toContinuousLinearEquiv_eventuallyEq g) X Y

end Representation
