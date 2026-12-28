module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Covariant
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Equivariant

/-!
# Sums, composites and values of equivariant maps

Maps equivariant near a point (`Representation.IsEquivariantNear`) are closed under sums and
composites, intertwining linear maps are equivariant everywhere, and the values `A(x) J(x)` of a
family of operators covariant near `x₀` (`Representation.IsCovariantNear`) at a map equivariant
near `x₀` are equivariant near `x₀` (`Representation.IsCovariantNear.clm_apply`): the projected
current `Π(X) J(X)` and the field `H(V)ᵀ J(V)` of the second correction are of this form.

## Main statements

* `Representation.IsIntertwiningMap.isEquivariantNear`: intertwining linear maps are equivariant.
* `Representation.IsEquivariantNear.add`, `Representation.IsEquivariantNear.comp`: sums and
  composites.
* `Representation.IsCovariantNear.clm_apply`: `x ↦ A(x) J(x)` is equivariant.
-/

@[expose] public section

open scoped Topology

namespace Representation

variable {𝕜 G : Type*} [NontriviallyNormedField 𝕜] [Group G]

section Equivariant

variable {E F Z : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup F]
  [Module 𝕜 F] [TopologicalSpace F] [AddCommGroup Z] [Module 𝕜 Z]
  {τ : Representation 𝕜 G E} {ρ : Representation 𝕜 G F} {ζ : Representation 𝕜 G Z} {x₀ : E}

/-- **An intertwining linear map is equivariant near every point.** -/
theorem IsIntertwiningMap.isEquivariantNear {T : E →ₗ[𝕜] Z} (hT : τ.IsIntertwiningMap ζ T) :
    τ.IsEquivariantNear ζ T x₀ :=
  fun g ↦ .of_forall fun x ↦ hT.isIntertwining g x

/-- **Sums of equivariant maps are equivariant.** -/
theorem IsEquivariantNear.add {Φ Ψ : E → Z} (hΦ : τ.IsEquivariantNear ζ Φ x₀)
    (hΨ : τ.IsEquivariantNear ζ Ψ x₀) : τ.IsEquivariantNear ζ (fun x ↦ Φ x + Ψ x) x₀ :=
  fun g ↦ (hΦ g).mp ((hΨ g).mono fun x hΨ hΦ ↦ by beta_reduce; rw [hΦ, hΨ, map_add])

/-- **Composites of equivariant maps are equivariant**, the inner map being continuous at the
point. -/
theorem IsEquivariantNear.comp {Φ : E → F} {Ψ : F → Z} (hΨ : ρ.IsEquivariantNear ζ Ψ (Φ x₀))
    (hΦ : τ.IsEquivariantNear ρ Φ x₀) (hc : ContinuousAt Φ x₀) :
    τ.IsEquivariantNear ζ (fun x ↦ Ψ (Φ x)) x₀ :=
  fun g ↦ (hΦ g).mp ((hc.eventually (hΨ g)).mono fun x hΨ hΦ ↦ by beta_reduce; rw [hΦ, hΨ])

end Equivariant

section Covariant

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] {τ : Representation 𝕜 G E}
  {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W} {x₀ : E}

/-- **The values of a covariant family at an equivariant map are equivariant**: if
`A(τ_g x) = σ(g) A(x) ρ(g)⁻¹` and `J(τ_g x) = ρ(g) J(x)` near `x₀`, then
`A(τ_g x) J(τ_g x) = σ(g) A(x) J(x)` there. -/
theorem IsCovariantNear.clm_apply {A : E → V →L[𝕜] W} {J : E → V} (hA : τ.IsCovariantNear ρ σ A x₀)
    (hJ : τ.IsEquivariantNear ρ J x₀) : τ.IsEquivariantNear σ (fun x ↦ A x (J x)) x₀ :=
  fun g ↦ (hA g).mp ((hJ g).mono fun x hJ hA ↦ by
    beta_reduce
    rw [hJ, ← ContinuousLinearMap.coe_coe (A _), hA, linHom_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self, ContinuousLinearMap.coe_coe])

end Covariant

end Representation
