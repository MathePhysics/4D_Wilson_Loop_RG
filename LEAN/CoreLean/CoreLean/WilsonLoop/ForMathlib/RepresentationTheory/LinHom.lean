module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.GroupWithZero.Units.Basic
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Unitary

/-!
# The conjugation of linear maps by representations

The representation `ρ.linHom σ` of `G` on the linear maps `V → W` is the conjugation
`f ↦ σ(g) f ρ(g)⁻¹`.  This file gives its algebraic API: it is compatible with composition
(`Representation.linHom_comp`), fixes the intertwining maps
(`Representation.IsIntertwiningMap.linHom_apply_eq`), is characterised by
`f' = σ(g) f ρ(g)⁻¹ ↔ f' ρ(g) = σ(g) f` (`Representation.eq_linHom_apply_iff`), commutes with
`Ring.inverse` on the endomorphisms (`Representation.ringInverse_linHom_apply`) and, for unitary
representations, with the adjoint (`Representation.IsUnitary.adjoint_linHom_apply`).  These are
the rules by which the covariance `A(g · c) = σ(g) A(c) ρ(g)⁻¹` of families of operators passes
to their sums, composites, inverses and adjoints.

## Main statements

* `Representation.linHom_comp`: `σ_τ(g)(f' f) = τ_σ(g) f' ∘ σ_ρ(g) f`.
* `Representation.ringInverse_linHom_apply`: `(ρ(g) f ρ(g)⁻¹)⁻¹ʳ = ρ(g) f⁻¹ʳ ρ(g)⁻¹`.
* `Representation.IsUnitary.adjoint_linHom_apply`: `(σ(g) f ρ(g)⁻¹)^* = ρ(g) f^* σ(g)⁻¹`.
-/

@[expose] public section

namespace Representation

section CommSemiring

variable {k G V W U : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid U] [Module k U] {ρ : Representation k G V}
  {σ : Representation k G W} {τ : Representation k G U}

/-- **The conjugation of a composite is the composite of the conjugations**:
`τ(g) (f' f) ρ(g)⁻¹ = (τ(g) f' σ(g)⁻¹) (σ(g) f ρ(g)⁻¹)`. -/
theorem linHom_comp (g : G) (f' : W →ₗ[k] U) (f : V →ₗ[k] W) :
    ρ.linHom τ g (f' ∘ₗ f) = σ.linHom τ g f' ∘ₗ ρ.linHom σ g f := by
  ext v
  simp [linHom_apply, ← mul_apply_eq_comp, ← map_mul]

/-- **The conjugate `σ(g) f ρ(g)⁻¹` is the map `f'` with `f' ρ(g) = σ(g) f`.** -/
theorem eq_linHom_apply_iff {g : G} {f : V →ₗ[k] W} {f' : V →ₗ[k] W} :
    f' = ρ.linHom σ g f ↔ f' ∘ₗ ρ g = σ g ∘ₗ f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext v
  · simp [h, linHom_apply, ← mul_apply_eq_comp, ← map_mul]
  · have := LinearMap.congr_fun h (ρ g⁻¹ v)
    simpa [linHom_apply, ← mul_apply_eq_comp, ← map_mul] using this

/-- **An intertwining map is fixed by the conjugation**: `σ(g) f ρ(g)⁻¹ = f`.  This is one
direction of Mathlib's `Representation.mem_linHom_invariants_iff_isIntertwining`, which is stated
over commutative rings and additive groups only. -/
theorem IsIntertwiningMap.linHom_apply_eq {f : V →ₗ[k] W} (hf : ρ.IsIntertwiningMap σ f)
    (g : G) : ρ.linHom σ g f = f :=
  (eq_linHom_apply_iff.2 (LinearMap.ext fun v ↦ hf.isIntertwining g v)).symm

/-- **`Ring.inverse` commutes with the conjugation of the endomorphisms**:
`(ρ(g) f ρ(g)⁻¹)⁻¹ʳ = ρ(g) f⁻¹ʳ ρ(g)⁻¹` (`Ring.inverse_units_conj`). -/
theorem ringInverse_linHom_apply (g : G) (f : Module.End k V) :
    Ring.inverse (ρ.linHom ρ g f) = ρ.linHom ρ g (Ring.inverse f) :=
  Ring.inverse_units_conj (ρ.asGroupHom g) f

end CommSemiring

section Unitary

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [FiniteDimensional 𝕜 W] {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W}

/-- **The adjoint of a conjugate is the conjugate of the adjoint**, for unitary representations:
`(σ(g) f ρ(g)⁻¹)^* = ρ(g) f^* σ(g)⁻¹` (`Representation.IsUnitary.adjoint_eq`). -/
theorem IsUnitary.adjoint_linHom_apply (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) (g : G)
    (f : V →ₗ[𝕜] W) : (ρ.linHom σ g f).adjoint = σ.linHom ρ g f.adjoint := by
  rw [linHom_apply, linHom_apply, LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    hρ.adjoint_eq, hσ.adjoint_eq, inv_inv, LinearMap.comp_assoc]

end Unitary

end Representation
