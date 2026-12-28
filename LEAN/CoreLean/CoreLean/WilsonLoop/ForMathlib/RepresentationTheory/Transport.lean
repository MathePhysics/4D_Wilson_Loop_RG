module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Irreducible

/-!
# Transport of a representation along a linear equivalence

A representation `ρ` of `G` on `V` and a linear equivalence `e : V ≃ₗ[k] W` give a representation
of `G` on `W`, `g ↦ e ∘ ρ g ∘ e⁻¹` (`Representation.transport`), equivalent to `ρ` through `e`
(`Representation.transportEquiv`).  It is how a representation is moved to another model of its
space, for instance from `Fin n → ℂ`, on which matrices act, to the Euclidean space
`EuclideanSpace ℂ (Fin n)`, whose inner product makes a unitary representation unitary.

## Main definitions

* `Representation.transport ρ e`: the representation `g ↦ e ∘ ρ g ∘ e⁻¹` on `W`.
* `Representation.transportEquiv ρ e`: `e` as an equivalence of `ρ` with `ρ.transport e`.

## Main statements

* `Representation.transport_apply_apply`: `ρ.transport e g w = e (ρ g (e⁻¹ w))`.
* `Representation.transport_refl`, `Representation.transport_transport`: transport along the
  identity and along a composite.
* `Representation.Equiv.transport_toLinearEquiv`: conversely, an equivalence `φ : ρ ≃ σ`
  transports `ρ` to `σ`.
* `Representation.isIntertwiningMap_transport_iff`: the transported maps intertwine the transported
  representations if and only if the maps intertwine the representations.
* `Representation.isIrreducible_transport_iff`: the transported representation is irreducible if
  and only if `ρ` is (an instance in one direction).

## Implementation notes

Mathlib candidate, next to `Representation.Equiv`
(`Mathlib/RepresentationTheory/Intertwining.lean`).  The action is `LinearEquiv.conj e (ρ g)`,
through the ring isomorphism `LinearEquiv.conjRingEquiv` of the endomorphism rings.  The library
`PeterWeyl` (`LEAN/Libraries/PeterWeyl`, not a dependency of `CoreLean`) has the same construction
for linear isometry equivalences, `transportRep`.
-/

@[expose] public section

namespace Representation

variable {k G V W U : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid U] [Module k U]

/-- **The transport of a representation `ρ` on `V` along a linear equivalence `e : V ≃ W`**: `G`
acts on `W` by `g ↦ e ∘ ρ g ∘ e⁻¹`. -/
def transport (ρ : Representation k G V) (e : V ≃ₗ[k] W) : Representation k G W :=
  e.conjRingEquiv.toMonoidHom.comp ρ

variable (ρ : Representation k G V) (e : V ≃ₗ[k] W)

theorem transport_apply (g : G) : ρ.transport e g = e.conj (ρ g) :=
  rfl

@[simp]
theorem transport_apply_apply (g : G) (w : W) : ρ.transport e g w = e (ρ g (e.symm w)) :=
  rfl

@[simp]
theorem transport_refl : ρ.transport (LinearEquiv.refl k V) = ρ :=
  rfl

theorem transport_transport (e' : W ≃ₗ[k] U) :
    (ρ.transport e).transport e' = ρ.transport (e.trans e') :=
  rfl

/-- **A representation is equivalent to its transports**: `e` intertwines `ρ` with
`ρ.transport e`. -/
def transportEquiv : ρ.Equiv (ρ.transport e) :=
  .mk e fun g ↦ LinearMap.ext fun v ↦ by simp

@[simp]
theorem transportEquiv_apply (v : V) : ρ.transportEquiv e v = e v :=
  rfl

@[simp]
theorem transportEquiv_symm_apply (w : W) : (ρ.transportEquiv e).symm w = e.symm w :=
  rfl

@[simp]
theorem toLinearEquiv_transportEquiv : (ρ.transportEquiv e).toLinearEquiv = e :=
  rfl

/-- **Every representation equivalent to `ρ` is a transport of `ρ`**: an equivalence `φ : ρ ≃ σ`
transports `ρ` to `σ`, `σ g = φ ∘ ρ g ∘ φ⁻¹` (`Representation.Equiv.conj_apply_self`; the
categorical form is `FDRep.Iso.conj_ρ`). -/
@[simp]
theorem Equiv.transport_toLinearEquiv {σ : Representation k G W} (φ : ρ.Equiv σ) :
    ρ.transport φ.toLinearEquiv = σ := by
  ext g : 1
  exact φ.conj_apply_self g

/-- **A linear map intertwines two representations if and only if the transported map intertwines
the transported representations.** -/
theorem isIntertwiningMap_transport_iff {V' W' : Type*} [AddCommMonoid V'] [Module k V']
    [AddCommMonoid W'] [Module k W'] {ρ : Representation k G V} {σ : Representation k G V'}
    (e : V ≃ₗ[k] W) (e' : V' ≃ₗ[k] W') {f : V →ₗ[k] V'} :
    (ρ.transport e).IsIntertwiningMap (σ.transport e') (e.arrowCongr e' f) ↔
      ρ.IsIntertwiningMap σ f := by
  refine ⟨fun h ↦ isIntertwiningMap_iff_comp.2 fun g ↦ LinearMap.ext fun v ↦ e'.injective ?_,
    fun h ↦ isIntertwiningMap_iff_comp.2 fun g ↦ LinearMap.ext fun w ↦ ?_⟩
  · simpa [transport_apply_apply] using LinearMap.congr_fun (h.comp_eq g) (e v)
  · simpa [transport_apply_apply] using congrArg e' (LinearMap.congr_fun (h.comp_eq g) (e.symm w))

section Field

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] (ρ : Representation k G V) (e : V ≃ₗ[k] W)

/-- **A transport of a representation is irreducible if and only if the representation is.** -/
@[simp]
theorem isIrreducible_transport_iff : (ρ.transport e).IsIrreducible ↔ ρ.IsIrreducible :=
  (ρ.transportEquiv e).isIrreducible_iff.symm

instance isIrreducible_transport [ρ.IsIrreducible] : (ρ.transport e).IsIrreducible :=
  (ρ.isIrreducible_transport_iff e).2 ‹_›

end Field

end Representation
