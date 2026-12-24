module

public import Mathlib.RepresentationTheory.Intertwining

@[expose] public section

/-!
# Intertwining maps and the action of the group algebra

Complements to `Mathlib/RepresentationTheory/Basic.lean` and
`Mathlib/RepresentationTheory/Intertwining.lean` on how the action `Representation.asAlgebraHom`
of the monoid algebra `k[G]` interacts with intertwining maps and with restriction along a
homomorphism `K →* G`:

* intertwining maps compose, and the identity is intertwining
  (`Representation.IsIntertwiningMap.comp`, `Representation.isIntertwiningMap_id`);
* the action of an element `a` of the monoid algebra of a finite monoid is `∑_g a(g) • ρ g`
  (`Representation.asAlgebraHom_eq_sum`);
* an intertwining map `f` (`Representation.IsIntertwiningMap ρ σ f`) intertwines the actions of
  every element of the monoid algebra (`Representation.IsIntertwiningMap.comp_asAlgebraHom`), and
  an endomorphism which commutes with `ρ` commutes with them
  (`Representation.commute_asAlgebraHom`);
* the monoid algebra of `K` acts through `ρ ∘ φ` as its image in the monoid algebra of `G` acts
  through `ρ` (`Representation.asAlgebraHom_comp`).

## Main statements

* `Representation.isIntertwiningMap_iff_comp`, `Representation.isIntertwiningMap_iff_commute`.
* `Representation.IsIntertwiningMap.comp`, `Representation.isIntertwiningMap_id`,
  `Representation.asAlgebraHom_eq_sum`.
* `Representation.IsIntertwiningMap.comp_monoidHom`,
  `Representation.IsIntertwiningMap.comp_asAlgebraHom`,
  `Representation.isIntertwiningMap_comp_subtype_iff`.
* `Representation.commute_asAlgebraHom`, `Representation.asAlgebraHom_comp`.

## Implementation notes

Mathlib candidates.  A bundled intertwining map `Representation.IntertwiningMap ρ σ` is the same
as a `k[G]`-linear map between the modules `ρ.asModule` and `σ.asModule`
(`Representation.IntertwiningMap.equivLinearMapAsModule`); the statements here are the unbundled
form of this, for the action `asAlgebraHom` on the underlying `k`-modules.
-/

open MonoidAlgebra

namespace Representation

variable {k G K V W : Type*} [CommSemiring k] [Monoid G] [Monoid K] [AddCommMonoid V]
  [Module k V] [AddCommMonoid W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

theorem isIntertwiningMap_iff_comp {f : V →ₗ[k] W} :
    ρ.IsIntertwiningMap σ f ↔ ∀ g, f ∘ₗ ρ g = σ g ∘ₗ f := by
  simp [isIntertwiningMap_iff, LinearMap.ext_iff]

theorem isIntertwiningMap_iff_commute {f : Module.End k V} :
    ρ.IsIntertwiningMap ρ f ↔ ∀ g, Commute f (ρ g) := by
  simp [isIntertwiningMap_iff_comp, commute_iff_eq, Module.End.mul_eq_comp]

namespace IsIntertwiningMap

variable {f : V →ₗ[k] W}

theorem comp_eq (hf : ρ.IsIntertwiningMap σ f) (g : G) : f ∘ₗ ρ g = σ g ∘ₗ f :=
  isIntertwiningMap_iff_comp.1 hf g

/-- **The composite of intertwining maps is intertwining.** -/
theorem comp {U : Type*} [AddCommMonoid U] [Module k U] {τ : Representation k G U}
    {f' : W →ₗ[k] U} (hf' : σ.IsIntertwiningMap τ f') (hf : ρ.IsIntertwiningMap σ f) :
    ρ.IsIntertwiningMap τ (f' ∘ₗ f) :=
  ⟨fun g v ↦ by rw [LinearMap.comp_apply, hf.isIntertwining, hf'.isIntertwining,
    LinearMap.comp_apply]⟩

/-- An intertwining map intertwines the restrictions of the representations along a monoid
homomorphism. -/
theorem comp_monoidHom (hf : ρ.IsIntertwiningMap σ f) (φ : K →* G) :
    IsIntertwiningMap (ρ.comp φ) (σ.comp φ) f :=
  ⟨fun g ↦ hf.isIntertwining (φ g)⟩

/-- **An intertwining map intertwines the actions of the monoid algebra**: if `f ∘ ρ g = σ g ∘ f`
for all `g`, then `f ∘ ρ(a) = σ(a) ∘ f` for every element `a` of `k[G]`. -/
theorem comp_asAlgebraHom (hf : ρ.IsIntertwiningMap σ f) (a : MonoidAlgebra k G) :
    f ∘ₗ ρ.asAlgebraHom a = σ.asAlgebraHom a ∘ₗ f := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simpa using hf.comp_eq g
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, hx]

theorem apply_asAlgebraHom (hf : ρ.IsIntertwiningMap σ f) (a : MonoidAlgebra k G) (v : V) :
    f (ρ.asAlgebraHom a v) = σ.asAlgebraHom a (f v) :=
  congr($(hf.comp_asAlgebraHom a) v)

end IsIntertwiningMap

variable (ρ) in
/-- The identity intertwines a representation with itself. -/
theorem isIntertwiningMap_id : ρ.IsIntertwiningMap ρ LinearMap.id :=
  ⟨fun _ _ ↦ rfl⟩

variable (ρ) in
/-- **The action of an element of the monoid algebra of a finite monoid** is the sum
`∑_g a(g) • ρ g`. -/
theorem asAlgebraHom_eq_sum [Fintype G] (a : MonoidAlgebra k G) :
    ρ.asAlgebraHom a = ∑ g, a.coeff g • ρ g := by
  classical
  conv_lhs => rw [← a.sum_coeff_single]
  rw [map_finsuppSum, Finsupp.sum_fintype _ _ (by simp)]
  simp [asAlgebraHom_single]

/-- A map intertwines the restrictions of two representations of an additive group to a subgroup
`S` exactly when it intertwines the actions of the elements of `S`. -/
theorem isIntertwiningMap_comp_subtype_iff {A : Type*} [AddGroup A]
    {ρ : Representation k (Multiplicative A) V} {σ : Representation k (Multiplicative A) W}
    {S : AddSubgroup A} {f : V →ₗ[k] W} :
    IsIntertwiningMap (ρ.comp S.subtype.toMultiplicative) (σ.comp S.subtype.toMultiplicative) f ↔
      ∀ y ∈ S, ∀ v, f (ρ (Multiplicative.ofAdd y) v) = σ (Multiplicative.ofAdd y) (f v) := by
  rw [isIntertwiningMap_iff]
  exact ⟨fun h y hy ↦ h (Multiplicative.ofAdd ⟨y, hy⟩), fun h y ↦ h _ (Multiplicative.toAdd y).2⟩

/-- An endomorphism which commutes with every `ρ g` commutes with the action of every element of
the monoid algebra. -/
theorem commute_asAlgebraHom {f : Module.End k V} (hf : ∀ g, Commute f (ρ g))
    (a : MonoidAlgebra k G) : Commute f (ρ.asAlgebraHom a) :=
  (isIntertwiningMap_iff_commute.2 hf).comp_asAlgebraHom a

variable (ρ) in
/-- **Restriction along a monoid homomorphism**: the monoid algebra of `K` acts through `ρ ∘ φ` as
its image under `φ` acts through `ρ`. -/
theorem asAlgebraHom_comp (φ : K →* G) :
    asAlgebraHom (ρ.comp φ) = ρ.asAlgebraHom.comp (mapDomainAlgHom k k φ) := by
  ext g : 2
  simp [asAlgebraHom_single]

variable (ρ) in
theorem asAlgebraHom_comp_apply (φ : K →* G) (a : MonoidAlgebra k K) :
    asAlgebraHom (ρ.comp φ) a = ρ.asAlgebraHom (mapDomainRingHom k φ a) := by
  rw [asAlgebraHom_comp]
  rfl

end Representation
