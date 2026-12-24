module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Isotypic
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Transport

@[expose] public section

/-!
# Unitary representations on inner product spaces

A representation `ρ` of a group on an inner product space over `𝕜 = ℝ` or `ℂ` is *unitary*
(*orthogonal*, for `𝕜 = ℝ`) when every `ρ g` preserves the inner product
(`Representation.IsUnitary`), as the translations of a torus do on the fields with the `ℓ²` inner
product.  Then `(ρ g)^* = ρ g⁻¹` (`Representation.IsUnitary.adjoint_eq`), so that:

* the adjoint of a map which intertwines two unitary representations intertwines them in the
  other direction (`Representation.IsIntertwiningMap.adjoint`);
* an element `a` of the group algebra with `a(g⁻¹) = conj a(g)` acts by a symmetric operator
  (`Representation.IsUnitary.isSymmetric_asAlgebraHom`).  The real isotypic projections are of
  this kind (`Representation.IsUnitary.isSymmetric_realIsotypicProj`), so that they are orthogonal
  projections.

## Main definitions

* `Representation.IsUnitary ρ`: every `ρ g` preserves the inner product.

## Main statements

* `Representation.IsUnitary.adjoint_eq`: `(ρ g)^* = ρ g⁻¹`.
* `Representation.isUnitary_transport_iff`, `Representation.IsUnitary.transport`: the transport
  along a linear isometry equivalence is unitary exactly when the representation is.
* `Representation.IsIntertwiningMap.adjoint`.
* `Representation.IsUnitary.isSymmetric_asAlgebraHom`,
  `Representation.IsUnitary.isSymmetric_realIsotypicProj`.

## Implementation notes

Mathlib candidates, next to `Mathlib/RepresentationTheory/Basic.lean` and
`Mathlib/Analysis/InnerProductSpace/Adjoint.lean`.  Mathlib has the unitary elements of a
C⋆-algebra (`unitary`), but no predicate for a representation by isometries.  The predicate is
unbundled and asks no continuity; `IsContinuousUnitary` of the library `PeterWeyl`
(`LEAN/Libraries/PeterWeyl`, not a dependency of `CoreLean`) is its complex, continuous form.
-/

open Finset LinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Representation

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- **A unitary representation** (an *orthogonal* one for `𝕜 = ℝ`): every `ρ g` preserves the
inner product.  The translations of a torus act in this way on the fields with the `ℓ²` inner
product. -/
def IsUnitary (ρ : Representation 𝕜 G V) : Prop :=
  ∀ g v w, ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜

variable {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W}

namespace IsUnitary

theorem inner_map_map (hρ : ρ.IsUnitary) (g : G) (v w : V) : ⟪ρ g v, ρ g w⟫_𝕜 = ⟪v, w⟫_𝕜 :=
  hρ g v w

theorem norm_map (hρ : ρ.IsUnitary) (g : G) (v : V) : ‖ρ g v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), hρ.inner_map_map, ← norm_eq_sqrt_re_inner]

/-- In a unitary representation `⟪ρ g v, w⟫ = ⟪v, ρ g⁻¹ w⟫`. -/
theorem inner_apply_left (hρ : ρ.IsUnitary) (g : G) (v w : V) :
    ⟪ρ g v, w⟫_𝕜 = ⟪v, ρ g⁻¹ w⟫_𝕜 := by
  rw [← hρ g v (ρ g⁻¹ w), self_inv_apply]

/-- The restriction of a unitary representation along a homomorphism is unitary. -/
theorem comp {K : Type*} [Group K] (hρ : ρ.IsUnitary) (φ : K →* G) : IsUnitary (ρ.comp φ) :=
  fun g ↦ hρ (φ g)

/-- **The adjoint of `ρ g` is `ρ g⁻¹`** in a unitary representation. -/
theorem adjoint_eq [FiniteDimensional 𝕜 V] (hρ : ρ.IsUnitary) (g : G) :
    (ρ g).adjoint = ρ g⁻¹ :=
  ((eq_adjoint_iff (ρ g⁻¹) (ρ g)).2 fun v w ↦ by rw [hρ.inner_apply_left, inv_inv]).symm

end IsUnitary

/-- **The transport of a representation along a linear isometry equivalence is unitary if and only
if the representation is.** -/
@[simp]
theorem isUnitary_transport_iff (e : V ≃ₗᵢ[𝕜] W) :
    (ρ.transport e.toLinearEquiv).IsUnitary ↔ ρ.IsUnitary := by
  refine ⟨fun h g v w ↦ ?_, fun h g v w ↦ ?_⟩
  · simpa [LinearIsometryEquiv.inner_map_map] using h g (e v) (e w)
  · simp [LinearIsometryEquiv.inner_map_map, h.inner_map_map]

/-- The transport of a unitary representation along a linear isometry equivalence is unitary. -/
theorem IsUnitary.transport (hρ : ρ.IsUnitary) (e : V ≃ₗᵢ[𝕜] W) :
    (ρ.transport e.toLinearEquiv).IsUnitary :=
  (isUnitary_transport_iff e).2 hρ

/-- **The adjoint of an intertwining map of unitary representations is intertwining**: if
`f ∘ ρ g = σ g ∘ f` for all `g`, then `f^* ∘ σ g = ρ g ∘ f^*`. -/
theorem IsIntertwiningMap.adjoint [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
    {f : V →ₗ[𝕜] W} (hf : ρ.IsIntertwiningMap σ f) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsIntertwiningMap ρ f.adjoint := by
  refine isIntertwiningMap_iff_comp.2 fun g ↦ ?_
  have := congrArg LinearMap.adjoint (hf.comp_eq g⁻¹)
  rwa [adjoint_comp, adjoint_comp, hρ.adjoint_eq, hσ.adjoint_eq, inv_inv, eq_comm] at this

/-- **An element `a` of the group algebra with `a(g⁻¹) = conj a(g)` acts symmetrically** in a
unitary representation of a finite group. -/
theorem IsUnitary.isSymmetric_asAlgebraHom [Finite G] (hρ : ρ.IsUnitary)
    {a : MonoidAlgebra 𝕜 G} (ha : ∀ g, a.coeff g⁻¹ = conj (a.coeff g)) :
    (ρ.asAlgebraHom a).IsSymmetric := fun v w ↦ by
  have := Fintype.ofFinite G
  rw [asAlgebraHom_eq_sum, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Equiv.inv_apply,
    hρ.inner_apply_left, ha]

/-- **The real isotypic projections of an orthogonal representation are symmetric**, hence
orthogonal projections: the coefficients of a real idempotent are even
(`AddChar.coeff_realIdempotent_neg`). -/
theorem IsUnitary.isSymmetric_realIsotypicProj {H V : Type*} [AddCommGroup H] [Fintype H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : Representation ℝ (Multiplicative H) V}
    (hρ : ρ.IsUnitary) (s : Finset (AddChar H ℂ)) : (ρ.realIsotypicProj s).IsSymmetric :=
  hρ.isSymmetric_asAlgebraHom fun g ↦ by
    simpa using AddChar.coeff_realIdempotent_neg s (Multiplicative.toAdd g)

end Representation
