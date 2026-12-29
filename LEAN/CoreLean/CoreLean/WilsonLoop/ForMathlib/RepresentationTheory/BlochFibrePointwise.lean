module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre

/-!
# The Bloch fibres of pointwise maps

A map of the functions on `X` given pointwise by a linear map `g : V → W`,
`f ↦ g ∘ f` (`LinearMap.compLeft`), commutes with the translations, and its Bloch fibre at every
character is the same pointwise map of the functions on the cell
(`Representation.blochFibre_compLeft`): the Bloch wave of `v` has the values `v` on the cell.

## Main statements

* `Representation.isIntertwiningMap_translation_compLeft`: `g ∘ ·` commutes with the translations.
* `Representation.blochFibre_compLeft`: the Bloch fibre of `g ∘ ·` is `g ∘ ·` on the cell.
-/

@[expose] public section

namespace Representation

open AddAction

variable {k H D X V W : Type*} [CommRing k] [AddCommGroup H] [AddAction H X] [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W] (c : FundamentalChart H D X) (χ : AddChar H k)

/-- **A pointwise map commutes with the translations**:
`g ∘ (f ∘ (h +ᵥ ·)) = (g ∘ f) ∘ (h +ᵥ ·)`. -/
theorem isIntertwiningMap_translation_compLeft (g : V →ₗ[k] W) :
    (translation k V H X).IsIntertwiningMap (translation k W H X) (LinearMap.compLeft g X) :=
  ⟨fun _ _ ↦ rfl⟩

/-- **The Bloch fibre of a pointwise map is the pointwise map of the cell**, at every character:
the Bloch wave of `v` is `v` on the cell, so `g ∘ ψ_χ v` is `g ∘ v` there. -/
@[simp]
theorem blochFibre_compLeft (g : V →ₗ[k] W) :
    blochFibre c c χ (LinearMap.compLeft g X) = LinearMap.compLeft g D :=
  LinearMap.ext fun v ↦ funext fun d ↦ by
    simp [blochFibre_apply, blochRestrict_apply, LinearMap.compLeft_apply]

end Representation
