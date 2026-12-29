module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre

/-!
# Maps acting on each slice of the functions on a product

A linear map `T` from the functions `X → V` to the functions `Y → W` acts on the functions on
`ι × X` slice by slice, `(T_ι f)(i, y) = T (x ↦ f (i, x)) y` (`LinearMap.prodSndMap`): on the
`𝔤`-valued `1`-forms `Fin 4 × Site → 𝔤` of a lattice it is the operator `T` on each component,
such as the Laplacian of the components, which is `𝐇(1) + D(1)D(1)ᵀ = ∂ᵀ∂ + ∂∂ᵀ` at `U = 1`.
The map `T ↦ T_ι` is linear, and it preserves the identity and the composition.

Its Bloch fibres in the charts of `ι × X` and `ι × Y` built from charts of `X` and `Y`
(`AddAction.FundamentalChart.prodSnd`, the charts of the bonds) are the slice maps of the Bloch
fibres of `T` (`Representation.blochFibre_prodSndMap`), since the Bloch waves of `ι × X` are the
Bloch waves of `X` on each slice (`Representation.blochWave_prodSnd_apply`).

## Main definitions

* `LinearMap.prodSndMap R ι T`: `T` acting on each slice `x ↦ f (i, x)`.

## Main statements

* `LinearMap.prodSndMap_id`, `LinearMap.prodSndMap_comp`: it preserves the identity and the
  composition.
* `Representation.blochFibre_prodSndMap`: its Bloch fibres are the slice maps of those of `T`.

## Implementation notes

Goes with the Bloch fibres of `BlochFibre.lean` (the fundamental charts
`AddAction.FundamentalChart` of a free action and the Bloch waves); with them, a Mathlib
candidate for a new file in `Mathlib/RepresentationTheory/`.
-/

@[expose] public section

namespace LinearMap

variable (R : Type*) [CommSemiring R] (ι : Type*) {X Y Z V W U : Type*} [AddCommMonoid V]
  [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid U] [Module R U]

/-- **A map acting on each slice of the functions on a product**:
`(T_ι f)(i, y) = T (x ↦ f (i, x)) y`, linear in `T`.  On the `1`-forms `Fin 4 × Site → 𝔤` of a
lattice it is `T` acting on each component. -/
def prodSndMap : ((X → V) →ₗ[R] (Y → W)) →ₗ[R] ((ι × X → V) →ₗ[R] (ι × Y → W)) where
  toFun T :=
    (LinearEquiv.curry R W ι Y).symm.toLinearMap ∘ₗ LinearMap.compLeft T ι ∘ₗ
      (LinearEquiv.curry R V ι X).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R ι}

@[simp]
theorem prodSndMap_apply (T : (X → V) →ₗ[R] (Y → W)) (f : ι × X → V) (b : ι × Y) :
    prodSndMap R ι T f b = T (fun x ↦ f (b.1, x)) b.2 :=
  rfl

variable (R ι) in
@[simp]
theorem prodSndMap_id : prodSndMap R ι (LinearMap.id : (X → V) →ₗ[R] (X → V)) = LinearMap.id :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ rfl

@[simp]
theorem prodSndMap_comp (T' : (Y → W) →ₗ[R] (Z → U)) (T : (X → V) →ₗ[R] (Y → W)) :
    prodSndMap R ι (T' ∘ₗ T) = prodSndMap R ι T' ∘ₗ prodSndMap R ι T :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ rfl

end LinearMap

namespace Representation

open AddAction

attribute [local instance] AddAction.prodSnd

variable {k H D D' X Y V W : Type*} [CommRing k] [AddCommGroup H] [AddAction H X] [AddAction H Y]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (ι : Type*)
  (c : FundamentalChart H D X) (c' : FundamentalChart H D' Y) (χ : AddChar H k)

/-- **The Bloch waves of `ι × X` are those of `X` on each slice.** -/
@[simp]
theorem blochWave_prodSnd_apply (v : ι × D → V) (i : ι) (x : X) :
    blochWave (c.prodSnd ι) χ v (i, x) = blochWave c χ (fun d ↦ v (i, d)) x := by
  obtain ⟨⟨h, d⟩, rfl⟩ := c.equiv.surjective x
  rw [blochWave_apply_equiv]
  exact blochWave_apply_equiv (c.prodSnd ι) χ v h (i, d)

/-- **The Bloch fibres of a map acting on each slice are the slice maps of its fibres**:
`(T_ι)^(χ) = (T̂(χ))_ι` in the charts of `ι × X`, `ι × Y` built from charts of `X`, `Y`
(`AddAction.FundamentalChart.prodSnd`). -/
theorem blochFibre_prodSndMap (T : (X → V) →ₗ[k] (Y → W)) :
    blochFibre (c.prodSnd ι) (c'.prodSnd ι) χ (LinearMap.prodSndMap k ι T) =
      LinearMap.prodSndMap k ι (blochFibre c c' χ T) := by
  ext v b
  simp only [blochFibre_apply, blochRestrict_apply, FundamentalChart.prodSnd_equiv_apply,
    LinearMap.prodSndMap_apply, blochWave_prodSnd_apply]

end Representation
