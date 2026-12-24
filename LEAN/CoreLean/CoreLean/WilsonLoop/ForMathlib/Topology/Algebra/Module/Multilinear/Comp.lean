module

public import Mathlib.Topology.Algebra.Module.Multilinear.Basic

@[expose] public section

/-!
# Composition of continuous multilinear maps

For a continuous multilinear map `g` of the variables `i : ι` and continuous multilinear maps
`f i` of the variables `j : β i`, the map `m ↦ g (f₁ (m 1 1, m 1 2, …), f₂ (m 2 1, …), …)` is
continuous multilinear in the variables `⟨i, j⟩ : Σ i, β i`.  This is the continuous version of
`MultilinearMap.compMultilinearMap`.

## Main definitions

* `ContinuousMultilinearMap.compContinuousMultilinearMap`: the composition `g ∘ (f i)ᵢ`.

## Main statements

* `ContinuousLinearMap.id_compContinuousMultilinearMap`: `id ∘ f = f` for Mathlib's
  `ContinuousLinearMap.compContinuousMultilinearMap`.

## Implementation notes

The underlying multilinear map is Mathlib's `MultilinearMap.compMultilinearMap`; continuity
follows from that of `g` and of the `f i`.  A Mathlib candidate, next to
`ContinuousMultilinearMap.compContinuousLinearMap` in
`Mathlib/Topology/Algebra/Module/Multilinear/Basic.lean`.
-/

namespace ContinuousMultilinearMap

variable {R ι : Type*} [Semiring R] {β : ι → Type*} {M₁ : (i : ι) → β i → Type*}
  {M₂ : ι → Type*} {M₃ : Type*} [∀ i b, AddCommMonoid (M₁ i b)] [∀ i b, Module R (M₁ i b)]
  [∀ i b, TopologicalSpace (M₁ i b)] [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]
  [∀ i, TopologicalSpace (M₂ i)] [AddCommMonoid M₃] [Module R M₃] [TopologicalSpace M₃]

/-- **Composition of continuous multilinear maps**: for a continuous multilinear map `g` of the
variables `i : ι` and continuous multilinear maps `f i` of the variables `j : β i`, the map
`m ↦ g (fun i ↦ f i (fun j ↦ m ⟨i, j⟩))` is continuous multilinear in the variables
`⟨i, j⟩ : Σ i, β i`. -/
@[simps! toMultilinearMap]
def compContinuousMultilinearMap (g : ContinuousMultilinearMap R M₂ M₃)
    (f : ∀ i, ContinuousMultilinearMap R (M₁ i) (M₂ i)) :
    ContinuousMultilinearMap R (fun j : Σ i, β i ↦ M₁ j.1 j.2) M₃ where
  toMultilinearMap := g.toMultilinearMap.compMultilinearMap fun i ↦ (f i).toMultilinearMap
  cont := g.cont.comp <| continuous_pi fun i ↦ (f i).cont.comp <|
    continuous_pi fun j ↦ continuous_apply (⟨i, j⟩ : Σ i, β i)

@[simp]
theorem compContinuousMultilinearMap_apply (g : ContinuousMultilinearMap R M₂ M₃)
    (f : ∀ i, ContinuousMultilinearMap R (M₁ i) (M₂ i)) (m : ∀ j : Σ i, β i, M₁ j.1 j.2) :
    g.compContinuousMultilinearMap f m = g fun i ↦ f i fun j ↦ m ⟨i, j⟩ :=
  rfl

end ContinuousMultilinearMap

namespace ContinuousLinearMap

variable {R ι : Type*} [Semiring R] {M₁ : ι → Type*} {M₂ : Type*} [∀ i, AddCommMonoid (M₁ i)]
  [∀ i, Module R (M₁ i)] [∀ i, TopologicalSpace (M₁ i)] [AddCommMonoid M₂] [Module R M₂]
  [TopologicalSpace M₂]

/-- The identity after a continuous multilinear map is the map. -/
@[simp]
theorem id_compContinuousMultilinearMap (f : ContinuousMultilinearMap R M₁ M₂) :
    (ContinuousLinearMap.id R M₂).compContinuousMultilinearMap f = f :=
  rfl

end ContinuousLinearMap
