module

public import CoreLean.WalkProductI

@[expose] public section

/-! # The products of two families of walks, as explicit objects

`lem:walk-expansion-product`(i): the indices of the product of two families are the linked pairs (`ProdIdx`), the
walks the composed walks (`prodW`, as in `prod_family`), the terms the products of the terms (`prodK`).
* `ProdIdx`, `prodW`, `prodW_cubes`, `prodW_X`, `prodK`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The linked pairs of indices of two families.** -/
abbrev ProdIdx {I I' : Type*} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) : Type _ :=
  {q : I × I' // (ω q.1).Linked (ω' q.2)}

/-- **The walks of the product**: the composed walks of the linked pairs. -/
abbrev prodW {I I' : Type*} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) (x : ProdIdx ω ω') : RWalk hD RW :=
  RWalk.compose x.2

lemma prodW_cubes {I I' : Type*} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) (x : ProdIdx ω ω') :
    (prodW ω ω' x).cubes = (ω x.1.1).cubes ++ (ω' x.1.2).cubes := rfl

lemma prodW_X {I I' : Type*} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) (x : ProdIdx ω ω') :
    (prodW ω ω' x).X = (ω x.1.1).X ∪ (ω' x.1.2).X :=
  RWalk.compose_X x.2

/-- **The terms of the product.** -/
abbrev prodK {E₁ E₂ E₃ : Type*} [TopologicalSpace E₁] [AddCommMonoid E₁] [Module ℂ E₁] [TopologicalSpace E₂]
    [AddCommMonoid E₂] [Module ℂ E₂] [TopologicalSpace E₃] [AddCommMonoid E₃] [Module ℂ E₃] {I I' : Type*}
    {ω : I → RWalk hD RW}
    {ω' : I' → RWalk hD RW} (K : I → Quad S N → E₂ →L[ℂ] E₃) (K' : I' → Quad S N → E₁ →L[ℂ] E₂) :
    ProdIdx ω ω' → Quad S N → E₁ →L[ℂ] E₃ :=
  fun x Φ => (K x.1.1 Φ).comp (K' x.1.2 Φ)

end WalkFamilies
end CoreLean
