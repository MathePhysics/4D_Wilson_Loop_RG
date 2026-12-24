module

public import CoreLean.WalkProdIdx

@[expose] public section

/-! # The products of three families of walks, as explicit objects

`lem:walk-expansion-product`(i) applied twice: the indices of the product of three families are the linked triples
(`Trip3`), the walks the three walks composed (`trip3W`).
* `Trip3`, `trip3W`, `trip3W_cubes`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The linked triples of indices of three families.** -/
abbrev Trip3 {I₁ I₂ I₃ : Type} (ω₁ : I₁ → RWalk hD RW) (ω₂ : I₂ → RWalk hD RW) (ω₃ : I₃ → RWalk hD RW) : Type :=
  {t : I₁ × I₂ × I₃ // (ω₁ t.1).Linked (ω₂ t.2.1) ∧ (ω₂ t.2.1).Linked (ω₃ t.2.2)}

/-- **The walk of a linked triple**: the three walks composed. -/
def trip3W {I₁ I₂ I₃ : Type} (ω₁ : I₁ → RWalk hD RW) (ω₂ : I₂ → RWalk hD RW) (ω₃ : I₃ → RWalk hD RW)
    (t : Trip3 ω₁ ω₂ ω₃) : RWalk hD RW :=
  (ω₁ t.1.1).append (RWalk.compose t.2.2) (by rw [RWalk.compose_first]; exact linked_junction t.2.1)

lemma trip3W_cubes {I₁ I₂ I₃ : Type} (ω₁ : I₁ → RWalk hD RW) (ω₂ : I₂ → RWalk hD RW) (ω₃ : I₃ → RWalk hD RW)
    (t : Trip3 ω₁ ω₂ ω₃) :
    (trip3W ω₁ ω₂ ω₃ t).cubes = (ω₁ t.1.1).cubes ++ ((ω₂ t.1.2.1).cubes ++ (ω₃ t.1.2.2).cubes) := rfl

end WalkFamilies
end CoreLean

end
