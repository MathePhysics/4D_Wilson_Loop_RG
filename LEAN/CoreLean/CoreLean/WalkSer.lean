module

public import CoreLean.WalkProductChain
public import CoreLean.WalkProdIdx

@[expose] public section

/-! # The series of a family of walk terms, as explicit objects

`lem:walk-expansion-product`(ii): the indices of the series `∑_n R^n` are the nonempty chains of linked indices
(`SerIdx`), the walks the walks of a chain concatenated (`serW`, by `chainRW`), the terms the products of the terms
along a chain (`serK`).
* `SerIdx`, `serW`, `serW_cubes`, `serK`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The nonempty chains of linked indices of a family.** -/
abbrev SerIdx {I : Type*} (ω : I → RWalk hD RW) : Type _ :=
  {l : List I // l ≠ [] ∧ l.IsChain fun ι ι' => (ω ι).Linked (ω ι')}

/-- **The walk of a chain**: the walks of its indices concatenated. -/
abbrev serW {I : Type*} (ω : I → RWalk hD RW) (j : SerIdx ω) : RWalk hD RW :=
  chainRW ω j.1 j.2.1 j.2.2

lemma serW_cubes {I : Type*} (ω : I → RWalk hD RW) (j : SerIdx ω) :
    (serW ω j).cubes = (j.1.map fun ι => (ω ι).cubes).flatten := rfl

/-- **The term of a chain**: the product of the terms of its indices. -/
abbrev serK {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E] {I : Type*} {ω : I → RWalk hD RW}
    (R : I → Quad S N → E →L[ℂ] E) : SerIdx ω → Quad S N → E →L[ℂ] E :=
  fun j Φ => j.1.foldr (fun ι T => (R ι Φ).comp T) (ContinuousLinearMap.id ℂ E)

end WalkFamilies
end CoreLean

end
