module

public import CoreLean.WalkScalarDirichlet
public import CoreLean.SFAssemblyLoc

@[expose] public section

/-! # The torus is a wide Dirichlet domain

BALABAN_CORE.tex, `def:dirichlet-domain`(iii). The walk expansions of §§9–10 are stated for a Dirichlet domain `Ω_D` of
cells of the walk grid (`GridDirichlet`) which is wide (`WideDom`); wideness is an instance argument
`Fact (WideDom S (S.ef ⁻¹' Ω_D))`, which holds for the torus (`fact_wideDom_univ`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SFBounds

/-- The torus is wide. -/
instance fact_wideDom_univ (S : SeqDom) :
    Fact (WideDom S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) :=
  ⟨fun _ _ _ _ => Set.mem_univ _⟩

/-- A cube of the walks of a Dirichlet domain is a cube of the walks on the torus. -/
lemma inDdir_univ {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : WalkBridge.GridDirichlet S hM hR ΩD) {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomainsDirichlet S hM hR hD).InD q) :
    (WalkBridge.toDomainsDirichlet S hM hR (ΩD := Set.univ) (Or.inl rfl)).InD q := by
  obtain ⟨e, hcell, hnext, -⟩ := hq
  exact ⟨e, hcell, hnext, fun _ => Set.subset_univ _⟩

end CoreLean.WalkFamilies

end
