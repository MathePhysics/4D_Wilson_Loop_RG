module

public import CoreLean.SeqDomFine

@[expose] public section

/-! # The support of a step

`IsWalkSupport`: the support `W` of a step contains the points within `2(R_W + 12)M_wa_j` of the Dirichlet domain `D`
of the old sequence, for `j = 0`, and of `Ω_j`, for `1 ≤ j ≤ n` (the paragraph "The support of the step" after
`def:step-setting`). The whole torus is such a support (`isWalkSupport_univ`). `latSupport S W` is the set of the
points of the torus at which there is no site outside `W`, so that `S.ef x ∈ latSupport S W ↔ x ∈ W`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages

/-- **The support `W` contains the neighbourhoods of the walk cubes** of the scales `j ≤ n` (see the module
documentation). -/
structure IsWalkSupport (S : SeqDom) (n mw RW : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (W : Set (Site (SequenceAverages.N0 S))) : Prop where
  near_domain : ∀ x, ∀ v ∈ ΩD, dist (S.ef x) v ≤ 2 * ((RW : ℝ) + 12) * (((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k 0) → x ∈ W
  near_layer : ∀ j, 1 ≤ j → j ≤ n → ∀ x, ∀ v ∈ S.Ω j,
    dist (S.ef x) v ≤ 2 * ((RW : ℝ) + 12) * (((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k j) → x ∈ W

/-- The torus is a support of every step. -/
theorem isWalkSupport_univ (S : SeqDom) (n mw RW : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) :
    IsWalkSupport S n mw RW ΩD Set.univ :=
  ⟨fun _ _ _ _ => Set.mem_univ _, fun _ _ _ _ _ _ _ => Set.mem_univ _⟩

/-- **A set of sites as a set of the torus**: the points `z` such that every site at `z` lies in `W`. -/
def latSupport (S : SeqDom) (W : Set (Site (SequenceAverages.N0 S))) : Set (Tor (ellT S.L S.mT)) :=
  {z | ∀ x : Site (SequenceAverages.N0 S), S.ef x = z → x ∈ W}

theorem ef_mem_latSupport {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))} {x : Site (SequenceAverages.N0 S)} :
    S.ef x ∈ latSupport S W ↔ x ∈ W :=
  ⟨fun h => h x rfl, fun h _ hy => emb_injective S.Lpos (N0_eq S) hy ▸ h⟩

/-- The torus is the set of the torus which belongs to all sites. -/
theorem latSupport_univ (S : SeqDom) : latSupport S Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ => Set.mem_univ _

end WalkFamilies
end CoreLean

end
