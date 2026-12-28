module

public import CoreLean.RetainedFluctuationPropagatorRegionalPlaquettes
public import CoreLean.WalkWideDomain

@[expose] public section

/-! **Wide Dirichlet domains as an instance.** The walk expansions are stated for a Dirichlet domain with
`Fact (S.IsWide Ω_D)`: the torus, or a domain which contains the points within `5a₁` of `Ω_1`. The condition on the fine
sites used by the local estimates, `Fact (WideDom S (S.ef ⁻¹' Ω_D))`, follows
(`WalkLocal.retainedFluctuation_wideDom_of_isWide`). -/

namespace CoreLean

open Lattices

/-- The torus is a wide Dirichlet domain. -/
instance fact_isWide_univ (S : SeqDom) : Fact (S.IsWide (Set.univ : Set (Tor (ellT S.L S.mT)))) := ⟨Or.inl rfl⟩

/-- A wide domain is wide in the sense of the fine sites. -/
instance fact_wideDom_of_isWide (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) [h : Fact (S.IsWide ΩD)] :
    Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD)) :=
  ⟨WalkLocal.retainedFluctuation_wideDom_of_isWide h.out⟩

end CoreLean
