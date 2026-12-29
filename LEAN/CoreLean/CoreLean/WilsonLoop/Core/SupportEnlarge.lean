module

public import CoreLean.WilsonLoop.Core.SequenceSupport
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood

/-!
# Supports from enlarged unions of coarse cubes — `def:support`, `def:label`

Core `def:support` (`Continuum Limit Drafts/BALABAN_CORE.tex`) asks of a support `W` of a sequence
of domains that it is a union of cubes of `π^{M₁}_0` and that it contains every point within
`R₂ M₁ a₁` of `Ω₁`.  The supports of the later sections are formed from cubes of a coarser grid,
by adding layers of cubes to `Ω₁`: the support `W = Ω₁^∼` of a label (`def:label`) and the set
`W⁺ = W^∼` (`def:density`(i)), with the cubes of `π₁`.  Core `def:label` gives the argument for
`W`: it is "a union of cubes of `π^{M₁}_0` which contains the points within the distance `M a₁` of
`Ω₁`, where `M a₁ ≥ M_c a₁ ≥ R₂ M₁ a₁`".  This file states it for every sequence of domains, every
grid whose side is a multiple of `M₁`, and every number of layers of a total width of at least
`R₂ M₁ a₁`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.Support.ofEnlargeIter`: the union `X^{∼k}` of the cubes within `k`
  layers of a union `X ⊇ Ω₁` of coarse cubes, as a support.

## Implementation notes

* The first domain is only asked to lie in the union of the cubes of `X`.  If it is itself a union
  of cubes of the grid `g`, take `X = g.inner (D.Ω 1)` (`CubeGrid.IsUnion.unionSites_inner`).
* `CoreLean.WilsonLoop.minimalSeqSupport` is not a case of this construction: there the support is
  given and `Ω₁` is formed inside it, and the support need not be an enlargement of a union of
  cubes (it may be a single cube, with `Ω₁ = ∅`).

## References

* Core, `def:support`, `thm:support`, `def:label`, `def:density`(i), `def:localisation`(ii) (the
  sets `X^{∼k}`).
-/

@[expose] public section

namespace CoreLean.WilsonLoop.DomainSeq.Support

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {eM₁ : ℕ}
  {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}

/-- **An enlarged union of coarse cubes is a support** (Core, `def:support`; the argument of
`def:label` for `W = Ω₁^∼`): if the side `s` of the cubes of the grid `g` is a multiple of `M₁`, the
first domain `Ω₁` lies in the union of the cubes of `X`, and `R₂ M₁ a₁ ≤ s k` (in units of `a₀`),
then the union `X^{∼k}` of the cubes of `g` within `k` layers of `X` is a support of the
sequence. -/
def ofEnlargeIter (g : CubeGrid S.size) (hg : (S.grid eM₁ heM₁).side ∣ g.side) {X : Finset g.Idx}
    (hX : D.Ω 1 ⊆ g.unionSites X) (k : ℕ) (hk : R₂ * S.L ^ eM₁ * S.L ≤ g.side * k) :
    D.Support eM₁ heM₁ R₂ where
  sites := g.unionSites (Cubes.enlargeIter k X)
  isUnion := (CubeGrid.isUnion_unionSites _).of_dvd hg
  mem_of_dinf_le _ y hy hxy :=
    g.siteNbhd_unionSites_subset_enlargeIter hk (mem_siteNbhd.2 ⟨y, hX hy, hxy⟩)

@[simp]
theorem ofEnlargeIter_sites (g : CubeGrid S.size) (hg : (S.grid eM₁ heM₁).side ∣ g.side)
    {X : Finset g.Idx} (hX : D.Ω 1 ⊆ g.unionSites X) (k : ℕ)
    (hk : R₂ * S.L ^ eM₁ * S.L ≤ g.side * k) :
    (ofEnlargeIter g hg hX k hk).sites = g.unionSites (Cubes.enlargeIter k X) :=
  rfl

end CoreLean.WilsonLoop.DomainSeq.Support
