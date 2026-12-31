module

public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ChainSettingSupport
public import CoreLean.WilsonLoop.Core.EnlargeSites

/-!
# The domains and the numbers of the chain at a pair

The configurations `c₃`, `c₂` of the chain at a pair (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `def:chain-pair`) are formed on domains `Y₂ ⊂ Y₃` of `𝐃_n`, each of which
contains every component of `𝒳` with which it shares a cube, with `Y₂^∼ ⊂ Y₃`.  The two structures
here are these hypotheses, for the statements about one configuration and about both.

The minimisers of the chain are taken on polydiscs which are small in terms of `G`, `r_G` and `L`.
The structure `Label.ChainCentre.HasSmallPolydisc` is this condition on the centre of the chain.

## Main definitions

* `Cubes.IsUnionOfComponents` means that a domain contains each component that it meets.
* `CoreLean.WilsonLoop.Label.IsConfigDomain`: the domain of a configuration of the chain.
* `CoreLean.WilsonLoop.Label.AreConfigDomains`: the domains `Y₂`, `Y₃` of the second and of the
  first configuration.
* `CoreLean.WilsonLoop.Label.ChainCentre.HasSmallPolydisc`: `a^v_0`, `ρ` and `B₆ρ` are at most `a`.

## Main statements

* `CoreLean.WilsonLoop.Label.AreConfigDomains.subset_shrink`: the cubes of `Y₂` touch no cube
  outside `Y₃`.

## Implementation notes

`Label.IsChainDomains` (`Core/ChainCollars.lean`) is about the four domains `Y₁, Y₂, Y₃, Y` as sets
of sites, with the layers of cubes between them which the chain at a real field uses.  The
propositions on the chain at a pair need two properties which it leaves out: the domains are
connected unions of cubes, and `Y₂` and `Y₃` too contain the components which they meet.

## References

* Core, `def:chain-pair`, `prop:first-configuration`, `prop:second-configuration`,
  `thm:background-field`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-- The domain `Y` contains every component of `𝒳` with which it shares a cube
(Core, `def:chain-pair`). Cubes outside all components are unrestricted. -/
def Cubes.IsUnionOfComponents {m : ℕ} (𝒳 : Finset (Finset (Fin 4 → ZMod m)))
    (Y : Finset (Fin 4 → ZMod m)) : Prop :=
  ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y

/-- A common cube puts the whole component in the domain (`def:chain-pair`). -/
theorem Cubes.IsUnionOfComponents.subset_of_mem {m : ℕ}
    {𝒳 : Finset (Finset (Fin 4 → ZMod m))} {X Y : Finset (Fin 4 → ZMod m)}
    (h : IsUnionOfComponents 𝒳 Y) (hX : X ∈ 𝒳) {i} (hi : i ∈ X) (hiY : i ∈ Y) : X ⊆ Y :=
  h X hX ⟨i, mem_inter.2 ⟨hi, hiY⟩⟩

/-- A common site suffices at any grid spacing (`def:chain-pair`). -/
theorem Cubes.IsUnionOfComponents.subset_of_mem_unionSites {n : ℕ} [NeZero n] {g : CubeGrid n}
    {𝒳 : Finset (Finset g.Idx)} {X Y : Finset g.Idx} (h : IsUnionOfComponents 𝒳 Y)
    (hX : X ∈ 𝒳) {x : Site n} (hx : x ∈ g.unionSites X) (hxY : x ∈ g.unionSites Y) : X ⊆ Y :=
  h.subset_of_mem hX (CubeGrid.mem_unionSites.1 hx) (CubeGrid.mem_unionSites.1 hxY)

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

variable (ℓ) in
/-- **The domain of a configuration of the chain** (Core, `def:chain-pair`): a nonempty
union of cubes of `π_n`, not necessarily connected, which contains every component of `𝒳` with which it shares a cube. -/
structure IsConfigDomain (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (Y : Finset (C.pi n ℓ.ord_le).Idx) : Prop where
  nonempty : Y.Nonempty
  subset_of_nonempty_inter : Cubes.IsUnionOfComponents 𝒳 Y

variable (ℓ) in
/-- **The domains `Y₂`, `Y₃` of the second and of the first configuration** (Core,
`def:chain-pair`): both are domains as in `IsConfigDomain` and `Y₂^∼ ⊂ Y₃`.  The configurations are
formed on the parts of the domains in the set `Wp` (see `Core/ChainAtPair.lean`) and in the treated
components, and the estimates of the links hold on `Y₃ ∩ (W' ∪ 𝒵)`, with the support `W'` of the links
(`Label.linkSupport`); so the two parts of `Y₃` are the same.  For `Wp = W'` this holds for every domain, and for `Wp = W⁺`
for a domain in `W' ∪ 𝒵`. -/
structure AreConfigDomains (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (Wp : Finset (Site C.size))
    (Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx) : Prop where
  second : ℓ.IsConfigDomain 𝒳 Y₂
  first : ℓ.IsConfigDomain 𝒳 Y₃
  enlargeSites_subset : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
    (C.pi n ℓ.ord_le).unionSites Y₃
  inter_union_treatedRegion : (C.pi n ℓ.ord_le).unionSites Y₃ ∩ (Wp ∪ ℓ.treatedRegion 𝒳) =
    (C.pi n ℓ.ord_le).unionSites Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)

namespace AreConfigDomains

variable {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Wp : Finset (Site C.size)}
  {Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} (h : ℓ.AreConfigDomains 𝒳 Wp Y₂ Y₃)

include h

/-- The cubes of `Y₂` touch no cube outside `Y₃`. -/
theorem subset_shrink : Y₂ ⊆ Cubes.shrink 1 Y₃ :=
  CubeGrid.enlargeSites_unionSites_subset_iff.1 h.enlargeSites_subset

/-- `Y₂ ⊆ Y₃`. -/
theorem second_subset_first : Y₂ ⊆ Y₃ :=
  h.subset_shrink.trans (Cubes.shrink_subset 1 Y₃)

end AreConfigDomains

/-- **The polydiscs of the centre of the chain are small** (Core, `thm:background-field`(ii),
`def:chain-pair`(ii)): the number `a^v_0` of `thm:minimiser`, the radius `ρ` of the polydiscs and
the product `B₆ρ` are at most `a`.  The averages of the minimisers at complex data are then these
data (`DomainSeq.exists_complexAverages_minimiserAt_eq`). -/
structure ChainCentre.HasSmallPolydisc {N : ℕ} {G : GaugeGroup N} (Z : ℓ.ChainCentre G)
    (a₀v a : ℝ) : Prop where
  a₀v_le : a₀v ≤ a
  radius_le : Z.radius ≤ a
  bound_mul_radius_le : Z.bound * Z.radius ≤ a

/-- The condition with a larger number `a`. -/
theorem ChainCentre.HasSmallPolydisc.mono {N : ℕ} {G : GaugeGroup N} {Z : ℓ.ChainCentre G}
    {a₀v a a' : ℝ} (h : Z.HasSmallPolydisc a₀v a) (ha : a ≤ a') : Z.HasSmallPolydisc a₀v a' :=
  ⟨h.a₀v_le.trans ha, h.radius_le.trans ha, h.bound_mul_radius_le.trans ha⟩

end Label

end CoreLean.WilsonLoop
