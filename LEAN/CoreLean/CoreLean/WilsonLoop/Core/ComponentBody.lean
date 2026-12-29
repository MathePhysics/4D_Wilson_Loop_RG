module

public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.ComponentFactor
public import CoreLean.WilsonLoop.Core.OldOperationComponents
public import CoreLean.WilsonLoop.Core.StepSupport

/-!
# The body of a component and the domains of its chain

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:wilson-part`) takes for a component `X` of
the region of large fields its *inner part* `X^∼` and its *body* `𝖻_X = X^{∼2}`, with the operation
of `𝗋_n`, and forms the chain on `𝖻_X`, `𝖻_X^∼`, `𝖻_X^{∼2}` and `𝖻_X^{∼3}`, with the operation of
`π_n`.  It supposes that `𝖻_X^{∼3}` meets no other component.  The sets `X^{∼k}` with the operation
of `𝗋_n` are `Label.componentNbhd` (`Core/ComponentFactor.lean`).  This file defines the others and
proves the supposition for small and old components: the enlargements lie in `X^{∼5}` for the
operation of `𝗋_n`, and a small and old component is free with a width which is at least three
(`def:treated-components`(v)).  So the four sets are domains of the chain, and the new background is
given on them.

## Main definitions

* `CoreLean.WilsonLoop.Label.bodyDomain`: the sets `𝖻_X^{∼k}`, with the operation of `π_n`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.disjoint_bodyDomain`: `𝖻_X^{∼3}` meets no other component of
  the region of large fields.
* `CoreLean.WilsonLoop.Label.AreSmallOld.isChainDomains_bodyDomain`: the sets are domains of the
  chain.
* `CoreLean.WilsonLoop.Label.AreSmallOld.bodyDomain_subset_chainNewSupport`: they lie in the support
  `W⁺ ∪ 𝒵` of the new background.

## References

* Core `def:wilson-part`, `def:treated-components`(v), `def:chain-pair`, `def:localisation`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

-- The home of this lemma is `Core/EnlargeSites.lean`; it is here to spare the dependents of that
-- file a rebuild.
/-- `(X^{∼k})^{∼l} = X^{∼(k+l)}` for a set `X` of sites, with one grid. -/
theorem CubeGrid.enlargeSites_enlargeSites {n : ℕ} [NeZero n] (g : CubeGrid n) (k l : ℕ)
    (X : Finset (Site n)) : g.enlargeSites l (g.enlargeSites k X) = g.enlargeSites (k + l) X := by
  rw [enlargeSites.eq_def g k, enlargeSites_unionSites, Cubes.enlargeIter_enlargeIter, enlargeSites]

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

/-- **The domains `𝖻_X^{∼k}` of the chain of the body**, with the operation of `π_n` (Core,
`def:wilson-part`): `Y₁`, `Y₂`, `Y₃`, `Y` for `k = 0, 1, 2, 3`. -/
def bodyDomain (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) (k : ℕ) : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).enlargeSites k (ℓ.componentNbhd X 2)

variable {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X X' : Finset (C.pi n ℓ.ord_le).Idx} {k l : ℕ}

variable (ℓ X) in
/-- A component is a union of cells of `T^{(n)}`. -/
theorem isUnion_cells_unionSites : (C.cells n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X) :=
  (CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)

theorem componentNbhd_two_subset_bodyDomain : ℓ.componentNbhd X 2 ⊆ ℓ.bodyDomain X k :=
  CubeGrid.subset_enlargeSites _ k _

theorem unionSites_subset_bodyDomain : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.bodyDomain X k :=
  (ℓ.unionSites_subset_componentNbhd X).trans componentNbhd_two_subset_bodyDomain

theorem isUnion_bodyDomain : (C.pi n ℓ.ord_le).IsUnion (ℓ.bodyDomain X k) :=
  CubeGrid.isUnion_enlargeSites _ k _

theorem isUnion_cells_bodyDomain : (C.cells n ℓ.ord_le).IsUnion (ℓ.bodyDomain X k) :=
  isUnion_bodyDomain.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)

theorem bodyDomain_mono (h : k ≤ l) : ℓ.bodyDomain X k ⊆ ℓ.bodyDomain X l :=
  CubeGrid.enlargeSites_mono_left _ h _

/-- `(𝖻_X^{∼k})^{∼l} = 𝖻_X^{∼(k+l)}`, with the operation of `π_n`. -/
theorem enlargeSites_bodyDomain :
    (C.pi n ℓ.ord_le).enlargeSites l (ℓ.bodyDomain X k) = ℓ.bodyDomain X (k + l) :=
  CubeGrid.enlargeSites_enlargeSites _ k l _

/-- **`𝖻_X^{∼3}` lies in `X^{∼5}`**, with the operation of `𝗋_n`: its cubes are not smaller than
those of `π_n`. -/
theorem bodyDomain_subset_componentNbhd (hk : k ≤ 3) : ℓ.bodyDomain X k ⊆ ℓ.componentNbhd X 5 := by
  refine (bodyDomain_mono hk).trans
    ((CubeGrid.enlargeSites_subset_of_dvd (C.pi_side_dvd_r ℓ.ord_le) (by norm_num) _).trans ?_)
  rw [componentNbhd, CubeGrid.enlargeSites_enlargeSites, componentNbhd]

/-- **The supposition of `def:wilson-part`** (Core), for a small and old component `X`: `𝖻_X^{∼3}`
meets no other component of the region of large fields.  By `def:treated-components`(v) `X` is free:
`X^{∼(2c+2)}`, with the operation of `𝗋_n`, meets no other component, and the width `c` is at least
three (`OperationParams.three_le_width`). -/
theorem IsSmallOld.disjoint_bodyDomain (hX : ℓ.IsSmallOld P X) (hX' : X' ∈ ℓ.largeComponents)
    (hne : X' ≠ X) (hk : k ≤ 3) :
    Disjoint (ℓ.bodyDomain X k) ((C.pi n ℓ.ord_le).unionSites X') := by
  have hw := P.three_le_width
  refine disjoint_left.2 fun x hx hx' ↦ disjoint_left.1 (hX.free X' hX' hne)
    (CubeGrid.mem_unionSites.1 (((bodyDomain_subset_componentNbhd hk).trans ?_) hx))
    (Cubes.subset_enlargeIter _ _ (CubeGrid.mem_unionSites.1
      (CubeGrid.unionSites_subset_cover (C.pi_side_dvd_r ℓ.ord_le) X' hx')))
  rw [componentNbhd, ← hX.unionSites_cover, CubeGrid.enlargeSites_unionSites]
  exact CubeGrid.unionSites_mono (Cubes.enlargeIter_mono_left (by omega) _)

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
include h𝒳 hX

/-- **The chain of the body has one component**: `X` is the only component of `𝒳` in `𝖻_X^{∼k}`. -/
theorem componentsIn_bodyDomain (hk : k ≤ 3) : ℓ.componentsIn 𝒳 (ℓ.bodyDomain X k) = {X} := by
  ext X'
  rw [mem_componentsIn, mem_singleton]
  refine ⟨fun ⟨hX', h⟩ ↦ ?_, by
    rintro rfl
    exact ⟨hX, unionSites_subset_bodyDomain⟩⟩
  by_contra hne
  have hl := (h𝒳 X' hX').mem_largeComponents
  obtain ⟨x, hx⟩ := CubeGrid.unionSites_nonempty.2 (nonempty_of_mem_largeComponents hl)
  exact disjoint_left.1 ((h𝒳 X hX).disjoint_bodyDomain hl hne hk) (h hx) hx

/-- **The sets `𝖻_X^{∼k}` are domains of the chain** (Core, `def:wilson-part`, `def:chain-pair`). -/
theorem isChainDomains_bodyDomain {G : GaugeGroup N} (𝔟 : BoundaryParams C G) :
    ℓ.IsChainDomains 𝔟 𝒳 (ℓ.bodyDomain X 0) (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2)
      (ℓ.bodyDomain X 3) where
  first := .inl ⟨isUnion_bodyDomain, enlargeSites_bodyDomain.subset⟩
  second := enlargeSites_bodyDomain.subset
  third := enlargeSites_bodyDomain.subset
  isUnion₂ := isUnion_bodyDomain
  isUnion₃ := isUnion_bodyDomain
  unionSites_subset X' hX' hmeet := by
    rcases eq_or_ne X' X with rfl | hne
    · exact unionSites_subset_bodyDomain
    · obtain ⟨x, hx⟩ := hmeet
      exact (disjoint_left.1 ((h𝒳 X hX).disjoint_bodyDomain (h𝒳 X' hX').mem_largeComponents hne
        (Nat.zero_le 3)) (mem_inter.1 hx).2 (mem_inter.1 hx).1).elim

/-- **The new background is given on the domains of the body** (Core, `def:wilson-part`,
`lem:wilson-part`): they lie in `W⁺ ∪ 𝒵`, as a site of the region of large fields in them lies in
`X`, and the other sites lie in `Λ_n ⊆ W⁺`. -/
theorem bodyDomain_subset_chainNewSupport (hk : k ≤ 3) :
    ℓ.bodyDomain X k ⊆ ℓ.chainNewSupport 𝒳 := by
  intro x hx
  by_cases hZ : x ∈ ℓ.Z n
  · obtain ⟨X', hX', hxX'⟩ := ℓ.exists_mem_largeComponents_of_mem_Z hZ
    rcases eq_or_ne X' X with rfl | hne
    · exact mem_union_right _ (unionSites_subset_treatedRegion hX hxX')
    · exact (disjoint_left.1 ((h𝒳 X hX).disjoint_bodyDomain hX' hne hk) hx hxX').elim
  · exact mem_union_left _ (ℓ.Λ_subset_supportPlus (by simpa [Z] using hZ))

end AreSmallOld

end Label

end CoreLean.WilsonLoop
