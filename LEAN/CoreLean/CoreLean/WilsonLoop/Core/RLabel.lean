module

public import CoreLean.WilsonLoop.Core.Label
public import CoreLean.WilsonLoop.Core.SiteGraph

/-!
# The new label of the operation on small regions of large fields

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`,
`sec:r-operation`) treats a set `𝒳` of small and old components of the region `Z_n` of large
fields of a label of the order `n` (`def:treated-components`); the components of a subset
`𝒳₁ ⊂ 𝒳`, of the *first class*, join the region of small fields, those of `𝒳 \ 𝒳₁`, of the
*second class*, remain regions of large fields and become relic regions.  This file defines the
label which the operation forms (the text after `lem:r-integrals`), proves that it is a label
(`def:label`), and gives its API: its sets, its relic regions, its agreement with the old label
outside the treated components, and the preservation of confined relic regions
(`lem:relic-reach`(i), the operation).

## The definition of the Core

With `𝒵` the union of the components of `𝒳`, the new label has

* `Ω_j ∪ 𝒵` in the place of `Ω_j` for `j ≤ n`;
* `Λ_j ∪ 𝒵` in the place of `Λ_j` for `j < n`, and `Λ_n ∪ ⋃_{X ∈ 𝒳₁} X` in the place of `Λ_n`;
* in the place of `S_j`, for `j < n`, the union of the cubes of `𝗌_j` in `S_j` which do not lie
  in `𝒵`, and for `j = n` the union of those in `S_n` which lie in no component of `𝒳₁`;
* as relic regions the pairs `(Y, n)` of the components `Y` of `𝒳 \ 𝒳₁`, and the relic regions
  of the old label whose sets do not lie in `𝒵`.

## Main definitions

* `CoreLean.WilsonLoop.Label.RChoice`: the sets `𝒳 ⊃ 𝒳₁` of components of `Z_n` which an operation
  treats, with the two properties of the small and old components which the new label needs.
* `CoreLean.WilsonLoop.Label.treatedRegion`: the set `𝒵 = ⋃_{X ∈ 𝒳} X` of a set of components.
* `CoreLean.WilsonLoop.Label.RChoice.region`, `.firstRegion`: the sets `𝒵` and `⋃_{X ∈ 𝒳₁} X`.
* `CoreLean.WilsonLoop.Label.keptCubes`: the union of the cubes of `𝗌_j` in `S_j` which lie in none
  of a family of sets.
* `CoreLean.WilsonLoop.Label.rLabel`: the new label.

## Main results

* `CoreLean.WilsonLoop.CubeSystem.IsRelicBox.isDinfPreconnected`: the set of a relic region is
  preconnected.
* `CoreLean.WilsonLoop.Label.RChoice.subset_or_disjoint_region`: a preconnected set in `Z_n` lies
  in `𝒵` or misses it; in particular a relic region of the old label, or a cube of `𝗌_j` in `S_j`.
* `CoreLean.WilsonLoop.Label.keptCubes_eq_sdiff_region`, `.keptCubes_eq_sdiff_firstRegion`: the
  kept cubes of `S_j` are `S_j \ 𝒵`, and those of `S_n` are `S_n \ ⋃_{X ∈ 𝒳₁} X`.
* `CoreLean.WilsonLoop.Label.rLabel_Ω_of_le`, `.rLabel_Λ_of_lt`, `.rLabel_Λ_self`,
  `.rLabel_S_of_lt`, `.rLabel_S_self`, `.mem_rLabel_relics`: the sets and relic regions of the new
  label; the sets `S_j` are `S_j \ 𝒵` and `S_n \ ⋃_{X ∈ 𝒳₁} X`.
* `CoreLean.WilsonLoop.Label.rLabel_agreeIn`: outside `𝒵` it is the old label.
* `CoreLean.WilsonLoop.Label.rLabel_confinedRelics`: the operation keeps confined relic regions
  confined (Core, `lem:relic-reach`(i)).
* `CoreLean.WilsonLoop.Label.rLabel_empty`: the operation which treats no component keeps the
  label.

## Implementation notes

* **The treated components** are data of the operation (`RChoice`), components of `Z_n` in the
  sense of `Label.largeComponents`, with two properties which `def:treated-components` implies:
  each component of the second class is a box of at most `100` cubes of `𝗋_n` per side
  (`IsRelicBox`), and each is at an `ℓ^∞`-distance of at least `M R_n a_n` from the rest of `Z_n`.
  For small and old components both hold for every label (`Label.IsSmallOld.isRelicBox`, by (i),
  (ii) at `j = n` and (iii) at `j = n - 1`, which makes the component a union of cubes of `𝗋_n`;
  `Label.IsSmallOld.distGE_Z_sdiff`, by the freeness (v)), and `Label.RChoice.ofSmallOld` forms
  the choice from small and old components (`Core/SmallOldComponents.lean`).
* **The separation** of the new sequence of domains (`def:label`(ii)) uses the distance of the
  treated components from the rest of `Z_n` and `27 < L R_n`, which the standing assumption
  `L ≥ 28` of `sec:r-operation` gives (`CubeSystem.lt_L_mul_R_of_le_L`), as the step
  uses `27 < 8 L R_{n+1}` (`Label.step`).
* **The sets `S_j`** are defined as the Core writes them, by their cubes; that a cube of `𝗌_j` in
  `S_j` lies in `𝒵` or misses it (`rLabel_S_of_lt`) is the preconnectedness of the cube
  (`CoreLean.WilsonLoop.IsDinfPreconnected`) and the distance of `𝒵` from the rest of `Z_n`.
* **The pending variables** of the new relic regions, the new data and the new background are
  analytic objects of the operation (`thm:r-operation`(i), (v)); a label records its sets and its
  relic regions only.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-- **The set of a relic region is preconnected** (Core, the proof of `lem:relic-reach`(i):
"`X` is connected, being a product of intervals"). -/
theorem CubeSystem.IsRelicBox.isDinfPreconnected {C : CubeSystem} {m : ℕ}
    {X : Finset (Site C.size)} (h : C.IsRelicBox m X) : IsDinfPreconnected X := by
  obtain ⟨hm, c, l, -, rfl⟩ := h
  exact (C.r m hm).isDinfPreconnected_unionSites_box c l

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-! ### The treated components -/

/-- **The components treated by an operation of the order `n`** (Core, `def:r-operation`(ii),
(iv), and the new label after `lem:r-integrals`): a set `𝒳` of connected components of the region
`Z_n` of large fields and its subset `𝒳₁` of the components of the first class, such that every
component of the second class (a new relic region) is a box of at most `100` cubes of `𝗋_n` per
side, and every component of `𝒳` lies at an `ℓ^∞`-distance of at least `M R_n a_n` from the rest
of `Z_n`.  Both properties hold for the small and old components of `def:treated-components`
(`Label.IsSmallOld.isRelicBox`, `Label.IsSmallOld.distGE_Z_sdiff`); that the components are small
and old is the predicate `Label.RChoice.TreatsSmallOld`, and `Label.RChoice.ofSmallOld` forms the
choice from them.

The choice records the set of the components which the operation may treat (`treatable`): the
factor `1 - P_X` of `def:r-operation`(ii) belongs to its components outside `𝒳`
(`CoreTerm.rDecompositionWeight`), and the new label does not read it.  So one pair `𝒳₁ ⊆ 𝒳`
belongs to several choices, and the operation sums over those with one given set
(`Label.SmallOldChoice`). -/
@[ext]
structure RChoice where
  /-- The components which the operation may treat, those outside `𝒳` being left untreated. -/
  treatable : Finset (Finset (C.pi n ℓ.ord_le).Idx)
  /-- The treated components `𝒳`. -/
  treated : Finset (Finset (C.pi n ℓ.ord_le).Idx)
  /-- The components `𝒳₁ ⊂ 𝒳` of the first class. -/
  first : Finset (Finset (C.pi n ℓ.ord_le).Idx)
  subset_treatable : treated ⊆ treatable
  treated_subset : treated ⊆ ℓ.largeComponents
  first_subset : first ⊆ treated
  /-- A treated component of the second class is a box of at most `100` cubes of `𝗋_n` per
  side. -/
  isRelicBox : ∀ X ∈ treated \ first, C.IsRelicBox n ((C.pi n ℓ.ord_le).unionSites X)
  /-- A treated component is at an `ℓ^∞`-distance of at least `M R_n a_n` from the rest of
  `Z_n`. -/
  distGE : ∀ X ∈ treated, DistGE (C.M * C.R n * C.L ^ n) ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.Z n \ (C.pi n ℓ.ord_le).unionSites X)

/-- The operation which may treat no component. -/
@[simps]
def RChoice.empty : ℓ.RChoice where
  treatable := ∅
  treated := ∅
  first := ∅
  subset_treatable := Subset.rfl
  treated_subset := empty_subset _
  first_subset := Subset.rfl
  isRelicBox _ h := absurd h (notMem_empty _)
  distGE _ h := absurd h (notMem_empty _)

instance : Inhabited ℓ.RChoice := ⟨RChoice.empty ℓ⟩

/-- **The set `𝒵 = ⋃_{X ∈ 𝒳} X`** of a set `𝒳` of components of `Z_n` (Core, `def:r-operation`,
`eq:chain-regions`): the set of the treated components of an operation (`RChoice.region`). -/
def treatedRegion (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).unionSites (𝒳.biUnion id)

variable {ℓ} in
theorem mem_treatedRegion {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {x : Site C.size} :
    x ∈ ℓ.treatedRegion 𝒳 ↔ ∃ X ∈ 𝒳, x ∈ (C.pi n ℓ.ord_le).unionSites X := by
  simp [treatedRegion, mem_unionSites]

variable {ℓ} in
/-- A component of `𝒳` lies in `𝒵`. -/
theorem unionSites_subset_treatedRegion {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) :
    (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.treatedRegion 𝒳 :=
  fun _ hx ↦ mem_treatedRegion.2 ⟨X, hX, hx⟩

/-- `𝒵` is a union of cubes of `π_n`. -/
theorem isUnion_treatedRegion (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) :
    (C.pi n ℓ.ord_le).IsUnion (ℓ.treatedRegion 𝒳) :=
  isUnion_unionSites _

namespace RChoice

variable {ℓ} (ρ : ℓ.RChoice)

/-- The union `𝒵` of the treated components. -/
def region : Finset (Site C.size) := ℓ.treatedRegion ρ.treated

/-- The union `⋃_{X ∈ 𝒳₁} X` of the components of the first class. -/
def firstRegion : Finset (Site C.size) := (C.pi n ℓ.ord_le).unionSites (ρ.first.biUnion id)

/-- The sites of `𝒵` are those of the treated components. -/
theorem mem_region {x : Site C.size} :
    x ∈ ρ.region ↔ ∃ X ∈ ρ.treated, x ∈ (C.pi n ℓ.ord_le).unionSites X :=
  mem_treatedRegion

/-- The sites of `⋃_{X ∈ 𝒳₁} X` are those of the components of the first class. -/
theorem mem_firstRegion {x : Site C.size} :
    x ∈ ρ.firstRegion ↔ ∃ X ∈ ρ.first, x ∈ (C.pi n ℓ.ord_le).unionSites X := by
  simp [firstRegion, mem_unionSites]

/-- A treated component lies in `𝒵`. -/
theorem unionSites_subset_region {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) :
    (C.pi n ℓ.ord_le).unionSites X ⊆ ρ.region :=
  unionSites_subset_treatedRegion hX

/-- The components of the first class lie in `𝒵`. -/
theorem firstRegion_subset_region : ρ.firstRegion ⊆ ρ.region := fun _ hx ↦ by
  obtain ⟨X, hX, hx⟩ := ρ.mem_firstRegion.1 hx
  exact ρ.mem_region.2 ⟨X, ρ.first_subset hX, hx⟩

/-- `𝒵` is a union of cubes of `π_n`. -/
theorem isUnion_region : (C.pi n ℓ.ord_le).IsUnion ρ.region := ℓ.isUnion_treatedRegion _

/-- `⋃_{X ∈ 𝒳₁} X` is a union of cubes of `π_n`. -/
theorem isUnion_firstRegion : (C.pi n ℓ.ord_le).IsUnion ρ.firstRegion := isUnion_unionSites _

/-- A treated component lies in `Z_n`. -/
theorem unionSites_subset_Z {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) :
    (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.Z n :=
  unionSites_subset_Z_of_mem_largeComponents (ρ.treated_subset hX)

/-- `𝒵` lies in `Z_n`. -/
theorem region_subset_Z : ρ.region ⊆ ℓ.Z n := fun _ hx ↦ by
  obtain ⟨X, hX, hx⟩ := ρ.mem_region.1 hx
  exact ρ.unionSites_subset_Z hX hx

/-- An operation treats components only at the orders `n ≥ 1`: at the order `0` there are no
large fields. -/
theorem one_le_of_mem {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) : 1 ≤ n := by
  refine Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_
  subst h0
  have := ρ.treated_subset hX
  rw [largeComponents_eq_empty_of_Z_eq_empty (by simp)] at this
  exact notMem_empty _ this

/-- Distinct treated components are disjoint. -/
theorem disjoint_unionSites {X X' : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated)
    (hX' : X' ∈ ρ.treated) (h : X ≠ X') :
    Disjoint ((C.pi n ℓ.ord_le).unionSites X) ((C.pi n ℓ.ord_le).unionSites X') := by
  have hd := Cubes.disjoint_of_mem_touchComponents (ρ.treated_subset hX) (ρ.treated_subset hX') h
  exact disjoint_left.2 fun x hx hx' ↦ disjoint_left.1 hd (mem_unionSites.1 hx)
    (mem_unionSites.1 hx')

/-- `𝒵` is at an `ℓ^∞`-distance of at least `M R_n a_n` from the rest of `Z_n`. -/
theorem distGE_region : DistGE (C.M * C.R n * C.L ^ n) ρ.region (ℓ.Z n \ ρ.region) := by
  intro x hx y hy
  obtain ⟨X, hX, hxX⟩ := ρ.mem_region.1 hx
  exact ρ.distGE X hX x hxX y (sdiff_subset_sdiff Subset.rfl (ρ.unionSites_subset_region hX) hy)

/-- `𝒵` is at a positive distance from the rest of `Z_n`. -/
theorem distGE_one_region : DistGE 1 ρ.region (ℓ.Z n \ ρ.region) :=
  ρ.distGE_region.mono (C.one_le_M_mul_R_mul_pow n) Subset.rfl Subset.rfl

/-- A treated component is at a positive distance from the rest of `Z_n`. -/
theorem distGE_one_unionSites {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) :
    DistGE 1 ((C.pi n ℓ.ord_le).unionSites X) (ℓ.Z n \ (C.pi n ℓ.ord_le).unionSites X) :=
  (ρ.distGE X hX).mono (C.one_le_M_mul_R_mul_pow n) Subset.rfl Subset.rfl

/-- **A preconnected set in `Z_n` lies in `𝒵` or misses it.** -/
theorem subset_or_disjoint_region {A : Finset (Site C.size)} (hA : IsDinfPreconnected A)
    (hAZ : A ⊆ ℓ.Z n) : A ⊆ ρ.region ∨ Disjoint A ρ.region :=
  hA.subset_or_disjoint_of_distGE hAZ ρ.distGE_one_region

/-- **A preconnected set in `Z_n` lies in a treated component or misses it.** -/
theorem subset_or_disjoint_unionSites {A : Finset (Site C.size)} (hA : IsDinfPreconnected A)
    (hAZ : A ⊆ ℓ.Z n) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) :
    A ⊆ (C.pi n ℓ.ord_le).unionSites X ∨ Disjoint A ((C.pi n ℓ.ord_le).unionSites X) :=
  hA.subset_or_disjoint_of_distGE hAZ (ρ.distGE_one_unionSites hX)

/-- **A relic region of the old label lies in `𝒵` or misses it** (Core, the proof of
`lem:relic-reach`(i): "`X ⊂ Z_m ⊂ Z_{n'}` is connected, being a product of intervals, so that it
lies in a connected component of `Z_{n'}`"). -/
theorem relic_subset_or_disjoint {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics) :
    r.2 ⊆ ρ.region ∨ Disjoint r.2 ρ.region := by
  refine ρ.subset_or_disjoint_region (ℓ.relic_box r hr).isDinfPreconnected fun x hx ↦ ?_
  refine ℓ.Z_mono (ℓ.relic_scale r hr).2 (mem_compl.2 fun h ↦ ?_)
  exact disjoint_left.1 (ℓ.relic_disjoint_Λ r hr) hx h

/-- A relic region of the old label which does not lie in `𝒵` misses it. -/
theorem disjoint_region_of_relic {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics)
    (h : ¬ r.2 ⊆ ρ.region) : Disjoint r.2 ρ.region :=
  (ρ.relic_subset_or_disjoint hr).resolve_left h

/-- A component of the second class misses the components of the first class. -/
theorem disjoint_firstRegion_of_mem_sdiff {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ρ.treated \ ρ.first) :
    Disjoint ((C.pi n ℓ.ord_le).unionSites X) ρ.firstRegion := by
  obtain ⟨hXt, hXf⟩ := mem_sdiff.1 hX
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  obtain ⟨X', hX', hxX'⟩ := ρ.mem_firstRegion.1 hx'
  exact disjoint_left.1 (ρ.disjoint_unionSites hXt (ρ.first_subset hX')
    (fun h ↦ hXf (h ▸ hX'))) hx hxX'

/-- The union of the components of the first class, as a family of sets. -/
theorem biUnion_image_unionSites_first :
    (ρ.first.image (C.pi n ℓ.ord_le).unionSites).biUnion id = ρ.firstRegion := by
  ext x
  simp [ρ.mem_firstRegion]

end RChoice

/-! ### The cubes of `S_j` which are kept -/

/-- The union of the cubes of `𝗌_j` in `S_j` which lie in none of the sets of the family `F`. -/
def keptCubes (j : ℕ) (hj : j ≤ C.k) (F : Finset (Finset (Site C.size))) :
    Finset (Site C.size) :=
  (C.s j hj).unionSites
    (((C.s j hj).inner (ℓ.S j)).filter fun c ↦ ∀ Y ∈ F, ¬ (C.s j hj).sites c ⊆ Y)

/-- The kept cubes lie in `S_j`. -/
theorem keptCubes_subset (j : ℕ) (hj : j ≤ C.k) (F : Finset (Finset (Site C.size))) :
    ℓ.keptCubes j hj F ⊆ ℓ.S j :=
  (unionSites_mono (filter_subset _ _)).trans (unionSites_inner_subset _)

/-- A cube of `𝗌_j`, `j ≤ n`, in `S_j` lies in `Z_n`. -/
theorem sites_subset_Z_of_mem_inner_S {j : ℕ} (hjn : j ≤ n) {hj : j ≤ C.k}
    {c : (C.s j hj).Idx} (hc : c ∈ (C.s j hj).inner (ℓ.S j)) : (C.s j hj).sites c ⊆ ℓ.Z n :=
  fun _ hx ↦ ℓ.Z_mono hjn
    (mem_compl.2 fun h ↦ disjoint_left.1 (ℓ.disjoint_S_Λ j) (mem_inner.1 hc hx) h)

/-- **The kept cubes are `S_j` minus the sets of `F`** when every set of `F` is at a positive
distance from the rest of `Z_n`, `j ≤ n`: a cube of `𝗌_j` in `S_j` is preconnected and lies in
`Z_n`. -/
theorem keptCubes_eq_sdiff {j : ℕ} (hjn : j ≤ n) (hj : j ≤ C.k)
    {F : Finset (Finset (Site C.size))} (hF : ∀ Y ∈ F, DistGE 1 Y (ℓ.Z n \ Y)) :
    ℓ.keptCubes j hj F = ℓ.S j \ F.biUnion id := by
  ext x
  have hdich : ∀ Y ∈ F, ∀ c ∈ (C.s j hj).inner (ℓ.S j),
      (C.s j hj).sites c ⊆ Y ∨ Disjoint ((C.s j hj).sites c) Y := fun Y hY c hc ↦
    ((C.s j hj).isDinfPreconnected_sites c).subset_or_disjoint_of_distGE
      (ℓ.sites_subset_Z_of_mem_inner_S hjn hc) (hF Y hY)
  simp only [keptCubes, mem_unionSites, mem_filter, mem_sdiff, mem_biUnion, id, not_exists,
    not_and]
  constructor
  · rintro ⟨hc, hF'⟩
    refine ⟨mem_inner.1 hc ((C.s j hj).mem_sites_cubeOf x), fun Y hY hxY ↦ hF' Y hY ?_⟩
    exact (hdich Y hY _ hc).resolve_right fun hd ↦
      disjoint_left.1 hd ((C.s j hj).mem_sites_cubeOf x) hxY
  · rintro ⟨hx, hF'⟩
    have hc : (C.s j hj).cubeOf x ∈ (C.s j hj).inner (ℓ.S j) :=
      mem_inner.2 (ℓ.isUnion_S j hjn x hx)
    exact ⟨hc, fun Y hY hsub ↦ hF' Y hY (hsub ((C.s j hj).mem_sites_cubeOf x))⟩

/-- **The cubes of `S_j` kept outside `𝒵` are `S_j \ 𝒵`**, `j ≤ n`. -/
theorem keptCubes_eq_sdiff_region (ρ : ℓ.RChoice) {j : ℕ} (hjn : j ≤ n) (hj : j ≤ C.k) :
    ℓ.keptCubes j hj {ρ.region} = ℓ.S j \ ρ.region := by
  rw [ℓ.keptCubes_eq_sdiff hjn hj (by simpa using ρ.distGE_one_region), singleton_biUnion, id]

/-- **The cubes of `S_n` kept outside the components of the first class are
`S_n \ ⋃_{X ∈ 𝒳₁} X`.** -/
theorem keptCubes_eq_sdiff_firstRegion (ρ : ℓ.RChoice) (hn : n ≤ C.k) :
    ℓ.keptCubes n hn (ρ.first.image (C.pi n ℓ.ord_le).unionSites) = ℓ.S n \ ρ.firstRegion := by
  rw [ℓ.keptCubes_eq_sdiff le_rfl hn (by
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun X hX ↦ ρ.distGE_one_unionSites (ρ.first_subset hX)),
    ρ.biUnion_image_unionSites_first]

/-! ### The new label -/

variable {ℓ}

/-- **`𝒵` is far from the complement of `Ω_j` outside it**, `j < n`: at the distance
`27 M a_j + 1` which the separation of the new label needs (`def:label`(ii)), when
`27 < L R_n`. -/
theorem RChoice.distGE_region_compl_Ω (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) {j : ℕ}
    (hjn : j < n) : DistGE (27 * C.M * C.L ^ j + 1) ρ.region ((ℓ.Ω j)ᶜ ∩ ρ.regionᶜ) := by
  refine ρ.distGE_region.mono (C.mul_M_mul_pow_lt_M_mul_R_mul_pow hLR hjn) Subset.rfl
    fun x hx ↦ ?_
  obtain ⟨hxΩ, hxZ⟩ := mem_inter.1 hx
  exact mem_sdiff.2 ⟨ℓ.Z_mono hjn.le (ℓ.compl_Ω_subset_Z j hxΩ), mem_compl.1 hxZ⟩

/-- **The label formed by an operation of the order `n`** (Core, the new label after
`lem:r-integrals`) from a label `ℓ` of the order `n` and the treated components `ρ`: the sets
`Ω_j ∪ 𝒵` (`j ≤ n`), `Λ_j ∪ 𝒵` (`j < n`), `Λ_n ∪ ⋃_{X ∈ 𝒳₁} X`; the cubes of `𝗌_j` in `S_j` which
do not lie in `𝒵` (`j < n`), and those of `S_n` which lie in no component of `𝒳₁`; as relic
regions the pairs `(Y, n)` of the components of the second class and the relic regions of `ℓ`
whose sets do not lie in `𝒵`.  The condition `27 < L R_n` gives the separation `27`; it follows
from the standing assumption `L ≥ 28` of `sec:r-operation`
(`CubeSystem.lt_L_mul_R_of_le_L`). -/
noncomputable def rLabel (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) : Label C n where
  ord_le := ℓ.ord_le
  Ω j := if j ≤ n then ℓ.Ω j ∪ ρ.region else ℓ.Ω j
  Λ j := if j < n then ℓ.Λ j ∪ ρ.region else if j = n then ℓ.Λ j ∪ ρ.firstRegion else ℓ.Λ j
  S j := if hj : j < n then ℓ.keptCubes j (hj.le.trans ℓ.ord_le) {ρ.region}
    else if hj' : j = n then
      ℓ.keptCubes j (hj'.trans_le ℓ.ord_le) (ρ.first.image (C.pi n ℓ.ord_le).unionSites)
    else ℓ.S j
  Ω_zero := by rw [ite_eq_left (Nat.zero_le n), ℓ.Ω_zero]; exact union_eq_left.2 (subset_univ _)
  Λ_zero := by split_ifs <;> simp [ℓ.Λ_zero]
  S_zero := by
    split_ifs
    · exact subset_empty.1 ((ℓ.keptCubes_subset _ _ _).trans ℓ.S_zero.subset)
    · exact subset_empty.1 ((ℓ.keptCubes_subset _ _ _).trans ℓ.S_zero.subset)
    · exact ℓ.S_zero
  Ω_of_lt j hj := by rw [ite_eq_right (by omega), ℓ.Ω_of_lt j hj]
  Λ_of_lt j hj := by rw [ite_eq_right (by omega), ite_eq_right (by omega), ℓ.Λ_of_lt j hj]
  S_of_lt j hj := by rw [dite_eq_right (by omega), dite_eq_right (by omega), ℓ.S_of_lt j hj]
  isUnion_Ω j hj := by
    rw [ite_eq_left hj]
    exact (ℓ.isUnion_Ω j hj).union (ρ.isUnion_region.of_dvd (C.pi_side_dvd_pi_of_le hj _))
  isUnion_Λ j hj := by
    by_cases h1 : j < n
    · rw [ite_eq_left h1]
      exact (ℓ.isUnion_Λ j hj).union (ρ.isUnion_region.of_dvd (C.pi_side_dvd_pi_of_le hj _))
    · obtain rfl : j = n := by omega
      rw [ite_eq_right h1, ite_eq_left rfl]
      exact (ℓ.isUnion_Λ _ hj).union ρ.isUnion_firstRegion
  Λ_subset_Ω j := by
    by_cases h1 : j < n
    · rw [ite_eq_left h1, ite_eq_left h1.le]
      exact union_subset_union (ℓ.Λ_subset_Ω j) Subset.rfl
    by_cases h2 : j = n
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2.le]
      exact union_subset_union (ℓ.Λ_subset_Ω j) ρ.firstRegion_subset_region
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]
      exact ℓ.Λ_subset_Ω j
  Ω_succ_subset_Λ j := by
    by_cases h1 : j < n
    · rw [ite_eq_left (by omega : j + 1 ≤ n), ite_eq_left h1]
      exact union_subset_union (ℓ.Ω_succ_subset_Λ j) Subset.rfl
    · rw [ite_eq_right (by omega : ¬ j + 1 ≤ n), ℓ.Ω_of_lt _ (by omega)]
      exact empty_subset _
  sep j hj hjn := by
    rw [ite_eq_left hjn.le, ite_eq_left (by omega : j + 1 ≤ n), compl_union]
    exact DistGE.symm (distGE_union_left.2 ⟨(ℓ.sep j hj hjn).symm.mono le_rfl Subset.rfl
      inter_subset_left, ρ.distGE_region_compl_Ω hLR hjn⟩)
  isUnion_S j hj := by
    split_ifs
    · exact isUnion_unionSites _
    · exact isUnion_unionSites _
    · exact ℓ.isUnion_S j hj
  S_subset_Ω j := by
    by_cases h1 : j < n
    · rw [dite_eq_left h1, ite_eq_left h1.le]
      exact (ℓ.keptCubes_subset _ _ _).trans ((ℓ.S_subset_Ω j).trans subset_union_left)
    by_cases h2 : j = n
    · rw [dite_eq_right h1, dite_eq_left h2, ite_eq_left h2.le]
      exact (ℓ.keptCubes_subset _ _ _).trans ((ℓ.S_subset_Ω j).trans subset_union_left)
    · rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right (by omega)]
      exact ℓ.S_subset_Ω j
  disjoint_S_Λ j := by
    by_cases h1 : j < n
    · rw [dite_eq_left h1, ite_eq_left h1, ℓ.keptCubes_eq_sdiff_region ρ h1.le]
      exact disjoint_union_right.2 ⟨(ℓ.disjoint_S_Λ j).mono_left sdiff_subset, sdiff_disjoint⟩
    by_cases h2 : j = n
    · subst h2
      rw [dite_eq_right h1, dite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl,
        ℓ.keptCubes_eq_sdiff_firstRegion ρ]
      exact disjoint_union_right.2 ⟨(ℓ.disjoint_S_Λ _).mono_left sdiff_subset, sdiff_disjoint⟩
    · rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
      exact ℓ.disjoint_S_Λ j
  relics := (ρ.treated \ ρ.first).image (fun X ↦ (n, (C.pi n ℓ.ord_le).unionSites X)) ∪
    ℓ.relics.filter fun r ↦ ¬ r.2 ⊆ ρ.region
  relic_scale r hr := by
    rcases mem_union.1 hr with h | h
    · obtain ⟨X, hX, rfl⟩ := mem_image.1 h
      exact ⟨ρ.one_le_of_mem (mem_sdiff.1 hX).1, le_rfl⟩
    · exact ℓ.relic_scale r (mem_filter.1 h).1
  relic_subset_Ω r hr := by
    rcases mem_union.1 hr with h | h
    · obtain ⟨X, hX, rfl⟩ := mem_image.1 h
      rw [ite_eq_left le_rfl]
      exact (ρ.unionSites_subset_region (mem_sdiff.1 hX).1).trans subset_union_right
    · have h' := (mem_filter.1 h).1
      rw [ite_eq_left (ℓ.relic_scale r h').2]
      exact (ℓ.relic_subset_Ω r h').trans subset_union_left
  relic_disjoint_Λ r hr := by
    rcases mem_union.1 hr with h | h
    · obtain ⟨X, hX, rfl⟩ := mem_image.1 h
      rw [ite_eq_right (lt_irrefl n), ite_eq_left rfl]
      exact disjoint_union_right.2 ⟨disjoint_left.2 fun x hx hxΛ ↦
        mem_compl.1 (ρ.unionSites_subset_Z (mem_sdiff.1 hX).1 hx) hxΛ,
        ρ.disjoint_firstRegion_of_mem_sdiff hX⟩
    · obtain ⟨h', hnot⟩ := mem_filter.1 h
      have hd := ρ.disjoint_region_of_relic h' hnot
      have hΛ : (if r.1 < n then ℓ.Λ r.1 ∪ ρ.region else if r.1 = n then ℓ.Λ r.1 ∪ ρ.firstRegion
          else ℓ.Λ r.1) ⊆ ℓ.Λ r.1 ∪ ρ.region := by
        split_ifs
        · exact Subset.rfl
        · exact union_subset_union Subset.rfl ρ.firstRegion_subset_region
        · exact subset_union_left
      exact (disjoint_union_right.2 ⟨ℓ.relic_disjoint_Λ r h', hd⟩).mono_right hΛ
  relic_box r hr := by
    rcases mem_union.1 hr with h | h
    · obtain ⟨X, hX, rfl⟩ := mem_image.1 h
      exact ρ.isRelicBox X hX
    · exact ℓ.relic_box r (mem_filter.1 h).1
  relic_disjoint r hr r' hr' hne := by
    have hnew : ∀ X ∈ ρ.treated \ ρ.first, ∀ q ∈ ℓ.relics.filter fun r ↦ ¬ r.2 ⊆ ρ.region,
        Disjoint ((C.pi n ℓ.ord_le).unionSites X) q.2 := fun X hX q hq ↦
      (ρ.disjoint_region_of_relic (mem_filter.1 hq).1 (mem_filter.1 hq).2).symm.mono_left
        (ρ.unionSites_subset_region (mem_sdiff.1 hX).1)
    rcases mem_union.1 hr with h | h <;> rcases mem_union.1 hr' with h' | h'
    · obtain ⟨X, hX, rfl⟩ := mem_image.1 h
      obtain ⟨X', hX', rfl⟩ := mem_image.1 h'
      exact ρ.disjoint_unionSites (mem_sdiff.1 hX).1 (mem_sdiff.1 hX').1
        (fun hXX ↦ hne (hXX ▸ rfl))
    · obtain ⟨X, hX, rfl⟩ := mem_image.1 h
      exact hnew X hX r' h'
    · obtain ⟨X, hX, rfl⟩ := mem_image.1 h'
      exact (hnew X hX r h).symm
    · exact ℓ.relic_disjoint r (mem_filter.1 h).1 r' (mem_filter.1 h').1 hne

/-! ### The sets and the relic regions of the new label -/

variable (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)

/-- The sets `Ω_j`, `j ≤ n`, of the new label are `Ω_j ∪ 𝒵`. -/
@[simp]
theorem rLabel_Ω_of_le {j : ℕ} (hj : j ≤ n) : (ℓ.rLabel ρ hLR).Ω j = ℓ.Ω j ∪ ρ.region :=
  ite_eq_left hj

/-- The sets `Λ_j`, `j < n`, of the new label are `Λ_j ∪ 𝒵`. -/
@[simp]
theorem rLabel_Λ_of_lt {j : ℕ} (hj : j < n) : (ℓ.rLabel ρ hLR).Λ j = ℓ.Λ j ∪ ρ.region :=
  ite_eq_left hj

/-- The set `Λ_n` of the new label is `Λ_n ∪ ⋃_{X ∈ 𝒳₁} X`. -/
@[simp]
theorem rLabel_Λ_self : (ℓ.rLabel ρ hLR).Λ n = ℓ.Λ n ∪ ρ.firstRegion :=
  (ite_eq_right (lt_irrefl n)).trans (ite_eq_left rfl)

/-- **The sets `S_j`, `j < n`, of the new label are `S_j \ 𝒵`**: a cube of `𝗌_j` in `S_j` lies
in `𝒵` or misses it. -/
@[simp]
theorem rLabel_S_of_lt {j : ℕ} (hj : j < n) : (ℓ.rLabel ρ hLR).S j = ℓ.S j \ ρ.region :=
  (dite_eq_left hj).trans (ℓ.keptCubes_eq_sdiff_region ρ hj.le _)

/-- **The set `S_n` of the new label is `S_n \ ⋃_{X ∈ 𝒳₁} X`.** -/
@[simp]
theorem rLabel_S_self : (ℓ.rLabel ρ hLR).S n = ℓ.S n \ ρ.firstRegion :=
  ((dite_eq_right (lt_irrefl n)).trans (dite_eq_left rfl)).trans
    (ℓ.keptCubes_eq_sdiff_firstRegion ρ _)

/-- The relic regions of the new label, as a `Finset`. -/
theorem rLabel_relics : (ℓ.rLabel ρ hLR).relics =
    (ρ.treated \ ρ.first).image (fun X ↦ (n, (C.pi n ℓ.ord_le).unionSites X)) ∪
      ℓ.relics.filter fun r ↦ ¬ r.2 ⊆ ρ.region :=
  rfl

/-- **The relic regions of the new label**: the components `(Y, n)` of the second class, and the
relic regions of the old label whose sets do not lie in `𝒵` (equivalently, miss `𝒵`,
`RChoice.relic_subset_or_disjoint`). -/
theorem mem_rLabel_relics {r : ℕ × Finset (Site C.size)} :
    r ∈ (ℓ.rLabel ρ hLR).relics ↔
      (∃ X ∈ ρ.treated \ ρ.first, (n, (C.pi n ℓ.ord_le).unionSites X) = r) ∨
        r ∈ ℓ.relics ∧ ¬ r.2 ⊆ ρ.region := by
  rw [rLabel_relics, mem_union, mem_image, mem_filter]

/-- The sets `Ω_j` grow under the operation. -/
theorem Ω_subset_rLabel_Ω (j : ℕ) : ℓ.Ω j ⊆ (ℓ.rLabel ρ hLR).Ω j := by
  by_cases hj : j ≤ n
  · rw [rLabel_Ω_of_le _ _ hj]
    exact subset_union_left
  · exact (ite_eq_right hj).symm.subset

/-- The sets `Λ_j` grow under the operation. -/
theorem Λ_subset_rLabel_Λ (j : ℕ) : ℓ.Λ j ⊆ (ℓ.rLabel ρ hLR).Λ j := by
  rcases lt_trichotomy j n with hj | rfl | hj
  · rw [rLabel_Λ_of_lt _ _ hj]
    exact subset_union_left
  · rw [rLabel_Λ_self]
    exact subset_union_left
  · rw [(ℓ.rLabel ρ hLR).Λ_of_lt j hj, ℓ.Λ_of_lt j hj]

/-- The new regions of large fields lie in the old ones. -/
theorem rLabel_Z_subset (j : ℕ) : (ℓ.rLabel ρ hLR).Z j ⊆ ℓ.Z j :=
  compl_subset_compl.2 (Λ_subset_rLabel_Λ ρ hLR j)

/-- **The region of large fields at the scale `n` of the new label** is `Z_n` without the
components of the first class. -/
@[simp]
theorem rLabel_Z_self : (ℓ.rLabel ρ hLR).Z n = ℓ.Z n \ ρ.firstRegion := by
  rw [Z, rLabel_Λ_self, compl_union, Z, sdiff_eq]

/-- **Outside `𝒵` the new label is the old one** (Core, the new label after `lem:r-integrals`:
"outside `𝒵` it is the old label"). -/
theorem rLabel_agreeIn : (ℓ.rLabel ρ hLR).AgreeIn ℓ ρ.regionᶜ := by
  have hf := ρ.firstRegion_subset_region
  intro j
  rcases lt_trichotomy j n with hj | rfl | hj
  · rw [rLabel_Ω_of_le _ _ hj.le, rLabel_Λ_of_lt _ _ hj, rLabel_S_of_lt _ _ hj]
    refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff, mem_compl] <;>
      tauto
  · rw [rLabel_Ω_of_le _ _ le_rfl, rLabel_Λ_self, rLabel_S_self]
    refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff, mem_compl] <;>
      have := @hf x <;> tauto
  · simp [(ℓ.rLabel ρ hLR).Ω_of_lt j hj, ℓ.Ω_of_lt j hj, (ℓ.rLabel ρ hLR).Λ_of_lt j hj,
      ℓ.Λ_of_lt j hj, (ℓ.rLabel ρ hLR).S_of_lt j hj, ℓ.S_of_lt j hj]

/-! ### Confined relic regions -/

/-- A treated component is a union of cubes of `𝗋_n` when `Λ_n` is: a cube of `𝗋_n` in `Z_n` is
preconnected, so it lies in the component or misses it. -/
theorem RChoice.isUnion_r_unionSites (hΛ : (C.r n ℓ.ord_le).IsUnion (ℓ.Λ n))
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) :
    (C.r n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X) := fun x hx ↦
  (ρ.subset_or_disjoint_unionSites ((C.r n ℓ.ord_le).isDinfPreconnected_sites _)
    (hΛ.compl x (ρ.unionSites_subset_Z hX hx)) hX).resolve_right fun hd ↦
      disjoint_left.1 hd ((C.r n ℓ.ord_le).mem_sites_cubeOf x) hx

/-- `𝒵` is a union of cubes of `𝗋_n` when `Λ_n` is. -/
theorem RChoice.isUnion_r_region (hΛ : (C.r n ℓ.ord_le).IsUnion (ℓ.Λ n)) :
    (C.r n ℓ.ord_le).IsUnion ρ.region := fun x hx ↦ by
  obtain ⟨X, hX, hxX⟩ := ρ.mem_region.1 hx
  exact (ρ.isUnion_r_unionSites hΛ hX x hxX).trans (ρ.unionSites_subset_region hX)

/-- `⋃_{X ∈ 𝒳₁} X` is a union of cubes of `𝗋_n` when `Λ_n` is. -/
theorem RChoice.isUnion_r_firstRegion (hΛ : (C.r n ℓ.ord_le).IsUnion (ℓ.Λ n)) :
    (C.r n ℓ.ord_le).IsUnion ρ.firstRegion := fun x hx ↦ by
  obtain ⟨X, hX, hxX⟩ := ρ.mem_firstRegion.1 hx
  exact (ρ.isUnion_r_unionSites hΛ (ρ.first_subset hX) x hxX).trans
    fun y hy ↦ ρ.mem_firstRegion.2 ⟨X, hX, hy⟩

/-- **The operation keeps confined relic regions confined** (Core, `lem:relic-reach`(i), the
operation): the new sets `Λ_j` are unions of cubes of `𝗋_j`, the treated components being unions
of cubes of `𝗋_n`; the new relic regions have the scale `n`, so no later domain of the label
constrains them; and a relic region of the old label which is kept misses `𝒵`, hence lies at the
distance `M R_n a_n ≥ M R_i a_i` from it. -/
theorem rLabel_confinedRelics (h : ℓ.ConfinedRelics) : (ℓ.rLabel ρ hLR).ConfinedRelics := by
  refine ⟨fun j hj hj1 ↦ ?_, fun r hr i hri hi ↦ ?_⟩
  · have hΛn := h.1 n le_rfl (hj1.trans hj)
    rcases lt_or_eq_of_le hj with hjn | rfl
    · rw [rLabel_Λ_of_lt _ _ hjn]
      exact (h.1 j hj hj1).union
        ((ρ.isUnion_r_region hΛn).of_dvd (C.r_side_dvd_r_of_le hj ℓ.ord_le))
    · rw [rLabel_Λ_self]
      exact (h.1 _ hj hj1).union (ρ.isUnion_r_firstRegion hΛn)
  · rcases (mem_rLabel_relics ρ hLR).1 hr with ⟨X, -, rfl⟩ | ⟨hr', hnot⟩
    · exact absurd (hri.trans_le hi) (lt_irrefl n)
    rw [rLabel_Ω_of_le _ _ hi]
    refine distGE_union_left.2 ⟨h.2 r hr' i hri hi, ?_⟩
    have hd := (ρ.relic_subset_or_disjoint hr').resolve_left hnot
    refine ρ.distGE_region.mono (C.M_mul_R_mul_pow_le hi ℓ.ord_le) Subset.rfl fun x hx ↦
      mem_sdiff.2 ⟨ℓ.Z_mono (ℓ.relic_scale r hr').2 (mem_compl.2 fun h ↦ ?_),
        disjoint_left.1 hd hx⟩
    exact disjoint_left.1 (ℓ.relic_disjoint_Λ r hr') hx h

/-! ### The operation which treats nothing -/

/-- The operation which treats nothing has `𝒵 = ∅`. -/
@[simp]
theorem RChoice.region_empty : (RChoice.empty ℓ).region = ∅ := by
  simp [RChoice.region, treatedRegion, unionSites_empty]

/-- The operation which treats nothing has no components of the first class. -/
@[simp]
theorem RChoice.firstRegion_empty : (RChoice.empty ℓ).firstRegion = ∅ := by
  simp [RChoice.firstRegion, unionSites_empty]

variable (ℓ) in
/-- **The operation which treats no component keeps the label.** -/
theorem rLabel_empty : ℓ.rLabel (RChoice.empty ℓ) hLR = ℓ := by
  apply Label.ext
  · funext j
    by_cases hj : j ≤ n
    · rw [rLabel_Ω_of_le _ _ hj, RChoice.region_empty, union_empty]
    · exact ite_eq_right hj
  · funext j
    rcases lt_trichotomy j n with hj | rfl | hj
    · rw [rLabel_Λ_of_lt _ _ hj, RChoice.region_empty, union_empty]
    · rw [rLabel_Λ_self, RChoice.firstRegion_empty, union_empty]
    · rw [(ℓ.rLabel _ hLR).Λ_of_lt j hj, ℓ.Λ_of_lt j hj]
  · funext j
    rcases lt_trichotomy j n with hj | rfl | hj
    · rw [rLabel_S_of_lt _ _ hj, RChoice.region_empty, sdiff_empty]
    · rw [rLabel_S_self, RChoice.firstRegion_empty, sdiff_empty]
    · rw [(ℓ.rLabel _ hLR).S_of_lt j hj, ℓ.S_of_lt j hj]
  · rw [rLabel_relics]
    simp only [RChoice.empty_treated, RChoice.empty_first, sdiff_self, bot_eq_empty, image_empty,
      empty_union, RChoice.region_empty, subset_empty]
    exact filter_true_of_mem fun r hr ↦ (ℓ.relic_box r hr).nonempty.ne_empty

end Label

end WilsonLoop

end CoreLean
