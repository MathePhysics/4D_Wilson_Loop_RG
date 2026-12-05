import CoreLean.WilsonLoop.Core.EffectiveTerms
import CoreLean.WilsonLoop.Core.Label
import CoreLean.WilsonLoop.Core.MinimalSequence

/-!
# The sets of a label which its boundary terms read

A family of boundary terms at the scale `j` for a label of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:other-terms`(ii)) has terms whose support `X^♮`
is fixed by the label, the width `w` and the range `k` of the family: the union of the set
`X^{∼w}` of the term, of the `k` layers of cubes of `π_j` about the cubes of `X^{∼w}` which lie
in `Z_j` or in the `k` layers of cubes about it, `(X^{∼w} ∩ Z_j^{[k]})^{[k]}`, and of the sets
`(X̂^+_{r,j})^{∼(w+3)}` of the relic regions `(X_r, m_r)` with `m_r ≤ j` whose set `X_r^+` has a
point in common with `X^{∼w}`.  The terms read the boundary field only on a smaller set, with
`(X̂^+_{r,j})^{∼1}` in the place of `(X̂^+_{r,j})^{∼(w+3)}`, and do not depend on the fields on
the connected components of `X^♮ ∩ Ω₁^∼` which do not meet `Ω_j`.  This file defines these sets
for a label, as a `BoundaryGeometry` of the grid `π_j`, the parameter of the classes of boundary
terms and relic terms (`BoundaryFamily.IsBoundaryShape`, `BoundaryFamily.IsRelicTerm`), together
with the anchors and the marked cube of a relic region (`def:label`, the paragraph on the relic
regions) and the bonds `𝖲_i` on which the boundary fields live (`def:boundary-field`(ii)).

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.meeting`: the cubes of a grid which share a site with a set.
* `CoreLean.WilsonLoop.CubeGrid.IsLexFirst`: the first cube of a set in the lexicographic order of
  the coordinates of the centres; `CubeSystem.IsMarkedCube`: the marked cube of a relic region.
* `CoreLean.WilsonLoop.Scales.centralBond`, `Scales.starBonds`: the central bonds `b_0(c)` and
  the bonds `𝖻^*(Ω)` of a step (`def:step-setting`(ii)); `Label.boundaryBonds`: the bonds `𝖲_i`
  of `def:boundary-field`(ii), the bonds of `𝖻^*(Ω_i)` with an end in `S_i^{∼2}`.
* `CoreLean.WilsonLoop.CubeSystem.relicPlus`: the set `X^+ = X^{∼2}` (operation of `𝗋_m`) of a
  relic region `(X, m)`; `CubeSystem.relicCubes`: the set `X̂^+_{r,j}` of the cubes of `π_j` which
  meet the interior of `X^+`; `CubeSystem.relicAnchors`: the anchors of the region, the points of
  `T^{(m)}` within the `ℓ^∞`-distance `a_m` of `X`; `CubeSystem.anchorConst`: the number `c_a` of
  the radius `θ^a_m = c_a ρ_{2,m}` of the rotations at the anchors.
* `CoreLean.WilsonLoop.Label.boundarySupport`: the support `X^♮`;
  `Label.boundaryFieldReach`: the pieces of it in which the boundary field is read;
  `Label.farPart`: the union of the connected components of `Y ∩ Ω₁^∼` which do not meet `Ω_j`.
* `CoreLean.WilsonLoop.Label.boundaryGeometry`: these sets, the bound `⌊R_j/8⌋ + 4` of the range
  and the lengths `L^{i-1}` of the bonds of the fields of the scale `i`.

## Main results

* `CoreLean.WilsonLoop.Label.enlargeIter_subset_boundarySupport`: the support contains the set
  `X^{∼w}` of the term; `Label.subset_boundarySupport_of_mem_boundaryFieldReach`: the boundary
  field is read inside the support.

## Implementation notes

* The bonds of `T^{(j)}` are given by their records `(μ, x)`, the direction and the fine site of
  the first end (`Scales.fineBond`), as the fields of the scale `j + 1` (`ScaleForms`).
* The lexicographic order of the coordinates is that of their representatives in `[0, n)`
  (`Site.lexKey`).  The Core does not fix the representatives; this is a convention, which matters
  only for a region that wraps around `0`.  The marked cube is a predicate, with existence and
  uniqueness, rather than a function, so that no value is chosen for an empty region.
* "Meets the interior of `X^+`" is "shares a site with `X^+`" (`CubeGrid.meeting`): the sets are
  unions of the closed cells of the fine sites, which meet in an interior point iff they share a
  cell.  "Has a point in common" with `X^+` is "is not at a positive distance from it",
  `¬ DistGE 1`: two closed unions of cells meet iff two of their sites are at an `ℓ^∞`-distance of
  at most `1`.
* The `k` layers of cubes of `π_j` about a union of cubes are its enlargement `·^{∼k}` with the
  operation of `π_j` (`Cubes.enlargeIter`), which contains the union itself.
* The components of `Y ∩ Ω₁^∼` are formed in the grid `π₁`, of which `Ω₁^∼` is a union of cubes,
  as the components of the union of the cubes of `π₁` inside `Y ∩ Ω₁^∼`; for the supports, which
  are unions of cubes of `π_j`, `j ≥ 1`, this is `Y ∩ Ω₁^∼` itself.  A component meets `Ω_j` if it
  shares a site with it (ledger #114).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The cubes which meet a set -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- The cubes of the grid which share a site with the set `S`: for a union `S` of fine cells, the
cubes which meet its interior. -/
def meeting (S : Finset (Site n)) : Finset g.Idx := univ.filter fun c ↦ ¬ Disjoint (g.sites c) S

variable {g}

@[simp]
theorem mem_meeting {S : Finset (Site n)} {c : g.Idx} :
    c ∈ g.meeting S ↔ ¬ Disjoint (g.sites c) S := by
  simp [meeting]

/-- A set lies in the union of the cubes which meet it. -/
theorem subset_unionSites_meeting (S : Finset (Site n)) : S ⊆ g.unionSites (g.meeting S) :=
  fun x hx ↦ mem_unionSites.2 (mem_meeting.2 (not_disjoint_iff.2 ⟨x, mem_sites_cubeOf x, hx⟩))

theorem meeting_mono {S S' : Finset (Site n)} (h : S ⊆ S') : g.meeting S ⊆ g.meeting S' :=
  fun _ hc ↦ mem_meeting.2 fun hd ↦ mem_meeting.1 hc (hd.mono_right h)

end CubeGrid

/-! ### The first cube in the lexicographic order -/

/-- The coordinates of a site of the torus, as natural numbers in `[0, n)`, in the lexicographic
order: the order in which the Core takes "the first cube in the lexicographic order of the
coordinates of its centre" (`def:label`). -/
def Site.lexKey {n : ℕ} (x : Site n) : Lex (Fin 4 → ℕ) := toLex fun μ ↦ (x μ).val

theorem Site.lexKey_injective {n : ℕ} [NeZero n] : Function.Injective (Site.lexKey (n := n)) :=
  fun _ _ h ↦ funext fun μ ↦ ZMod.val_injective _ (congrFun (toLex.injective h) μ)

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- **`c` is the first cube of `A`** in the lexicographic order of the coordinates of the centres
(Core, `def:label`, the marked cube of a relic region). -/
def IsLexFirst (A : Finset g.Idx) (c : g.Idx) : Prop :=
  c ∈ A ∧ ∀ c' ∈ A, Site.lexKey (g.centre c) ≤ Site.lexKey (g.centre c')

variable {g}

omit [NeZero n] in
/-- A nonempty set of cubes has a first cube. -/
theorem exists_isLexFirst {A : Finset g.Idx} (hA : A.Nonempty) : ∃ c, g.IsLexFirst A c := by
  obtain ⟨c, hc, h⟩ := A.exists_min_image (fun c ↦ Site.lexKey (g.centre c)) hA
  exact ⟨c, hc, h⟩

/-- The first cube of a set is unique. -/
theorem IsLexFirst.unique {A : Finset g.Idx} {c c' : g.Idx} (h : g.IsLexFirst A c)
    (h' : g.IsLexFirst A c') : c = c' :=
  g.centre_injective (Site.lexKey_injective (le_antisymm (h.2 c' h'.1) (h'.2 c h.1)))

end CubeGrid

/-! ### The bonds `𝖻^*(Ω)` of a step -/

namespace Scales

variable (S : Scales)

/-- The record `(μ, x)` of a positive bond `(μ, y)` of `T^{(j)}`, from `y` to `y + e_μ`: its
direction and the fine site `x` of its first end, the centre of the cell of `y`.  The fields of
the scale `j + 1` (`ScaleForms`) are recorded at these pairs. -/
def fineBond (j : ℕ) (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) : Fin 4 × Site S.size :=
  (b.1, (S.cells j hj).centre b.2)

theorem fineBond_injective (j : ℕ) (hj : j ≤ S.k) : Function.Injective (S.fineBond j hj) :=
  fun _ _ h ↦ by
    simp only [fineBond, Prod.mk.injEq] at h
    exact Prod.ext h.1 ((S.cells j hj).centre_injective h.2)

/-- **The central bond `b_0(c)`** of a positive bond `c = (μ, y)` of `T^{(j)}`, `j ≥ 1` (Core,
`def:step-setting`(ii), `def:block-paths`(ii)): the bond of the straight path `[c]` of `L` bonds
of `T^{(j-1)}` from `y` to `y + e_μ` which goes from the block `B^1(y)` to the block
`B^1(y + e_μ)`; its first end is `y + ((L - 1)/2) a_{j-1} e_μ`.  Given by its record. -/
def centralBond (j : ℕ) (hj : j ≤ S.k) (c : Fin 4 × Site (S.cellNum j)) : Fin 4 × Site S.size :=
  (c.1, (S.cells j hj).centre c.2 + ((S.L - 1) / 2 * S.L ^ (j - 1)) • unit _ c.1)

/-- **The bonds `𝖻^*(Ω)` of a step to the scale `j`** (Core, `def:step-setting`(i), (ii), with
`𝒪 = Ω`): the positive bonds of `T^{(j-1)}` with an end in `Ω`, but the central bonds of the
positive bonds of `T^{(j)}` with an end in `Ω`; given by their records. -/
def starBonds (j : ℕ) (hj : j ≤ S.k) (Ω : Finset (Site S.size)) : Set (Fin 4 × Site S.size) :=
  S.fineBond (j - 1) (by omega) '' ↑(S.bondsMeeting (j - 1) (by omega) Ω) \
    S.centralBond j hj '' ↑(S.bondsMeeting j hj Ω)

theorem starBonds_empty (j : ℕ) (hj : j ≤ S.k) : S.starBonds j hj ∅ = ∅ := by
  simp [starBonds, bondsMeeting]

end Scales

/-! ### Relic regions: the sets `X^+`, `X̂^+_{r,j}` and the anchors -/

namespace CubeSystem

variable (C : CubeSystem)

/-- **The set `X^+` of a relic region `(X, m)`** (Core, the paragraph on the relic regions after
`def:label`), given as `r = (m, X)`: the set `X^{∼2}` of the operation of `𝗋_m`, the union of `X`
and of the cubes of `𝗋_m` in the two layers about it. -/
def relicPlus (r : ℕ × Finset (Site C.size)) : Finset (Site C.size) :=
  if h : r.1 ≤ C.k then (C.r r.1 h).unionSites (Cubes.enlargeIter 2 ((C.r r.1 h).inner r.2))
  else ∅

open Classical in
/-- **The anchors of a relic region `(X, m)`** (Core, the paragraph on the relic regions after
`def:label`), given as `r = (m, X)`: the points of `T^{(m)}` at an `ℓ^∞`-distance of at most
`a_m` from `X`.  In fine units the distance of a site `y` from the closed union of the cells of
the sites of `X` is `min_{x ∈ X} |y - x|_∞ - ½`, so the condition reads `|y - x|_∞ ≤ L^m` for some
`x ∈ X`. -/
def relicAnchors (r : ℕ × Finset (Site C.size)) : Finset (Site C.size) :=
  if h : r.1 ≤ C.k then
    univ.filter fun y ↦ y ∈ Set.range (C.cells r.1 h).centre ∧
      ∃ x ∈ r.2, Blocks.dinf y x ≤ C.L ^ r.1
  else ∅

/-- **The number `c_a = (L² C_tw C_int)⁻¹`** of the anchor condition (Core, `def:other-terms`(iii)),
with `C_tw = 2^14` and `C_int = 2^7`, the numbers of `lem:membership-twist` and
`lem:twist-interpolation`; the radius of the rotations at the anchors of a relic region of the
scale `m` is `θ^a_m = c_a ρ_{2,m}`. -/
def anchorConst : ℝ := ((C.L : ℝ) ^ 2 * 2 ^ 14 * 2 ^ 7)⁻¹

theorem anchorConst_pos : 0 < C.anchorConst := by
  unfold anchorConst
  have := C.three_le_L
  positivity

/-- **The set `X̂^+_{r,j}`** of a relic region `r` (Core, `def:other-terms`(ii)): the union of the
cubes of `π_j` which meet the interior of `X_r^+`, as a set of cubes of `π_j`. -/
def relicCubes (j : ℕ) (hj : j ≤ C.k) (r : ℕ × Finset (Site C.size)) : Finset (C.pi j hj).Idx :=
  (C.pi j hj).meeting (C.relicPlus r)

/-- **The marked cube of a relic region `(X, m)`** (Core, `def:label`, the paragraph on the relic
regions): `□` is the first cube of `π_m` in `X`, in the lexicographic order of the coordinates of
its centre.  It exists for a nonempty region and is unique (`CubeGrid.exists_isLexFirst`,
`CubeGrid.IsLexFirst.unique`). -/
def IsMarkedCube (m : ℕ) (hm : m ≤ C.k) (X : Finset (Site C.size)) (c : (C.pi m hm).Idx) : Prop :=
  (C.pi m hm).IsLexFirst ((C.pi m hm).inner X) c

end CubeSystem

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

open Classical in
/-- The relic regions `(X_r, m_r)` of the label with `m_r ≤ j` whose set `X_r^+` has a point in
common with the set `S` (Core, `def:other-terms`(ii), for `S = X^{∼w}`). -/
def nearRelics (j : ℕ) (S : Finset (Site C.size)) : Finset (ℕ × Finset (Site C.size)) :=
  ℓ.relics.filter fun r ↦ r.1 ≤ j ∧ ¬ DistGE 1 S (C.relicPlus r)

/-! ### The support of a boundary term -/

/-- The cubes `(Y ∩ Z_j^{[k]})^{[k]}`: the `k` layers of cubes of `π_j` about the cubes of `Y`
which lie in `Z_j` or in the `k` layers of cubes about it (Core, `def:other-terms`(ii)). -/
def largeLayers (j : ℕ) (hj : j ≤ C.k) (k : ℕ) (Y : Finset (C.pi j hj).Idx) :
    Finset (C.pi j hj).Idx :=
  Cubes.enlargeIter k (Y ∩ Cubes.enlargeIter k (ℓ.largeCubes j hj))

/-- **The support `X^♮` of a boundary term at the scale `j`** with the domain `X`, the width `w`
and the range `k` (Core, `def:other-terms`(ii)): the union of the set `X^{∼w}` of the term, of
`(X^{∼w} ∩ Z_j^{[k]})^{[k]}`, and of the sets `(X̂^+_{r,j})^{∼(w+3)}` of the relic regions
`(X_r, m_r)` with `m_r ≤ j` such that `X^{∼w}` and `X_r^+` have a point in common; the operations
are those of `π_j`. -/
def boundarySupport (j : ℕ) (hj : j ≤ C.k) (w k : ℕ) (X : Finset (C.pi j hj).Idx) :
    Finset (Site C.size) :=
  (C.pi j hj).unionSites (Cubes.enlargeIter w X) ∪
    (C.pi j hj).unionSites (ℓ.largeLayers j hj k (Cubes.enlargeIter w X)) ∪
      (ℓ.nearRelics j ((C.pi j hj).unionSites (Cubes.enlargeIter w X))).biUnion fun r ↦
        (C.pi j hj).unionSites (Cubes.enlargeIter (w + 3) (C.relicCubes j hj r))

/-- **The pieces of the support in which a boundary term reads the boundary field** (Core,
`def:other-terms`(ii): "the function depends on the boundary field `h_i(b)` only at the bonds `b`
of the set `𝖲_i` which lie in `X^{∼w}`, in the set `(X^{∼w} ∩ Z_j^{[k_j]})^{[k_j]}`, or in the
first of the layers of cubes of `π_j` about a set `X̂^+_{r,j}` of the support"): the set
`X^{∼w}`, the set `(X^{∼w} ∩ Z_j^{[k]})^{[k]}`, and the sets `(X̂^+_{r,j})^{∼1}` of the relic
regions of the support.  A bond is read if it lies in one of them
(`BoundaryGeometry.reachBondsIn`). -/
def boundaryFieldReach (j : ℕ) (hj : j ≤ C.k) (w k : ℕ) (X : Finset (C.pi j hj).Idx) :
    Finset (Finset (Site C.size)) :=
  insert ((C.pi j hj).unionSites (Cubes.enlargeIter w X)) <|
    insert ((C.pi j hj).unionSites (ℓ.largeLayers j hj k (Cubes.enlargeIter w X))) <|
      (ℓ.nearRelics j ((C.pi j hj).unionSites (Cubes.enlargeIter w X))).image fun r ↦
        (C.pi j hj).unionSites (Cubes.enlarge (C.relicCubes j hj r))

/-- The support contains the set `X^{∼w}` of the term. -/
theorem enlargeIter_subset_boundarySupport (j : ℕ) (hj : j ≤ C.k) (w k : ℕ)
    (X : Finset (C.pi j hj).Idx) :
    (C.pi j hj).unionSites (Cubes.enlargeIter w X) ⊆ ℓ.boundarySupport j hj w k X :=
  subset_union_left.trans subset_union_left

/-- The boundary field is read inside the support: every piece of the reach lies in it. -/
theorem subset_boundarySupport_of_mem_boundaryFieldReach {j : ℕ} {hj : j ≤ C.k} {w k : ℕ}
    {X : Finset (C.pi j hj).Idx} {A : Finset (Site C.size)}
    (hA : A ∈ ℓ.boundaryFieldReach j hj w k X) : A ⊆ ℓ.boundarySupport j hj w k X := by
  unfold boundaryFieldReach at hA
  unfold boundarySupport
  simp only [mem_insert, mem_image] at hA
  obtain rfl | rfl | ⟨r, hr, rfl⟩ := hA
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right.trans subset_union_left
  · refine Subset.trans ?_ subset_union_right
    refine Subset.trans ?_ (subset_biUnion_of_mem (fun r ↦ (C.pi j hj).unionSites
      (Cubes.enlargeIter (w + 3) (C.relicCubes j hj r))) hr)
    exact CubeGrid.unionSites_mono (Cubes.enlargeIter_mono_left (k := 1) (l := w + 3) (by omega) _)

/-- **The part of a set `Y` on which a boundary term at the scale `j` does not depend on the
fields** (Core, `def:other-terms`(ii): "independent of the fields on the connected components of
`X^♮ ∩ Ω₁^∼` which do not meet `Ω_j`"): the union of the connected components of the union of the
cubes of `π₁` in `Y ∩ Ω₁^∼` which share no site with `Ω_j`. -/
def farPart (j : ℕ) (Y : Finset (Site C.size)) : Finset (Site C.size) :=
  if h : 1 ≤ C.k then
    ((Cubes.components ((C.pi 1 h).inner (Y ∩ ℓ.support))).filter fun K ↦
      Disjoint ((C.pi 1 h).unionSites K) (ℓ.Ω j)).biUnion (C.pi 1 h).unionSites
  else ∅

/-- The far part of a set shares no site with `Ω_j`. -/
theorem disjoint_farPart (j : ℕ) (Y : Finset (Site C.size)) : Disjoint (ℓ.farPart j Y) (ℓ.Ω j) := by
  unfold farPart
  split_ifs with h
  · exact (disjoint_biUnion_left _ _ _).2 fun K hK ↦ (mem_filter.1 hK).2
  · exact disjoint_empty_left _

/-! ### The bonds `𝖲_i` of the boundary fields -/

/-- The set `S_i^{∼2}`: the union of `S_i` and of the cubes of `𝗌_i` in the two layers about it,
with the operation of `𝗌_i`. -/
def enlargedS (i : ℕ) (hi : i ≤ C.k) : Finset (Site C.size) :=
  (C.s i hi).unionSites (Cubes.enlargeIter 2 ((C.s i hi).inner (ℓ.S i)))

/-- **The bonds `𝖲_i` of the boundary field of the scale `i`** (Core, `def:boundary-field`(ii),
for the step which formed the regions of the index `i` of the label, `def:other-terms`(ii)): the
bonds of `𝖻^*(Ω_i)` with an end in `S_i^{∼2}`, bonds of `T^{(i-1)}` given by their records
(`Scales.fineBond`); empty for `i = 0` and above the scales of the system. -/
def boundaryBonds (i : ℕ) : Set (Fin 4 × Site C.size) :=
  if h : 1 ≤ i ∧ i ≤ C.k then
    C.starBonds i h.2 (ℓ.Ω i) ∩
      C.fineBond (i - 1) (by omega) '' ↑(C.bondsMeeting (i - 1) (by omega) (ℓ.enlargedS i h.2))
  else ∅

theorem boundaryBonds_of_one_le {i : ℕ} (h : 1 ≤ i) (hi : i ≤ C.k) :
    ℓ.boundaryBonds i = C.starBonds i hi (ℓ.Ω i) ∩
      C.fineBond (i - 1) (by omega) '' ↑(C.bondsMeeting (i - 1) (by omega) (ℓ.enlargedS i hi)) := by
  simp [boundaryBonds, h, hi]

/-- The bonds `𝖲_i` are bonds of `𝖻^*(Ω_i)`. -/
theorem boundaryBonds_subset_starBonds {i : ℕ} (h : 1 ≤ i) (hi : i ≤ C.k) :
    ℓ.boundaryBonds i ⊆ C.starBonds i hi (ℓ.Ω i) := by
  rw [ℓ.boundaryBonds_of_one_le h hi]
  exact Set.inter_subset_left

/-- Above the order of the label there are no bonds `𝖲_i`. -/
theorem boundaryBonds_of_lt {i : ℕ} (h : ord < i) : ℓ.boundaryBonds i = ∅ := by
  unfold boundaryBonds
  split_ifs with hi
  · rw [ℓ.Ω_of_lt i h, Scales.starBonds_empty, Set.empty_inter]
  · rfl

/-- **The sets of the label which its boundary terms at the scale `j` read** (Core,
`def:other-terms`(ii)): the supports `X^♮`, the pieces in which the boundary field is read, the far
parts, the bound `⌊R_j/8⌋ + 4` of the range and the lengths `L^{i-1}` of the bonds of `T^{(i-1)}`,
which carry the fields of the scale `i`. -/
def boundaryGeometry (j : ℕ) (hj : j ≤ C.k) : BoundaryGeometry (C.pi j hj) where
  support := ℓ.boundarySupport j hj
  fieldReach := ℓ.boundaryFieldReach j hj
  farPart := ℓ.farPart j
  maxRange := C.R j / 8 + 4
  bondLength i := C.L ^ (i - 1)

@[simp]
theorem boundaryGeometry_support (j : ℕ) (hj : j ≤ C.k) :
    (ℓ.boundaryGeometry j hj).support = ℓ.boundarySupport j hj := rfl

@[simp]
theorem boundaryGeometry_maxRange (j : ℕ) (hj : j ≤ C.k) :
    (ℓ.boundaryGeometry j hj).maxRange = C.R j / 8 + 4 := rfl

@[simp]
theorem boundaryGeometry_fieldReach (j : ℕ) (hj : j ≤ C.k) :
    (ℓ.boundaryGeometry j hj).fieldReach = ℓ.boundaryFieldReach j hj := rfl

/-- The bonds at which a boundary term of the label reads the boundary field are bonds of `𝖲_i` in
its support. -/
theorem reachBondsIn_subset_boundaryBondsIn (j : ℕ) (hj : j ≤ C.k)
    (S : ℕ → Set (Fin 4 × Site C.size)) (w k : ℕ) (X : Finset (C.pi j hj).Idx) (i : ℕ) :
    (ℓ.boundaryGeometry j hj).reachBondsIn S w k X i ⊆
      (ℓ.boundaryGeometry j hj).boundaryBondsIn S (ℓ.boundarySupport j hj w k X) i :=
  BoundaryGeometry.reachBondsIn_subset _
    (fun _ hA ↦ ℓ.subset_boundarySupport_of_mem_boundaryFieldReach hA) i

end Label

end WilsonLoop

end CoreLean
