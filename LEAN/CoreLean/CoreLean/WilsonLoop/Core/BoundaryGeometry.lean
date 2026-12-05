import CoreLean.WilsonLoop.Core.EffectiveTerms
import CoreLean.WilsonLoop.Core.Label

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
with the anchors of a relic region (`def:label`, the paragraph on the relic regions).

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.meeting`: the cubes of a grid which share a site with a set.
* `CoreLean.WilsonLoop.CubeSystem.relicPlus`: the set `X^+ = X^{∼2}` (operation of `𝗋_m`) of a
  relic region `(X, m)`; `CubeSystem.relicCubes`: the set `X̂^+_{r,j}` of the cubes of `π_j` which
  meet the interior of `X^+`; `CubeSystem.relicAnchors`: the anchors of the region, the points of
  `T^{(m)}` within the `ℓ^∞`-distance `a_m` of `X`; `CubeSystem.anchorConst`: the number `c_a` of
  the radius `θ^a_m = c_a ρ_{2,m}` of the rotations at the anchors.
* `CoreLean.WilsonLoop.Label.boundarySupport`: the support `X^♮`;
  `Label.boundaryFieldReach`: the part of it at which the boundary field is read;
  `Label.farPart`: the union of the connected components of `Y ∩ Ω₁^∼` which do not meet `Ω_j`.
* `CoreLean.WilsonLoop.Label.boundaryGeometry`: these sets, the bound `⌊R_j/8⌋ + 4` of the range
  and the lengths `L^{i-1}` of the bonds of the fields of the scale `i`.

## Main results

* `CoreLean.WilsonLoop.Label.enlargeIter_subset_boundarySupport`: the support contains the set
  `X^{∼w}` of the term; `Label.boundaryFieldReach_subset_boundarySupport`: the boundary field is
  read inside the support.

## Implementation notes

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

/-- **The part of the support at which a boundary term reads the boundary field** (Core,
`def:other-terms`(ii): "the function depends on the boundary field `h_i(b)` only at the bonds `b`
of the set `𝖲_i` which lie in `X^{∼w}`, in the set `(X^{∼w} ∩ Z_j^{[k_j]})^{[k_j]}`, or in the
first of the layers of cubes of `π_j` about a set `X̂^+_{r,j}` of the support"). -/
def boundaryFieldReach (j : ℕ) (hj : j ≤ C.k) (w k : ℕ) (X : Finset (C.pi j hj).Idx) :
    Finset (Site C.size) :=
  (C.pi j hj).unionSites (Cubes.enlargeIter w X) ∪
    (C.pi j hj).unionSites (ℓ.largeLayers j hj k (Cubes.enlargeIter w X)) ∪
      (ℓ.nearRelics j ((C.pi j hj).unionSites (Cubes.enlargeIter w X))).biUnion fun r ↦
        (C.pi j hj).unionSites (Cubes.enlarge (C.relicCubes j hj r))

/-- The support contains the set `X^{∼w}` of the term. -/
theorem enlargeIter_subset_boundarySupport (j : ℕ) (hj : j ≤ C.k) (w k : ℕ)
    (X : Finset (C.pi j hj).Idx) :
    (C.pi j hj).unionSites (Cubes.enlargeIter w X) ⊆ ℓ.boundarySupport j hj w k X :=
  subset_union_left.trans subset_union_left

/-- The boundary field is read inside the support. -/
theorem boundaryFieldReach_subset_boundarySupport (j : ℕ) (hj : j ≤ C.k) (w k : ℕ)
    (X : Finset (C.pi j hj).Idx) :
    ℓ.boundaryFieldReach j hj w k X ⊆ ℓ.boundarySupport j hj w k X := by
  unfold boundaryFieldReach boundarySupport
  refine union_subset_union Subset.rfl (biUnion_mono fun r _ ↦ CubeGrid.unionSites_mono ?_)
  exact Cubes.enlargeIter_mono_left (k := 1) (l := w + 3) (by omega) _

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

/-- **The sets of the label which its boundary terms at the scale `j` read** (Core,
`def:other-terms`(ii)): the supports `X^♮`, the parts at which the boundary field is read, the far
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

end Label

end WilsonLoop

end CoreLean
