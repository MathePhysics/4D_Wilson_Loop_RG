module

public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.Core.StepFluctuationGeometry

@[expose] public section

/-!
# The geometry of the bound of the activities — `eq:activity-sum-counts`,
`eq:activity-sum-geometry`

The proof of the Core's `lem:activity-sum` (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the
activity `𝖧(Z)` of a polymer `Z` of `π_{n+1}` by a sum over the pairs `(𝐃, P)` of domains and of
bonds of the large fields with `Z'₀ ⊆ Z`, `Z₀ = Z₀(𝐃, P)`.  Two of its steps are geometric:

* "Two counts", `eq:activity-sum-counts`: the cubes of `Z₀` outside `Y₀ = Y₀(𝐃)` contain an end of a
  bond of `P`, and every component of `Z₀` contains a domain or an end of a bond of `P`;
* "The linear size of `Z`", `eq:activity-sum-geometry`:
  `d_{n+1}(Z) ≤ ½ ∑_{Y ∈ 𝐃} d_n(Y) + 15 #𝐃 + 314 #P + 3 #σ`, `σ` the cubes of `Z \ Z'₀`.

This file proves both, for unions of cubes of nested grids and for the cube geometry
`FluctuationGeometry` of the data, given the inequalities of `lem:contracted-geometry`
(`Core/LinearSizeBounds.lean`).

## Main definitions

* `CoreLean.WilsonLoop.FluctuationGeometry.IsConnected`: the cubes of every domain and of the ends
  of every bond form a connected union.
* `CoreLean.WilsonLoop.FluctuationGeometry.IsGridGeometry`: a cube geometry on a grid whose domains
  are distinct connected unions of cubes with sizes at least their linear sizes, and whose bonds
  have at most two cubes, which form a connected union (it extends `IsConnected`).  The geometry
  of a step has it (`Scales.isGridGeometry_stepGeometry`).
* `CoreLean.WilsonLoop.CubeGrid.parentGrid`: the grid of the parents on the indices of the cubes of
  a finer grid; `CubeGrid.parent_add_unit`: the parent of a neighbour is the parent or its
  neighbour.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.sum_linSizeRel_components_le`: `∑_c d(Z^c; D) ≤ ∑_{Y ∈ 𝐃} d(Y) +
  3 #𝐃 + 3 m_D + 18 #(Z₀ \ Y₀)` over the components `Z^c` of `Z₀`, `Y₀ = ⋃ 𝐃 ∪ D`
  (`lem:contracted-geometry`(i),(ii)); `CubeGrid.sum_linSize_components_le` for `D = ∅`.
* `CoreLean.WilsonLoop.CubeGrid.linSizeRel_activityCentre_le_sum_components`:
  `d(M; D') ≤ ∑_c d((Z^c)'_3; (D ∩ Z^c)'_3) + 3 #σ + 3 (m_Z - m_M)` (`lem:contracted-geometry`(iv)).
* `CoreLean.WilsonLoop.CubeGrid.linSize_le_sum_linSize_add_of_activityCentre_subset`: the general
  form of `eq:activity-sum-geometry`, with the counts left as they are.
* `FluctuationGeometry.card_pairUnion_sdiff_baseUnion_le`,
  `FluctuationGeometry.card_components_pairUnion_le`: the two counts, for every geometry;
  `FluctuationGeometry.IsGridGeometry.card_pairUnion_sdiff_baseUnion_le` and
  `.card_components_pairUnion_le`: `#(Z₀ \ Y₀) ≤ 2 #P` and `m ≤ #𝐃 + m_# + 2 #P` on a grid, `m`
  the number of the components of `Z₀` and `m_#` that of `D^#` (`0` without marked factors).
* `FluctuationGeometry.IsGridGeometry.isDomainSummable`: `eq:domain-sum` for `κ ≥ κ_c`
  (`lem:cube-count`).
* `FluctuationGeometry.IsGridGeometry.card_pairUnion_le_add_card_markedUnion`,
  `FluctuationGeometry.IsGridGeometry.card_pairUnion_le`:
  `#(Z₀) ≤ 2⁹ Σ_{Y ∈ 𝐃}(1 + d_n(Y)) + #(D^#) + 2 #P`, and without marked factors.
* `FluctuationGeometry.IsGridGeometry.linSize_le_of_activityCentre_subset`:
  `eq:activity-sum-geometry`.

## Implementation notes

* **The counts.**  The Core counts `#(Z₀ \ Y₀) ≤ 32 #P`.  The ends of a bond are sites, and no
  site lies on the boundary of a cube (the centres are on `M a_n ℤ⁴` and the sides are odd), so
  every site lies in exactly one cube (`CubeGrid.cubeOf`), in the Core's geometry as in the model;
  a bond has at most two cubes (`Scales.card_endCubes_fluctuationGeometry_le`), and
  `#(Z₀ \ Y₀) ≤ 2 #P`.  The Core's `32` is a crude count, implied by this one.  The bound of the
  linear size keeps the Core's constants `15` and `314`; the general form
  `CubeGrid.linSize_le_sum_linSize_add_of_activityCentre_subset` gives `29/2` and `44` on a grid.
* **The marked factors.**  `lem:activity-sum` takes data without marked factors; the bound of the
  linear size assumes `IsEmpty 𝔊`, the counts do not.
* **The step `(iii)`.**  The bound uses `lem:contracted-geometry`(iii) for `l = 3` layers in its
  absolute form, `CubeGrid.linSize_activityCentre_le` (`Core/LinearSizeBounds.lean`).
* **Relative to `D`.**  The bounds over the components of `Z₀` are stated relative to a union
  `D ⊆ Z₀` of cubes, for `lem:marked-activity` (`Core/MarkedActivityGeometry.lean`), and
  specialised to `D = ∅` here.

## References

* Core, `lem:activity-sum` (its proof, "Two counts" and "The linear size of `Z`"),
  `eq:activity-sum-counts`, `eq:activity-sum-geometry`, `lem:contracted-geometry`,
  `def:fluctuation-activities`(ii),(iii).
-/

open Finset

namespace CoreLean.WilsonLoop

/-! ### The linear size of a polymer around a union of domains -/

namespace CubeGrid

open Cubes

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- A component `Y` of the union of the connected sets `A y` and of a union `D` of cubes is the
union of the sets `A y` and of the components of `D` in it, so that
`d(Y; D) ≤ ∑_{A y ⊆ Y} d(A y) + 3 (#{y | A y ⊆ Y} + #{E | E ⊆ Y})` over the components `E` of `D`
(`lem:contracted-geometry`(i)). -/
theorem linSizeRel_le_sum_filter_subset {ι : Type*} (𝒟 : Finset ι) (A : ι → Finset g.Idx)
    (hA : ∀ y ∈ 𝒟, IsConn (A y)) (D : Finset g.Idx) {Y : Finset g.Idx}
    (hY : Y ∈ components (𝒟.biUnion A ∪ D)) :
    g.linSizeRel Y D ≤ ∑ y ∈ 𝒟 with A y ⊆ Y, g.linSize (A y) +
      3 * ((#{y ∈ 𝒟 | A y ⊆ Y} : ℝ) + #{E ∈ components D | E ⊆ Y}) := by
  classical
  -- a connected part of the union which meets `Y` lies in `Y`
  have hin : ∀ W, IsConn W → W ⊆ 𝒟.biUnion A ∪ D → ∀ c ∈ W, c ∈ Y → W ⊆ Y :=
    fun W hW hWU c hcW hcY ↦ hW.subset_of_mem_components hWU hY ⟨c, mem_inter.2 ⟨hcW, hcY⟩⟩
  have hAU : ∀ y ∈ 𝒟, A y ⊆ 𝒟.biUnion A ∪ D := fun y hy ↦
    (subset_biUnion_of_mem A hy).trans subset_union_left
  have hcov : Y = ((𝒟.filter (A · ⊆ Y)).image A).biUnion id ∪ D ∩ Y := by
    refine Subset.antisymm (fun c hc ↦ ?_)
      (union_subset (biUnion_subset.2 fun Y' hY' ↦ ?_) inter_subset_right)
    · rcases mem_union.1 (subset_of_mem_components hY hc) with hcA | hcD
      · obtain ⟨y, hy, hcy⟩ := mem_biUnion.1 hcA
        exact mem_union_left _ (mem_biUnion.2 ⟨A y, mem_image_of_mem _
          (mem_filter.2 ⟨hy, hin _ (hA y hy) (hAU y hy) c hcy hc⟩), hcy⟩)
      · exact mem_union_right _ (mem_inter.2 ⟨hcD, hc⟩)
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hY'
      exact (mem_filter.1 hy).2
  have h := linSizeRel_le_sum_linSize_add (isConn_of_mem_components hY) _
    (fun Y' hY' ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hY'
      exact hA y (mem_filter.1 hy).1) hcov
  rw [linSizeRel_inter_right_self] at h
  -- `D ∩ Y` is the union of the components of `D` in `Y`
  have hDY : D ∩ Y = {E ∈ components D | E ⊆ Y}.biUnion id := by
    refine Subset.antisymm (fun c hc ↦ ?_) (biUnion_subset.2 fun E hE ↦ ?_)
    · obtain ⟨hcD, hcY⟩ := mem_inter.1 hc
      exact mem_biUnion.2 ⟨component D c, mem_filter.2 ⟨mem_components.2 ⟨c, hcD, rfl⟩,
        hin _ (isConn_component hcD) ((component_subset D c).trans subset_union_right) c
          (self_mem_component hcD) hcY⟩, self_mem_component hcD⟩
    · obtain ⟨hE, hEY⟩ := mem_filter.1 hE
      exact subset_inter (subset_of_mem_components hE) hEY
  have hcomp : (#(components (D ∩ Y)) : ℝ) ≤ #{E ∈ components D | E ⊆ Y} := by
    rw [hDY]
    refine Nat.cast_le.2 ((card_components_biUnion_le _ _).trans ?_)
    rw [card_eq_sum_ones]
    exact sum_le_sum fun E hE ↦
      (card_components_of_isConn (isConn_of_mem_components (mem_filter.1 hE).1)).le
  have hsum := sum_image_le_of_nonneg (s := 𝒟.filter (A · ⊆ Y)) (g := A)
    (f := fun Y' ↦ g.linSize Y') fun Y' _ ↦ linSize_nonneg Y'
  have hcard : ((#((𝒟.filter (A · ⊆ Y)).image A) : ℕ) : ℝ) ≤ #(𝒟.filter (A · ⊆ Y)) := by
    exact_mod_cast card_image_le
  linarith

/-- A component `C` of `Z₀ ⊇ Y₀ ⊇ D` is joined by the components of `Y₀` in it and by its cubes
outside `Y₀`: `d(C; D) ≤ ∑_{Y ⊆ C} d(Y; D) + 18 #(C \ Y₀)` over the components `Y` of `Y₀`
(`lem:contracted-geometry`(ii)). -/
theorem linSizeRel_le_sum_components_filter_subset {Y₀ Z₀ C D : Finset g.Idx} (hY₀Z₀ : Y₀ ⊆ Z₀)
    (hDY₀ : D ⊆ Y₀) (hC : C ∈ components Z₀) :
    g.linSizeRel C D ≤ ∑ Y ∈ components Y₀ with Y ⊆ C, g.linSizeRel Y D + 18 * #(C \ Y₀) := by
  classical
  set s := (components Y₀).filter (· ⊆ C)
  have hsep : (s : Set (Finset g.Idx)).Pairwise fun Y Y' ↦
      (wallGraph (ZMod g.num)).Separated (Y : Set g.Idx) Y' := by
    intro Y hY Y' hY' hYY'
    have hY := (mem_filter.1 (mem_coe.1 hY)).1
    have hY' := (mem_filter.1 (mem_coe.1 hY')).1
    rw [components_eq_parts_componentsIn] at hY hY'
    exact SimpleGraph.separated_of_mem_parts hY hY' hYY'
  -- a cube of `C ∩ Y₀` lies in its component in `Y₀`, which lies in `C`
  have hmem : ∀ c ∈ C, c ∈ Y₀ → c ∈ s.biUnion fun Y ↦ Y := fun c hcC hcY₀ ↦
    mem_biUnion.2 ⟨component Y₀ c, mem_filter.2 ⟨mem_components.2 ⟨c, hcY₀, rfl⟩,
      (isConn_component hcY₀).subset_of_mem_components ((component_subset Y₀ c).trans hY₀Z₀) hC
        ⟨c, mem_inter.2 ⟨self_mem_component hcY₀, hcC⟩⟩⟩, self_mem_component hcY₀⟩
  have h := linSizeRel_le_sum_linSizeRel_of_separated s (isConn_of_mem_components hC)
    (fun Y ↦ Y) (fun Y hY ↦ isConn_of_mem_components (mem_filter.1 hY).1)
    (fun Y hY ↦ (mem_filter.1 hY).2) hsep (D := D ∩ C)
    fun c hc ↦ hmem c (mem_inter.1 hc).2 (hDY₀ (mem_inter.1 hc).1)
  rw [linSizeRel_inter_right_self] at h
  have hsub : C \ s.biUnion (fun Y ↦ Y) ⊆ C \ Y₀ := fun c hc ↦ by
    rw [mem_sdiff] at hc ⊢
    exact ⟨hc.1, fun hcY₀ ↦ hc.2 (hmem c hc.1 hcY₀)⟩
  refine h.trans (add_le_add (le_of_eq (sum_congr rfl fun Y hY ↦ ?_))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) (by norm_num)))
  rw [inter_assoc, inter_eq_right.2 (mem_filter.1 hY).2, linSizeRel_inter_right_self]

/-- **The linear sizes of the components of `Z₀` relative to `D`** (Core, the proofs of
`lem:activity-sum`, "The linear size of `Z`", and of `lem:marked-activity`, "The linear size of
`M`"): if `Y₀ = ⋃_{y ∈ 𝒟} A y ∪ D ⊆ Z₀`, the sets `A y` connected, the components `Z^c` of `Z₀`
satisfy `∑_c d(Z^c; D) ≤ ∑_{y ∈ 𝒟} d(A y) + 3 #𝒟 + 3 m_D + 18 #(Z₀ \ Y₀)`, `m_D` the number of
the components of `D`. -/
theorem sum_linSizeRel_components_le {ι : Type*} (𝒟 : Finset ι) (A : ι → Finset g.Idx)
    (hA : ∀ y ∈ 𝒟, IsConn (A y)) {Z₀ D : Finset g.Idx} (hAZ₀ : ∀ y ∈ 𝒟, A y ⊆ Z₀)
    (hDZ₀ : D ⊆ Z₀) :
    ∑ C ∈ components Z₀, g.linSizeRel C D ≤ ∑ y ∈ 𝒟, g.linSize (A y) + 3 * #𝒟 +
      3 * #(components D) + 18 * #(Z₀ \ (𝒟.biUnion A ∪ D)) := by
  classical
  set Y₀ := 𝒟.biUnion A ∪ D
  have hY₀Z₀ : Y₀ ⊆ Z₀ := union_subset (biUnion_subset.2 hAZ₀) hDZ₀
  have hcompY : ∀ Y ∈ components Y₀, IsConn Y ∧ Y ⊆ Z₀ := fun Y hY ↦
    ⟨isConn_of_mem_components hY, (subset_of_mem_components hY).trans hY₀Z₀⟩
  have hAY : ∀ y ∈ 𝒟, A y ⊆ Y₀ := fun y hy ↦ (subset_biUnion_of_mem A hy).trans subset_union_left
  have hEY : ∀ E ∈ components D, E ⊆ Y₀ := fun E hE ↦
    (subset_of_mem_components hE).trans subset_union_right
  have hcard𝒟 := sum_components_sum_filter_subset Y₀ 𝒟 A hA hAY fun _ ↦ (1 : ℝ)
  have hcardD := sum_components_sum_filter_subset Y₀ (components D) id
    (fun E hE ↦ isConn_of_mem_components hE) hEY fun _ ↦ (1 : ℝ)
  simp only [sum_const, nsmul_eq_mul, mul_one, id] at hcard𝒟 hcardD
  calc ∑ C ∈ components Z₀, g.linSizeRel C D
      ≤ ∑ C ∈ components Z₀,
          (∑ Y ∈ components Y₀ with Y ⊆ C, g.linSizeRel Y D + 18 * #(C \ Y₀)) :=
        sum_le_sum fun C hC ↦ linSizeRel_le_sum_components_filter_subset hY₀Z₀ subset_union_right hC
    _ = ∑ Y ∈ components Y₀, g.linSizeRel Y D + 18 * #(Z₀ \ Y₀) := by
        rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, sum_card_sdiff_components,
          sum_components_sum_filter_subset Z₀ (components Y₀) (fun Y ↦ Y)
            (fun Y hY ↦ (hcompY Y hY).1) (fun Y hY ↦ (hcompY Y hY).2)]
    _ ≤ ∑ Y ∈ components Y₀, (∑ y ∈ 𝒟 with A y ⊆ Y, g.linSize (A y) +
          3 * ((#{y ∈ 𝒟 | A y ⊆ Y} : ℝ) + #{E ∈ components D | E ⊆ Y})) + 18 * #(Z₀ \ Y₀) :=
        add_le_add (sum_le_sum fun Y hY ↦ linSizeRel_le_sum_filter_subset 𝒟 A hA D hY) le_rfl
    _ = ∑ y ∈ 𝒟, g.linSize (A y) + 3 * #𝒟 + 3 * #(components D) + 18 * #(Z₀ \ Y₀) := by
        rw [sum_add_distrib, ← mul_sum, sum_add_distrib, hcard𝒟, hcardD,
          sum_components_sum_filter_subset Y₀ 𝒟 A hA hAY fun y ↦ g.linSize (A y)]
        ring

/-- **The linear sizes of the components of `Z₀`** (Core, the proof of `lem:activity-sum`, "The
linear size of `Z`"): if `Y₀ = ⋃_{y ∈ 𝒟} A y ⊆ Z₀` is a union of connected sets, the components
`Z^c` of `Z₀` satisfy `∑_c d(Z^c) ≤ ∑_{y ∈ 𝒟} d(A y) + 3 #𝒟 + 18 #(Z₀ \ Y₀)`. -/
theorem sum_linSize_components_le {ι : Type*} (𝒟 : Finset ι) (A : ι → Finset g.Idx)
    (hA : ∀ y ∈ 𝒟, IsConn (A y)) {Z₀ : Finset g.Idx} (hAZ₀ : ∀ y ∈ 𝒟, A y ⊆ Z₀) :
    ∑ C ∈ components Z₀, g.linSize C ≤
      ∑ y ∈ 𝒟, g.linSize (A y) + 3 * #𝒟 + 18 * #(Z₀ \ 𝒟.biUnion A) := by
  have h := sum_linSizeRel_components_le 𝒟 A hA hAZ₀ (empty_subset Z₀)
  rw [components_empty, card_empty, Nat.cast_zero, mul_zero, add_zero, union_empty] at h
  exact h

/-- **The linear size of `M` relative to `D'` by the components of `Z₀`** (Core, the proofs of
`lem:activity-sum` and `lem:marked-activity`: `lem:contracted-geometry`(iv) for the sets
`(Z^c)'_3`): for nested grids, a union `M` of cubes of the coarser grid `G` (a polymer, or a marked
polymer, of `π_{n+1}`), a union `Z₀` of cubes of `g` (`π_n`) with `Z'₀ ⊆ M`, and `D ⊆ Z₀`,
`d(M; D') ≤ ∑_c d((Z^c)'_3; (D ∩ Z^c)'_3) + 3 #(M \ Z'₀) + 3 (m_Z - m_M)` over the components
`Z^c` of `Z₀`, `m_Z` and `m_M` the numbers of the components of `Z₀` and `M`. -/
theorem linSizeRel_activityCentre_le_sum_components (h : g.side ∣ G.side) {M : Finset G.Idx}
    {Z₀ D : Finset g.Idx} (hZ₀M : activityCentre g G Z₀ ⊆ M) (hDZ₀ : D ⊆ Z₀) :
    G.linSizeRel M (activityCentre g G D) ≤
      ∑ C ∈ components Z₀, G.linSizeRel (activityCentre g G C) (activityCentre g G (D ∩ C)) +
        3 * #(M \ activityCentre g G Z₀) + 3 * ((#(components Z₀) : ℝ) - #(components M)) := by
  classical
  have hZ : activityCentre g G Z₀ = (components Z₀).biUnion (activityCentre g G) := by
    conv_lhs => rw [← biUnion_components Z₀]
    exact activityCentre_biUnion g G _ id
  have hD : activityCentre g G D =
      (components Z₀).biUnion fun C ↦ activityCentre g G (D ∩ C) := by
    have hD : D = D ∩ (components Z₀).biUnion id := by
      rw [biUnion_components, inter_eq_left.2 hDZ₀]
    conv_lhs => rw [hD, inter_biUnion]
    exact activityCentre_biUnion g G _ _
  rw [hD, hZ]
  exact linSizeRel_le_sum_linSizeRel_sub_card_components _ M _
    (fun C hC ↦ (isConn_of_mem_components hC).cover_enlargeIter h 3)
    (fun C hC ↦ (activityCentre_mono (subset_of_mem_components hC)).trans hZ₀M) _
    fun _ _ ↦ activityCentre_mono inter_subset_right

/-- **The linear size of a polymer around `Z'₀`** (Core, the proof of `lem:activity-sum`, "The
linear size of `Z`", before the counts): for nested grids of the ratio `L ≥ 49`, a connected union
`Z` of cubes of the coarser grid `G` (a polymer of `π_{n+1}`) and a union `Z₀` of cubes of `g`
(`π_n`) with `Z'₀ ⊆ Z`, and connected sets `A y ⊆ Z₀`, `y ∈ 𝒟`, with the union `Y₀`,
`d_G(Z) ≤ ½ ∑_{y ∈ 𝒟} d_g(A y) + 3/2 #𝒟 + 9 #(Z₀ \ Y₀) + 10 m + 3 (m - 1) + 3 #σ`, where `m` is
the number
of the components of `Z₀` and `σ` the set of the cubes of `Z \ Z'₀`.  With the counts
`eq:activity-sum-counts` it gives `eq:activity-sum-geometry`
(`FluctuationGeometry.IsGridGeometry.linSize_le_of_activityCentre_subset`). -/
theorem linSize_le_sum_linSize_add_of_activityCentre_subset (h : g.side ∣ G.side)
    (hL : 49 ≤ G.side / g.side) {Z : Finset G.Idx} (hZ : IsConn Z) {Z₀ : Finset g.Idx}
    (hZ₀Z : activityCentre g G Z₀ ⊆ Z) {ι : Type*} (𝒟 : Finset ι) (A : ι → Finset g.Idx)
    (hA : ∀ y ∈ 𝒟, IsConn (A y)) (hAZ₀ : ∀ y ∈ 𝒟, A y ⊆ Z₀) :
    G.linSize Z ≤ 1 / 2 * ∑ y ∈ 𝒟, g.linSize (A y) + 3 / 2 * #𝒟 + 9 * #(Z₀ \ 𝒟.biUnion A) +
      10 * #(components Z₀) + 3 * ((#(components Z₀) : ℝ) - 1) +
      3 * #(Z \ activityCentre g G Z₀) := by
  -- `lem:contracted-geometry`(iv) for `Z` and the sets `(Z^c)'_3`
  have h4 := linSizeRel_activityCentre_le_sum_components h hZ₀Z (empty_subset Z₀)
  simp only [empty_inter, activityCentre_empty, card_components_of_isConn hZ, Nat.cast_one]
    at h4
  change G.linSize Z ≤ ∑ C ∈ components Z₀, G.linSize (activityCentre g G C) + _ + _ at h4
  -- `lem:contracted-geometry`(iii) for `l = 3`
  have h3 : ∑ C ∈ components Z₀, G.linSize (activityCentre g G C) ≤
      1 / 2 * ∑ C ∈ components Z₀, g.linSize C + 10 * #(components Z₀) := by
    rw [mul_sum, mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun C hC ↦ by
      have := linSize_activityCentre_le h hL (isConn_of_mem_components hC)
      linarith
  have hcomp := sum_linSize_components_le 𝒟 A hA hAZ₀
  linarith

/-! ### The parent cubes of neighbours -/

/-- **The grid of the parents** on the torus `ℤ / g.num ℤ` of the indices of the cubes of `g`, for
a grid `G` whose side is a multiple of that of `g`: arcs of `L = G.side / g.side` indices, `G.num`
in each direction.  Its map `cubeOf` is `parent g G` (`cubeOf_parentGrid`). -/
def parentGrid (h : g.side ∣ G.side) : CubeGrid g.num where
  side := G.side / g.side
  num := G.num
  odd_side := odd_div_side h
  side_mul_num := div_side_mul_num h

omit [NeZero n] in
/-- The cube of the grid of the parents which contains a cube of `g` is its parent. -/
@[simp]
theorem cubeOf_parentGrid (h : g.side ∣ G.side) (c : g.Idx) :
    (parentGrid h).cubeOf c = parent g G c :=
  rfl

/-- **The parent of the neighbour `c + e_μ` of a cube is the parent of `c` or the next one in the
direction `μ`** (the sibling of `cubeOf_add_unit`). -/
theorem parent_add_unit (h : g.side ∣ G.side) (c : g.Idx) (μ : Fin 4) :
    parent g G (c + unit g.num μ) = parent g G c ∨
      parent g G (c + unit g.num μ) = parent g G c + unit G.num μ :=
  (parentGrid h).cubeOf_add_unit c μ

end CubeGrid

/-! ### The cube geometry of the data on a grid -/

namespace FluctuationGeometry

open Cubes

variable {T ι 𝔊 : Type*}

section Counts

variable [Fintype 𝔊]

/-- **The first count of `eq:activity-sum-counts`**: a cube of `Z₀(𝐃, P)` outside `Y₀(𝐃)`
contains an end of a bond of `P`, so that `#(Z₀ \ Y₀) ≤ ∑_{b ∈ P} #(cubes of b)`. -/
theorem card_pairUnion_sdiff_baseUnion_le {Q : Type*} [DecidableEq Q]
    (K : FluctuationGeometry T ι 𝔊 Q) (𝒟 : Finset ι) (P : Finset T) :
    #(K.pairUnion 𝒟 P \ K.baseUnion 𝒟) ≤ ∑ b ∈ P, #(K.endCubes b) := by
  refine (card_le_card fun c hc ↦ ?_).trans card_biUnion_le
  obtain ⟨hc, hc'⟩ := mem_sdiff.1 hc
  exact (mem_union.1 hc).resolve_left hc'

/-- **The second count of `eq:activity-sum-counts`**: every component of `Z₀(𝐃, P)` contains a
component of a domain of `𝐃`, of `D^#` or of the cubes of a bond of `P`, different components
different ones. -/
theorem card_components_pairUnion_le {m : ℕ} (K : FluctuationGeometry T ι 𝔊 (Fin 4 → ZMod m))
    (𝒟 : Finset ι) (P : Finset T) :
    #(components (K.pairUnion 𝒟 P)) ≤ ∑ y ∈ 𝒟, #(components (K.domainCubes y)) +
      #(components (K.markedUnion univ)) + ∑ b ∈ P, #(components (K.endCubes b)) := by
  refine (card_components_union_le _ _).trans (add_le_add ?_ (card_components_biUnion_le _ _))
  exact (card_components_union_le _ _).trans
    (add_le_add (card_components_biUnion_le _ _) le_rfl)

end Counts

variable {n : ℕ} [NeZero n]

section Connected

variable {g : CubeGrid n} (K : FluctuationGeometry T ι 𝔊 g.Idx)

/-- **A connected cube geometry** (Core, `def:fluctuation-data` and the second fact of the proof
of `lem:fluctuation-identity`: "a domain `Y ∈ 𝐃` is connected", "every bond of `Z₀` joins two
points of one component of `Z₀`"): the cubes of every domain and the cubes of the ends of every
bond form connected unions of cubes. -/
structure IsConnected : Prop where
  /-- A domain is a connected union of cubes. -/
  isConn_domainCubes : ∀ y, Cubes.IsConn (K.domainCubes y)
  /-- The cubes of the ends of a bond form a connected union. -/
  isConn_endCubes : ∀ b, Cubes.IsConn (K.endCubes b)

variable {K}

omit [NeZero n] in
/-- A geometry with relabelled marks is connected if the geometry is: the domains and the bonds
are the same. -/
theorem IsConnected.comapMarks {𝔊' : Type*} (hK : K.IsConnected) (f : 𝔊' → 𝔊) :
    (K.comapMarks f).IsConnected :=
  ⟨hK.isConn_domainCubes, hK.isConn_endCubes⟩

end Connected

/-- **A cube geometry on a grid** (Core, `def:fluctuation-data`, `def:localisation`(iv); the
setting of `lem:activity-sum`): over the cubes of a grid `g` (the Core's `π_n`), a connected
geometry (`IsConnected`: the domains, and the cubes of the ends of a bond, form connected unions;
the Core's second fact of the proof of `lem:fluctuation-identity`, "every bond of `Z₀` joins two
points of one component of `Z₀`") whose domains (domains of `𝐃_n`) are counted once, with sizes
at least their linear sizes `d_n(Y)`, and every bond has at most two cubes, those of its two ends
(a site lies in exactly one cube, in the Core's geometry as in the model: no site lies on the
boundary of a cube).  The geometry of a step has it (`Scales.isGridGeometry_stepGeometry`);
`eq:domain-sum` follows (`IsGridGeometry.isDomainSummable`). -/
structure IsGridGeometry (g : CubeGrid n) (K : FluctuationGeometry T ι 𝔊 g.Idx) : Prop
    extends K.IsConnected where
  /-- The size of a domain is at least its linear size. -/
  linSize_domainCubes_le : ∀ y, g.linSize (K.domainCubes y) ≤ K.size y
  /-- A bond has at most two cubes, those of its ends. -/
  card_endCubes_le : ∀ b, #(K.endCubes b) ≤ 2
  /-- Distinct indices are distinct domains: `𝐃_n` is a set of domains. -/
  injective_domainCubes : Function.Injective K.domainCubes

/-- A geometry on a grid with relabelled marks is one: the domains and the bonds are the same. -/
theorem IsGridGeometry.comapMarks {𝔊' : Type*} {g : CubeGrid n}
    {K : FluctuationGeometry T ι 𝔊 g.Idx} (hK : IsGridGeometry g K) (f : 𝔊' → 𝔊) :
    IsGridGeometry g (K.comapMarks f) :=
  ⟨hK.toIsConnected.comapMarks f, hK.linSize_domainCubes_le, hK.card_endCubes_le,
    hK.injective_domainCubes⟩

namespace IsGridGeometry

variable {g : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} (hK : IsGridGeometry g K)
include hK

/-- The sizes of the domains of a geometry on a grid are nonnegative. -/
theorem size_nonneg (y : ι) : 0 ≤ K.size y :=
  (CubeGrid.linSize_nonneg _).trans (hK.linSize_domainCubes_le y)

/-- The domain geometry of a geometry on a grid has nonnegative sizes. -/
theorem nonnegSize [Fintype T] : K.toDomainGeometry.NonnegSize :=
  hK.size_nonneg

/-- The domains of a geometry on a grid are nonempty. -/
theorem domainCubes_nonempty (y : ι) : (K.domainCubes y).Nonempty :=
  (hK.isConn_domainCubes y).nonempty

/-- **`eq:domain-sum` for a geometry on a grid** (Core, `lem:cube-count`): for `κ ≥ κ_c` and every
cube `q`, the sum of `e^{-κ d(Y)}` over the domains `Y ∋ q` is at most `c_dom`.  The domains are
distinct domains of the grid, with sizes at least their linear sizes, so the sum is at most that
of `CubeGrid.sum_exp_neg_linSize_le_D7`. -/
theorem isDomainSummable [Fintype ι] {κ : ℝ} (hκ : kappaC ≤ κ) :
    K.IsDomainSummable κ PolymerGrid.D7 := by
  classical
  intro q
  have hκ0 : 0 ≤ κ := kappaC_pos.le.trans hκ
  calc ∑ y with q ∈ K.domainCubes y, Real.exp (-(κ * K.size y))
      ≤ ∑ y with q ∈ K.domainCubes y, Real.exp (-(κ * g.linSize (K.domainCubes y))) :=
        sum_le_sum fun y _ ↦ Real.exp_le_exp.2 <| neg_le_neg <|
          mul_le_mul_of_nonneg_left (hK.linSize_domainCubes_le y) hκ0
    _ = ∑ X ∈ (univ.filter fun y ↦ q ∈ K.domainCubes y).image K.domainCubes,
          Real.exp (-(κ * g.linSize X)) := by
        rw [sum_image fun _ _ _ _ h ↦ hK.injective_domainCubes h]
    _ ≤ ∑ X ∈ Cubes.domains g.num with q ∈ X, Real.exp (-(κ * g.linSize X)) :=
        sum_le_sum_of_subset_of_nonneg (fun X hX ↦ by
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hX
          exact mem_filter.2 ⟨Cubes.mem_domains.2 (hK.isConn_domainCubes y),
            (mem_filter.1 hy).2⟩) fun _ _ _ ↦ (Real.exp_pos _).le
    _ ≤ PolymerGrid.D7 := g.sum_exp_neg_linSize_le_D7 hκ q

variable [Fintype 𝔊]

/-- **`#(Z₀ \ Y₀) ≤ 2 #P`** on a grid (Core, `eq:activity-sum-counts`, which counts crudely `32` in
the place of `2`). -/
theorem card_pairUnion_sdiff_baseUnion_le (𝒟 : Finset ι) (P : Finset T) :
    #(K.pairUnion 𝒟 P \ K.baseUnion 𝒟) ≤ 2 * #P :=
  (K.card_pairUnion_sdiff_baseUnion_le 𝒟 P).trans <| by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun b _ ↦ hK.card_endCubes_le b

/-- **The components of `Z₀(𝐃, P)` are at most `#𝐃 + m_# + 2 #P`**, `m_#` the number of the
components of `D^#` (Core, `eq:activity-sum-counts`, where `D^# = ∅`). -/
theorem card_components_pairUnion_le (𝒟 : Finset ι) (P : Finset T) :
    #(components (K.pairUnion 𝒟 P)) ≤ #𝒟 + #(components (K.markedUnion univ)) + 2 * #P := by
  refine (K.card_components_pairUnion_le 𝒟 P).trans (add_le_add (add_le_add ?_ le_rfl) ?_)
  · rw [card_eq_sum_ones]
    exact sum_le_sum fun y _ ↦ (card_components_of_isConn (hK.isConn_domainCubes y)).le
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun b _ ↦ (card_components_le_card _).trans (hK.card_endCubes_le b)

/-- **The cubes of `Z₀(𝐃, P)` on a grid** (Core, the proofs of `lem:activity-sum` and
`lem:marked-activity`, "The sum"): `#(Z₀) ≤ Σ_{Y ∈ 𝐃} #(Y) + #(D^#) + #(Z₀ \ Y₀) ≤
2⁹ Σ_{Y ∈ 𝐃}(1 + d_n(Y)) + #(D^#) + 2 #P`, by `lem:cube-count` and `eq:activity-sum-counts` (the
Core: `32 #P`). -/
theorem card_pairUnion_le_add_card_markedUnion (𝒟 : Finset ι) (B : Finset T) :
    (#(K.pairUnion 𝒟 B) : ℝ) ≤
      2 ^ 9 * ∑ y ∈ 𝒟, (1 + K.size y) + #(K.markedUnion univ) + 2 * #B := by
  classical
  have h₁ : (#(K.pairUnion 𝒟 B) : ℝ) ≤
      #(K.pairUnion 𝒟 B \ K.baseUnion 𝒟) + #(K.baseUnion 𝒟) := by
    exact_mod_cast card_le_card_sdiff_add_card
  have h₂ : (#(K.pairUnion 𝒟 B \ K.baseUnion 𝒟) : ℝ) ≤ 2 * #B := by
    exact_mod_cast hK.card_pairUnion_sdiff_baseUnion_le 𝒟 B
  have h₃ : (#(K.baseUnion 𝒟) : ℝ) ≤
      ∑ y ∈ 𝒟, (#(K.domainCubes y) : ℝ) + #(K.markedUnion univ) := by
    have : #(K.baseUnion 𝒟) ≤ ∑ y ∈ 𝒟, #(K.domainCubes y) + #(K.markedUnion univ) :=
      (card_union_le (𝒟.biUnion K.domainCubes) _).trans (Nat.add_le_add_right card_biUnion_le _)
    exact_mod_cast this
  have h₄ : ∑ y ∈ 𝒟, (#(K.domainCubes y) : ℝ) ≤ 2 ^ 9 * ∑ y ∈ 𝒟, (1 + K.size y) := by
    rw [mul_sum]
    exact sum_le_sum fun y _ ↦ (CubeGrid.card_le_two_pow_nine_mul g (hK.isConn_domainCubes y)).trans
      (by gcongr; exact hK.linSize_domainCubes_le y)
  linarith

/-- **The cubes of `Z₀(𝐃, P)` on a grid**, without marked factors (Core, the proof of
`lem:activity-sum`, "The sum"): `#(Z₀) ≤ 2⁹ Σ_{Y ∈ 𝐃}(1 + d_n(Y)) + 2 #P` (the Core: `32 #P`). -/
theorem card_pairUnion_le [IsEmpty 𝔊] (𝒟 : Finset ι) (B : Finset T) :
    (#(K.pairUnion 𝒟 B) : ℝ) ≤ 2 ^ 9 * ∑ y ∈ 𝒟, (1 + K.size y) + 2 * #B := by
  simpa using hK.card_pairUnion_le_add_card_markedUnion 𝒟 B

/-- **`eq:activity-sum-geometry`** (Core, the proof of `lem:activity-sum`): for data without
marked factors on a grid `g` (the Core's `π_n`), nested in a grid `G` (`π_{n+1}`) of the ratio
`L ≥ 49`, a polymer `Z` of `G` (a connected union of its cubes) and a pair `(𝐃, P)` with
`Z'₀ ⊆ Z`, `Z₀ = Z₀(𝐃, P)`,
`d_{n+1}(Z) ≤ ½ ∑_{Y ∈ 𝐃} d_n(Y) + 15 #𝐃 + 314 #P + 3 #σ`, `σ` the set of the cubes of
`Z \ Z'₀`.  On a grid the proof gives `29/2` and `44` in the place of `15` and `314`
(`CubeGrid.linSize_le_sum_linSize_add_of_activityCentre_subset` and the counts). -/
theorem linSize_le_of_activityCentre_subset [IsEmpty 𝔊] {G : CubeGrid n} (h : g.side ∣ G.side)
    (hL : 49 ≤ G.side / g.side) {Z : Finset G.Idx} (hZ : IsConn Z) (𝒟 : Finset ι) (P : Finset T)
    (hZ₀Z : CubeGrid.activityCentre g G (K.pairUnion 𝒟 P) ⊆ Z) :
    G.linSize Z ≤ 1 / 2 * ∑ y ∈ 𝒟, K.size y + 15 * #𝒟 + 314 * #P +
      3 * #(Z \ CubeGrid.activityCentre g G (K.pairUnion 𝒟 P)) := by
  classical
  have hbase : K.baseUnion 𝒟 = 𝒟.biUnion K.domainCubes := by
    simp [baseUnion, univ_eq_empty]
  have hgeom := CubeGrid.linSize_le_sum_linSize_add_of_activityCentre_subset h hL hZ hZ₀Z 𝒟
    K.domainCubes
    (fun y _ ↦ hK.isConn_domainCubes y)
    (fun y hy ↦ (domainCubes_subset_baseUnion hy).trans (baseUnion_subset_pairUnion 𝒟 P))
  rw [← hbase] at hgeom
  have hcount₁ : (#(K.pairUnion 𝒟 P \ K.baseUnion 𝒟) : ℝ) ≤ 2 * #P := by
    exact_mod_cast hK.card_pairUnion_sdiff_baseUnion_le 𝒟 P
  have hcount₂ : (#(components (K.pairUnion 𝒟 P)) : ℝ) ≤ #𝒟 + 2 * #P := by
    have := hK.card_components_pairUnion_le 𝒟 P
    rw [univ_eq_empty, markedUnion_empty, components_empty, card_empty, add_zero] at this
    exact_mod_cast this
  have hsize : ∑ y ∈ 𝒟, g.linSize (K.domainCubes y) ≤ ∑ y ∈ 𝒟, K.size y :=
    sum_le_sum fun y _ ↦ hK.linSize_domainCubes_le y
  have h𝒟 : (0 : ℝ) ≤ #𝒟 := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  linarith

end IsGridGeometry

end FluctuationGeometry

/-! ### The geometry of a step -/

namespace Scales

variable {S : Scales} {j : ℕ} {hj : j ≤ S.k} {g : CubeGrid S.size}
  {B₀ : Finset (Fin 4 × Site (S.cellNum j))} {ι 𝔊 : Type*} {domainCubes : ι → Finset g.Idx}
  {size : ι → ℝ} {markedCubes : 𝔊 → Finset g.Idx}

/-- **A bond has at most two cubes**, the cubes of its two ends. -/
theorem card_endCubes_fluctuationGeometry_le (b : B₀) :
    #((S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes).endCubes b) ≤ 2 := by
  refine (card_le_card (t := {g.cubeOf ((S.cells j hj).centre b.1.2),
    g.cubeOf ((S.cells j hj).centre (b.1.2 + unit _ b.1.1))}) fun c hc ↦ ?_).trans card_le_two
  rcases mem_endCubes_fluctuationGeometry.1 hc with rfl | rfl <;> simp

/-- **The cubes of the ends of a bond form a connected union**, for a grid `g` whose side is a
multiple of that of the cells: the cube of the second end is that of the first end or its
neighbour in the direction of the bond (`CubeGrid.parent_add_unit`).  Geometrically
`cells.side ≤ g.side` would do; the divisibility, which holds for the grids `π_n`
(`CubeSystem.cells_side_dvd_pi`), makes the cube of a cell its parent. -/
theorem isConn_endCubes_fluctuationGeometry (hg : (S.cells j hj).side ∣ g.side) (b : B₀) :
    Cubes.IsConn ((S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes).endCubes b) := by
  have key (y : (S.cells j hj).Idx) (μ : Fin 4) : Cubes.IsConn
      {g.cubeOf ((S.cells j hj).centre y),
        g.cubeOf ((S.cells j hj).centre (y + unit (S.cells j hj).num μ))} := by
    rw [CubeGrid.cubeOf_centre_eq_parent hg, CubeGrid.cubeOf_centre_eq_parent hg]
    rcases CubeGrid.parent_add_unit hg y μ with h | h
    · rw [h, insert_eq_of_mem (mem_singleton_self _)]
      exact Cubes.isConn_singleton _
    · rw [h]
      exact Cubes.isConn_pair_add_unit _ _
  convert key b.1.2 b.1.1 using 1
  ext c
  rw [mem_endCubes_fluctuationGeometry, mem_insert, mem_singleton, @eq_comm _ c, @eq_comm _ c]
  rfl

/-- **The geometry of a grid is a cube geometry on the grid** when its domains are connected,
distinct, and their sizes are at least their linear sizes, and the side of the grid is a multiple
of that of the cells. -/
theorem isGridGeometry_fluctuationGeometry (hg : (S.cells j hj).side ∣ g.side)
    (hY : ∀ y, Cubes.IsConn (domainCubes y)) (hsize : ∀ y, g.linSize (domainCubes y) ≤ size y)
    (hinj : Function.Injective domainCubes) :
    FluctuationGeometry.IsGridGeometry g
      (S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes) :=
  ⟨⟨hY, isConn_endCubes_fluctuationGeometry hg⟩, hsize, card_endCubes_fluctuationGeometry_le, hinj⟩

variable (S j hj g B₀ markedCubes) in
/-- **The geometry of a step is a cube geometry on its grid** (Core, `lem:activity-sum`), for a
grid whose side is a multiple of that of the cells: its domains are the domains `𝐃` of the grid,
with their linear sizes. -/
theorem isGridGeometry_stepGeometry (hg : (S.cells j hj).side ∣ g.side) :
    FluctuationGeometry.IsGridGeometry g (S.stepGeometry j hj g B₀ markedCubes) := by
  rw [stepGeometry_eq_fluctuationGeometry]
  exact isGridGeometry_fluctuationGeometry hg (fun Y ↦ Cubes.mem_domains.1 Y.2) (fun _ ↦ le_rfl)
    Subtype.val_injective

end Scales

end CoreLean.WilsonLoop
