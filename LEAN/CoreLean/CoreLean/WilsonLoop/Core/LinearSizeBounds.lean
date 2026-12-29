module

public import CoreLean.WilsonLoop.Core.ContractedLayers
public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Core.LinkedClasses
public import CoreLean.WilsonLoop.Core.WallGraph
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsInCount
public import CoreLean.WilsonLoop.ForMathlib.Order.Partition.Finpartition

/-!
# The five geometric inequalities for the linear size — `lem:contracted-geometry`

Upstream's `CoreLean/ContractedGeometry.lean` and `CoreLean/ContractedCoarse.lean` prove the
inequalities of the Core's `lem:contracted-geometry` (`Continuum Limit Drafts/BALABAN_CORE.tex`)
for the infimum `CoreLean.Contracted.Grid.d` of `eq:contracted-size`, on upstream's grids of real
cubes, with families indexed by a `Fintype`.  This file states them for the linear size
`CubeGrid.linSizeRel` of our grids (`Core/LinearSize.lean`), with families indexed by a `Finset`,
together with `lem:cube-count`, and counts the components of unions of cubes.

## Main statements

* `Cubes.IsConn.subset_component`, `Cubes.IsConn.subset_of_mem_components`: a connected part of a
  union lies in one of its components.
* `Cubes.mem_components_of_forall_mem_enlarge_iff`: a component of a union is a component of every
  union with the same cubes in and next to it.
* `Cubes.card_components_biUnion_le`, `Cubes.card_components_union_le`: a union has at most as
  many components as its pieces together; `Cubes.card_components_le_card`.
* `Cubes.sum_components_sum_filter_subset`, `Cubes.sum_card_inter_components`,
  `Cubes.sum_card_sdiff_components`, `Cubes.sum_card_components`: sums and counts by components.
* `Cubes.card_filter_components_inter_biUnion_le`: `s` connected parts of a union meet at most `s`
  of its components; `Cubes.isConn_pair_add_unit`: a cube and its neighbour are connected.
* `CoreLean.Contracted.Grid.d_le_d_of_subset`, `CubeGrid.linSizeRel_anti`: `d(X; D)` is antitone
  in `D`.
* `CubeGrid.linSizeRel_le_sum_linSize_add` (`lem:contracted-geometry`(i)),
  `CubeGrid.linSizeRel_le_sum_linSizeRel_of_separated` ((ii)),
  `CubeGrid.linSizeRel_le_sum_linSizeRel_of_subset` ((iv)), `CubeGrid.card_le_linSizeRel` ((v)):
  from upstream's `contracted_i`, `contracted_ii`, `contracted_iv` and `contracted_v`.
* `CubeGrid.linSizeRel_le_sum_linSizeRel_sub_card_components`,
  `CubeGrid.card_le_linSizeRel_of_forall_components`: (iv) and (v) for unions which need not be
  connected, component by component.
* `CubeGrid.card_le_eightyOne_add_linSize`: (v) without `D`, `#(X) ≤ 81 + 324 d(X)`;
  `CubeGrid.card_le_linSizeRel_add_card_components`: `#(X) ≤ 81 #(D ∩ X) + 324 d(X; D) + 81 m`,
  `m` the number of the components of `X` which miss `D`.
* `CubeGrid.card_le_linSize`, `CubeGrid.card_le_two_pow_nine_mul`: `lem:cube-count`,
  `#X ≤ 2⁸(2 + d(X)) ≤ 2⁹(1 + d(X))`, from upstream's `CoreLean.card_le_size`.
* `Cubes.enlargeIter_biUnion`, `CubeGrid.cover_biUnion`, `CubeGrid.activityCentre_biUnion`: the
  enlargement, the cover and `Z'₀` of a union are the unions.
* `Cubes.IsConn.cover_enlargeIter`: `Z'_l` is connected (`lem:contracted-geometry`(iii)).
* `CubeGrid.cover_eq_image_K`, `CubeGrid.d_coarse_eq`: the cover and the linear size of the
  coarser grid are upstream's.
* `CubeGrid.linSize_cover_enlargeIter_le`, `CubeGrid.linSizeRel_cover_enlargeIter_le`:
  `lem:contracted-geometry`(iii) for `l` layers, absolute and relative, from
  `CoreLean.Contracted.Grid.contracted_iii_iterate_absolute` and
  `CoreLean.Contracted.Grid.contracted_iii_iterate` (`Core/ContractedLayers.lean`).
* `CubeGrid.linSize_activityCentre_le`, `CubeGrid.linSizeRel_activityCentre_activityCentre_le`:
  (iii) for `l = 3` at `L ≥ 49`, `d'(Z'_3) ≤ ½ d(Z) + 10` and `d'(Z'_3; D'_3) ≤ ⅔ d(Z; D)`.

## Implementation notes

* `Z'_l`, the smallest union of cubes of the coarser grid `G` which contains `Z^{∼l}`, is
  `CubeGrid.cover g G (Cubes.enlargeIter l Z)` for nested grids (`CubeGrid.cover_subset_iff`):
  `Z'_1` is `CubeGrid.meet g G Z`, and `Z'_3` is `CubeGrid.activityCentre g G Z`.
* The ratio `L` of the sides of nested grids is odd (`CubeGrid.odd_div_side`), so the grids of
  upstream's `CoreLean.Contracted.Grid.coarse` with `L = 2h + 1` cover all of them
  (`CubeGrid.meet_eq_prime`).

## References

* Core, `lem:contracted-geometry`(i)–(v), `lem:cube-count`, `def:localisation`(i)–(iii), the
  proofs of `lem:activity-sum` ("The linear size of `Z`") and of `lem:marked-activity`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open SimpleGraph

/-! ### Components of unions of cubes -/

namespace Cubes

variable {m : ℕ} {X Y C : Finset (Fin 4 → ZMod m)} {c : Fin 4 → ZMod m}

/-- **A connected part of a union lies in the component of each of its cubes.** -/
theorem IsConn.subset_component (hY : IsConn Y) (hYX : Y ⊆ X) (hc : c ∈ Y) :
    Y ⊆ component X c := by
  rw [component_eq_part_componentsIn]
  exact subset_part_componentsIn_of_connected hY hYX hc

/-- **A connected part of a union lies in each component which it meets.** -/
theorem IsConn.subset_of_mem_components (hY : IsConn Y) (hYX : Y ⊆ X) (hC : C ∈ components X)
    (hYC : (Y ∩ C).Nonempty) : Y ⊆ C := by
  obtain ⟨c, hc⟩ := hYC
  obtain ⟨hcY, hcC⟩ := mem_inter.1 hc
  obtain ⟨d, -, rfl⟩ := mem_components.1 hC
  rw [← component_eq_of_mem hcC]
  exact hY.subset_component hYX hcY

/-- The components of a union are nonempty. -/
theorem nonempty_of_mem_components (hC : C ∈ components X) : C.Nonempty := by
  obtain ⟨d, hd, rfl⟩ := mem_components.1 hC
  exact ⟨d, self_mem_component hd⟩

/-- The components of a union lie in it. -/
theorem subset_of_mem_components (hC : C ∈ components X) : C ⊆ X := by
  obtain ⟨d, -, rfl⟩ := mem_components.1 hC
  exact component_subset X d

/-- **A component of a union of cubes is a component of every union with the same cubes in and next
to it.** -/
theorem mem_components_of_forall_mem_enlarge_iff [NeZero m] {X Z Z' : Finset (Fin 4 → ZMod m)}
    (hX : X ∈ components Z) (h : ∀ c ∈ enlarge X, c ∈ Z ↔ c ∈ Z') : X ∈ components Z' := by
  obtain ⟨c, hc⟩ := nonempty_of_mem_components hX
  have hXZ' : X ⊆ Z' := fun d hd ↦
    (h d (subset_enlarge X hd)).1 (subset_of_mem_components hX hd)
  refine mem_components.2 ⟨c, hXZ' hc, Subset.antisymm (fun b hb ↦ ?_)
    ((isConn_of_mem_components hX).subset_component hXZ' hc)⟩
  refine (linked_iff_reachableIn.1 (mem_component.1 hb).2).mem_of_closed (t := (X : Set _)) hc
    fun u hu v hv huv ↦ ?_
  have hvZ : v ∈ Z := (h v (mem_enlarge.2 ⟨u, hu, touch_of_adj huv⟩)).2 hv
  obtain ⟨d, -, rfl⟩ := mem_components.1 hX
  obtain ⟨huZ, hdu⟩ := mem_component.1 (mem_coe.1 hu)
  exact mem_coe.2 (mem_component.2 ⟨hvZ, linked_iff_reachableIn.2
    ((linked_iff_reachableIn.1 hdu).trans (huv.reachableIn huZ hvZ))⟩)

/-- The empty union has no components. -/
@[simp]
theorem components_empty : components (∅ : Finset (Fin 4 → ZMod m)) = ∅ := by
  classical
  simp [components]

/-- **A union has at most as many components as its pieces together** (Core, the proof of
`lem:activity-sum`, `eq:activity-sum-counts`). -/
theorem card_components_biUnion_le {ι : Type*} (I : Finset ι) (A : ι → Finset (Fin 4 → ZMod m)) :
    #(components (I.biUnion A)) ≤ ∑ i ∈ I, #(components (A i)) := by
  simp only [components_eq_parts_componentsIn]
  exact card_parts_componentsIn_biUnion_le I A

/-- `X ∪ Y` has at most as many components as `X` and `Y` together. -/
theorem card_components_union_le (X Y : Finset (Fin 4 → ZMod m)) :
    #(components (X ∪ Y)) ≤ #(components X) + #(components Y) := by
  simp only [components_eq_parts_componentsIn]
  exact card_parts_componentsIn_union_le X Y

/-- A union has at most as many components as cubes. -/
theorem card_components_le_card (X : Finset (Fin 4 → ZMod m)) : #(components X) ≤ #X := by
  rw [components_eq_parts_componentsIn]
  exact Finpartition.card_parts_le_card _

/-- A connected union has one component. -/
theorem card_components_of_isConn [NeZero m] (hX : IsConn X) : #(components X) = 1 := by
  rw [components_eq_singleton hX, card_singleton]

/-- The number of components of a union of cubes is that of the connected components of the
graph of its walls (upstream's `n_D` in `CoreLean.Contracted.Grid.contracted_i`). -/
theorem card_components_eq_natCard (X : Finset (Fin 4 → ZMod m)) :
    #(components X) =
      Nat.card ((wallGraph (ZMod m)).induce (X : Set (Fin 4 → ZMod m))).ConnectedComponent := by
  rw [components_eq_parts_componentsIn, natCard_connectedComponent_induce]

/-- `(⋃_i X_i)^{∼k} = ⋃_i X_i^{∼k}` (the sibling of `Cubes.enlargeIter_union`). -/
theorem enlargeIter_biUnion [NeZero m] {ι : Type*} (k : ℕ) (s : Finset ι)
    (X : ι → Finset (Fin 4 → ZMod m)) :
    enlargeIter k (s.biUnion X) = s.biUnion fun i ↦ enlargeIter k (X i) := by
  ext c'
  simp only [mem_enlargeIter, mem_biUnion]
  exact ⟨fun ⟨c, ⟨i, hi, hc⟩, hcc'⟩ ↦ ⟨i, hi, c, hc, hcc'⟩,
    fun ⟨i, hi, c, hc, hcc'⟩ ↦ ⟨c, ⟨i, hi, hc⟩, hcc'⟩⟩

/-- `∅^{∼k} = ∅`. -/
@[simp]
theorem enlargeIter_empty [NeZero m] (k : ℕ) : enlargeIter k (∅ : Finset (Fin 4 → ZMod m)) = ∅ :=
  Function.iterate_fixed enlarge_empty k

/-! ### Sums over the components -/

/-- **A sum over connected parts of a union, by components**: if the sets `A y`, `y ∈ 𝒟`, are
connected parts of `X`, each lies in exactly one component of `X`, so that the sum of `f` over `𝒟`
is the sum over the components `C` of `X` of the sums over the `y` with `A y ⊆ C`. -/
theorem sum_components_sum_filter_subset {ι M : Type*} [AddCommMonoid M]
    (X : Finset (Fin 4 → ZMod m)) (𝒟 : Finset ι) (A : ι → Finset (Fin 4 → ZMod m))
    (hA : ∀ y ∈ 𝒟, IsConn (A y)) (hAX : ∀ y ∈ 𝒟, A y ⊆ X) (f : ι → M) :
    ∑ C ∈ components X, ∑ y ∈ 𝒟 with A y ⊆ C, f y = ∑ y ∈ 𝒟, f y := by
  classical
  rw [← sum_biUnion]
  · congr 1
    ext y
    simp only [mem_biUnion, mem_filter]
    refine ⟨fun ⟨_, _, hy, _⟩ ↦ hy, fun hy ↦ ?_⟩
    obtain ⟨c, hc⟩ := (hA y hy).nonempty
    exact ⟨component X c, mem_components.2 ⟨c, hAX y hy hc, rfl⟩, hy,
      (hA y hy).subset_component (hAX y hy) hc⟩
  · intro C hC C' hC' hCC'
    refine disjoint_filter.2 fun y hy hyC hyC' ↦ ?_
    obtain ⟨c, hc⟩ := (hA y hy).nonempty
    exact disjoint_left.1 (disjoint_of_mem_components hC hC' hCC') (hyC hc) (hyC' hc)

/-- **The cubes of a set, by the components of a union**: `∑_C #(S ∩ C) = #(S ∩ X)` over the
components `C` of `X`. -/
theorem sum_card_inter_components (X S : Finset (Fin 4 → ZMod m)) :
    ∑ C ∈ components X, #(S ∩ C) = #(S ∩ X) := by
  rw [components_eq_parts_componentsIn, Finpartition.sum_card_inter]

/-- `∑_C #(C \ T) = #(X \ T)` over the components `C` of `X`. -/
theorem sum_card_sdiff_components (X T : Finset (Fin 4 → ZMod m)) :
    ∑ C ∈ components X, #(C \ T) = #(X \ T) := by
  rw [components_eq_parts_componentsIn, Finpartition.sum_card_sdiff]

/-- The cubes of a union are those of its components. -/
theorem sum_card_components (X : Finset (Fin 4 → ZMod m)) :
    ∑ C ∈ components X, #C = #X := by
  rw [components_eq_parts_componentsIn, Finpartition.sum_card_parts]

/-- **`s` connected parts of a union meet at most `s` of its components**: each lies in a single
component (`IsConn.subset_of_mem_components`). -/
theorem card_filter_components_inter_biUnion_le {ι : Type*} (s : Finset ι)
    {A : ι → Finset (Fin 4 → ZMod m)} (hA : ∀ i ∈ s, IsConn (A i)) (hAX : ∀ i ∈ s, A i ⊆ X) :
    #{C ∈ components X | (C ∩ s.biUnion A).Nonempty} ≤ #s := by
  classical
  calc #{C ∈ components X | (C ∩ s.biUnion A).Nonempty}
      ≤ #(s.biUnion fun i ↦ {C ∈ components X | (A i ∩ C).Nonempty}) := by
        refine card_le_card fun C hC ↦ ?_
        obtain ⟨hC, c, hc⟩ := mem_filter.1 hC
        obtain ⟨hcC, i, hi, hci⟩ := by simpa only [mem_inter, mem_biUnion] using hc
        exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨hC, c, mem_inter.2 ⟨hci, hcC⟩⟩⟩
    _ ≤ ∑ i ∈ s, #{C ∈ components X | (A i ∩ C).Nonempty} := card_biUnion_le
    _ ≤ ∑ _i ∈ s, 1 := sum_le_sum fun i hi ↦ card_le_one.2 fun C hC C' hC' ↦ by
        obtain ⟨hC, hiC⟩ := mem_filter.1 hC
        obtain ⟨hC', hiC'⟩ := mem_filter.1 hC'
        by_contra hne
        obtain ⟨c, hc⟩ := (hA i hi).nonempty
        exact disjoint_left.1 (disjoint_of_mem_components hC hC' hne)
          ((hA i hi).subset_of_mem_components (hAX i hi) hC hiC hc)
          ((hA i hi).subset_of_mem_components (hAX i hi) hC' hiC' hc)
    _ = #s := by rw [sum_const, smul_eq_mul, mul_one]

/-- **A cube and its neighbour in a direction form a connected union.** -/
theorem isConn_pair_add_unit (c : Fin 4 → ZMod m) (μ : Fin 4) : IsConn {c, c + unit m μ} := by
  by_cases h : c + unit m μ = c
  · rw [h, insert_eq_of_mem (mem_singleton_self c)]
    exact isConn_singleton c
  · unfold IsConn
    rw [coe_pair]
    exact SimpleGraph.induce_pair_connected_of_adj (wallGraph_adj_add_unit h)

end Cubes

/-! ### The linear size is antitone in `D` -/

section Antitone

open Contracted Contracted.Grid in
/-- **An admissible family for `D` is admissible for every `D' ⊇ D` within `X`**
(`eq:contracted-size`): it meets every cube of `X`, so the cubes of `D'` join its union
(`CoreLean.Contracted.isPreconnected_hub`). -/
theorem _root_.CoreLean.Contracted.Grid.Adm.mono {g : Contracted.Grid} {X D D' : Finset g.Idx}
    {S : Finset Contracted.Seg} (h : g.Adm X D S) (hD : D ⊆ D') (hD'X : D' ⊆ X) :
    g.Adm X D' S := by
  refine ⟨h.1, h.2.1, ?_⟩
  have := isPreconnected_hub h.2.2 D' g.cube (fun c _ ↦ isPreconnected_cube c) fun c hc ↦ by
    obtain ⟨σ, hσ, x, hxσ, hxc⟩ := h.2.1 c (hD'X hc)
    exact ⟨x, hxc, Or.inl (Set.mem_biUnion hσ hxσ)⟩
  rwa [Set.union_assoc, ← Grid.cubes, Set.union_eq_right.2 (cubes_mono hD)] at this

open Contracted.Grid in
/-- **The linear size `d(X; D)` of `eq:contracted-size` decreases as `D ⊆ X` grows**, for a
connected `X`: every family admissible for `D` is admissible for `D' ⊇ D` (`Adm.mono`), and its
length outside `D'` is at most that outside `D` (`CoreLean.Contracted.lenOut_anti`). -/
theorem _root_.CoreLean.Contracted.Grid.d_le_d_of_subset {g : Contracted.Grid}
    {X D D' : Finset g.Idx} (hX : ((wallGraph (ZMod g.n)).induce (X : Set g.Idx)).Connected)
    (hD : D ⊆ D') (hD'X : D' ⊆ X) : g.d X D' ≤ g.d X D := by
  refine le_of_mul_le_mul_left (le_a_mul_d (exists_adm hX (hD.trans hD'X)) fun S hS ↦ ?_) g.ha
  exact (a_mul_d_le (hS.mono hD hD'X)).trans
    (sum_le_sum fun σ _ ↦ Contracted.lenOut_anti (cubes_mono hD) σ)

end Antitone

/-! ### The inequalities (i), (ii) and (iv) -/

namespace CubeGrid

open Cubes

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- `d(X; D ∩ X) = d(X; D)`: the linear size relative to `D` sees only the cubes of `D` in `X`. -/
@[simp]
theorem linSizeRel_inter_right_self (X D : Finset g.Idx) :
    g.linSizeRel X (D ∩ X) = g.linSizeRel X D :=
  sum_congr rfl fun C hC ↦ by rw [inter_assoc, inter_eq_right.2 (subset_of_mem_components hC)]

/-- `d(X; ∅) = d(X)`. -/
@[simp]
theorem linSizeRel_empty_right (X : Finset g.Idx) : g.linSizeRel X ∅ = g.linSize X :=
  rfl

/-- **`lem:contracted-geometry`(i)**: for a connected union `Y₀` of cubes, a finite family `𝒴` of
connected unions of cubes and a union `D` of cubes, `D` with `n_D` components, such that
`Y₀ = ⋃_{Y ∈ 𝒴} Y ∪ D`, `d(Y₀; D) ≤ ∑_{Y ∈ 𝒴} d(Y) + 3(#𝒴 + n_D - 1)`.  From upstream's
`CoreLean.Contracted.Grid.contracted_i`. -/
theorem linSizeRel_le_sum_linSize_add {Y₀ D : Finset g.Idx} (hY₀ : IsConn Y₀)
    (𝒴 : Finset (Finset g.Idx)) (h𝒴 : ∀ Y ∈ 𝒴, IsConn Y) (hcov : Y₀ = 𝒴.biUnion id ∪ D) :
    g.linSizeRel Y₀ D ≤
      ∑ Y ∈ 𝒴, g.linSize Y + 3 * ((#𝒴 : ℝ) + #(components D) - 1) := by
  have hDY₀ : D ⊆ Y₀ := hcov ▸ subset_union_right
  have h := Contracted.Grid.contracted_i (g := g.toContracted) hY₀ 𝒴
    (fun Y hY ↦ ⟨h𝒴 Y hY, hcov ▸ (subset_biUnion_of_mem id hY).trans subset_union_left⟩) D hcov
  rw [linSizeRel_of_isConn hY₀, inter_eq_left.2 hDY₀, card_components_eq_natCard]
  rw [sum_congr rfl fun Y hY ↦ linSize_of_isConn (h𝒴 Y hY)]
  linarith

/-- **`lem:contracted-geometry`(ii)**: for a connected union `Z` of cubes, connected unions
`Y_i ⊆ Z`, `i ∈ s`, of which no two have a cube in common or contain two cubes which share a wall
(they are pairwise separated in the graph of the walls), and a union `D ⊆ ⋃_i Y_i` of cubes,
`d(Z; D) ≤ ∑_i d(Y_i; D ∩ Y_i) + 18 #(Z \ ⋃_i Y_i)`.  From upstream's
`CoreLean.Contracted.Grid.contracted_ii`. -/
theorem linSizeRel_le_sum_linSizeRel_of_separated {ι : Type*} (s : Finset ι) {Z : Finset g.Idx}
    (hZ : IsConn Z) (Y : ι → Finset g.Idx) (hY : ∀ i ∈ s, IsConn (Y i)) (hYZ : ∀ i ∈ s, Y i ⊆ Z)
    (hsep : (s : Set ι).Pairwise fun i j ↦
      (wallGraph (ZMod g.num)).Separated (Y i : Set g.Idx) (Y j))
    {D : Finset g.Idx} (hD : D ⊆ s.biUnion Y) :
    g.linSizeRel Z D ≤ ∑ i ∈ s, g.linSizeRel (Y i) (D ∩ Y i) + 18 * #(Z \ s.biUnion Y) := by
  classical
  have hUZ : s.biUnion Y ⊆ Z := biUnion_subset.2 hYZ
  have h := Contracted.Grid.contracted_ii (g := g.toContracted) (ι := s) hZ (fun i ↦ Y i)
    (fun i ↦ hY i i.2) (fun i ↦ hYZ i i.2)
    (fun i j hij c hc c' hc' ↦ hsep i.2 j.2 (Subtype.coe_ne_coe.2 hij) c hc c' hc') D
    (by rwa [univ_eq_attach, attach_biUnion])
  rw [univ_eq_attach, attach_biUnion, sum_attach s fun i ↦ g.toContracted.d (Y i) (D ∩ Y i)] at h
  rw [linSizeRel_of_isConn hZ, inter_eq_left.2 (hD.trans hUZ)]
  refine h.trans_eq ?_
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [linSizeRel_of_isConn (hY i hi), inter_assoc, inter_self]

/-- **`lem:contracted-geometry`(iv)**: for a connected union `Z` of cubes, connected unions
`Z_i ⊆ Z`, `i ∈ s`, and unions `D_i ⊆ Z_i` of cubes, possibly empty, with `Z₀ = ⋃_i Z_i` and
`D = ⋃_i D_i`, `d(Z; D) ≤ ∑_i d(Z_i; D_i) + 3 #(Z \ Z₀) + 3(#s - 1)`.  The Core states it for
the grid `π^{LM}_k` and `s ≠ ∅`; it holds on every grid and for every `s`.  From upstream's
`CoreLean.Contracted.Grid.contracted_iv`. -/
theorem linSizeRel_le_sum_linSizeRel_of_subset {ι : Type*} (s : Finset ι) {Z : Finset g.Idx}
    (hZ : IsConn Z) (Zi : ι → Finset g.Idx) (hZi : ∀ i ∈ s, IsConn (Zi i))
    (hZiZ : ∀ i ∈ s, Zi i ⊆ Z) (Di : ι → Finset g.Idx) (hDi : ∀ i ∈ s, Di i ⊆ Zi i) :
    g.linSizeRel Z (s.biUnion Di) ≤
      ∑ i ∈ s, g.linSizeRel (Zi i) (Di i) + 3 * #(Z \ s.biUnion Zi) + 3 * ((#s : ℝ) - 1) := by
  classical
  have h := Contracted.Grid.contracted_iv (g := g.toContracted) (ι := s) hZ (fun i ↦ Zi i)
    (fun i ↦ hZi i i.2) (fun i ↦ hZiZ i i.2) (fun i ↦ Di i) (fun i ↦ hDi i i.2)
  have hcard : ((univ.filter fun i : s ↦ Di i = ∅).card : ℝ) +
      (univ.filter fun i : s ↦ (Di i).Nonempty).card = #s := by
    have := card_filter_add_card_filter_not (s := (univ : Finset s)) fun i ↦ Di i = ∅
    simp only [← nonempty_iff_ne_empty, card_univ, Fintype.card_coe] at this
    exact_mod_cast this
  rw [hcard, univ_eq_attach, attach_biUnion, attach_biUnion,
    sum_attach s fun i ↦ g.toContracted.d (Zi i) (Di i)] at h
  rw [linSizeRel_of_isConn hZ, inter_eq_left.2 (biUnion_subset.2 fun i hi ↦ (hDi i hi).trans
    (hZiZ i hi))]
  refine h.trans_eq ?_
  congr 2
  refine sum_congr rfl fun i hi ↦ ?_
  rw [linSizeRel_of_isConn (hZi i hi), inter_eq_left.2 (hDi i hi)]

/-- **`lem:contracted-geometry`(iv) for a union `Z` which need not be connected**: for connected
unions `Z_i ⊆ Z`, `i ∈ s`, and unions `D_i ⊆ Z_i` of cubes,
`d(Z; ⋃_i D_i) ≤ ∑_i d(Z_i; D_i) + 3 #(Z \ ⋃_i Z_i) + 3 (#s - m)`, `m` the number of the
components of `Z`: (iv) for each component `Zᵏ` and the `Z_i` in it, each `Z_i` lying in one
component.  For a connected `Z` it is (iv) (`linSizeRel_le_sum_linSizeRel_of_subset`). -/
theorem linSizeRel_le_sum_linSizeRel_sub_card_components {ι : Type*} (s : Finset ι)
    (Z : Finset g.Idx) (Zi : ι → Finset g.Idx) (hZi : ∀ i ∈ s, IsConn (Zi i))
    (hZiZ : ∀ i ∈ s, Zi i ⊆ Z) (Di : ι → Finset g.Idx) (hDi : ∀ i ∈ s, Di i ⊆ Zi i) :
    g.linSizeRel Z (s.biUnion Di) ≤ ∑ i ∈ s, g.linSizeRel (Zi i) (Di i) +
      3 * #(Z \ s.biUnion Zi) + 3 * ((#s : ℝ) - #(components Z)) := by
  classical
  -- a set `Z_i` which meets a component `C` lies in it
  have hmem : ∀ C ∈ components Z, ∀ i ∈ s, ∀ c ∈ Zi i, c ∈ C → Zi i ⊆ C :=
    fun C hC i hi c hc hcC ↦
      (hZi i hi).subset_of_mem_components (hZiZ i hi) hC ⟨c, mem_inter.2 ⟨hc, hcC⟩⟩
  have hD : ∀ C ∈ components Z, s.biUnion Di ∩ C = {i ∈ s | Zi i ⊆ C}.biUnion Di := by
    intro C hC
    ext c
    simp only [mem_inter, mem_biUnion, mem_filter]
    exact ⟨fun ⟨⟨i, hi, hc⟩, hcC⟩ ↦ ⟨i, ⟨hi, hmem C hC i hi c (hDi i hi hc) hcC⟩, hc⟩,
      fun ⟨i, ⟨hi, hiC⟩, hc⟩ ↦ ⟨⟨i, hi, hc⟩, hiC (hDi i hi hc)⟩⟩
  -- (iv) for each component
  have hC : ∀ C ∈ components Z, g.toContracted.d C (s.biUnion Di ∩ C) ≤
      ∑ i ∈ s with Zi i ⊆ C, g.linSizeRel (Zi i) (Di i) + 3 * #(C \ s.biUnion Zi) +
        3 * ((#{i ∈ s | Zi i ⊆ C} : ℝ) - 1) := by
    intro C hC
    have h := linSizeRel_le_sum_linSizeRel_of_subset _ (isConn_of_mem_components hC) Zi
      (fun i hi ↦ hZi i (mem_filter.1 hi).1) (fun i hi ↦ (mem_filter.1 hi).2) Di
      (fun i hi ↦ hDi i (mem_filter.1 hi).1)
    rw [linSizeRel_of_isConn (isConn_of_mem_components hC), ← hD C hC, inter_assoc,
      inter_self] at h
    have hout : (#(C \ {i ∈ s | Zi i ⊆ C}.biUnion Zi) : ℝ) ≤ #(C \ s.biUnion Zi) := by
      refine Nat.cast_le.2 (card_le_card fun c hc ↦ ?_)
      simp only [mem_sdiff, mem_biUnion, mem_filter, not_exists, not_and] at hc ⊢
      exact ⟨hc.1, fun i hi hci ↦ hc.2 i ⟨hi, hmem C hC i hi c hci hc.1⟩ hci⟩
    linarith
  have hsum := sum_components_sum_filter_subset Z s Zi hZi hZiZ
    fun i ↦ g.linSizeRel (Zi i) (Di i)
  have hout := sum_card_sdiff_components Z (s.biUnion Zi)
  have hcard := sum_components_sum_filter_subset Z s Zi hZi hZiZ fun _ ↦ (1 : ℝ)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcard
  calc g.linSizeRel Z (s.biUnion Di)
      ≤ ∑ C ∈ components Z, (∑ i ∈ s with Zi i ⊆ C, g.linSizeRel (Zi i) (Di i) +
          3 * #(C \ s.biUnion Zi) + 3 * ((#{i ∈ s | Zi i ⊆ C} : ℝ) - 1)) := sum_le_sum hC
    _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, hsum, hcard, sum_const,
          nsmul_eq_mul, mul_one]
        rw [← Nat.cast_sum, hout]

/-! ### The cubes of a domain -/

variable (g) in
/-- **`lem:cube-count`**, `eq:cube-count`, for the grids of the model: a connected union `X` of
cubes has `#X ≤ 2⁸(2 + d(X))`.  From upstream's `CoreLean.card_le_size`. -/
theorem card_le_linSize {X : Finset g.Idx} (hX : IsConn X) :
    (#X : ℝ) ≤ 2 ^ 8 * (2 + g.linSize X) := by
  rw [linSize_eq_size g hX]
  exact card_le_size (by exact_mod_cast g.side_pos) hX

variable (g) in
/-- **`lem:cube-count`**, the second form: `#X ≤ 2⁹(1 + d(X))` for a connected union `X`. -/
theorem card_le_two_pow_nine_mul {X : Finset g.Idx} (hX : IsConn X) :
    (#X : ℝ) ≤ 2 ^ 9 * (1 + g.linSize X) := by
  have := card_le_linSize g hX
  have := linSize_nonneg (g := g) X
  linarith

/-- **`lem:contracted-geometry`(v)**: for a connected union `X` of cubes and a nonempty union
`D ⊆ X` of cubes, `#(X) ≤ 81 #(D) + 324 d(X; D)`.  From upstream's
`CoreLean.Contracted.Grid.contracted_v`. -/
theorem card_le_linSizeRel {X D : Finset g.Idx} (hX : IsConn X) (hDX : D ⊆ X)
    (hD : D.Nonempty) : (#X : ℝ) ≤ 81 * #D + 324 * g.linSizeRel X D := by
  rw [linSizeRel_of_isConn hX, inter_eq_left.2 hDX]
  exact Contracted.Grid.contracted_v (g := g.toContracted) hX hDX hD

/-- **The linear size relative to `D` is antitone in `D`**: `d(X; D') ≤ d(X; D)` for `D ⊆ D'`,
on each component of `X` (`CoreLean.Contracted.Grid.d_le_d_of_subset`). -/
theorem linSizeRel_anti (X : Finset g.Idx) {D D' : Finset g.Idx} (h : D ⊆ D') :
    g.linSizeRel X D' ≤ g.linSizeRel X D :=
  sum_le_sum fun _ hC ↦ Contracted.Grid.d_le_d_of_subset (isConn_of_mem_components hC)
    (inter_subset_inter h subset_rfl) inter_subset_right

/-- `d(X; D) ≤ d(X)`. -/
theorem linSizeRel_le_linSize (X D : Finset g.Idx) : g.linSizeRel X D ≤ g.linSize X :=
  linSizeRel_anti X (empty_subset D)

/-- **`lem:contracted-geometry`(v) without `D`**: a connected union `X` of cubes has
`#(X) ≤ 81 + 324 d(X)`, by (v) for a single cube `c` of `X` and `d(X; {c}) ≤ d(X)`. -/
theorem card_le_eightyOne_add_linSize {X : Finset g.Idx} (hX : IsConn X) :
    (#X : ℝ) ≤ 81 + 324 * g.linSize X := by
  obtain ⟨c, hc⟩ := hX.nonempty
  have h := card_le_linSizeRel hX (singleton_subset_iff.2 hc) (singleton_nonempty c)
  have h' := linSizeRel_le_linSize (g := g) X {c}
  rw [card_singleton, Nat.cast_one] at h
  linarith

/-- **`lem:contracted-geometry`(v) component by component**: for any union `X` of cubes and any
`D`, `#(X) ≤ 81 #(D ∩ X) + 324 d(X; D) + 81 m`, `m` the number of the components of `X` which
miss `D`: (v) on each component which meets `D` (Core, the proof of `lem:marked-activity`, "The
sum"), and `#(C) ≤ 81 + 324 d(C)` on the others (`card_le_eightyOne_add_linSize`). -/
theorem card_le_linSizeRel_add_card_components (X D : Finset g.Idx) :
    (#X : ℝ) ≤ 81 * #(D ∩ X) + 324 * g.linSizeRel X D +
      81 * #{C ∈ components X | Disjoint C D} := by
  rw [← sum_card_components X, ← sum_card_inter_components X D, linSizeRel, card_filter,
    Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun C hC ↦ ?_
  have hCc := isConn_of_mem_components hC
  by_cases hCD : Disjoint C D
  · have h := card_le_eightyOne_add_linSize hCc
    rw [linSize_of_isConn hCc] at h
    rw [disjoint_iff_inter_eq_empty.1 hCD.symm, ite_eq_left hCD, card_empty, Nat.cast_zero,
      Nat.cast_one]
    linarith
  · have h := card_le_linSizeRel hCc inter_subset_right
      (inter_comm C D ▸ not_disjoint_iff_nonempty_inter.1 hCD)
    rw [linSizeRel_of_isConn hCc, inter_assoc, inter_self] at h
    rw [ite_eq_right hCD, Nat.cast_zero, mul_zero, add_zero]
    exact h

/-- **`lem:contracted-geometry`(v) for a union `X` every component of which meets `D`**:
`#(X) ≤ 81 #(D ∩ X) + 324 d(X; D)`, (v) for each component (Core, the proof of
`lem:marked-activity`, "The sum": "applied to each component `Mⁱ` of `M`, which contains cubes of
`D'`"). -/
theorem card_le_linSizeRel_of_forall_components {X D : Finset g.Idx}
    (hD : ∀ C ∈ components X, (C ∩ D).Nonempty) :
    (#X : ℝ) ≤ 81 * #(D ∩ X) + 324 * g.linSizeRel X D := by
  have h := card_le_linSizeRel_add_card_components (g := g) X D
  rwa [filter_false_of_mem fun C hC ↦ not_disjoint_iff_nonempty_inter.2 (hD C hC), card_empty,
    Nat.cast_zero, mul_zero, add_zero] at h

/-! ### `Z'_l` and the inequality (iii) -/

omit [NeZero n] in
variable (g G) in
/-- The cover of a union is the union of the covers (the sibling of `CubeGrid.cover_union`). -/
theorem cover_biUnion {ι : Type*} (s : Finset ι) (X : ι → Finset g.Idx) :
    cover g G (s.biUnion X) = s.biUnion fun i ↦ cover g G (X i) :=
  biUnion_image

variable (g G) in
/-- **`(⋃_i Z_i)'₀ = ⋃_i (Z_i)'₀`** (the sibling of `CubeGrid.activityCentre_union`). -/
theorem activityCentre_biUnion {ι : Type*} (s : Finset ι) (X : ι → Finset g.Idx) :
    activityCentre g G (s.biUnion X) = s.biUnion fun i ↦ activityCentre g G (X i) := by
  rw [activityCentre, enlargeIter_biUnion, cover_biUnion]
  rfl

variable (g G) in
/-- `∅' = ∅`. -/
@[simp]
theorem activityCentre_empty : activityCentre g G ∅ = ∅ := by
  simp [activityCentre, cover]

/-- **`Z'_l` is connected** for a connected `Z` (Core, `lem:contracted-geometry`(iii)): `Z^{∼l}`
is connected, and the cover of a connected union is connected. -/
theorem _root_.CoreLean.WilsonLoop.Cubes.IsConn.cover_enlargeIter {Z : Finset g.Idx}
    (hZ : IsConn Z) (h : g.side ∣ G.side) (l : ℕ) :
    IsConn (CubeGrid.cover g G (enlargeIter l Z)) :=
  CubeGrid.IsConn.cover h (hZ.enlargeIter l)

/-- **The cover is the image under upstream's `K`**: for nested grids, the cover in `G` of a union
`Y` of cubes of `g` is `Y.image K` (the sibling of `CubeGrid.meet_eq_prime`). -/
theorem cover_eq_image_K (h : g.side ∣ G.side) {hh : ℕ}
    (hn : (Cubes.idxGrid g.num).n = (2 * hh + 1) * G.num) (Y : Finset g.Idx) :
    cover g G Y = Y.image (Contracted.Grid.K hn) :=
  image_congr fun c _ ↦ parent_eq_K h hn c

/-- Upstream's coarse grid `CoreLean.Contracted.Grid.coarse` of `g`, of the ratio
`2h + 1 = G.side / g.side`, has the linear size of `G`. -/
theorem d_coarse_eq (h : g.side ∣ G.side) {hh : ℕ} (hs : 2 * hh + 1 = G.side / g.side)
    (hn : g.toContracted.n = (2 * hh + 1) * G.num) (A B : Finset G.Idx) :
    (Contracted.Grid.coarse g.toContracted hh G.num hn).d A B = G.toContracted.d A B :=
  Contracted.Grid.d_congr_grid (by rw [← side_mul_div_side h, ← hs]; push_cast; ring) A B

/-- **`lem:contracted-geometry`(iii) for `l` layers, the absolute form**: for nested grids of the
ratio `L = G.side / g.side`, an integer `l` with `2l < L`, and a connected union `Z` of cubes of
`g`, the union `Z'_l` of the cubes of `G` which contain a cube of `Z^{∼l}` satisfies
`L d_G(Z'_l) ≤ (1 + 324 l / L) d_g(Z) + 162 l`.  The Core states it for `1 ≤ l`; it holds for
`l = 0` as well.  From `CoreLean.Contracted.Grid.contracted_iii_iterate_absolute`. -/
theorem linSize_cover_enlargeIter_le (h : g.side ∣ G.side) {l : ℕ}
    (hlL : 2 * l < G.side / g.side) {Z : Finset g.Idx} (hZ : IsConn Z) :
    ((G.side / g.side : ℕ) : ℝ) * G.linSize (cover g G (enlargeIter l Z)) ≤
      (1 + 324 * l / ((G.side / g.side : ℕ) : ℝ)) * g.linSize Z + 162 * l := by
  set hh := (G.side / g.side - 1) / 2
  have hs : 2 * hh + 1 = G.side / g.side := two_mul_half_add_one h
  have hn : g.toContracted.n = (2 * hh + 1) * G.num := num_eq_of_two_mul_add_one hs h
  rw [linSize_of_isConn (IsConn.cover h (hZ.enlargeIter l)), linSize_of_isConn hZ,
    ← d_coarse_eq h hs hn, cover_eq_image_K h hn, ← hs]
  exact Contracted.Grid.contracted_iii_iterate_absolute (by omega) hZ

/-- **`lem:contracted-geometry`(iii) for `l` layers, the relative form**: for nested grids of the
ratio `L = G.side / g.side`, an integer `l` with `2l < L`, a connected union `Z` of cubes of `g`
and a nonempty union `D ⊆ Z` of cubes, `L d_G(Z'_l; D'_l) ≤ (1 + 486 l / L) d_g(Z; D)`.  The Core
states it for `1 ≤ l`; it holds for `l = 0` as well.  From
`CoreLean.Contracted.Grid.contracted_iii_iterate`.  For `l = 1` it is also
`CubeGrid.linSizeRel_meet_le`, from upstream's `CoreLean.Contracted.Grid.contracted_iii`. -/
theorem linSizeRel_cover_enlargeIter_le (h : g.side ∣ G.side) {l : ℕ}
    (hlL : 2 * l < G.side / g.side) {Z D : Finset g.Idx} (hZ : IsConn Z) (hDZ : D ⊆ Z)
    (hD : D.Nonempty) :
    ((G.side / g.side : ℕ) : ℝ) *
        G.linSizeRel (cover g G (enlargeIter l Z)) (cover g G (enlargeIter l D)) ≤
      (1 + 486 * l / ((G.side / g.side : ℕ) : ℝ)) * g.linSizeRel Z D := by
  set hh := (G.side / g.side - 1) / 2
  have hs : 2 * hh + 1 = G.side / g.side := two_mul_half_add_one h
  have hn : g.toContracted.n = (2 * hh + 1) * G.num := num_eq_of_two_mul_add_one hs h
  rw [linSizeRel_of_isConn (IsConn.cover h (hZ.enlargeIter l)), linSizeRel_of_isConn hZ,
    inter_eq_left.2 (cover_mono (enlargeIter_mono hDZ l)), inter_eq_left.2 hDZ,
    ← d_coarse_eq h hs hn, cover_eq_image_K h hn, cover_eq_image_K h hn, ← hs]
  exact Contracted.Grid.contracted_iii_iterate (by omega) hZ hDZ hD

/-- **`lem:contracted-geometry`(iii) for `l = 3` at `L ≥ 49`, the absolute form**: for a connected
union `Z` of cubes, `Z'₀ = Z'_3` satisfies `d_G(Z'₀) ≤ ½ d_g(Z) + 10`, since `(1 + 972/L)/L ≤ ½`
and `486/L ≤ 10` (Core, the proof of `lem:activity-sum`). -/
theorem linSize_activityCentre_le (h : g.side ∣ G.side) (hL : 49 ≤ G.side / g.side)
    {Z : Finset g.Idx} (hZ : IsConn Z) :
    G.linSize (activityCentre g G Z) ≤ g.linSize Z / 2 + 10 := by
  set L : ℝ := ((G.side / g.side : ℕ) : ℝ)
  have h3 : L * G.linSize (activityCentre g G Z) ≤ (1 + 324 * ((3 : ℕ) : ℝ) / L) * g.linSize Z +
      162 * ((3 : ℕ) : ℝ) := linSize_cover_enlargeIter_le h (l := 3) (by omega) hZ
  have hL' : (49 : ℝ) ≤ L := by simp only [L]; exact_mod_cast hL
  have hd := linSize_nonneg (g := g) Z
  have hc : 1 + 324 * ((3 : ℕ) : ℝ) / L ≤ L / 2 := by
    have : 324 * ((3 : ℕ) : ℝ) / L ≤ 972 / 49 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      push_cast
      nlinarith
    linarith
  have h2 : L * G.linSize (activityCentre g G Z) ≤ L * (g.linSize Z / 2 + 10) := by
    push_cast at h3 hc ⊢
    nlinarith [mul_le_mul_of_nonneg_right hc hd]
  exact le_of_mul_le_mul_left h2 (by linarith)

/-- **`lem:contracted-geometry`(iii) for `l = 3` at `L ≥ 49`, the relative form**: for a connected
union `Z` of cubes and a nonempty union `D ⊆ Z` of cubes, `d_G(Z'₀; D'₀) ≤ ⅔ d_g(Z; D)`, with
`Z'₀ = Z'_3` and `D'₀ = D'_3`, since `(1 + 1458/L)/L ≤ ⅔` (Core, the proof of
`lem:marked-activity`, "The linear size of `M`"). -/
theorem linSizeRel_activityCentre_activityCentre_le (h : g.side ∣ G.side)
    (hL : 49 ≤ G.side / g.side) {Z D : Finset g.Idx} (hZ : IsConn Z) (hDZ : D ⊆ Z)
    (hD : D.Nonempty) :
    G.linSizeRel (activityCentre g G Z) (activityCentre g G D) ≤ 2 / 3 * g.linSizeRel Z D := by
  set L : ℝ := ((G.side / g.side : ℕ) : ℝ)
  have h3 : L * G.linSizeRel (activityCentre g G Z) (activityCentre g G D) ≤
      (1 + 486 * ((3 : ℕ) : ℝ) / L) * g.linSizeRel Z D :=
    linSizeRel_cover_enlargeIter_le h (l := 3) (by omega) hZ hDZ hD
  have hL' : (49 : ℝ) ≤ L := by simp only [L]; exact_mod_cast hL
  have hd := linSizeRel_nonneg (g := g) Z D
  have hc : 1 + 486 * ((3 : ℕ) : ℝ) / L ≤ 2 / 3 * L := by
    have : 486 * ((3 : ℕ) : ℝ) / L ≤ 1458 / 49 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      push_cast
      nlinarith
    linarith
  have h2 : L * G.linSizeRel (activityCentre g G Z) (activityCentre g G D) ≤
      L * (2 / 3 * g.linSizeRel Z D) := by
    nlinarith [mul_le_mul_of_nonneg_right hc hd]
  exact le_of_mul_le_mul_left h2 (by linarith)

end CubeGrid

end CoreLean.WilsonLoop
