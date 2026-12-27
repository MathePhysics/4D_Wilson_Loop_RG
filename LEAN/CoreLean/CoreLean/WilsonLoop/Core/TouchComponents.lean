module

public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Core.Filling
public import CoreLean.WilsonLoop.Core.LinkedClasses
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.Separated

/-!
# The components of a union of cubes joined by chains of touching cubes

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:step-locality`) divides a region of large
fields into "the maximal unions of its cubes which are joined by chains of touching cubes".  Two
such unions contain no two cubes which touch, so that the operations of a grid which add touching
cubes, the enlargements `X^{∼k}` and the passage `X ↦ X'` to a coarser grid, act on each of them
separately.  The components `Cubes.components` are finer: their chains are of cubes which share a
wall.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.touchGraph m`: the graph on the cubes of a grid whose edges are the
  pairs of distinct cubes which touch.
* `CoreLean.WilsonLoop.Cubes.touchComponents U`: the components of `U` in this graph
  (`SimpleGraph.componentsIn`), the unions of cubes joined by chains of touching cubes.
* `CoreLean.WilsonLoop.Cubes.IsTouchClosed X U`: `X ⊆ U`, and a cube of `U` which touches a cube of
  `X` lies in `X`.

## Main statements

* `Cubes.isClique_touchGraph_iff`: a clique of the graph is a set of cubes any two of which touch.
* `Cubes.isTouchClosed_iff_separated`: `X ⊆ U` is touch-closed iff it is separated in the graph from
  the rest of `U` (`SimpleGraph.Separated`).
* `Cubes.isTouchClosed_of_mem_touchComponents`, `biUnion_touchComponents`,
  `disjoint_of_mem_touchComponents`: the components are touch-closed, cover `U`, and are disjoint.
* `IsTouchClosed.enlargeIter_inter`, `IsTouchClosed.meet_inter`: the enlargements and the
  contraction of a union commute with the intersection with a touch-closed part, if the result
  lies in `U`.
* `IsTouchClosed.box_subset`: a box of cubes in `U` which meets `X` lies in `X`.
* `Cubes.mem_enlargeIter_iff_of_notMem_layer`: two sets of cubes with the same part in a set have
  the same enlargements there, if the enlargement of the larger one misses the layer around it.
* `Cubes.IsBox.mem_touchComponents`: a box which is separated from the rest of a union is one of its
  components.
* `IsTouchClosed.component_inter`: the wall components of a union `A ⊆ U` in `X` are those of
  `A ∩ X`.
* `CubeGrid.pairwiseDisjoint_refine_touchComponents`, `CubeGrid.biUnion_refine_touchComponents`: the
  cubes of any other grid (`CubeGrid.refine`) in a union `U` divide into those in the components of
  `U`, which are pairwise disjoint sets.
* `CubeGrid.refine_sdiff_refine_eq_biUnion`: those in a union `D` off a union `Ω` divide into those
  in the components of the complement of `Ω`.

## References

* Core, `lem:region-components`, `lem:step-weight-components`, `def:localisation`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace Cubes

variable {m : ℕ} [NeZero m] {X U A Y : Finset (Fin 4 → ZMod m)} {c d : Fin 4 → ZMod m}

/-! ### The graph of the touching cubes -/

omit [NeZero m] in
variable (m) in
/-- **The graph of the touching cubes** of a grid of `m⁴` cubes: two distinct cubes are joined if
they touch (`Cubes.Touch`).  The graph `wallGraph` of the walls is a part of it
(`wallGraph_le_touchGraph`). -/
def touchGraph : SimpleGraph (Fin 4 → ZMod m) :=
  SimpleGraph.fromRel Touch

@[simp]
theorem touchGraph_adj : (touchGraph m).Adj c d ↔ c ≠ d ∧ Touch c d := by
  rw [touchGraph, SimpleGraph.fromRel_adj, or_iff_left_of_imp fun h ↦ Near.symm h]

theorem wallGraph_le_touchGraph : wallGraph (ZMod m) ≤ touchGraph m := fun _ _ h ↦
  touchGraph_adj.2 ⟨h.ne, touch_of_adj h⟩

/-- **A clique in the graph of the touching cubes** is a set of cubes any two of which touch. -/
theorem isClique_touchGraph_iff {s : Set (Fin 4 → ZMod m)} :
    (touchGraph m).IsClique s ↔ ∀ c ∈ s, ∀ d ∈ s, Touch c d :=
  ⟨fun h c hc d hd ↦ (eq_or_ne c d).elim (fun hcd ↦ hcd ▸ near_refl _ _)
    fun hcd ↦ (touchGraph_adj.1 (h hc hd hcd)).2,
    fun h c hc d hd hcd ↦ touchGraph_adj.2 ⟨hcd, h c hc d hd⟩⟩

/-! ### Touch-closed parts of a union -/

/-- **A part `X` of a union `U` of cubes is touch-closed** if every cube of `U` which touches a cube
of `X` lies in `X`: `X` is a union of components for the chains of touching cubes. -/
structure IsTouchClosed (X U : Finset (Fin 4 → ZMod m)) : Prop where
  subset : X ⊆ U
  mem_of_touch : ∀ ⦃c⦄, c ∈ X → ∀ ⦃d⦄, d ∈ U → Touch c d → d ∈ X

/-- **A part of a union is touch-closed iff it is separated from the rest** in the graph of the
touching cubes. -/
theorem isTouchClosed_iff_separated :
    IsTouchClosed X U ↔ X ⊆ U ∧ (touchGraph m).Separated (X : Set _) ↑(U \ X) := by
  refine ⟨fun h ↦ ⟨h.subset, fun c hc d hd ↦ ?_⟩, fun ⟨hXU, h⟩ ↦ ⟨hXU, fun c hc d hd hcd ↦ ?_⟩⟩
  · obtain ⟨hdU, hdX⟩ := mem_sdiff.1 (mem_coe.1 hd)
    exact ⟨fun h' ↦ hdX (h' ▸ hc),
      fun h' ↦ hdX (h.mem_of_touch hc hdU (touchGraph_adj.1 h').2)⟩
  · by_contra hdX
    obtain ⟨hne, hadj⟩ := h c hc d (mem_coe.2 (mem_sdiff.2 ⟨hd, hdX⟩))
    exact hadj (touchGraph_adj.2 ⟨hne, hcd⟩)

namespace IsTouchClosed

/-- The rest of `U` is touch-closed as well. -/
theorem sdiff (h : IsTouchClosed X U) : IsTouchClosed (U \ X) U where
  subset := sdiff_subset
  mem_of_touch _ hc _ hd hcd := mem_sdiff.2
    ⟨hd, fun hdX ↦ (mem_sdiff.1 hc).2 (h.mem_of_touch hdX (mem_sdiff.1 hc).1 hcd.symm)⟩

/-- **The enlargements commute with the intersection with a touch-closed part**, if `Y^{∼k}` lies
in `U`: a chain of `k` touching cubes from `Y` stays in the part. -/
theorem enlargeIter_inter (h : IsTouchClosed X U) {k : ℕ} (hY : enlargeIter k Y ⊆ U) :
    enlargeIter k (Y ∩ X) = enlargeIter k Y ∩ X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ih ((enlargeIter_mono_left (Nat.le_succ k) Y).trans hY)
    ext c
    rw [enlargeIter_succ, enlargeIter_succ, hk] at *
    simp only [mem_enlarge, mem_inter]
    refine ⟨fun ⟨d, hd, hdc⟩ ↦ ?_, fun ⟨⟨d, hd, hdc⟩, hc⟩ ↦ ?_⟩
    · exact ⟨⟨d, hd.1, hdc⟩, h.mem_of_touch hd.2 (hY (mem_enlarge.2 ⟨d, hd.1, hdc⟩)) hdc⟩
    · exact ⟨d, ⟨hd, h.mem_of_touch hc (hY (subset_enlarge _ hd)) hdc.symm⟩, hdc⟩

/-- **A box of cubes of `U` which meets a touch-closed part lies in it.** -/
theorem box_subset (h : IsTouchClosed X U) {a : Fin 4 → ZMod m} {l : Fin 4 → ℕ}
    (hb : box a l ⊆ U) (hc : c ∈ X) (hcb : c ∈ box a l) : box a l ⊆ X := by
  -- the chain `a + min (t, k)`, `k = 0, 1, …`, from the corner `a` to a cube `a + t` of the box
  have key : ∀ d ∈ box a l, (d ∈ X ↔ a ∈ X) := fun d hd ↦ by
    let p : ℕ → Fin 4 → ZMod m := fun k μ ↦ a μ + ((min (d μ - a μ).val k : ℕ) : ZMod m)
    have hp : ∀ k, p k ∈ box a l := fun k ↦ mem_box.2 fun μ ↦ by
      have hlt : min (d μ - a μ).val k < m := (min_le_left _ _).trans_lt (ZMod.val_lt _)
      simp only [mem_arc, p, add_sub_cancel_left, ZMod.val_natCast_of_lt hlt]
      exact (min_le_left _ _).trans_lt (mem_arc.1 (mem_box.1 hd μ))
    have htouch : ∀ k, Touch (p k) (p (k + 1)) := fun k ↦ near_iff'.2 fun μ ↦ by
      have : p (k + 1) μ - p k μ =
          (((min (d μ - a μ).val (k + 1) : ℕ) - (min (d μ - a μ).val k : ℕ) : ℤ) : ZMod m) := by
        simp only [p, Int.cast_sub, Int.cast_natCast]
        ring
      rw [this]
      exact (Blocks.cd_intCast_le _).trans (by omega)
    have hiff : ∀ k, (p k ∈ X ↔ p 0 ∈ X) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← ih]
        exact ⟨fun hk ↦ h.mem_of_touch hk (hb (hp k)) (htouch k).symm,
          fun hk ↦ h.mem_of_touch hk (hb (hp _)) (htouch k)⟩
    have h0 : p 0 = a := by funext μ; simp [p]
    have hm : p m = d := by
      funext μ
      simp [p, min_eq_left (ZMod.val_lt (d μ - a μ)).le]
    rw [← hm, hiff, h0]
  exact fun d hd ↦ (key d hd).2 ((key c hcb).1 hc)

/-- **The wall components of a union `A ⊆ U` at the cubes of a touch-closed part `X`** are those of
`A ∩ X`. -/
theorem component_inter (h : IsTouchClosed X U) (hA : A ⊆ U) (hc : c ∈ A ∩ X) :
    component (A ∩ X) c = component A c := by
  rw [component_eq_part_componentsIn, component_eq_part_componentsIn]
  exact SimpleGraph.part_componentsIn_inter ((isTouchClosed_iff_separated.1 h).2.mono
    wallGraph_le_touchGraph (coe_subset.2 inter_subset_right)
    (coe_subset.2 (sdiff_subset_sdiff hA Subset.rfl))) hc

end IsTouchClosed

/-- **The enlargements of two sets of cubes with the same part in a set `A`** agree in `A`, if the
enlargement of the larger one misses the layer of cubes around `A`: a chain of cubes from outside
`A` into it passes this layer. -/
theorem mem_enlargeIter_iff_of_notMem_layer {W Z A : Finset (Fin 4 → ZMod m)} {k : ℕ} (hW : W ⊆ Z)
    (hZ : ∀ q ∈ Z, q ∈ A → q ∈ W) (hA : ∀ c ∈ enlarge A, c ∉ A → c ∉ enlargeIter k Z)
    {c : Fin 4 → ZMod m} (hc : c ∈ A) : c ∈ enlargeIter k Z ↔ c ∈ enlargeIter k W := by
  refine ⟨fun h ↦ ?_, fun h ↦ enlargeIter_mono hW k h⟩
  obtain ⟨q, hq, hqc⟩ := mem_enlargeIter.1 h
  by_cases hqA : q ∈ A
  · exact mem_enlargeIter.2 ⟨q, hZ q hq hqA, hqc⟩
  · obtain ⟨d, hd, hdA, hdq⟩ := hqc.symm.exists_mem_enlarge_notMem hc hqA
    exact absurd (mem_enlargeIter.2 ⟨q, hq, hdq.symm⟩) (hA d hd hdA)

/-! ### The components -/

/-- **The components of a union `U` of cubes for the chains of touching cubes** (Core,
`lem:region-components`): "the maximal unions of its cubes which are joined by chains of touching
cubes", the components of `U` in the graph of the touching cubes. -/
noncomputable def touchComponents (U : Finset (Fin 4 → ZMod m)) :
    Finset (Finset (Fin 4 → ZMod m)) :=
  ((touchGraph m).componentsIn U).parts

/-- The components are touch-closed. -/
theorem isTouchClosed_of_mem_touchComponents (hX : X ∈ touchComponents U) : IsTouchClosed X U :=
  isTouchClosed_iff_separated.2
    ⟨((touchGraph m).componentsIn U).le hX, SimpleGraph.separated_sdiff_of_mem_parts hX le_rfl⟩

section Cover

omit [NeZero m]

/-- Every cube of the union lies in a component. -/
theorem exists_mem_touchComponents (hc : c ∈ U) : ∃ X ∈ touchComponents U, c ∈ X :=
  ((touchGraph m).componentsIn U).exists_mem hc

/-- The components cover the union. -/
theorem biUnion_touchComponents (U : Finset (Fin 4 → ZMod m)) :
    (touchComponents U).biUnion id = U :=
  ((touchGraph m).componentsIn U).biUnion_parts

/-- Distinct components are disjoint. -/
theorem disjoint_of_mem_touchComponents (hX : X ∈ touchComponents U) (hY : Y ∈ touchComponents U)
    (hXY : X ≠ Y) : Disjoint X Y :=
  ((touchGraph m).componentsIn U).disjoint hX hY hXY

end Cover

/-- **A nonempty box which is separated from the rest of a union of cubes is a component** of the
union, for the chains of touching cubes. -/
theorem IsBox.mem_touchComponents {X U : Finset (Fin 4 → ZMod m)} (hX : IsBox X)
    (hne : X.Nonempty) (h : IsTouchClosed X U) : X ∈ touchComponents U := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨Y, hY, hcY⟩ := exists_mem_touchComponents (h.subset hc)
  suffices X = Y from this ▸ hY
  refine Subset.antisymm ?_ ?_
  · obtain ⟨a, l, rfl⟩ := hX
    exact (isTouchClosed_of_mem_touchComponents hY).box_subset h.subset hcY hc
  · have hpart := SimpleGraph.part_componentsIn_inter (Γ := touchGraph m) (s := U) (t := X)
      (a := c) ((isTouchClosed_iff_separated.1 h).2.mono le_rfl
        (coe_subset.2 inter_subset_right) Subset.rfl) (mem_inter.2 ⟨h.subset hc, hc⟩)
    rw [← ((touchGraph m).componentsIn U).part_eq_of_mem hY hcY, ← hpart]
    exact (Finpartition.part_subset _ _).trans inter_subset_right

end Cubes

/-! ### The contraction to a coarser grid -/

namespace Cubes

open CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **The contraction commutes with the intersection with a touch-closed part**: if `Y'`, for a
union `Y` of cubes of the finer grid, lies in `U`, then the part of `Y'` in `X` is `(Y ∩ X)'`. -/
theorem IsTouchClosed.meet_inter {X U : Finset G.Idx}
    (h : IsTouchClosed X U) (hgG : g.side ∣ G.side) {Y : Finset g.Idx}
    (hY : meet g G Y ⊆ U) : meet g G (Y ∩ refine g G X) = meet g G Y ∩ X := by
  have hpar : ∀ c ∈ Y, parent g G c ∈ U := fun c hc ↦
    hY (cover_subset_meet Y (mem_cover.2 ⟨c, hc, rfl⟩))
  ext Q
  simp only [mem_meet, mem_inter, mem_refine]
  refine ⟨fun ⟨q, hqQ, c, hc, hcq⟩ ↦ ?_, fun ⟨⟨q, hqQ, c, hc, hcq⟩, hQ⟩ ↦ ?_⟩
  · refine ⟨⟨q, hqQ, c, hc.1, hcq⟩, h.mem_of_touch hc.2 (hY (mem_meet.2 ⟨q, hqQ, c, hc.1, hcq⟩)) ?_⟩
    exact hqQ ▸ Touch.parent hgG hcq
  · exact ⟨q, hqQ, c, ⟨hc, h.mem_of_touch hQ (hpar c hc)
      (hqQ ▸ (Touch.parent hgG hcq).symm)⟩, hcq⟩

end Cubes

/-! ### The cubes of another grid in the components -/

namespace CubeGrid

open Cubes

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- The cubes of a grid `g` in the components of a union `U` of cubes of a grid `G` are pairwise
disjoint sets. -/
theorem pairwiseDisjoint_refine_touchComponents (U : Finset G.Idx) :
    (touchComponents U : Set (Finset G.Idx)).PairwiseDisjoint (refine g G) := fun _ hX _ hX' hne ↦
  disjoint_left.2 fun _ hc hc' ↦ disjoint_left.1 (disjoint_of_mem_touchComponents hX hX' hne)
    (mem_refine.1 hc) (mem_refine.1 hc')

/-- The cubes of `g` in the components of a union `U` are those in `U`. -/
theorem biUnion_refine_touchComponents (U : Finset G.Idx) :
    (touchComponents U).biUnion (refine g G) = refine g G U := by
  ext c
  conv_rhs => rw [← biUnion_touchComponents U]
  simp only [mem_biUnion, mem_refine, id]

/-- **The cubes of `g` in a union `D`, off a union `Ω`, divide into those in the components** of the
complement of `Ω` (Core, the proof of `lem:step-weight-components`). -/
theorem refine_sdiff_refine_eq_biUnion (Ω D : Finset G.Idx) :
    refine g G D \ refine g G Ω = (touchComponents Ωᶜ).biUnion fun X ↦ refine g G (D ∩ X) := by
  simp only [refine_inter, ← inter_biUnion, biUnion_refine_touchComponents]
  ext c
  simp

end CubeGrid

end WilsonLoop

end CoreLean
