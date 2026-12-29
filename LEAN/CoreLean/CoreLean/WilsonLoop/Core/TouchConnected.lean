module

public import CoreLean.WilsonLoop.Core.TouchComponents
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentFamilies
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.IntermediateValue

/-!
# Unions of cubes connected through touching cubes

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) measures the domains of the
groups of the steps (`def:dressed-loop`(vii)) by unions of cubes which are connected through
cubes with a point in common, a weaker connectivity than that of the walls of the Core
(`CoreLean.WilsonLoop.Cubes.IsConn`).  This file defines it, connects it with the components of
`CoreLean.WilsonLoop.Cubes.touchComponents`, and proves the first statement of `lem:coarse-cubes`
in the units of the grid: such a union of `n` cubes has a diameter of less than `n` cubes.  The
count of the coarse cubes which it meets is in `CoreLean.WilsonLoop.Core.CoarseCubes`.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.IsTouchConn`: a union of cubes connected through cubes which touch
  ([WL] `def:dressed-loop`(vii)).

## Main statements

* `CoreLean.WilsonLoop.Cubes.isTouchConn_of_le`, `CoreLean.WilsonLoop.Cubes.IsConn.isTouchConn`:
  a union connected in a part of the graph of the touching cubes, for instance through walls, is
  connected through touching cubes.
* `CoreLean.WilsonLoop.Cubes.isTouchConn_singleton`, `CoreLean.WilsonLoop.Cubes.IsTouchConn.union`:
  a cube is touch-connected, and so is the union of two touch-connected unions with touching
  cubes.
* `CoreLean.WilsonLoop.Cubes.IsTouchConn.induction_on`: a property which passes along touching
  cubes holds on a touch-connected union if it holds at one of its cubes.
* `CoreLean.WilsonLoop.Cubes.isTouchConn_of_mem_touchComponents`,
  `CoreLean.WilsonLoop.Cubes.isTouchConn_iff_touchComponents_eq`: the components of a union are
  touch-connected, and a union is touch-connected iff it is its only component.
* `CoreLean.WilsonLoop.Cubes.IsTouchConn.dinf_lt_card`: the diameter of a touch-connected union of
  `n` cubes is less than `n` in the units of its grid.
* `CoreLean.WilsonLoop.Cubes.IsTouchConn.le_card_filter_dinf_lt`: a touch-connected union which
  reaches `r - 1` steps from one of its cubes has at least `r` cubes within `r - 1` steps of it.

## References

* [WL] `def:dressed-loop`(vii), `lem:coarse-cubes` and its proof.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

namespace Cubes

variable {m : ℕ} {X Y U : Finset (Fin 4 → ZMod m)} {a b c d : Fin 4 → ZMod m}

/-- **A union of cubes connected through touching cubes** ([WL] `def:dressed-loop`(vii)): any two
of its cubes are joined by a chain of its cubes in which consecutive ones have a point in common;
in particular it is nonempty. -/
def IsTouchConn (X : Finset (Fin 4 → ZMod m)) : Prop :=
  ((touchGraph m).induce (X : Set (Fin 4 → ZMod m))).Connected

/-- A union of cubes is touch-connected iff its cubes induce a connected graph. -/
theorem isTouchConn_iff :
    IsTouchConn X ↔ ((touchGraph m).induce (X : Set (Fin 4 → ZMod m))).Connected :=
  Iff.rfl

/-- The component of a cube of a part of `U` in the graph of the touching cubes is this part. -/
theorem touchComponent_eq_of_mem_parts [NeZero m] (hX : X ∈ ((touchGraph m).componentsIn U).parts)
    (hc : c ∈ X) : touchComponent U c = X := by
  have hcl : IsTouchClosed X U := isTouchClosed_iff_separated.2
    ⟨((touchGraph m).componentsIn U).le hX, SimpleGraph.separated_sdiff_of_mem_parts hX le_rfl⟩
  refine Subset.antisymm (fun d hd ↦ ?_) fun d hd ↦ mem_touchComponent.2 ⟨hcl.subset hd, ?_⟩
  · obtain ⟨-, h1⟩ := mem_touchComponent.1 hd
    clear hd
    induction h1 with
    | refl => exact hc
    | tail _ h3 ih => exact hcl.mem_of_touch ih h3.2.2 h3.1
  · have h := (SimpleGraph.connected_induce_of_mem_parts hX).preconnected
      ⟨c, mem_coe.2 hc⟩ ⟨d, mem_coe.2 hd⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    exact h.lift Subtype.val fun u v huv ↦
      ⟨(touchGraph_adj.1 huv).2, hcl.subset (mem_coe.1 u.2), hcl.subset (mem_coe.1 v.2)⟩

/-- The components of a union for the touching cubes are those of the graph of the touching
cubes. -/
theorem touchComponents_eq [NeZero m] :
    touchComponents U = ((touchGraph m).componentsIn U).parts := by
  ext Y
  rw [mem_touchComponents]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun hY ↦ ?_⟩
  · obtain ⟨X, hX, hcX⟩ := ((touchGraph m).componentsIn U).exists_mem hc
    rwa [← h, touchComponent_eq_of_mem_parts hX hcX]
  · obtain ⟨c, hc⟩ := ((touchGraph m).componentsIn U).nonempty_of_mem_parts hY
    exact ⟨c, ((touchGraph m).componentsIn U).le hY hc, touchComponent_eq_of_mem_parts hY hc⟩

theorem IsTouchConn.nonempty (h : IsTouchConn X) : X.Nonempty := by
  obtain ⟨c⟩ := SimpleGraph.Connected.nonempty h
  exact ⟨c.1, c.2⟩

/-- A single cube is touch-connected. -/
theorem isTouchConn_singleton (c : Fin 4 → ZMod m) : IsTouchConn {c} := by
  rw [IsTouchConn, coe_singleton]
  exact SimpleGraph.induce_singleton_eq_top (touchGraph m) c ▸ SimpleGraph.connected_top

/-- **A union connected in a part of the graph of the touching cubes is touch-connected.** -/
theorem isTouchConn_of_le {G : SimpleGraph (Fin 4 → ZMod m)} (hG : G ≤ touchGraph m)
    (h : (G.induce (X : Set (Fin 4 → ZMod m))).Connected) : IsTouchConn X :=
  h.mono fun _ _ hcd ↦ hG hcd

/-- The components of a union for the touching cubes are touch-connected. -/
theorem isTouchConn_of_mem_touchComponents [NeZero m] (hX : X ∈ touchComponents U) :
    IsTouchConn X :=
  SimpleGraph.connected_induce_of_mem_parts (touchComponents_eq (U := U) ▸ hX)

/-- **A union is touch-connected iff it is its only component** for the touching cubes. -/
theorem isTouchConn_iff_touchComponents_eq [NeZero m] :
    IsTouchConn X ↔ touchComponents X = {X} :=
  ⟨fun h ↦ touchComponents_eq.trans (SimpleGraph.parts_componentsIn_eq_singleton h), fun h ↦
    isTouchConn_of_mem_touchComponents (U := X) (h ▸ mem_singleton_self X)⟩

variable [NeZero m]

/-- A union connected through walls (Core, `def:localisation`(i)) is connected through touching
cubes. -/
theorem IsConn.isTouchConn (h : IsConn X) : IsTouchConn X :=
  isTouchConn_of_le (fun _ _ hcd ↦ wallGraph_le_touchGraph hcd) h

/-- **The union of two touch-connected unions with touching cubes is touch-connected** ([WL] the
proof of `lem:group-covering`(iv)): if a cube of `X` touches a cube of `Y`, or they have a cube in
common, then `X ∪ Y` is touch-connected. -/
theorem IsTouchConn.union (hX : IsTouchConn X) (hY : IsTouchConn Y) (hc : c ∈ X) (hd : d ∈ Y)
    (hcd : Touch c d) : IsTouchConn (X ∪ Y) := by
  rw [IsTouchConn, coe_union]
  rcases eq_or_ne c d with rfl | hne
  · exact SimpleGraph.induce_union_connected hX.preconnected hY.preconnected ⟨c, hc, hd⟩
  · exact SimpleGraph.connected_induce_union hX.preconnected hY.preconnected hc hd
      (touchGraph_adj.2 ⟨hne, hcd⟩)

/-- **Induction along the chains of touching cubes**: a property of the cubes of a
touch-connected union which holds at one of its cubes and passes from a cube to every cube of the
union which touches it holds at every cube of the union. -/
theorem IsTouchConn.induction_on {p : (Fin 4 → ZMod m) → Prop} (hX : IsTouchConn X) (ha : a ∈ X)
    (hb : b ∈ X) (h₀ : p a) (h : ∀ c ∈ X, ∀ d ∈ X, Touch c d → p c → p d) : p b := by
  suffices ∀ y : (X : Set (Fin 4 → ZMod m)), p y from this ⟨b, hb⟩
  intro y
  induction (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hX.preconnected ⟨a, ha⟩ y) with
  | refl => exact h₀
  | tail _ hcd ih => exact h _ (Subtype.prop _) _ (Subtype.prop _) (touchGraph_adj.1 hcd).2 ih

/-- On a touch-connected union the distance from a cube grows by at most one along the chains. -/
theorem dinf_le_add_one_of_touchGraph_adj (h : (touchGraph m).Adj c d) :
    dinf a d ≤ dinf a c + 1 :=
  (dinf_triangle a c d).trans (Nat.add_le_add_left (touchGraph_adj.1 h).2 _)

/-- **The diameter of a touch-connected union** of `n` cubes is less than `n`: `|a - b|_∞ < n`
for two of its cubes ([WL] `lem:coarse-cubes`, the first statement, in the units of the grid). -/
theorem IsTouchConn.dinf_lt_card (hX : IsTouchConn X) (ha : a ∈ X) (hb : b ∈ X) :
    dinf a b < #X := by
  have := SimpleGraph.le_add_card_of_preconnected_induce (f := dinf a) hX.preconnected
    (fun _ _ _ _ h ↦ dinf_le_add_one_of_touchGraph_adj h) ha hb
  rw [dinf_self] at this
  omega

/-- **A touch-connected union which reaches far from one of its cubes has many cubes near it**: if
it has a cube `b` with `r ≤ |a - b|_∞ + 1`, it has at least `r` cubes within the distance `r - 1`
of its cube `a`. -/
theorem IsTouchConn.le_card_filter_dinf_lt (hX : IsTouchConn X) (ha : a ∈ X) (hb : b ∈ X) {r : ℕ}
    (hr : r ≤ dinf a b + 1) : r ≤ #(X.filter fun c ↦ dinf a c < r) := by
  have hsub : range r ⊆ (X.filter fun c ↦ dinf a c < r).image (dinf a) := fun i hi ↦ by
    have hi := mem_range.1 hi
    obtain ⟨c, hc, rfl⟩ := mem_image.1 (SimpleGraph.Icc_subset_image_of_preconnected_induce
      (f := dinf a) hX.preconnected (fun _ _ _ _ h ↦ dinf_le_add_one_of_touchGraph_adj h) ha hb
      (show i ∈ Icc (dinf a a) (dinf a b) from mem_Icc.2 ⟨by simp, by omega⟩))
    exact mem_image_of_mem _ (mem_filter.2 ⟨hc, hi⟩)
  simpa using (card_le_card hsub).trans card_image_le

end Cubes

end CoreLean.WilsonLoop
