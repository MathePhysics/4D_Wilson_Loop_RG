module

public import CoreLean.WilsonLoop.Core.TouchConnected

/-!
# Components of unions of cubes for the relation of touching

The components of the region of large fields of a label are the components of the union of the closed
cubes (`Cubes.touchComponents`; Core, `def:component-weight`(ii)).  This file has three general facts
about them: a connected part of a union lies in each component which it meets; a component is a
component of every union with the same cubes in and next to it; and removing components keeps the
others.

## Main statements

* `Cubes.IsTouchConn.subset_of_mem_touchComponents`
* `Cubes.mem_touchComponents_of_forall_mem_enlarge_iff`
* `Cubes.touchComponents_sdiff_biUnion`, `Cubes.touchComponent_sdiff_biUnion`

## References

* Core, `def:component-weight`(ii), `def:treated-components`, `def:r-operation`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ} [NeZero m] {X Y Z Z' C : Finset (Fin 4 → ZMod m)}

/-- **A connected part of a union lies in each component which it meets.** -/
theorem IsTouchConn.subset_of_mem_touchComponents (hY : IsTouchConn Y) (hYX : Y ⊆ X)
    (hC : C ∈ touchComponents X) (hYC : (Y ∩ C).Nonempty) : Y ⊆ C := by
  obtain ⟨c, hc⟩ := hYC
  obtain ⟨hcY, hcC⟩ := mem_inter.1 hc
  intro d hd
  have h := hY.preconnected ⟨c, mem_coe.2 hcY⟩ ⟨d, mem_coe.2 hd⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  rw [← touchComponent_eq_of_mem_touchComponents hC hcC, mem_touchComponent]
  exact ⟨hYX hd, h.lift Subtype.val fun u v huv ↦
    ⟨(touchGraph_adj.1 huv).2, hYX (mem_coe.1 u.2), hYX (mem_coe.1 v.2)⟩⟩

/-- **A component of a union of cubes is a component of every union with the same cubes in and next
to it.** -/
theorem mem_touchComponents_of_forall_mem_enlarge_iff (hX : X ∈ touchComponents Z)
    (h : ∀ c ∈ enlarge X, c ∈ Z ↔ c ∈ Z') : X ∈ touchComponents Z' := by
  obtain ⟨c, hc⟩ := nonempty_of_mem_touchComponents hX
  have hXZ' : X ⊆ Z' := fun d hd ↦
    (h d (subset_enlarge X hd)).1 (subset_of_mem_touchComponents hX hd)
  obtain ⟨Y, hY, hcY⟩ := exists_mem_touchComponents (hXZ' hc)
  have hXY : X ⊆ Y := (isTouchConn_of_mem_touchComponents hX).subset_of_mem_touchComponents hXZ' hY
    ⟨c, mem_inter.2 ⟨hc, hcY⟩⟩
  suffices hYX : Y ⊆ X by rwa [hXY.antisymm hYX]
  intro b hb
  rw [← touchComponent_eq_of_mem_touchComponents hY hcY] at hb
  have hr := (mem_touchComponent.1 hb).2
  clear hb
  induction hr with
  | refl => exact hc
  | tail _ h3 ih =>
    exact (isTouchClosed_of_mem_touchComponents hX).mem_of_touch ih
      ((h _ (mem_enlarge.2 ⟨_, ih, h3.1⟩)).2 h3.2.2) h3.1

/-- **The components of `X` without the components `F` are the components of `X` not in `F`.** -/
theorem touchComponents_sdiff_biUnion {F : Finset (Finset (Fin 4 → ZMod m))}
    (hF : F ⊆ touchComponents X) :
    touchComponents (X \ F.biUnion id) = touchComponents X \ F := by
  rw [touchComponents_eq] at hF ⊢
  rw [← sup_eq_biUnion, touchComponents_eq]
  exact SimpleGraph.parts_componentsIn_sdiff_sup hF

/-- **Removing components keeps the others**: a cube which lies in none of the components `F` of `X`
has the same component in `X` and in `X` without the components `F`. -/
theorem touchComponent_sdiff_biUnion {F : Finset (Finset (Fin 4 → ZMod m))}
    (hF : F ⊆ touchComponents X) {c : Fin 4 → ZMod m} (hc : c ∈ X \ F.biUnion id) :
    touchComponent (X \ F.biUnion id) c = touchComponent X c := by
  obtain ⟨hcX, hcF⟩ := mem_sdiff.1 hc
  have h : touchComponent X c ∈ touchComponents X \ F :=
    mem_sdiff.2 ⟨mem_touchComponents.2 ⟨c, hcX, rfl⟩,
      fun h ↦ hcF (mem_biUnion.2 ⟨_, h, self_mem_touchComponent hcX⟩)⟩
  exact touchComponent_eq_of_mem_touchComponents (touchComponents_sdiff_biUnion hF ▸ h)
    (self_mem_touchComponent hcX)

end CoreLean.WilsonLoop.Cubes
