module

public import CoreLean.WilsonLoop.Core.BoundaryStrip
public import CoreLean.WilsonLoop.Core.RegularValueCells

/-!
# The support of the remainder weight in the regular sum

## Main definitions

* `CubeSystem.IsBoundaryWeight` describes the remainder `ψ` after subtraction of
  the base point weights of `Ω`.

## Main statements

* `Label.IsValueRegion.card_boundaryWeight_le` bounds the support in each layer
  by the inner strips and the cells meeting the outside collar.

## References

Core `sec:regular-values`, “The counterterm by base points”, `eq:theorem-two`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

variable {C : CubeSystem} {n i j : ℕ} {ℓ : Label C n} {hj : j ≤ C.k}
  {Ω : Finset (Site C.size)} {ψ : Site C.size → ℝ}

/-- The remainder in Core `sec:regular-values`, “The counterterm by base points”:
`|ψ| ≤ 1`, supported in `Ω^∼`, zero in `Ω` at distance at least `a_j` from its complement. -/
structure CubeSystem.IsBoundaryWeight (C : CubeSystem) (j : ℕ) (hj : j ≤ C.k)
    (Ω : Finset (Site C.size)) (ψ : Site C.size → ℝ) : Prop where
  /-- The absolute bound. -/
  abs_le : ∀ x, |ψ x| ≤ 1
  /-- The outer support condition. -/
  outside : ∀ x ∉ (C.r j hj).enlargeSites 1 Ω, ψ x = 0
  /-- The inner support condition. -/
  inside : ∀ x ∈ Ω, (∀ y ∉ Ω, C.L ^ j ≤ dinf x y) → ψ x = 0

/-- The support in layer `i` has at most `8 L^j (L^i)³` sites per cell inside
`Ω` and at most `(L^i)⁴` per cell meeting `Ω^∼ ∖ Ω` (Core `sec:regular-values`,
“The counterterm by base points”). -/
theorem Label.IsValueRegion.card_boundaryWeight_le (hΩ : ℓ.IsValueRegion j hj Ω)
    (hs : ℓ.Separated) (hj₁ : 1 ≤ j) (hji : j ≤ i) (hi : i ≤ n)
    (hψ : C.IsBoundaryWeight j hj Ω ψ) {X : Finset (Site C.size)}
    (hX : ∀ x ∈ X, ψ x ≠ 0 ∧ i = ℓ.toDomainSeq.toDomSeq.sc x) :
    #X ≤ 8 * C.L ^ j * (C.L ^ i) ^ 3 * ℓ.toDomainSeq.layerCount (hi.trans ℓ.ord_le) Ω +
      (C.L ^ i) ^ 4 * ℓ.toDomainSeq.layerCellCount (hi.trans ℓ.ord_le)
        ((C.r j hj).enlargeSites 1 Ω \ Ω) := by
  classical
  let c := C.cells i (hi.trans ℓ.ord_le)
  have hu : c.IsUnion (layerOf ℓ.Ω n Ω i) :=
    (hΩ.isUnion_layerOf hs hj₁ hji hi).of_dvd (CubeSystem.cells_side_dvd_pi _)
  have hl (x) (hx : x ∈ X) : c.cubeOf x ∈ ℓ.toDomainSeq.layer i (hi.trans ℓ.ord_le) :=
    ℓ.toDomainSeq.cubeOf_mem_layer_iff.2 (hX x hx).2
  have hin (x) (hx : x ∈ X ∩ Ω) : c.sites (c.cubeOf x) ⊆ Ω := by
    obtain ⟨hx, hxΩ⟩ := mem_inter.1 hx
    rw [ℓ.layerOf_eq hi] at hu
    exact (hu _ (mem_inter.2 ⟨hxΩ, ℓ.toDomainSeq.cubeOf_mem_layer_iff_mem_sdiff.1
      (hl x hx)⟩)).trans inter_subset_left
  rw [← card_sdiff_add_card_inter X Ω, add_comm]
  refine add_le_add ?_ ?_
  · have hm : ∀ x ∈ X ∩ Ω, c.cubeOf x ∈
        ℓ.toDomainSeq.layer i (hi.trans ℓ.ord_le) ∩ c.pointsIn Ω :=
      fun x hx ↦ mem_inter.2 ⟨hl x (mem_inter.1 hx).1,
        mem_pointsIn.2 (hin x hx (centre_mem_sites _))⟩
    refine card_le_mul_card_image_of_maps_to hm _ fun b _ ↦ ?_
    by_cases he : {x ∈ X ∩ Ω | c.cubeOf x = b}.Nonempty
    · obtain ⟨x, hx⟩ := he
      obtain ⟨hx₀, rfl⟩ := mem_filter.1 hx
      refine card_boundaryStrip_le (r := C.L ^ j) (hin x hx₀)
        (fun _ hy ↦ mem_sites.2 (mem_filter.1 hy).2) ?_
      intro y hy
      obtain ⟨hyX, hyΩ⟩ := mem_inter.1 (mem_filter.1 hy).1
      by_contra! hn
      exact (hX y hyX).1 (hψ.inside y hyΩ hn)
    · rw [not_nonempty_iff_eq_empty.1 he, card_empty]
      exact Nat.zero_le _
  · have hm : ∀ x ∈ X \ Ω, c.cubeOf x ∈ ℓ.toDomainSeq.layer i (hi.trans ℓ.ord_le) ∩
        c.meeting ((C.r j hj).enlargeSites 1 Ω \ Ω) := by
      intro x hx
      obtain ⟨hx, hxΩ⟩ := mem_sdiff.1 hx
      exact mem_inter.2 ⟨hl x hx, mem_meeting_iff_exists_cubeOf_eq.2
        ⟨x, mem_sdiff.2 ⟨Classical.byContradiction fun h ↦ (hX x hx).1 (hψ.outside x h), hxΩ⟩, rfl⟩⟩
    exact card_le_mul_card_image_of_maps_to hm _ fun b _ ↦
      (card_le_card (show _ ⊆ c.sites b from fun _ hx ↦ mem_sites.2 (mem_filter.1 hx).2)).trans_eq
        (card_sites b)

end CoreLean.WilsonLoop
