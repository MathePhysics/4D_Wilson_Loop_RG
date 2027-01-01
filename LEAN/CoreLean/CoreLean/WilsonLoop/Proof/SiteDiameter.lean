module

public import CoreLean.WilsonLoop.Core.LinfDiam
public import CoreLean.WilsonLoop.Core.SiteGraph

/-!
# Diameter of a connected union of site sets

## Main statements

`Blocks.dinfDiam_biUnion_le_of_connected` bounds the width of the union by the
sum of the widths of its pieces. A site contributes one unit of width.

## Implementation notes

Distance from one end of a diameter takes every integer value up to the diameter.
Count these values separately on each piece, which may itself be disconnected.

## References

[WL] `lem:cube-set-sizes`(ii), `lem:group-covering`(i).
-/

public section

open Finset CoreLean.WilsonLoop

namespace CoreLean.Blocks

variable {n : ℕ} [NeZero n]

/-- A piece of diameter `d` meets at most `d + 1` distance levels from any site
([WL] `lem:cube-set-sizes`(ii)). -/
theorem card_image_dinf_le (x : Site n) (S : Finset (Site n)) :
    #(S.image (dinf x)) ≤ dinfDiam S + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨y, hy, hmin⟩ := exists_min_image S (dinf x) hS
  have hsub : S.image (dinf x) ⊆ Icc (dinf x y) (dinf x y + dinfDiam S) := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hr
    exact mem_Icc.2 ⟨hmin z hz, (dinf_triangle x y z).trans
      (Nat.add_le_add_left (dinf_le_dinfDiam hy hz) _)⟩
  refine (card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  omega

/-- Width is subadditive on connected finite unions of site sets, allowing a
unit gap at every join ([WL] `lem:cube-set-sizes`(ii)). -/
theorem dinfDiam_biUnion_le_of_connected {ι : Type*} (s : Finset ι) (A : ι → Finset (Site n))
    (h : ((siteGraph n).induce (s.biUnion A : Set (Site n))).Connected) :
    dinfDiam (s.biUnion A) + 1 ≤ ∑ i ∈ s, (dinfDiam (A i) + 1) := by
  set S := s.biUnion A
  obtain ⟨v⟩ := h.nonempty
  have hS : S.Nonempty := ⟨v, v.property⟩
  obtain ⟨x, hx, he⟩ := exists_mem_eq_sup S hS (fun x ↦ S.sup (dinf x))
  obtain ⟨y, hy, he'⟩ := exists_mem_eq_sup S hS (dinf x)
  have hd : dinfDiam S = dinf x y := he.trans he'
  have hsub : range (dinfDiam S + 1) ⊆ S.image (dinf x) := by
    intro r hr
    have hr' := mem_range.1 hr
    by_cases hzero : r = 0
    · exact mem_image.2 ⟨x, hx, (dinf_self x).trans hzero.symm⟩
    have hc : IsDinfPreconnected S := h.preconnected
    obtain ⟨z, -, w, hw, hz, hw', hzw⟩ :=
      hc.exists_boundary_pair (S.filter fun z ↦ dinf x z < r) hx hy
        (mem_filter.2 ⟨hx, by rw [dinf_self]; omega⟩)
        (fun h ↦ by have := (mem_filter.1 h).2; omega)
    have := (mem_filter.1 hz).2
    have hn : ¬dinf x w < r := fun h ↦ hw' (mem_filter.2 ⟨hw, h⟩)
    exact mem_image.2 ⟨w, hw, by have := dinf_triangle x z w; omega⟩
  refine (card_range _).symm.le.trans ((card_le_card hsub).trans ?_)
  rw [show S = s.biUnion A from rfl, biUnion_image]
  exact card_biUnion_le.trans (sum_le_sum fun i _ ↦ card_image_dinf_le x (A i))

end CoreLean.Blocks
