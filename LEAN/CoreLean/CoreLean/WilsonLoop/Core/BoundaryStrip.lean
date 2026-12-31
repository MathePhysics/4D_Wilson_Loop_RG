module

public import CoreLean.WilsonLoop.Core.CubeBoxCard
public import CoreLean.WilsonLoop.Core.Grid

/-!
# Counting fine sites near the boundary of a cube

## Main statements

* `CubeGrid.card_boundaryStrip_le` counts the sites within distance `r` of the
  complement of a set containing a cube. The estimate is valid across the seam
  of the torus.

## References

Core `sec:regular-values`, “The counterterm by base points”, `eq:theorem-two`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.CubeGrid

open Blocks

variable {m : ℕ} [NeZero m] {g : CubeGrid m}

/-- The concentric box of side `s - 2r` lies at distance at least `r` from
the complement of the cube of side `s` (Core `sec:regular-values`). -/
theorem exists_inner_box (b : g.Idx) (r : ℕ) :
    ∃ Y ⊆ g.sites b, #Y = (g.side - 2 * r) ^ 4 ∧
      ∀ x ∈ Y, ∀ y ∉ g.sites b, r ≤ dinf x y := by
  let d := (g.side - 1) / 2
  let a : Site m := fun μ ↦ g.centre b μ - ↑(d - r)
  let Y := Cubes.box a fun _ ↦ g.side - 2 * r
  have hi (x) (hx : x ∈ Y) : dinf x (g.centre b) + r ≤ d := by
    have hl := Cubes.mem_arc.1 (Cubes.mem_box.1 hx 0)
    have hr : r ≤ d := by unfold d; omega
    refine (Nat.le_sub_iff_add_le hr).1 (dinf_le_iff.2 fun μ ↦ ?_)
    have hv := Cubes.mem_arc.1 (Cubes.mem_box.1 hx μ)
    have he : x μ - g.centre b μ =
        ((((x μ - a μ).val : ℤ) - ↑(d - r) : ℤ) : ZMod m) := by
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast]
      unfold a
      abel
    rw [he]
    refine (cd_intCast_le _).trans ?_
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    obtain ⟨k, hk⟩ := g.odd_side
    unfold d at *
    omega
  refine ⟨Y, fun x hx ↦ mem_siteBox.2 (le_trans (Nat.le_add_right _ _) (hi x hx)), ?_, ?_⟩
  · have hs : g.side ≤ m := Nat.le_of_dvd (NeZero.pos _) ⟨g.num, g.side_mul_num.symm⟩
    unfold Y
    rw [Cubes.card_box]
    simp [min_eq_left (le_trans (Nat.sub_le g.side (2 * r)) hs)]
  · intro x hx y hy
    apply le_of_not_gt
    intro h
    apply hy
    refine mem_siteBox.2 ((dinf_triangle y x _).trans ?_)
    rw [dinf_comm y x]
    exact (add_comm _ _).trans_le ((Nat.add_le_add_left h.le _).trans (hi x hx))

/-- **The strip at the boundary of a set** (Core `sec:regular-values`, “The counterterm
by base points”). In a cube of side `s` contained in `Ω` at most `8 r s³` sites
can have distance less than `r` from the complement of `Ω`. -/
theorem card_boundaryStrip_le {b : g.Idx} {Ω X : Finset (Site m)} {r : ℕ}
    (hb : g.sites b ⊆ Ω) (hX : X ⊆ g.sites b)
    (h : ∀ x ∈ X, ∃ y ∉ Ω, dinf x y < r) : #X ≤ 8 * r * g.side ^ 3 := by
  obtain ⟨Y, hY, hcard, hi⟩ := exists_inner_box b r
  have hd : Disjoint X Y := disjoint_left.2 fun x hx hy ↦ by
    obtain ⟨y, hy', hxy⟩ := h x hx
    exact hxy.not_ge (hi x hy y (fun h ↦ hy' (hb h)))
  have hc := card_le_card (union_subset hX hY)
  rw [card_union_of_disjoint hd, hcard, card_sites] at hc
  set s := g.side
  set a := s - 2 * r
  have ha : a ≤ s := Nat.sub_le _ _
  have he : s - a ≤ 2 * r := by omega
  have hp : (s - a) * (s ^ 3 + s ^ 2 * a + s * a ^ 2 + a ^ 3) ≤
      (2 * r) * (s ^ 3 + s ^ 2 * s + s * s ^ 2 + s ^ 3) := by gcongr
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add] at hp
  linarith only [hp, hc]

end CoreLean.WilsonLoop.CubeGrid
