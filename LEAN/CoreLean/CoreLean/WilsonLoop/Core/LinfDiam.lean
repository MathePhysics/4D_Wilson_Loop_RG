module

public import CoreLean.WilsonLoop.Core.SiteNeighbourhood

/-!
# The `ℓ^∞`-diameter of a finite set of points of the torus

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) measures the bodies of the
constituents of a group (`eq:bodies`) by their `ℓ^∞`-diameter `d(c) = diam_∞ B(c)`, and the
chord–arc bound of the loops turns a diameter into a length along a loop (`lem:group-covering`,
`lem:cube-set-sizes`).  This file defines the diameter of a finite set of points of the torus
`(ℤ / N ℤ)⁴` for the distance `CoreLean.Blocks.dinf`, with values in `ℕ`, and its basic API.

## Main definitions

* `CoreLean.Blocks.dinfDiam S`: `max_{x, y ∈ S} |x - y|_∞`, and `0` for the empty set.

## Main statements

* `CoreLean.Blocks.dinf_le_dinfDiam`, `CoreLean.Blocks.dinfDiam_le_iff`: the diameter is the least
  bound on the distances of the points of the set.
* `CoreLean.Blocks.cast_dinfDiam_le_iff`: the same for a real bound, on a nonempty set.
* `CoreLean.Blocks.dinfDiam_union_le`: the diameter of a union is at most the sum of the
  diameters and of the distance of a point of one set to a point of the other.
* `CoreLean.WilsonLoop.dinfDiam_siteNbhd_le`: the `ρ`-neighbourhood of a set has a diameter of
  at most that of the set plus `2 ρ`.

## References

* [WL] `eq:bodies`, `lem:group-covering`, `lem:cube-set-sizes`.
-/

@[expose] public section

open Finset

namespace CoreLean.Blocks

variable {N : ℕ} {S T : Finset (Pt N)} {x y : Pt N} {d : ℕ}

/-- **The `ℓ^∞`-diameter** `diam_∞ S = max_{x, y ∈ S} |x - y|_∞` of a finite set of points of the
torus, `0` for the empty set. -/
def dinfDiam (S : Finset (Pt N)) : ℕ := S.sup fun x ↦ S.sup (dinf x)

theorem dinfDiam_le_iff : dinfDiam S ≤ d ↔ ∀ x ∈ S, ∀ y ∈ S, dinf x y ≤ d := by
  simp [dinfDiam, Finset.sup_le_iff]

theorem dinf_le_dinfDiam (hx : x ∈ S) (hy : y ∈ S) : dinf x y ≤ dinfDiam S :=
  dinfDiam_le_iff.1 le_rfl x hx y hy

/-- A real number bounds the diameter of a nonempty set iff it bounds all the distances of its
points. -/
theorem cast_dinfDiam_le_iff {c : ℝ} (hS : S.Nonempty) :
    (dinfDiam S : ℝ) ≤ c ↔ ∀ x ∈ S, ∀ y ∈ S, (dinf x y : ℝ) ≤ c := by
  refine ⟨fun h x hx y hy ↦ (Nat.cast_le.2 (dinf_le_dinfDiam hx hy)).trans h, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := hS
  have hc : 0 ≤ c := (Nat.cast_nonneg _).trans (h x hx x hx)
  exact (Nat.le_floor_iff hc).1 (dinfDiam_le_iff.2 fun y hy z hz ↦ Nat.le_floor (h y hy z hz))

theorem dinfDiam_mono (h : S ⊆ T) : dinfDiam S ≤ dinfDiam T :=
  dinfDiam_le_iff.2 fun _ hx _ hy ↦ dinf_le_dinfDiam (h hx) (h hy)

@[simp]
theorem dinfDiam_empty : dinfDiam (∅ : Finset (Pt N)) = 0 := by
  simp [dinfDiam]

@[simp]
theorem dinfDiam_singleton (x : Pt N) : dinfDiam {x} = 0 := by
  simp [dinfDiam]

variable [NeZero N]

/-- **The diameter of a union**: `diam(S ∪ T) ≤ diam S + |x - y|_∞ + diam T` for `x ∈ S` and
`y ∈ T`. -/
theorem dinfDiam_union_le (hx : x ∈ S) (hy : y ∈ T) :
    dinfDiam (S ∪ T) ≤ dinfDiam S + dinf x y + dinfDiam T := by
  have key (a) (ha : a ∈ S) (b) (hb : b ∈ T) :
      dinf a b ≤ dinfDiam S + dinf x y + dinfDiam T :=
    calc dinf a b ≤ dinf a x + dinf x y + dinf y b :=
          (dinf_triangle a y b).trans (Nat.add_le_add_right (dinf_triangle a x y) _)
      _ ≤ dinfDiam S + dinf x y + dinfDiam T :=
          Nat.add_le_add (Nat.add_le_add_right (dinf_le_dinfDiam ha hx) _)
            (dinf_le_dinfDiam hy hb)
  refine dinfDiam_le_iff.2 fun a ha b hb ↦ ?_
  rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
  · exact (dinf_le_dinfDiam ha hb).trans (by omega)
  · exact key a ha b hb
  · rw [dinf_comm]; exact key b hb a ha
  · exact (dinf_le_dinfDiam ha hb).trans (by omega)

/-- **The diameter of a union of two sets with a common point** is at most the sum of their
diameters. -/
theorem dinfDiam_union_le_of_mem (hS : x ∈ S) (hT : x ∈ T) :
    dinfDiam (S ∪ T) ≤ dinfDiam S + dinfDiam T := by
  simpa using dinfDiam_union_le hS hT

end CoreLean.Blocks

namespace CoreLean.WilsonLoop

open Blocks

variable {n : ℕ} [NeZero n] {S : Finset (Site n)} {ρ : ℕ}

/-- **The diameter of a neighbourhood**: `diam_∞` of the closed `ρ`-neighbourhood of `S` is at most
`diam_∞ S + 2 ρ`. -/
theorem dinfDiam_siteNbhd_le : dinfDiam (siteNbhd S ρ) ≤ dinfDiam S + 2 * ρ := by
  refine dinfDiam_le_iff.2 fun a ha b hb ↦ ?_
  obtain ⟨x, hx, hax⟩ := mem_siteNbhd.1 ha
  obtain ⟨y, hy, hby⟩ := mem_siteNbhd.1 hb
  calc dinf a b ≤ dinf a x + dinf x y + dinf y b :=
        (dinf_triangle a y b).trans (Nat.add_le_add_right (dinf_triangle a x y) _)
    _ ≤ ρ + dinfDiam S + ρ := by
        rw [dinf_comm y b]
        exact Nat.add_le_add (Nat.add_le_add hax (dinf_le_dinfDiam hx hy)) hby
    _ = dinfDiam S + 2 * ρ := by ring

end CoreLean.WilsonLoop
