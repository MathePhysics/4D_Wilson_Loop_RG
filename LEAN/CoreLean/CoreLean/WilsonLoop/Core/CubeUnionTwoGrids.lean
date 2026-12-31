module

public import CoreLean.WilsonLoop.Core.CollectedFamily
public import CoreLean.WilsonLoop.Core.ContractedLayers

/-!
# Unions of cubes in a grid and in a coarser one

A union `X` of cubes of a grid `G` is a union of cubes of every grid `g` whose side divides that of
`G` (`CubeGrid.refine`).  This file compares the cubes and the enlargements of `X` in the two grids:
`a` layers of cubes of `g` lie in `b` layers of cubes of `G` if `a side_g ≤ b side_G`, and contain
them if `b side_G ≤ a side_g`.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.sites_subset_unionSites_iff`: a cube of `g` lies in `X` iff its
  parent is a cube of `X`.
* `CubeGrid.parent_surjective`, `CubeGrid.refine_injective`: every cube of `G` contains one of `g`,
  and `X` is determined by its cubes in `g`.
* `CubeGrid.cover_refine`, `CubeGrid.IsUnion.refine_cover`: the cubes of `G` with a cube in a union
  of cubes, for unions of cubes of `G`.
* `CubeGrid.meet_refine`: the cubes of `G` which meet the refinement of a union `X` of its cubes
  form `X^∼`.
* `CubeGrid.unionSites_enlargeIter_refine_subset`, `CubeGrid.unionSites_enlargeIter_subset_refine`:
  the comparison of the enlargements.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:parameters`(ii), `lem:step-gluing`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.CubeGrid

open Blocks Cubes

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- A cube of a grid lies in a union of cubes of a coarser grid iff its parent is one of them. -/
theorem sites_subset_unionSites_iff (h : g.side ∣ G.side) {c : g.Idx} {X : Finset G.Idx} :
    g.sites c ⊆ G.unionSites X ↔ parent g G c ∈ X := by
  rw [← mem_inner, inner_unionSites_of_dvd h, mem_refine]

/-- A cube of a grid lies in the complement of a union of cubes of a coarser grid iff it does not
lie in the union. -/
theorem sites_subset_unionSites_compl_iff (h : g.side ∣ G.side) {c : g.Idx} {X : Finset G.Idx} :
    g.sites c ⊆ G.unionSites Xᶜ ↔ ¬g.sites c ⊆ G.unionSites X := by
  rw [sites_subset_unionSites_iff h, sites_subset_unionSites_iff h, mem_compl]

/-- Every cube of the coarser grid contains a cube of the finer one. -/
theorem parent_surjective (h : g.side ∣ G.side) : Function.Surjective (parent g G) := fun Q ↦
  ⟨g.cubeOf (G.centre Q), by rw [parent_cubeOf h, cubeOf_centre]⟩

/-- A union of cubes of the coarser grid is determined by its cubes in the finer one. -/
theorem refine_injective (h : g.side ∣ G.side) : Function.Injective (refine g G) := fun X X' hX ↦ by
  ext Q
  obtain ⟨c, rfl⟩ := parent_surjective h Q
  rw [← mem_refine, hX, mem_refine]

/-- The cubes of the coarser grid with a cube in a union `X` of its cubes are the cubes of `X`. -/
theorem cover_refine (h : g.side ∣ G.side) (X : Finset G.Idx) : cover g G (refine g G X) = X := by
  refine (cover_subset_iff.2 Subset.rfl).antisymm fun Q hQ ↦ ?_
  obtain ⟨c, rfl⟩ := parent_surjective h Q
  exact mem_cover.2 ⟨c, mem_refine.2 hQ, rfl⟩

/-- **The cubes of a coarser grid which meet the refinement of a union of its cubes**: for nested
grids, `(X^{(g)})' = X^∼`, the cubes of `G` touching a cube of `X` (Core `def:step-regions`, where
`X'` is the set of the cubes which *meet* `X`, closed cubes).  A cube `Q` touching `P ∈ X` contains
the cube of `g` at its corner next to `P`, which touches the cube of `g` at the corner of `P` next
to `Q`.

This is `CubeGrid.meet_cover` (`Core/StepComponentPieces.lean`) for `H = G`, proved here directly
so that the geometry of two grids does not import the components of a step. -/
theorem meet_refine (h : g.side ∣ G.side) (X : Finset G.Idx) :
    meet g G (refine g G X) = enlarge X := by
  ext Q
  constructor
  · intro hQ
    obtain ⟨q, rfl, c, hc, hcq⟩ := mem_meet.1 hQ
    exact mem_enlarge.2 ⟨_, mem_refine.1 hc, Touch.parent h hcq⟩
  · intro hQ
    obtain ⟨P, hP, hPQ⟩ := mem_enlarge.1 hQ
    obtain ⟨δ, hδ, rfl⟩ := near_iff_exists_int.1 hPQ
    obtain ⟨a, ha⟩ := odd_div_side h
    have hmul : (2 * a + 1) * G.num = g.num := ha ▸ div_side_mul_num h
    have h1 : ∀ μ, (δ μ).natAbs ≤ 1 := fun μ ↦ by
      have := hδ μ
      rw [Nat.cast_one, abs_le] at this
      omega
    set c : g.Idx := fun μ ↦ blockCtr (2 * a + 1) (P μ) + ((δ μ * a : ℤ) : ZMod g.num)
    have hc : parent g G c = P := by
      refine funext fun μ ↦ ?_
      rw [parent, ha, ← cd_sub_blockCtr_le_iff_eq hmul (odd_two_mul_add_one a),
        show (2 * a + 1 - 1) / 2 = a by omega]
      refine le_of_eq_of_le (congrArg cd (add_sub_cancel_left _ _)) ((cd_intCast_le _).trans ?_)
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact (Nat.mul_le_mul_right a (h1 μ)).trans_eq (one_mul a)
    obtain ⟨q, hq, hqc⟩ := (exists_parent_eq_near_iff h (P + fun μ ↦ (δ μ : ZMod G.num)) c 1).2
      fun μ ↦ by
        rw [ha, show (2 * a + 1 - 1) / 2 = a by omega, Pi.add_apply, blockCtr_add hmul,
          blockCtr_eq_intCast hmul (t := δ μ) rfl]
        have e : c μ - (blockCtr (2 * a + 1) (P μ) +
            ((((2 * a + 1 : ℕ) : ℤ) * δ μ : ℤ) : ZMod g.num)) =
            ((-(δ μ * (a + 1)) : ℤ) : ZMod g.num) := by
          simp only [c]
          push_cast
          ring
        rw [e]
        refine (cd_intCast_le _).trans ?_
        rw [Int.natAbs_neg, Int.natAbs_mul]
        exact (Nat.mul_le_mul_right _ (h1 μ)).trans_eq (by omega)
    exact mem_meet.2 ⟨q, hq, c, mem_refine.2 (hc ▸ hP), hqc.symm⟩

/-- A union of cubes of the finer grid which is a union of cubes of the coarser one consists of the
cubes in the cubes of the coarser grid which meet it. -/
theorem IsUnion.refine_cover (h : g.side ∣ G.side) {X : Finset g.Idx}
    (hX : G.IsUnion (g.unionSites X)) : refine g G (cover g G X) = X := by
  refine Subset.antisymm ?_ (subset_refine_cover X)
  rw [← unionSites_subset_unionSites, unionSites_refine h, ← hX.unionSites_inner]
  refine unionSites_mono ?_
  rw [cover_subset_iff_unionSites h, hX.unionSites_inner]

/-- **The enlargements of a union `X` of cubes of a grid, in a finer grid and in its own**: `a`
layers of cubes of the finer grid lie in `b` layers of cubes of the grid of `X`, if
`a side_g ≤ b side_G`. -/
theorem unionSites_enlargeIter_refine_subset (h : g.side ∣ G.side) {a b : ℕ}
    (hab : a * g.side ≤ b * G.side) (X : Finset G.Idx) :
    g.unionSites (enlargeIter a (refine g G X)) ⊆ G.unionSites (enlargeIter b X) := by
  rw [unionSites_enlargeIter_refine h, unionSites_enlargeIter]
  exact biUnion_mono fun Q _ ↦ siteBox_mono _ (Nat.add_le_add_left hab _)

/-- **The enlargements of a union `X` of cubes of a grid, in its own grid and in a finer one**: `b`
layers of cubes of the grid of `X` lie in `a` layers of cubes of the finer grid, if
`b side_G ≤ a side_g`. -/
theorem unionSites_enlargeIter_subset_refine (h : g.side ∣ G.side) {a b : ℕ}
    (hab : b * G.side ≤ a * g.side) (X : Finset G.Idx) :
    G.unionSites (enlargeIter b X) ⊆ g.unionSites (enlargeIter a (refine g G X)) := by
  rw [unionSites_enlargeIter_refine h, unionSites_enlargeIter]
  exact biUnion_mono fun Q _ ↦ siteBox_mono _ (Nat.add_le_add_left hab _)

end CoreLean.WilsonLoop.CubeGrid
