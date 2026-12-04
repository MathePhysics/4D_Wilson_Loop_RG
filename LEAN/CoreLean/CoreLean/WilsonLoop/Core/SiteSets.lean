import CoreLean.WilsonLoop.Core.Localisation

/-!
# Unions of cubes as sets of sites, and their distances

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares unions of cubes of different grids
(`def:label`, l.12620-12627: `Λ_j ⊂ Ω_j`, `S_j ⊂ Ω_j ∩ Z_j`, with `Ω_j`, `Λ_j` unions of cubes of
`π_j` and `S_j` a union of cubes of `𝗌_j`) and measures `ℓ^∞`-distances between them
(`eq:separation`, l.510; the separated labels after `def:label`, l.12629; the remark after
`def:step-regions`, l.12831).  All these sets are closed unions of cubes of grids of odd side
on the fine lattice, hence closed unions of the cells `Δ₀(x)` of side `a₀` of the fine sites
(the remark after `def:lattices`, l.182).  We describe such a set by the `Finset` of its fine
sites.

* Two closed unions of cells are contained in one another if and only if their sets of sites
  are.  The closure of the complement of a union of cells is the union of the other cells; so
  `S_j ⊂ Z_j`, `Z_j` the closure of the complement of `Λ_j`, means that no site of `S_j` is a
  site of `Λ_j`, and `Z_j` is described by the complement of the set of sites of `Λ_j`.
* Two closed cells `Δ₀(x)`, `Δ₀(y)` of side one (in units of `a₀`) have the `ℓ^∞`-distance
  `max (0, |x - y|_∞ - 1)` on the torus, coordinate by coordinate.  The distance of two unions
  of cells is the least of these numbers; it is an integer.  `CoreLean.WilsonLoop.DistGE D A B`
  says that it is at least `D`, and "greater than `D`" is `DistGE (D + 1)`.

## Main definitions

* `CoreLean.WilsonLoop.siteDist`: the `ℓ^∞`-distance `|x - y|_∞` of two sites of the torus.
* `CoreLean.WilsonLoop.DistGE D A B`: the `ℓ^∞`-distance of the unions of the cells of the
  sites of `A` and of `B` is at least `D`.
* `CoreLean.WilsonLoop.CubeGrid.inner`: the cubes of a grid contained in a set of sites.
* `CoreLean.WilsonLoop.CubeGrid.IsUnion`: a set of sites is (the set of sites of) a union of
  cubes of the grid.

## Main results

* `CoreLean.WilsonLoop.CubeGrid.isUnion_iff`: `X` is a union of cubes iff it is the union of the
  cubes it contains.
* `CoreLean.WilsonLoop.CubeGrid.IsUnion.of_dvd`: a union of cubes of a grid is a union of cubes
  of every finer grid of the same nested family.
* `CoreLean.WilsonLoop.CubeGrid.distGE_unionSites`: two unions of cubes of a grid of side `s`
  none of whose cubes are within the index distance `r` of each other have an `ℓ^∞`-distance
  of at least `r s` (Core, the proof of `lem:region-cascade`(v), l.12866: "two cubes of a grid
  of side `s` which do not touch have, in some coordinate, indices which differ by at least
  two, so that their points differ by at least `s` in that coordinate").
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks

/-! ### The distance of sites and of unions of cells -/

section Dist

variable {n : ℕ}

/-- The `ℓ^∞`-distance `|x - y|_∞` of two sites of the torus `(ℤ / n ℤ)⁴`, in units of the
spacing of the lattice. -/
def siteDist (x y : Site n) : ℕ := univ.sup fun μ => cd (x μ - y μ)

theorem cd_le_siteDist (x y : Site n) (μ : Fin 4) : cd (x μ - y μ) ≤ siteDist x y :=
  le_sup (f := fun μ => cd (x μ - y μ)) (mem_univ μ)

theorem siteDist_le_iff {x y : Site n} {d : ℕ} : siteDist x y ≤ d ↔ ∀ μ, cd (x μ - y μ) ≤ d := by
  simp [siteDist, Finset.sup_le_iff]

theorem siteDist_comm [NeZero n] (x y : Site n) : siteDist x y = siteDist y x := by
  simp only [siteDist, cd_sub_comm (x _)]

/-- The `ℓ^∞`-distance of the closed unions of the cells `Δ₀(x)`, `x ∈ A`, and `Δ₀(y)`,
`y ∈ B`, of side one is at least `D`: the cells of two sites at the distance `d` have the
distance `d - 1` (truncated at `0`).  The condition is empty if one of the sets is empty. -/
def DistGE (D : ℕ) (A B : Finset (Site n)) : Prop := ∀ x ∈ A, ∀ y ∈ B, D ≤ siteDist x y - 1

variable {D D' : ℕ} {A A' B B' : Finset (Site n)}

theorem DistGE.symm [NeZero n] (h : DistGE D A B) : DistGE D B A := fun y hy x hx => by
  rw [siteDist_comm]; exact h x hx y hy

theorem distGE_comm [NeZero n] : DistGE D A B ↔ DistGE D B A := ⟨DistGE.symm, DistGE.symm⟩

theorem DistGE.mono (h : DistGE D A B) (hD : D' ≤ D) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    DistGE D' A' B' := fun x hx y hy => hD.trans (h x (hA hx) y (hB hy))

theorem distGE_zero (A B : Finset (Site n)) : DistGE 0 A B := fun _ _ _ _ => Nat.zero_le _

/-- Sets at a positive distance are disjoint. -/
theorem DistGE.disjoint [NeZero n] (h : DistGE D A B) (hD : 0 < D) : Disjoint A B :=
  Finset.disjoint_left.2 fun x hxA hxB => by
    have := h x hxA x hxB
    have h0 : siteDist x x = 0 := Nat.le_zero.1 (siteDist_le_iff.2 fun μ => by simp [cd_zero])
    omega

theorem distGE_empty_left (D : ℕ) (B : Finset (Site n)) : DistGE D ∅ B := by
  simp [DistGE]

theorem distGE_union_left : DistGE D (A ∪ A') B ↔ DistGE D A B ∧ DistGE D A' B := by
  simp only [DistGE, mem_union]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

end Dist

/-! ### Unions of cubes as sets of sites -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- The cubes of the grid which are contained in a set of sites. -/
def inner (X : Finset (Site n)) : Finset g.Idx := univ.filter fun c => g.sites c ⊆ X

/-- A set of sites is (the set of the sites of) a union of cubes of the grid: with every site it
contains the cube of the site. -/
def IsUnion (X : Finset (Site n)) : Prop := ∀ x ∈ X, g.sites (g.cubeOf x) ⊆ X

variable {g} {X Y : Finset (Site n)}

@[simp]
theorem mem_inner {c : g.Idx} : c ∈ g.inner X ↔ g.sites c ⊆ X := by simp [inner]

theorem unionSites_inner_subset (X : Finset (Site n)) : g.unionSites (g.inner X) ⊆ X :=
  fun x hx => (mem_inner.1 (mem_unionSites.1 hx)) (mem_sites_cubeOf x)

/-- A union of cubes is the union of the cubes which it contains. -/
theorem isUnion_iff : g.IsUnion X ↔ g.unionSites (g.inner X) = X := by
  refine ⟨fun h => (unionSites_inner_subset X).antisymm fun x hx =>
    mem_unionSites.2 (mem_inner.2 (h x hx)), fun h x hx => ?_⟩
  rw [← h] at hx ⊢
  exact fun y hy => mem_unionSites.2 (by rw [mem_sites.1 hy]; exact mem_unionSites.1 hx)

theorem IsUnion.unionSites_inner (h : g.IsUnion X) : g.unionSites (g.inner X) = X :=
  isUnion_iff.1 h

theorem isUnion_unionSites (Y : Finset g.Idx) : g.IsUnion (g.unionSites Y) := fun x hx y hy =>
  mem_unionSites.2 (by rw [mem_sites.1 hy]; exact mem_unionSites.1 hx)

theorem isUnion_iff_exists : g.IsUnion X ↔ ∃ Y, g.unionSites Y = X :=
  ⟨fun h => ⟨_, h.unionSites_inner⟩, fun ⟨_, hY⟩ => hY ▸ isUnion_unionSites _⟩

@[simp]
theorem inner_unionSites (Y : Finset g.Idx) : g.inner (g.unionSites Y) = Y := by
  ext c
  rw [mem_inner, ← unionSites_singleton, unionSites_subset_unionSites, singleton_subset_iff]

/-- A site lies in a union of cubes iff the centre of its cube does. -/
theorem IsUnion.mem_iff_centre (h : g.IsUnion X) (x : Site n) :
    x ∈ X ↔ g.centre (g.cubeOf x) ∈ X := by
  refine ⟨fun hx => h x hx (centre_mem_sites _), fun hc => ?_⟩
  have := h _ hc
  rw [cubeOf_centre] at this
  exact this (mem_sites_cubeOf x)

theorem isUnion_univ : g.IsUnion univ := fun _ _ _ _ => mem_univ _

theorem isUnion_empty : g.IsUnion ∅ := fun _ hx => absurd hx (notMem_empty _)

theorem IsUnion.compl (h : g.IsUnion X) : g.IsUnion Xᶜ := by
  obtain ⟨Y, rfl⟩ := isUnion_iff_exists.1 h
  rw [← unionSites_compl]
  exact isUnion_unionSites _

theorem IsUnion.union (hX : g.IsUnion X) (hY : g.IsUnion Y) : g.IsUnion (X ∪ Y) :=
  fun x hx => (mem_union.1 hx).elim (fun h => (hX x h).trans subset_union_left)
    (fun h => (hY x h).trans subset_union_right)

theorem IsUnion.inter (hX : g.IsUnion X) (hY : g.IsUnion Y) : g.IsUnion (X ∩ Y) :=
  fun x hx => subset_inter (hX x (mem_inter.1 hx).1) (hY x (mem_inter.1 hx).2)

theorem IsUnion.sdiff (hX : g.IsUnion X) (hY : g.IsUnion Y) : g.IsUnion (X \ Y) := by
  rw [sdiff_eq_inter_compl]
  exact hX.inter hY.compl

/-- A union of cubes of a grid is a union of cubes of every grid whose side divides its side
(the grids of the Core are nested, the remark after `def:grids`, l.495). -/
theorem IsUnion.of_dvd {G : CubeGrid n} (hgG : g.side ∣ G.side) (h : G.IsUnion X) :
    g.IsUnion X := fun x hx y hy => by
  refine h x hx (mem_sites.2 ?_)
  rw [← parent_cubeOf hgG, ← parent_cubeOf hgG x, mem_sites.1 hy]

/-- A site whose cube lies within the index distance `r` of the cube `c` in every coordinate lies
within the `ℓ^∞`-distance `(s - 1) / 2 + s r` of the centre of `c`, `s` the side of the grid. -/
theorem siteDist_centre_le {x : Site n} {c : g.Idx} {r : ℕ}
    (h : ∀ μ, cd (g.cubeOf x μ - c μ) ≤ r) :
    siteDist x (g.centre c) ≤ (g.side - 1) / 2 + g.side * r :=
  siteDist_le_iff.2 fun μ => by
    rw [centre, cd_sub_blockCtr_le_iff g.side_mul_num g.odd_side]
    exact h μ

/-- Two unions of cubes of a grid of side `s`, no cube of one of which lies within the index
distance `r` of a cube of the other, have an `ℓ^∞`-distance of at least `r s`. -/
theorem distGE_unionSites {r : ℕ} {X Y : Finset g.Idx}
    (h : ∀ c ∈ X, ∀ c' ∈ Y, ¬ Cubes.Near r c c') :
    DistGE (r * g.side) (g.unionSites X) (g.unionSites Y) := by
  intro x hx y hy
  obtain ⟨μ, hμ⟩ : ∃ μ, r < cd (g.cubeOf y μ - g.cubeOf x μ) := by
    by_contra! h'
    exact h _ (mem_unionSites.1 hx) _ (mem_unionSites.1 hy) h'
  have hy' : ¬ cd (y μ - g.centre (g.cubeOf x) μ) ≤ (g.side - 1) / 2 + g.side * r := by
    rw [centre, cd_sub_blockCtr_le_iff g.side_mul_num g.odd_side]
    exact not_le.2 hμ
  have hx' : cd (x μ - g.centre (g.cubeOf x) μ) ≤ (g.side - 1) / 2 :=
    cd_sub_blockCtr_blockIdx_le g.side_mul_num g.odd_side (x μ)
  have htri := cd_sub_le (y μ) (x μ) (g.centre (g.cubeOf x) μ)
  have hxy := cd_le_siteDist x y μ
  rw [cd_sub_comm] at hxy
  rw [mul_comm] at hy'
  omega

end CubeGrid

end WilsonLoop

end CoreLean
