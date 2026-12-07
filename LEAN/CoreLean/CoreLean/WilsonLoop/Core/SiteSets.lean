import CoreLean.WilsonLoop.Core.Localisation

/-!
# Unions of cubes as sets of sites, and their distances

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares unions of cubes of different grids
(`def:label`: `Λ_j ⊂ Ω_j`, `S_j ⊂ Ω_j ∩ Z_j`, with `Ω_j`, `Λ_j` unions of cubes of
`π_j` and `S_j` a union of cubes of `𝗌_j`) and measures `ℓ^∞`-distances between them
(`eq:separation`; the separated labels after `def:label`; the remark after
`def:step-regions`).  All these sets are closed unions of cubes of grids of odd side
on the fine lattice, hence closed unions of the cells `Δ₀(x)` of side `a₀` of the fine sites
(the remark after `def:lattices`).  We describe such a set by the `Finset` of its fine
sites.

* Two closed unions of cells are contained in one another if and only if their sets of sites
  are.  The closure of the complement of a union of cells is the union of the other cells; so
  `S_j ⊂ Z_j`, `Z_j` the closure of the complement of `Λ_j`, means that no site of `S_j` is a
  site of `Λ_j`, and `Z_j` is described by the complement of the set of sites of `Λ_j`.
* Two closed cells `Δ₀(x)`, `Δ₀(y)` of side one (in units of `a₀`) have the `ℓ^∞`-distance
  `max (0, |x - y|_∞ - 1)` on the torus, coordinate by coordinate.  The distance of two unions
  of cells is the least of these numbers; it is an integer.  The distance of two sites is
  upstream's `CoreLean.Blocks.dinf`.  `CoreLean.WilsonLoop.DistGE D A B`
  says that it is at least `D`, and "greater than `D`" is `DistGE (D + 1)`.

## Main definitions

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
  of at least `r s` (Core, the proof of `lem:region-cascade`(v): "two cubes of a grid
  of side `s` which do not touch have, in some coordinate, indices which differ by at least
  two, so that their points differ by at least `s` in that coordinate").
* `CoreLean.WilsonLoop.CubeGrid.exists_dinf_le_one_of_touch`: conversely, two touching cubes
  contain sites at the distance at most `1`.
* `CoreLean.WilsonLoop.DistGE.compl_of_forall_distGE_mem`: if `Y` contains the sites at the
  distance `D` from `Xᶜ`, a set at the distance `D + e` from `Xᶜ` is at the distance `e` from
  `Yᶜ`.
* `CoreLean.WilsonLoop.CubeGrid.dinf_le_side_sub_one_of_mem_sites`: two sites of a cube of side
  `s` lie within the distance `s - 1`.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks

/-! ### The distance of sites and of unions of cells -/

section Dist

variable {n : ℕ}

/-- The `ℓ^∞`-distance of the closed unions of the cells `Δ₀(x)`, `x ∈ A`, and `Δ₀(y)`,
`y ∈ B`, of side one is at least `D`: the cells of two sites at the distance `d` have the
distance `d - 1` (truncated at `0`).  The condition is empty if one of the sets is empty. -/
def DistGE (D : ℕ) (A B : Finset (Site n)) : Prop := ∀ x ∈ A, ∀ y ∈ B, D ≤ dinf x y - 1

variable {D D' : ℕ} {A A' B B' : Finset (Site n)}

theorem DistGE.symm [NeZero n] (h : DistGE D A B) : DistGE D B A := fun y hy x hx => by
  rw [dinf_comm]; exact h x hx y hy

theorem distGE_comm [NeZero n] : DistGE D A B ↔ DistGE D B A := ⟨DistGE.symm, DistGE.symm⟩

theorem DistGE.mono (h : DistGE D A B) (hD : D' ≤ D) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    DistGE D' A' B' := fun x hx y hy => hD.trans (h x (hA hx) y (hB hy))

theorem distGE_zero (A B : Finset (Site n)) : DistGE 0 A B := fun _ _ _ _ => Nat.zero_le _

/-- Sets at a positive distance are disjoint. -/
theorem DistGE.disjoint [NeZero n] (h : DistGE D A B) (hD : 0 < D) : Disjoint A B :=
  Finset.disjoint_left.2 fun x hxA hxB => by
    have := h x hxA x hxB
    simp only [dinf_self, zero_tsub, Nat.le_zero] at this
    omega

/-- If `A` and `B` have the distance `D`, a site within the `ℓ^∞`-distance `D` of a site of `B`
outside `A` lies outside `A`: the cells of two distinct sites at the distance `d ≤ D` have the
distance `d - 1 < D`.  In particular a set `X ⊇ B` with `DistGE D Xᶜ B` contains every site
within the distance `D` of `B`. -/
theorem DistGE.notMem_of_dinf_le [NeZero n] (h : DistGE D A B) {x y : Site n} (hy : y ∈ B)
    (hyA : y ∉ A) (hxy : dinf x y ≤ D) : x ∉ A := fun hx ↦ by
  rcases eq_or_ne x y with rfl | hne
  · exact hyA hx
  · have h1 := h x hx y hy
    have h2 := dinf_pos.2 hne
    omega

/-- **A set far from `B` contains a neighbourhood of `B`**: if the complement of `X` has the
distance `D > 0` from `B`, then `X` contains every site within the `ℓ^∞`-distance `D` of `B`. -/
theorem DistGE.mem_of_dinf_le [NeZero n] {X : Finset (Site n)} (h : DistGE D Xᶜ B) (hD : 0 < D)
    {x y : Site n} (hy : y ∈ B) (hxy : dinf x y ≤ D) : x ∈ X := by
  by_contra hx
  exact h.notMem_of_dinf_le hy (fun h' ↦ disjoint_left.1 (h.disjoint hD) h' hy) hxy
    (mem_compl.2 hx)

@[simp]
theorem distGE_empty_left (D : ℕ) (B : Finset (Site n)) : DistGE D ∅ B := by
  simp [DistGE]

@[simp]
theorem distGE_empty_right (D : ℕ) (A : Finset (Site n)) : DistGE D A ∅ := by
  simp [DistGE]

theorem distGE_union_left : DistGE D (A ∪ A') B ↔ DistGE D A B ∧ DistGE D A' B := by
  simp only [DistGE, mem_union]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

/-- A set is at the distance `D` from a site `x` iff each of its sites `z` has
`D ≤ |z - x|_∞ - 1`.  (For `D = 0` the condition is empty, so it is not `D < |z - x|_∞`; for
`D > 0` it is, `distGE_singleton_right_iff_of_pos`.) -/
@[simp]
theorem distGE_singleton_right_iff {x : Site n} :
    DistGE D A {x} ↔ ∀ z ∈ A, D ≤ dinf z x - 1 := by
  simp [DistGE]

/-- A site `x` is at the distance `D` from a set iff `D ≤ |x - z|_∞ - 1` for each of its sites
`z`. -/
@[simp]
theorem distGE_singleton_left_iff {x : Site n} :
    DistGE D {x} B ↔ ∀ z ∈ B, D ≤ dinf x z - 1 := by
  simp [DistGE]

/-- For `D > 0`, a set is at the distance `D` from a site `x` iff its sites are at an
`ℓ^∞`-distance greater than `D` from `x`. -/
theorem distGE_singleton_right_iff_of_pos {x : Site n} (hD : 0 < D) :
    DistGE D A {x} ↔ ∀ z ∈ A, D < dinf z x := by
  rw [distGE_singleton_right_iff]
  exact forall₂_congr fun _ _ ↦ by omega

/-- For `D > 0`, a site `x` is at the distance `D` from a set iff its sites are at an
`ℓ^∞`-distance greater than `D` from `x`. -/
theorem distGE_singleton_left_iff_of_pos {x : Site n} (hD : 0 < D) :
    DistGE D {x} B ↔ ∀ z ∈ B, D < dinf x z := by
  rw [distGE_singleton_left_iff]
  exact forall₂_congr fun _ _ ↦ by omega

/-- A site which is not at the distance `D` from `A` lies within the `ℓ^∞`-distance `D` of a site
of `A`. -/
theorem exists_dinf_le_of_not_distGE {x : Site n}
    (h : ¬ DistGE D A {x}) : ∃ z ∈ A, dinf z x ≤ D := by
  simp only [distGE_singleton_right_iff, not_forall, not_le] at h
  obtain ⟨z, hz, hzx⟩ := h
  exact ⟨z, hz, by omega⟩

/-- **The distance to the complement of a set of deep points**: if `Y` contains every site at the
distance `D` from `Xᶜ`, then a set at the distance `D + e` from `Xᶜ` is at the distance `e` from
`Yᶜ`.  A site `w ∉ Y` lies within `D` of a site `z ∉ X`, and the triangle inequality at `z`
gives the rest. -/
theorem DistGE.compl_of_forall_distGE_mem [NeZero n] {X Y : Finset (Site n)} {e : ℕ}
    (hY : ∀ w, DistGE D Xᶜ {w} → w ∈ Y) (h : DistGE (D + e) Xᶜ A) : DistGE e Yᶜ A := by
  intro w hw y hy
  obtain ⟨z, hz, hzw⟩ := exists_dinf_le_of_not_distGE fun h' ↦ mem_compl.1 hw (hY w h')
  have := h z hz y hy
  have := dinf_triangle z w y
  omega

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

/-- The centre of a cube lies in a union of cubes iff the cube does. -/
theorem IsUnion.centre_mem_iff (h : g.IsUnion X) (c : g.Idx) : g.centre c ∈ X ↔ g.sites c ⊆ X := by
  refine ⟨fun hc => ?_, fun hc => hc (centre_mem_sites c)⟩
  simpa [cubeOf_centre] using h _ hc

/-- A cube is a union of cubes of its grid. -/
theorem isUnion_sites (c : g.Idx) : g.IsUnion (g.sites c) := fun _ hx => by
  rw [mem_sites.1 hx]

theorem isUnion_univ : g.IsUnion univ := fun _ _ _ _ => mem_univ _

theorem isUnion_empty : g.IsUnion ∅ := fun _ hx => absurd hx (notMem_empty _)

/-- Every set of sites is a union of cubes of a grid of side `1`, whose cubes are the sites. -/
theorem isUnion_of_side_eq_one (hg : g.side = 1) (X : Finset (Site n)) : g.IsUnion X :=
  fun x hx y hy => by
    have hc : ∀ z : Site n, g.centre (g.cubeOf z) = z := fun z =>
      centre_cubeOf_eq_self_iff.2 fun μ => ⟨(z μ).val, by rw [hg]; simp⟩
    rwa [← hc y, mem_sites.1 hy, hc x]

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
(the grids of the Core are nested, the remark after `def:grids`). -/
theorem IsUnion.of_dvd {G : CubeGrid n} (hgG : g.side ∣ G.side) (h : G.IsUnion X) :
    g.IsUnion X := fun x hx y hy => by
  refine h x hx (mem_sites.2 ?_)
  rw [← parent_cubeOf hgG, ← parent_cubeOf hgG x, mem_sites.1 hy]

/-- A site whose cube lies within the index distance `r` of the cube `c` in every coordinate lies
within the `ℓ^∞`-distance `(s - 1) / 2 + s r` of the centre of `c`, `s` the side of the grid. -/
theorem dinf_centre_le {x : Site n} {c : g.Idx} {r : ℕ}
    (h : ∀ μ, cd (g.cubeOf x μ - c μ) ≤ r) :
    dinf x (g.centre c) ≤ (g.side - 1) / 2 + g.side * r :=
  dinf_le_iff.2 fun μ => by
    rw [centre, cd_sub_blockCtr_le_iff g.side_mul_num g.odd_side]
    exact h μ

/-- A cube of side `s` lies in the `ℓ^∞`-ball of radius `(s - 1) / 2` about its centre. -/
theorem sites_subset_siteBox (c : g.Idx) : g.sites c ⊆ siteBox (g.centre c) ((g.side - 1) / 2) :=
  fun x hx ↦ mem_siteBox.2 <| by
    simpa using dinf_centre_le (g := g) (r := 0) fun μ ↦ by simp [mem_sites.1 hx, cd_zero]

/-- Two sites of a cube of side `s` lie within the `ℓ^∞`-distance `s - 1`. -/
theorem dinf_le_side_sub_one_of_mem_sites {c : g.Idx} {x y : Site n} (hx : x ∈ g.sites c)
    (hy : y ∈ g.sites c) : dinf x y ≤ g.side - 1 := by
  have hx' := mem_siteBox.1 (sites_subset_siteBox c hx)
  have hy' := mem_siteBox.1 (sites_subset_siteBox c hy)
  have htri := dinf_triangle x (g.centre c) y
  rw [dinf_comm (g.centre c) y] at htri
  obtain ⟨a, ha⟩ := g.odd_side
  omega

/-- Two sites of the same cube of a grid of side `s` lie within the `ℓ^∞`-distance `s - 1`. -/
theorem dinf_le_side_sub_one {x y : Site n} (h : g.cubeOf x = g.cubeOf y) :
    dinf x y ≤ g.side - 1 :=
  dinf_le_side_sub_one_of_mem_sites (mem_sites_cubeOf x) (mem_sites.2 h.symm)

/-- Two unions of cubes of a grid of side `s`, no cube of one of which lies within the index
distance `r` of a cube of the other, have an `ℓ^∞`-distance of at least `r s`. -/
theorem distGE_unionSites {r : ℕ} {X Y : Finset g.Idx}
    (h : ∀ c ∈ X, ∀ c' ∈ Y, ¬ Cubes.Near r c c') :
    DistGE (r * g.side) (g.unionSites X) (g.unionSites Y) := by
  intro x hx y hy
  obtain ⟨μ, hμ⟩ : ∃ μ, r < cd (g.cubeOf y μ - g.cubeOf x μ) := by
    by_contra! h'
    exact h _ (mem_unionSites.1 hx) _ (mem_unionSites.1 hy) (Cubes.near_iff'.2 h')
  have hy' : ¬ cd (y μ - g.centre (g.cubeOf x) μ) ≤ (g.side - 1) / 2 + g.side * r := by
    rw [centre, cd_sub_blockCtr_le_iff g.side_mul_num g.odd_side]
    exact not_le.2 hμ
  have hx' : cd (x μ - g.centre (g.cubeOf x) μ) ≤ (g.side - 1) / 2 :=
    cd_sub_blockCtr_blockIdx_le g.side_mul_num g.odd_side (x μ)
  have htri := cd_sub_le (y μ) (x μ) (g.centre (g.cubeOf x) μ)
  have hxy := cd_le_dinf x y μ
  rw [cd_sub_comm] at hxy
  rw [mul_comm] at hy'
  omega

/-- **Sites within the distance `r` lie in cubes within the index distance `r`**: the cubes of a
grid of two sites at the `ℓ^∞`-distance at most `r` are `Cubes.Near r`. -/
theorem near_cubeOf_of_dinf_le {x y : Site n} {r : ℕ} (h : dinf x y ≤ r) :
    Cubes.Near r (g.cubeOf x) (g.cubeOf y) := Cubes.near_iff.2 fun μ ↦ by
  simp only [cubeOf]
  rw [← cd_sub_blockCtr_le_iff g.side_mul_num g.odd_side]
  calc cd (x μ - blockCtr g.side (blockIdx g.side g.num (y μ)))
      ≤ cd (x μ - y μ) + cd (y μ - blockCtr g.side (blockIdx g.side g.num (y μ))) :=
        cd_sub_le _ _ _
    _ ≤ r + (g.side - 1) / 2 :=
        add_le_add (dinf_le_iff.1 h μ) (cd_sub_blockCtr_blockIdx_le g.side_mul_num g.odd_side _)
    _ ≤ (g.side - 1) / 2 + g.side * r := by
        rw [add_comm]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left r g.side_pos) _

/-- **Touching cubes have neighbouring sites**: two cubes of a grid whose indices differ by at
most one in each coordinate (`Cubes.Touch`, they have a point in common, Core,
`def:localisation`(i)) contain sites at the `ℓ^∞`-distance at most `1`. -/
theorem exists_dinf_le_one_of_touch {c c' : g.Idx} (h : Cubes.Touch c c') :
    ∃ x ∈ g.sites c, ∃ y ∈ g.sites c', dinf x y ≤ 1 := by
  set k := (g.side - 1) / 2 with hk
  have hs : (g.side : ℤ) = 2 * k + 1 := by obtain ⟨a, ha⟩ := g.odd_side; omega
  -- the index difference `t μ ∈ {-1, 0, 1}` in each coordinate
  set t : Fin 4 → ℤ := fun μ ↦ (c' μ - c μ).valMinAbs
  have ht μ : (t μ).natAbs ≤ 1 := Cubes.near_iff'.1 h μ
  have hct μ : g.centre c' μ - g.centre c μ = ((g.side * t μ : ℤ) : ZMod n) := by
    rw [centre, centre, ← blockCtr_sub g.side_mul_num,
      blockCtr_eq_intCast g.side_mul_num (ZMod.coe_valMinAbs _)]
  have hcd {a : ℤ} (ha : a.natAbs ≤ k) : cd (a : ZMod n) ≤ k := (cd_intCast_le a).trans ha
  have hmem {x : Site n} {c₀ : g.Idx} (hx : ∀ μ, cd (x μ - g.centre c₀ μ) ≤ k) :
      x ∈ g.sites c₀ :=
    mem_sites.2 (funext fun μ ↦
      (cd_sub_blockCtr_le_iff_eq g.side_mul_num g.odd_side (x μ) (c₀ μ)).1 (hx μ))
  refine ⟨fun μ ↦ g.centre c μ + ((t μ * k : ℤ) : ZMod n), hmem fun μ ↦ ?_,
    fun μ ↦ g.centre c μ + ((t μ * (k + 1) : ℤ) : ZMod n), hmem fun μ ↦ ?_,
    dinf_le_iff.2 fun μ ↦ ?_⟩
  · rw [add_sub_cancel_left]
    exact hcd (by simpa [Int.natAbs_mul] using Nat.mul_le_mul_right k (ht μ))
  · rw [show ∀ p q a : ZMod n, p + a - q = a - (q - p) by intros; ring, hct, ← Int.cast_sub]
    exact hcd (by
      rw [show t μ * (k + 1) - g.side * t μ = -(t μ * k) by rw [hs]; ring, Int.natAbs_neg]
      simpa [Int.natAbs_mul] using Nat.mul_le_mul_right k (ht μ))
  · rw [add_sub_add_left_eq_sub, ← Int.cast_sub,
      show t μ * k - t μ * (k + 1) = -t μ by ring]
    exact (cd_intCast_le _).trans (by rw [Int.natAbs_neg]; exact ht μ)

end CubeGrid

end WilsonLoop

end CoreLean
