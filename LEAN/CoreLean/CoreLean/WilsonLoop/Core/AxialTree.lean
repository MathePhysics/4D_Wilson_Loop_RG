module

public import CoreLean.CubeGauge
public import CoreLean.WilsonLoop.Core.Filling
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Lattice.RootedForest

@[expose] public section

/-!
# The tree of `lem:axial-poincare` of a set of sites, and the gauge of a box

The tree of a box `P = {x₀ + m | 0 ≤ m_μ < ℓ_μ}` of the lattice consists, for every point
`x ∈ P`, of the path from `x₀` to `x` which changes the coordinates in the order `3, 2, 1, 0`
(Core, `lem:axial-poincare`, `lem:cube-gauge`): the bonds of the direction `0`, those of the
direction `1` with `m₀ = 0`, and so on.  It is defined here for every finite set `Q` of sites, as
the positive bonds `(y, y + e_ν)` with both ends in `Q` such that `y - e_μ ∉ Q` for `μ < ν`; on a
box which does not wrap around the torus it is upstream's `CoreLean.IsTree`
(`mem_axialTree_box_iff`).  A gauge field which equals `1` on the tree of a box and has small
plaquettes in the box is close to `1` on the bonds of the box (Core, `lem:box-gauges`(i), upstream's
`CoreLean.cube_gauge_tree`).

## Main definitions

* `CoreLean.WilsonLoop.axialTree Q`: the tree of `lem:axial-poincare` of a set `Q` of sites.
* `CoreLean.WilsonLoop.axialRoot Q`: the bond `(y - e_0, y)` at the root `y` of the tree
  (Core, `def:box-background`(ii)).
* `CoreLean.WilsonLoop.axialParentBond Q y`: the bond of the tree or the root bond which ends at
  `y`.
* `CoreLean.WilsonLoop.axialRootedForest`: the tree of a box shorter than the torus and its root
  bond, as a forest which spans the box and is rooted outside it (`RootedForest`).

## Main statements

* `CoreLean.WilsonLoop.pt_mem_box_iff`, `CoreLean.WilsonLoop.exists_pt_eq_of_mem_box`: the points
  of a box which does not wrap are the points `pt x₀ m` with `m` in the box.
* `CoreLean.WilsonLoop.mem_axialTree_box_iff`: on such a box `axialTree` is upstream's tree
  `CoreLean.IsTree`.
* `CoreLean.WilsonLoop.sub_unit_mem_axialTree_box_iff`,
  `CoreLean.WilsonLoop.sub_unit_mem_axialRoot_box_iff`: the bond of the tree which ends at
  `x₀ + m'` is in the direction of the first nonzero coordinate of `m'`, and the root bond ends at
  the corner; `exists_mem_axialTree_union_axialRoot_add_unit_eq`,
  `eq_of_add_unit_eq_of_mem_axialTree_union_axialRoot`: every point of the box is the end of
  exactly one bond of the tree or of the root bond.
* `CoreLean.WilsonLoop.exists_mem_bondEnds_of_mem_axialTree`,
  `CoreLean.WilsonLoop.exists_mem_bondEnds_of_mem_axialRoot`: the bonds of the tree and the root
  bond have an end in the set.
* `CoreLean.WilsonLoop.GField.hs_sub_one_le_of_eq_one_on_axialTree`,
  `GField.norm_sub_one_le_of_eq_one_on_axialTree`: `lem:box-gauges`(i).

## References

* Core, `lem:axial-poincare`, `lem:cube-gauge`, `lem:box-gauges`, `def:box-background`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

variable {m : ℕ} [NeZero m]

/-! ### The tree and its root -/

/-- **The tree of `lem:axial-poincare`** of a set `Q` of sites (Core): the positive bonds
`(y, y + e_ν)` with both ends in `Q` such that `y - e_μ ∉ Q` for `μ < ν`.  For a box with the
corner `x₀` these are the bonds of the paths from `x₀` which change the coordinates in the order
`3, 2, 1, 0` (`mem_axialTree_box_iff`). -/
def axialTree (Q : Finset (Site m)) : Finset (Fin 4 × Site m) :=
  univ.filter fun b ↦ b.2 ∈ Q ∧ b.2 + unit m b.1 ∈ Q ∧ ∀ μ < b.1, b.2 - unit m μ ∉ Q

/-- **The bond at the root of the tree** (Core, `def:box-background`(ii)): the positive bond
`(y - e_0, y)` for the points `y ∈ Q` with `y - e_μ ∉ Q` for all `μ`; for a box, `y` is its
corner `x₀`. -/
def axialRoot (Q : Finset (Site m)) : Finset (Fin 4 × Site m) :=
  univ.filter fun b ↦ b.1 = 0 ∧ b.2 + unit m 0 ∈ Q ∧ ∀ μ, b.2 + unit m 0 - unit m μ ∉ Q

/-- The bonds of the tree have both ends in `Q`, and `y - e_μ ∉ Q` for `μ` below the direction. -/
theorem mem_axialTree {Q : Finset (Site m)} {b : Fin 4 × Site m} :
    b ∈ axialTree Q ↔ b.2 ∈ Q ∧ b.2 + unit m b.1 ∈ Q ∧ ∀ μ < b.1, b.2 - unit m μ ∉ Q := by
  simp [axialTree]

/-- The root bond is `(y - e_0, y)` with `y ∈ Q` and `y - e_μ ∉ Q` for all `μ`. -/
theorem mem_axialRoot {Q : Finset (Site m)} {b : Fin 4 × Site m} :
    b ∈ axialRoot Q ↔ b.1 = 0 ∧ b.2 + unit m 0 ∈ Q ∧ ∀ μ, b.2 + unit m 0 - unit m μ ∉ Q := by
  simp [axialRoot]

/-- **A bond of the tree has an end in the set**: its origin. -/
theorem exists_mem_bondEnds_of_mem_axialTree {Q : Finset (Site m)} {b : Fin 4 × Site m}
    (hb : b ∈ axialTree Q) : ∃ y ∈ bondEnds b, y ∈ Q :=
  ⟨_, Sym2.mem_mk_left _ _, (mem_axialTree.1 hb).1⟩

/-- **The root bond has an end in the set**: the root. -/
theorem exists_mem_bondEnds_of_mem_axialRoot {Q : Finset (Site m)} {b : Fin 4 × Site m}
    (hb : b ∈ axialRoot Q) : ∃ y ∈ bondEnds b, y ∈ Q :=
  let ⟨h0, hQ, _⟩ := mem_axialRoot.1 hb
  ⟨_, h0 ▸ Sym2.mem_mk_right _ _, hQ⟩

/-- The bonds of the tree have both ends in the set. -/
theorem axialTree_subset_bondsIn (Q : Finset (Site m)) : axialTree Q ⊆ bondsIn Q := fun _ hb ↦
  mem_bondsIn.2 ⟨(mem_axialTree.1 hb).1, (mem_axialTree.1 hb).2.1⟩

/-! ### The tree of a box which does not wrap around the torus -/

/-- A point `pt x₀ m'` with `m'_μ < m` lies in the box `{x₀ + t | 0 ≤ t_μ < ℓ_μ}` exactly when
`m'` is in the box. -/
theorem pt_mem_box_iff {x₀ : Site m} {ℓv m' : Fin 4 → ℕ} (hm' : ∀ μ, m' μ < m) :
    pt x₀ m' ∈ Cubes.box x₀ ℓv ↔ InBox ℓv m' := by
  simp only [Cubes.mem_box, Cubes.mem_arc, pt, add_sub_cancel_left, ZMod.val_natCast,
    Nat.mod_eq_of_lt (hm' _)]
  rfl

/-- Every point of the box `{x₀ + t | 0 ≤ t_μ < ℓ_μ}` is `pt x₀ m'` with `m'` in the box. -/
theorem exists_pt_eq_of_mem_box {x₀ y : Site m} {ℓv : Fin 4 → ℕ} (hy : y ∈ Cubes.box x₀ ℓv) :
    ∃ m', InBox ℓv m' ∧ (∀ μ, m' μ < m) ∧ y = pt x₀ m' := by
  refine ⟨fun μ ↦ (y μ - x₀ μ).val, fun μ ↦ Cubes.mem_arc.1 (Cubes.mem_box.1 hy μ),
    fun μ ↦ ZMod.val_lt _, funext fun μ ↦ ?_⟩
  simp [pt]

/-- In a box with sides shorter than the torus, the point `x₀ + m' - e_μ` of a point `x₀ + m'` of
the box lies in the box exactly when `m'_μ > 0`. -/
theorem pt_sub_unit_mem_box_iff {x₀ : Site m} {ℓv m' : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m)
    (hm : InBox ℓv m') (μ : Fin 4) : pt x₀ m' - unit m μ ∈ Cubes.box x₀ ℓv ↔ 0 < m' μ := by
  have hm' : ∀ κ, m' κ < m := fun κ ↦ (hm κ).trans (hℓ κ)
  have hcoord : ∀ κ, (pt x₀ m' - unit m μ) κ - x₀ κ =
      (m' κ : ZMod m) - if κ = μ then 1 else 0 := fun κ ↦ by
    by_cases h : κ = μ
    · subst h
      simp only [unit, Pi.sub_apply, pt, Pi.single_eq_same, ↓reduceIte]
      ring
    · simp [pt, unit, h]
  simp only [Cubes.mem_box, Cubes.mem_arc, hcoord]
  rcases Nat.eq_zero_or_pos (m' μ) with h0 | hpos
  · simp only [h0, lt_self_iff_false, iff_false, not_forall]
    refine ⟨μ, ?_⟩
    have h1 : ((0 : ℕ) : ZMod m) - 1 = ((m - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_zero, Nat.cast_one]
    simp only [h0, ↓reduceIte]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos m) one_pos)]
    have := hℓ μ
    omega
  · simp only [hpos, iff_true]
    intro κ
    by_cases h : κ = μ
    · subst h
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero hpos.ne'
      have h1 := hm' κ
      have h2 := hm κ
      simp only [↓reduceIte]
      rw [hk, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · simpa [h, ZMod.val_natCast, Nat.mod_eq_of_lt (hm' κ)] using hm κ

/-- Upstream's tree `CoreLean.IsTree`: the bond `(x₀ + m', x₀ + m' + e_ν)` belongs to it exactly
when `m'_μ = 0` for `μ < ν`. -/
theorem isTree_iff {m' : Fin 4 → ℕ} {ν : Fin 4} : IsTree m' ν ↔ ∀ μ < ν, m' μ = 0 := by
  fin_cases ν <;> simp [IsTree, Fin.forall_fin_succ, Fin.lt_def]

/-- In a box with sides shorter than the torus, the point `x₀ + m' + e_μ` of a point `x₀ + m'` of
the box lies in the box exactly when `m'_μ + 1 < ℓ_μ`. -/
theorem pt_add_unit_mem_box_iff {x₀ : Site m} {ℓv m' : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m)
    (hm : InBox ℓv m') (μ : Fin 4) : pt x₀ m' + unit m μ ∈ Cubes.box x₀ ℓv ↔ m' μ + 1 < ℓv μ := by
  have hμ : m' μ + 1 < m ∨ m' μ + 1 = m := by have := hm μ; have := hℓ μ; omega
  rw [pt_add_unit, pt_mem_box_iff fun κ ↦ ?_]
  · refine ⟨fun h ↦ by simpa using h μ, fun h κ ↦ ?_⟩
    by_cases hκ : κ = μ
    · subst hκ; simpa using h
    · simpa [Function.update_of_ne hκ] using hm κ
  · by_cases hκ : κ = μ
    · subst hκ; simp only [Function.update_self]; have := hm κ; have := hℓ κ; omega
    · simpa [Function.update_of_ne hκ] using (hm κ).trans (hℓ κ)

/-- **The tree of a box is upstream's tree** (Core, `lem:axial-poincare`, `lem:cube-gauge`): in a
box with sides shorter than the torus, the bond `(x₀ + m', x₀ + m' + e_ν)` belongs to the tree
exactly when `m'` and `m' + e_ν` are in the box and `m'_μ = 0` for `μ < ν` (`CoreLean.IsTree`). -/
theorem mem_axialTree_box_iff {x₀ : Site m} {ℓv m' : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m)
    (hm' : ∀ μ, m' μ < m) {ν : Fin 4} :
    (ν, pt x₀ m') ∈ axialTree (Cubes.box x₀ ℓv) ↔
      InBox ℓv m' ∧ m' ν + 1 < ℓv ν ∧ IsTree m' ν := by
  have hupd : ∀ {k : ℕ}, k < m → ∀ κ, Function.update m' ν k κ < m := fun hk κ ↦ by
    by_cases h : κ = ν
    · subst h; simpa using hk
    · simpa [Function.update_of_ne h] using hm' κ
  have hinbox : ∀ {k : ℕ}, InBox ℓv m' → k < ℓv ν → InBox ℓv (Function.update m' ν k) :=
    fun hb hk κ ↦ by
      by_cases h : κ = ν
      · subst h; simpa using hk
      · simpa [Function.update_of_ne h] using hb κ
  rw [mem_axialTree, isTree_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hb := (pt_mem_box_iff hm').1 h1
    have hν : m' ν + 1 < m := by have := hb ν; have := hℓ ν; omega
    rw [pt_add_unit, pt_mem_box_iff (hupd hν)] at h2
    refine ⟨hb, by simpa using h2 ν, fun μ hμ ↦ ?_⟩
    by_contra h
    exact h3 μ hμ ((pt_sub_unit_mem_box_iff hℓ hb μ).2 (Nat.pos_of_ne_zero h))
  · rintro ⟨hb, hν, ht⟩
    have hν' : m' ν + 1 < m := hν.trans (hℓ ν)
    refine ⟨(pt_mem_box_iff hm').2 hb, ?_, fun μ hμ h ↦ ?_⟩
    · rw [pt_add_unit, pt_mem_box_iff (hupd hν')]
      exact hinbox hb hν
    · have := (pt_sub_unit_mem_box_iff hℓ hb μ).1 h
      rw [ht μ hμ] at this
      exact lt_irrefl _ this

/-! ### The tree of a box as a rooted forest -/

/-- `x₀ + m' - e_ν = x₀ + (m' - e_ν)` for `m'_ν > 0`. -/
theorem pt_sub_unit {x₀ : Site m} {m' : Fin 4 → ℕ} {ν : Fin 4} (hν : 0 < m' ν) :
    pt x₀ m' - unit m ν = pt x₀ (Function.update m' ν (m' ν - 1)) := by
  rw [sub_eq_iff_eq_add, pt_add_unit, Function.update_self, Function.update_idem,
    Nat.sub_add_cancel hν, Function.update_eq_self]

omit [NeZero m] in
/-- The coordinates of the point `x₀ + m'` relative to `x₀` are `m'` if `m'_μ < m`. -/
theorem val_pt_sub {x₀ : Site m} {m' : Fin 4 → ℕ} (hm' : ∀ μ, m' μ < m) (μ : Fin 4) :
    (pt x₀ m' μ - x₀ μ).val = m' μ := by
  rw [pt, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (hm' μ)]

/-- In a box with sides shorter than the torus, the bond in the direction `ν` which ends at the
point `x₀ + m'` of the box belongs to the tree exactly when `ν` is the first direction in which
`m'` does not vanish. -/
theorem sub_unit_mem_axialTree_box_iff {x₀ : Site m} {ℓv m' : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m)
    (hm : InBox ℓv m') (ν : Fin 4) :
    (ν, pt x₀ m' - unit m ν) ∈ axialTree (Cubes.box x₀ ℓv) ↔ 0 < m' ν ∧ ∀ μ < ν, m' μ = 0 := by
  have hy : pt x₀ m' ∈ Cubes.box x₀ ℓv := (pt_mem_box_iff fun μ ↦ (hm μ).trans (hℓ μ)).2 hm
  rw [mem_axialTree, sub_add_cancel, eq_true hy, true_and, pt_sub_unit_mem_box_iff hℓ hm]
  refine and_congr_right fun hν ↦ forall₂_congr fun μ hμ ↦ ?_
  have hm' : InBox ℓv (Function.update m' ν (m' ν - 1)) := inBox_update hm ν (Nat.sub_le _ _)
  rw [pt_sub_unit hν, pt_sub_unit_mem_box_iff hℓ hm' μ, Function.update_of_ne hμ.ne]
  omega

/-- In a box with sides shorter than the torus, the bond in the direction `ν` which ends at the
point `x₀ + m'` of the box is the root bond exactly when `ν = 0` and `m' = 0`. -/
theorem sub_unit_mem_axialRoot_box_iff {x₀ : Site m} {ℓv m' : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m)
    (hm : InBox ℓv m') (ν : Fin 4) :
    (ν, pt x₀ m' - unit m ν) ∈ axialRoot (Cubes.box x₀ ℓv) ↔ ν = 0 ∧ ∀ μ, m' μ = 0 := by
  rw [mem_axialRoot]
  refine and_congr_right fun hν ↦ ?_
  subst hν
  have hy : pt x₀ m' ∈ Cubes.box x₀ ℓv := (pt_mem_box_iff fun μ ↦ (hm μ).trans (hℓ μ)).2 hm
  rw [sub_add_cancel, eq_true hy, true_and]
  refine forall_congr' fun μ ↦ ?_
  rw [pt_sub_unit_mem_box_iff hℓ hm μ]
  omega

/-- The bonds of the tree and the root bond end in the set. -/
theorem add_unit_mem_of_mem_axialTree_union_axialRoot {Q : Finset (Site m)} {b : Fin 4 × Site m}
    (hb : b ∈ axialTree Q ∪ axialRoot Q) : b.2 + unit m b.1 ∈ Q := by
  rcases mem_union.1 hb with hb | hb
  · exact (mem_axialTree.1 hb).2.1
  · obtain ⟨h0, h1, -⟩ := mem_axialRoot.1 hb
    rwa [h0]

/-- The bonds of the tree or the root bond which end at a point `x₀ + m'` of a box shorter than
the torus: the bond in the direction `ν` is one exactly when `ν` is the first direction in which
`m'` does not vanish, or `ν = 0` and `m' = 0`. -/
private theorem sub_unit_mem_axialTree_union_axialRoot_box_iff {x₀ : Site m} {ℓv m' : Fin 4 → ℕ}
    (hℓ : ∀ μ, ℓv μ < m) (hm : InBox ℓv m') (ν : Fin 4) :
    (ν, pt x₀ m' - unit m ν) ∈ axialTree (Cubes.box x₀ ℓv) ∪ axialRoot (Cubes.box x₀ ℓv) ↔
      (0 < m' ν ∧ ∀ μ < ν, m' μ = 0) ∨ (ν = 0 ∧ ∀ μ, m' μ = 0) := by
  rw [mem_union, sub_unit_mem_axialTree_box_iff hℓ hm, sub_unit_mem_axialRoot_box_iff hℓ hm]

/-- **Every point of a box shorter than the torus is the end of exactly one bond of the tree or
of the root bond**, in the sense that the bond ends there: existence. -/
theorem exists_mem_axialTree_union_axialRoot_add_unit_eq {x₀ : Site m} {ℓv : Fin 4 → ℕ}
    (hℓ : ∀ μ, ℓv μ < m) {y : Site m} (hy : y ∈ Cubes.box x₀ ℓv) :
    ∃ b ∈ axialTree (Cubes.box x₀ ℓv) ∪ axialRoot (Cubes.box x₀ ℓv), b.2 + unit m b.1 = y := by
  classical
  obtain ⟨m', hm, -, rfl⟩ := exists_pt_eq_of_mem_box hy
  by_cases h0 : ∀ μ, m' μ = 0
  · exact ⟨(0, pt x₀ m' - unit m 0),
      (sub_unit_mem_axialTree_union_axialRoot_box_iff hℓ hm 0).2 (Or.inr ⟨rfl, h0⟩),
      sub_add_cancel _ _⟩
  simp only [not_forall] at h0
  have hne : (univ.filter fun μ ↦ m' μ ≠ 0).Nonempty := by simpa [Finset.Nonempty] using h0
  set ν := (univ.filter fun μ ↦ m' μ ≠ 0).min' hne
  have hν : m' ν ≠ 0 := (mem_filter.1 (min'_mem _ hne)).2
  refine ⟨(ν, pt x₀ m' - unit m ν),
    (sub_unit_mem_axialTree_union_axialRoot_box_iff hℓ hm ν).2
      (Or.inl ⟨Nat.pos_of_ne_zero hν, fun μ hμ ↦ ?_⟩), sub_add_cancel _ _⟩
  by_contra hμ'
  exact (min'_le _ μ (mem_filter.2 ⟨mem_univ _, hμ'⟩)).not_gt hμ

/-- **Every point of a box shorter than the torus is the end of exactly one bond of the tree or
of the root bond**: uniqueness. -/
theorem eq_of_add_unit_eq_of_mem_axialTree_union_axialRoot {x₀ : Site m} {ℓv : Fin 4 → ℕ}
    (hℓ : ∀ μ, ℓv μ < m) {b b' : Fin 4 × Site m}
    (hb : b ∈ axialTree (Cubes.box x₀ ℓv) ∪ axialRoot (Cubes.box x₀ ℓv))
    (hb' : b' ∈ axialTree (Cubes.box x₀ ℓv) ∪ axialRoot (Cubes.box x₀ ℓv))
    (h : b.2 + unit m b.1 = b'.2 + unit m b'.1) : b = b' := by
  obtain ⟨m', hm, -, hm'⟩ :=
    exists_pt_eq_of_mem_box (add_unit_mem_of_mem_axialTree_union_axialRoot hb)
  have hb₂ : b.2 = pt x₀ m' - unit m b.1 := by rw [← hm', add_sub_cancel_right]
  have hb₂' : b'.2 = pt x₀ m' - unit m b'.1 := by rw [← hm', h, add_sub_cancel_right]
  have hν := (sub_unit_mem_axialTree_union_axialRoot_box_iff hℓ hm b.1).1 (by
    rwa [show (b.1, pt x₀ m' - unit m b.1) = b from Prod.ext rfl hb₂.symm])
  have hν' := (sub_unit_mem_axialTree_union_axialRoot_box_iff hℓ hm b'.1).1 (by
    rwa [show (b'.1, pt x₀ m' - unit m b'.1) = b' from Prod.ext rfl hb₂'.symm])
  have h1 : b.1 = b'.1 := by
    rcases hν with ⟨hpos, hlt⟩ | ⟨h0, hall⟩ <;> rcases hν' with ⟨hpos', hlt'⟩ | ⟨h0', hall'⟩
    · rcases lt_trichotomy b.1 b'.1 with h | h | h
      exacts [absurd (hlt' _ h) hpos.ne', h, absurd (hlt _ h) hpos'.ne']
    · exact absurd (hall' _) hpos.ne'
    · exact absurd (hall _) hpos'.ne'
    · rw [h0, h0']
  exact Prod.ext h1 (by rw [hb₂, hb₂', h1])

open Classical in
/-- The bond of the tree of `lem:axial-poincare` of `Q` or the root bond which ends at `y`, if
there is one; for a box shorter than the torus there is exactly one for every point of the box
(`exists_mem_axialTree_union_axialRoot_add_unit_eq`,
`eq_of_add_unit_eq_of_mem_axialTree_union_axialRoot`). -/
noncomputable def axialParentBond (Q : Finset (Site m)) (y : Site m) : Fin 4 × Site m :=
  if h : ∃ b ∈ axialTree Q ∪ axialRoot Q, b.2 + unit m b.1 = y then h.choose else (0, y)

theorem axialParentBond_spec {Q : Finset (Site m)} {y : Site m}
    (h : ∃ b ∈ axialTree Q ∪ axialRoot Q, b.2 + unit m b.1 = y) :
    axialParentBond Q y ∈ axialTree Q ∪ axialRoot Q ∧
      (axialParentBond Q y).2 + unit m (axialParentBond Q y).1 = y := by
  rw [axialParentBond, dite_eq_left h]
  exact h.choose_spec

/-- **The tree of `lem:axial-poincare` of a box shorter than the torus and the bond at its root
form a forest which spans the box and is rooted outside it** (Core, `def:box-background`(ii) and
the remark after it): the parent bond of a point `y` of the box is the bond of the tree, or the
root bond, which ends at `y`; the height of `x₀ + m'` is `m'_0 + m'_1 + m'_2 + m'_3`, and the
root bond leaves the box at the corner `x₀`. -/
noncomputable def axialRootedForest {x₀ : Site m} {ℓv : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m) :
    RootedForest (Cubes.box x₀ ℓv : Set (Site m))
      (axialTree (Cubes.box x₀ ℓv) ∪ axialRoot (Cubes.box x₀ ℓv) : Finset (Fin 4 × Site m)) where
  parent y := (axialParentBond (Cubes.box x₀ ℓv) y).2
  parentBond := axialParentBond (Cubes.box x₀ ℓv)
  height y := ∑ μ, (y μ - x₀ μ).val
  parentBond_mem y hy :=
    (axialParentBond_spec (exists_mem_axialTree_union_axialRoot_add_unit_eq hℓ hy)).1
  bondEnds_parentBond y hy := by
    rw [bondEnds, (axialParentBond_spec (exists_mem_axialTree_union_axialRoot_add_unit_eq hℓ hy)).2]
  height_lt y hy hp := by
    obtain ⟨hb, hby⟩ :=
      axialParentBond_spec (exists_mem_axialTree_union_axialRoot_add_unit_eq hℓ hy)
    set b := axialParentBond (Cubes.box x₀ ℓv) y
    have hbt : b ∈ axialTree (Cubes.box x₀ ℓv) := by
      refine (mem_union.1 hb).resolve_right fun hr ↦ ?_
      have := (mem_axialRoot.1 hr).2.2 0
      rw [add_sub_cancel_right] at this
      exact this hp
    obtain ⟨m', hm, hm'm, hm'⟩ := exists_pt_eq_of_mem_box (Finset.mem_coe.1 hp)
    have hν := (pt_add_unit_mem_box_iff hℓ hm b.1).1 (hm' ▸ (mem_axialTree.1 hbt).2.1)
    have hupd : ∀ μ, Function.update m' b.1 (m' b.1 + 1) μ < m := fun μ ↦
      (inBox_succ hm hν μ).trans (hℓ μ)
    rw [← hby, hm', pt_add_unit]
    simp only [val_pt_sub hm'm, val_pt_sub hupd]
    rw [← Finset.sum_erase_add _ _ (mem_univ b.1), ← Finset.sum_erase_add _ _ (mem_univ b.1),
      Function.update_self, Finset.sum_congr rfl fun μ hμ ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hμ) _ _]
    omega
  exists_parentBond_eq b hb := by
    have hy := add_unit_mem_of_mem_axialTree_union_axialRoot hb
    have hspec := axialParentBond_spec (exists_mem_axialTree_union_axialRoot_add_unit_eq hℓ hy)
    exact ⟨_, hy, eq_of_add_unit_eq_of_mem_axialTree_union_axialRoot hℓ hspec.1 hb hspec.2⟩

/-! ### The gauge of a box -/

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

private theorem GField.sub_one_le_of_eq_one_on_axialTree {V : GField G m} {x₀ : Site m}
    {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓm : ∀ μ, ℓv μ < m) (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ} (hε : 0 ≤ ε)
    (hplaq : ∀ p ∈ plaquettesIn (Cubes.box x₀ ℓv), (plaqDev V p : ℝ) ≤ ε)
    (htree : ∀ b ∈ axialTree (Cubes.box x₀ ℓv), V b.1 b.2 = 1) {b : Fin 4 × Site m}
    (hb : b ∈ bondsIn (Cubes.box x₀ ℓv)) :
    hs ((((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1) ≤ 3 * ℓ * ε ∧
      ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1‖ ≤ 3 * Real.sqrt N * ℓ * ε := by
  have hlt : ∀ {m'}, InBox ℓv m' → ∀ κ, m' κ < m := fun hm κ ↦ (hm κ).trans (hℓm κ)
  obtain ⟨ν, y⟩ := b
  obtain ⟨hb1, hb2⟩ := mem_bondsIn.1 hb
  dsimp only at hb1 hb2 ⊢
  obtain ⟨m', hm, -, rfl⟩ := exists_pt_eq_of_mem_box hb1
  have hν : m' ν + 1 < ℓv ν := (pt_add_unit_mem_box_iff hℓm hm ν).1 hb2
  have hB : BoxData V.toConfig x₀ ℓv ε := by
    refine ⟨fun _ _ _ _ ↦ G.unitary _ (Subtype.prop _), fun m'' μ ν' hμν hm'' h1 h2 ↦ ?_⟩
    have hμ := (pt_add_unit_mem_box_iff (x₀ := x₀) hℓm hm'' μ).2 h1
    have hν' := (pt_add_unit_mem_box_iff (x₀ := x₀) hℓm hm'' ν').2 h2
    have hupd : InBox ℓv (Function.update m'' μ (m'' μ + 1)) := fun κ ↦ by
      by_cases h : κ = μ
      · subst h; simpa using h1
      · simpa [Function.update_of_ne h] using hm'' κ
    have hμν' : pt x₀ m'' + unit m μ + unit m ν' ∈ Cubes.box x₀ ℓv := by
      rw [pt_add_unit]
      refine (pt_add_unit_mem_box_iff hℓm hupd ν').2 ?_
      rwa [Function.update_of_ne hμν.ne']
    have hc : plaqCorners (pt x₀ m'') μ ν' ⊆ Cubes.box x₀ ℓv := by
      intro z hz
      simp only [plaqCorners, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h <;> rw [h]
      exacts [(pt_mem_box_iff (hlt hm'')).2 hm'', hμ, hν', hμν']
    exact hplaq (pt x₀ m'', μ, ν') (mem_plaquettesIn.2 ⟨hμν, hc⟩)
  have htree' : ∀ m'' ν', InBox ℓv m'' → m'' ν' + 1 < ℓv ν' → IsTree m'' ν' →
      V.toConfig ν' (pt x₀ m'') = 1 := fun m'' ν' hm'' h1 ht ↦ by
    have := htree _ ((mem_axialTree_box_iff hℓm (hlt hm'')).2 ⟨hm'', h1, ht⟩)
    simp [GField.toConfig_apply, this]
  exact cube_gauge_tree hℓ hε hB htree' hm hν

/-- **`lem:box-gauges`(i)** (Core): on a box `P = {x₀ + t | 0 ≤ t_μ < ℓ_μ}` with sides shorter
than the torus and at most `ℓ` points on a side, a gauge field which equals `1` on the tree of
`lem:axial-poincare` and whose plaquettes in `P` are at most `ε` satisfies `|V(b) - 1| ≤ 3ℓε` on
the bonds `b` with both ends in `P`.  The Core's proof: "This is `lem:cube-gauge`(i) for the
lattice `T^{(n)}`", which is upstream's `CoreLean.cube_gauge_tree`. -/
theorem GField.hs_sub_one_le_of_eq_one_on_axialTree {V : GField G m} {x₀ : Site m}
    {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓm : ∀ μ, ℓv μ < m) (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ} (hε : 0 ≤ ε)
    (hplaq : ∀ p ∈ plaquettesIn (Cubes.box x₀ ℓv), (plaqDev V p : ℝ) ≤ ε)
    (htree : ∀ b ∈ axialTree (Cubes.box x₀ ℓv), V b.1 b.2 = 1) {b : Fin 4 × Site m}
    (hb : b ∈ bondsIn (Cubes.box x₀ ℓv)) :
    hs ((((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1) ≤ 3 * ℓ * ε :=
  (sub_one_le_of_eq_one_on_axialTree hℓm hℓ hε hplaq htree hb).1

/-- **`lem:box-gauges`(i)** (Core), in the operator norm: under the hypotheses of
`GField.hs_sub_one_le_of_eq_one_on_axialTree`, `‖V(b) - 1‖ ≤ 3√N ℓε` on the bonds `b` with both
ends in the box. -/
theorem GField.norm_sub_one_le_of_eq_one_on_axialTree {V : GField G m} {x₀ : Site m}
    {ℓv : Fin 4 → ℕ} {ℓ : ℕ} (hℓm : ∀ μ, ℓv μ < m) (hℓ : ∀ μ, ℓv μ ≤ ℓ) {ε : ℝ} (hε : 0 ≤ ε)
    (hplaq : ∀ p ∈ plaquettesIn (Cubes.box x₀ ℓv), (plaqDev V p : ℝ) ≤ ε)
    (htree : ∀ b ∈ axialTree (Cubes.box x₀ ℓv), V b.1 b.2 = 1) {b : Fin 4 × Site m}
    (hb : b ∈ bondsIn (Cubes.box x₀ ℓv)) :
    ‖(((V b.1 b.2 : G.carrier) : GLN) : Mat) - 1‖ ≤ 3 * Real.sqrt N * ℓ * ε :=
  (sub_one_le_of_eq_one_on_axialTree hℓm hℓ hε hplaq htree hb).2

end WilsonLoop

end CoreLean
