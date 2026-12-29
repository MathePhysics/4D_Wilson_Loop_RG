module

public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.GaugeTree
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.EdgeTree
public import CoreLean.WilsonLoop.Lattice.ShellTree

/-!
# The tree of a pair of boxes is a tree

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:box-fluctuation`(ii)) defines the tree of
`(P, P')` for a box `P` of points of a lattice and a box `P'` in its interior, and remarks after the
definition that it is a tree which spans `P \ P'`.  This file proves the remark for the set of bonds
`CoreLean.WilsonLoop.shellTree`: if `P` does not wrap around the torus, the bonds form a rooted
forest (`CoreLean.WilsonLoop.RootedForest`) which spans `P \ P'` without the corner of `P`.

In the coordinates `a_μ = x_μ - x⁻_μ` of a point `x ∈ P \ P'` relative to the corner `x⁻` of `P`
and with `r_μ = y⁻_μ - x⁻_μ`, the bond which joins `x` to its parent (`shellParentBond`) is the last
bond of the Core's path from the corner to `x`, after the backtracking of the path on the axis
`a_1 = 0` is removed: for `a_0 > r_0` and `a_1 = 0` the Core's path runs along the direction `0` up
to the upper face and back down to `x`.  It is

* the bond below `x` in the direction `0` if `0 < a_0 ≤ r_0`, or if `a_0 > r_0` and `a_1 = 0`;
* the bond above `x` in the direction `0` if `a_0 > r_0`, `a_1 > 0` and `x` is not on the upper
  face of `P`; there the paths come down from the upper face;
* otherwise the bond below `x` in the first of the directions `1`, `2`, `3` in which `a` does not
  vanish.

## Main definitions

* `CoreLean.WilsonLoop.shellParentBond`, `CoreLean.WilsonLoop.shellParent`,
  `CoreLean.WilsonLoop.shellHeight`: the bond which joins a point of the shell to its parent, the
  parent, and a height which decreases to the parent.
* `CoreLean.WilsonLoop.shellRootedForest`: the tree of a pair of boxes as a rooted forest.
* `CoreLean.WilsonLoop.IsInteriorIn`: a set of sites lies in the interior of another.

## Main statements

* `CoreLean.WilsonLoop.shellParentBond_mem_shellTree`,
  `CoreLean.WilsonLoop.exists_shellParentBond_eq`: the bonds of the tree are the parent bonds.
* `CoreLean.WilsonLoop.isInteriorIn_iff`: the relation in terms of the neighbours `x ± e_μ`.
* `CoreLean.WilsonLoop.IsInteriorIn.exists_eq_box_pt`: the coordinates of a box in the interior of a
  box.
* `CoreLean.WilsonLoop.exists_rootedForest_pullbackBonds_shellTree` and
  `CoreLean.WilsonLoop.isEdgeTree_pullbackBonds_shellTree`: the tree of a pair of boxes in the
  coordinates of any symmetry of the lattice, with and without a choice of root.
* `CoreLean.WilsonLoop.axialRoot_box`, `CoreLean.WilsonLoop.exists_pullbackBonds_axialRoot_eq`: the
  bond at the root of the tree of a box is one bond, which leaves the box.

## Implementation notes

* The second half of the Core's remark, that the paths still form a tree when `P'` is enlarged and
  the paths to the points of the enlargement are removed, is not stated here.
* The hypotheses are needed.  If `P` wraps around the torus in one direction, or if `P' = ∅`, the
  rule of `shellTree` gives a set of bonds with cycles (checked by brute force on small boxes).
* The statements in the coordinates of a symmetry `S` of the lattice (`LatticeSymm.pullbackBonds`)
  are those in the standard coordinates for the images of the boxes under `S`, which are boxes, and
  pulled back along `S` (`EdgeForest.comap`).

## References

* Core, `def:box-fluctuation`(ii), (iii) and the remark after the definition.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

variable {m : ℕ} [NeZero m]

/-! ### The coordinates of a point relative to a corner -/

/-- Moving a point by `e_ν` raises its coordinate `ν` relative to `x₀` by one, unless this
coordinate is `m - 1`. -/
theorem val_add_unit_sub {x₀ x : Site m} {ν : Fin 4} (h : (x ν - x₀ ν).val + 1 < m) (μ : Fin 4) :
    ((x + unit m ν) μ - x₀ μ).val = (x μ - x₀ μ).val + if μ = ν then 1 else 0 := by
  rcases eq_or_ne μ ν with rfl | hμ
  · have : (x + unit m μ) μ - x₀ μ = (((x μ - x₀ μ).val + 1 : ℕ) : ZMod m) := by
      rw [Pi.add_apply, unit, Pi.single_eq_same, add_sub_right_comm, Nat.cast_add,
        ZMod.natCast_zmod_val, Nat.cast_one]
    rw [this, ZMod.val_cast_of_lt h, ite_eq_left rfl]
  · simp [unit, hμ]

/-- Moving a point by `-e_ν` lowers its coordinate `ν` relative to `x₀` by one, unless this
coordinate is `0`. -/
theorem val_sub_unit_sub {x₀ x : Site m} {ν : Fin 4} (h : 0 < (x ν - x₀ ν).val) (μ : Fin 4) :
    ((x - unit m ν) μ - x₀ μ).val = (x μ - x₀ μ).val - if μ = ν then 1 else 0 := by
  rcases eq_or_ne μ ν with rfl | hμ
  · rw [Pi.sub_apply, unit, Pi.single_eq_same, sub_right_comm,
      ZMod.val_sub_one_of_ne_zero (ZMod.val_pos.1 h)]
    simp
  · simp [unit, hμ]

/-- A point whose coordinate `ν` relative to `x₀` does not vanish is not `x - e_ν`. -/
theorem sub_unit_ne {x₀ x : Site m} {ν : Fin 4} (h : 0 < (x ν - x₀ ν).val) : x - unit m ν ≠ x := by
  intro he
  have := val_sub_unit_sub h ν
  rw [he, ite_eq_left rfl] at this
  omega

variable {x₀ : Site m} {ℓv : Fin 4 → ℕ}

/-- The points of a box are those whose coordinates relative to its corner are below its sides. -/
theorem mem_box_iff_val {x : Site m} : x ∈ Cubes.box x₀ ℓv ↔ ∀ μ, (x μ - x₀ μ).val < ℓv μ := by
  simp only [Cubes.mem_box, Cubes.mem_arc]

/-- In a box shorter than the torus, `x - e_ν` lies in the box iff `x` is not on its lower face in
the direction `ν`. -/
theorem sub_unit_mem_box_iff_val (hℓ : ∀ μ, ℓv μ < m) {x : Site m} (hx : x ∈ Cubes.box x₀ ℓv)
    (ν : Fin 4) : x - unit m ν ∈ Cubes.box x₀ ℓv ↔ 0 < (x ν - x₀ ν).val := by
  obtain ⟨a, ha, ham, rfl⟩ := exists_pt_eq_of_mem_box hx
  rw [pt_sub_unit_mem_box_iff hℓ ha, val_pt_sub ham]

/-- In a box shorter than the torus, `x + e_ν` lies in the box iff `x` is not on its upper face in
the direction `ν`. -/
theorem add_unit_mem_box_iff_val (hℓ : ∀ μ, ℓv μ < m) {x : Site m} (hx : x ∈ Cubes.box x₀ ℓv)
    (ν : Fin 4) : x + unit m ν ∈ Cubes.box x₀ ℓv ↔ (x ν - x₀ ν).val + 1 < ℓv ν := by
  obtain ⟨a, ha, ham, rfl⟩ := exists_pt_eq_of_mem_box hx
  rw [pt_add_unit_mem_box_iff hℓ ha, val_pt_sub ham]

/-- The points of the box with the corner `x₀ + r` and the sides `s`, in the coordinates relative
to `x₀`, if `r + s` is below the size of the torus. -/
theorem mem_box_pt_iff_val {r s : Fin 4 → ℕ} (hrs : ∀ μ, r μ + s μ < m) {x : Site m} :
    x ∈ Cubes.box (pt x₀ r) s ↔
      ∀ μ, r μ ≤ (x μ - x₀ μ).val ∧ (x μ - x₀ μ).val < r μ + s μ := by
  refine mem_box_iff_val.trans (forall_congr' fun μ ↦ ?_)
  have hr : r μ < m := by have := hrs μ; omega
  have hx := ZMod.val_lt (x μ - x₀ μ)
  rw [pt, ← sub_sub]
  rcases le_or_gt (r μ) (x μ - x₀ μ).val with h | h
  · rw [ZMod.val_sub (by rwa [ZMod.val_cast_of_lt hr]), ZMod.val_cast_of_lt hr]
    omega
  · have key : (x μ - x₀ μ - (r μ : ZMod m)).val = (x μ - x₀ μ).val + m - r μ := by
      have : x μ - x₀ μ - (r μ : ZMod m) = (((x μ - x₀ μ).val + m - r μ : ℕ) : ZMod m) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self,
          add_zero]
      rw [this, ZMod.val_cast_of_lt (by omega)]
    rw [key]
    have := hrs μ
    omega

/-! ### The parents in the tree of a pair of boxes -/

/-- **The parent bond of a point in the tree of a pair of boxes** `(P, P')` (Core,
`def:box-fluctuation`(ii)), the last bond of the path from the corner `x₀` of `P` to `x` after its
backtracking on the axis `c_1 = 0` is removed: with the coordinates `c` of `x` relative to `x₀`,
`ℓv` the sides of `P` and `r` the corner of `P'`, if `c_0 ≤ r_0` or `c_1 = 0` the bond which ends at
`x` in the first direction `ν` with `c_ν > 0`; if `c_0 > r_0` and `c_1 > 0`, the bond from `x` in
the direction `0`, or, if `x` lies on the upper face of `P` in the direction `0`, the bond which
ends at `x` in the direction `1`. -/
def shellParentBond (x₀ : Site m) (ℓv r : Fin 4 → ℕ) (x : Site m) : Fin 4 × Site m :=
  if r 0 < (x 0 - x₀ 0).val ∧ 0 < (x 1 - x₀ 1).val then
    if (x 0 - x₀ 0).val + 1 < ℓv 0 then (0, x) else (1, x - unit m 1)
  else if 0 < (x 0 - x₀ 0).val then (0, x - unit m 0)
  else if 0 < (x 1 - x₀ 1).val then (1, x - unit m 1)
  else if 0 < (x 2 - x₀ 2).val then (2, x - unit m 2)
  else (3, x - unit m 3)

/-- **The parent of a point in the tree of a pair of boxes**: the other end of its parent bond
(`bondEnds_shellParentBond`). -/
def shellParent (x₀ : Site m) (ℓv r : Fin 4 → ℕ) (x : Site m) : Site m :=
  if (shellParentBond x₀ ℓv r x).2 = x then x + unit m (shellParentBond x₀ ℓv r x).1
  else (shellParentBond x₀ ℓv r x).2

/-- **The height of a point in the tree of a pair of boxes**, with the coordinates `c` of `x`
relative to `x₀`: the sum of the `c_μ` if `c_0 ≤ r_0` or `c_1 = 0`, and
`(ℓ_0 - c_0) + ℓ_0 + c_1 + c_2 + c_3` for the points which the paths reach from the upper face. -/
def shellHeight (x₀ : Site m) (ℓv r : Fin 4 → ℕ) (x : Site m) : ℕ :=
  if r 0 < (x 0 - x₀ 0).val ∧ 0 < (x 1 - x₀ 1).val then
    2 * ℓv 0 + (x 1 - x₀ 1).val + (x 2 - x₀ 2).val + (x 3 - x₀ 3).val - (x 0 - x₀ 0).val
  else (x 0 - x₀ 0).val + (x 1 - x₀ 1).val + (x 2 - x₀ 2).val + (x 3 - x₀ 3).val

/-- The three cases of the parent bond of a point other than the corner. -/
theorem shellParentBond_cases (r : Fin 4 → ℕ) {x : Site m} (hx : x ∈ Cubes.box x₀ ℓv)
    (hne : x ≠ x₀) :
    (r 0 < (x 0 - x₀ 0).val ∧ 0 < (x 1 - x₀ 1).val ∧ (x 0 - x₀ 0).val + 1 < ℓv 0 ∧
        shellParentBond x₀ ℓv r x = (0, x)) ∨
      (r 0 < (x 0 - x₀ 0).val ∧ 0 < (x 1 - x₀ 1).val ∧ (x 0 - x₀ 0).val + 1 = ℓv 0 ∧
        shellParentBond x₀ ℓv r x = (1, x - unit m 1)) ∨
      ((x 0 - x₀ 0).val ≤ r 0 ∨ (x 1 - x₀ 1).val = 0) ∧
        ∃ ν, 0 < (x ν - x₀ ν).val ∧ (∀ μ < ν, (x μ - x₀ μ).val = 0) ∧
          shellParentBond x₀ ℓv r x = (ν, x - unit m ν) := by
  have h0 := mem_box_iff_val.1 hx 0
  have hpos : 0 < (x 0 - x₀ 0).val ∨ 0 < (x 1 - x₀ 1).val ∨ 0 < (x 2 - x₀ 2).val ∨
      0 < (x 3 - x₀ 3).val := by
    by_contra! h
    refine hne (funext fun μ ↦ sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (Nat.le_zero.1 ?_)))
    fin_cases μ
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]
  unfold shellParentBond
  split_ifs with h1 h2 h2 h3 h4
  · exact Or.inl ⟨h1.1, h1.2, h2, rfl⟩
  · exact Or.inr (Or.inl ⟨h1.1, h1.2, by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨by omega, 0, h2, fun μ hμ ↦ absurd hμ (Fin.not_lt_zero μ), rfl⟩)
  · refine Or.inr (Or.inr ⟨by omega, 1, h3, fun μ hμ ↦ ?_, rfl⟩)
    obtain rfl : μ = 0 := by omega
    omega
  · refine Or.inr (Or.inr ⟨by omega, 2, h4, fun μ hμ ↦ ?_, rfl⟩)
    obtain rfl | rfl : μ = 0 ∨ μ = 1 := by omega
    all_goals omega
  · refine Or.inr (Or.inr ⟨by omega, 3, by omega, fun μ hμ ↦ ?_, rfl⟩)
    obtain rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 := by omega
    all_goals omega

/-! ### The rule of the tree in coordinates -/

/-- **The lower face of a box** shorter than the torus, with the corner `x₀`, lies in the direction
`0` on the one level of the corner. -/
theorem lowerLevels_box (hℓ : ∀ μ, ℓv μ < m) (hpos : ∀ μ, 0 < ℓv μ) :
    lowerLevels (Cubes.box x₀ ℓv) = {x₀ 0} := by
  ext t
  rw [mem_lowerLevels, mem_singleton]
  constructor
  · rintro ⟨w, hw, hw', rfl⟩
    rw [sub_unit_mem_box_iff_val hℓ hw, Nat.pos_iff_ne_zero, not_not, ZMod.val_eq_zero] at hw'
    exact sub_eq_zero.1 hw'
  · rintro rfl
    have hx : x₀ ∈ Cubes.box x₀ ℓv := mem_box_iff_val.2 fun μ ↦ by simpa using hpos μ
    exact ⟨x₀, hx, by simp [sub_unit_mem_box_iff_val hℓ hx], rfl⟩

/-- The rule of the bonds of the tree of a pair of boxes in the coordinates relative to the corner
`x₀` of `P`: `P` has the sides `ℓv`, shorter than the torus, and `P'` the corner `x₀ + r` and the
sides `s`. -/
theorem mem_shellTree_box_iff {r s : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m) (hs : ∀ μ, 0 < s μ)
    (hrs : ∀ μ, r μ + s μ < ℓv μ) {b : Fin 4 × Site m} :
    b ∈ shellTree (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r) s) ↔
      b.2 ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s ∧
      b.2 + unit m b.1 ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s ∧
      ((∀ μ < b.1, (b.2 μ - x₀ μ).val = 0) ∨ (b.1 = 1 ∧ (b.2 0 - x₀ 0).val + 1 = ℓv 0)) ∧
      ¬(b.1 = 0 ∧ 0 < (b.2 1 - x₀ 1).val ∧ (b.2 0 - x₀ 0).val = r 0) := by
  have hsm (μ : Fin 4) : s μ < m := by have := hℓ μ; have := hrs μ; omega
  have hr0 : r 0 < m := by have := hℓ 0; have := hrs 0; omega
  have hlevel : b.2 0 = pt x₀ r 0 ↔ (b.2 0 - x₀ 0).val = r 0 := by
    rw [pt, ← sub_eq_iff_eq_add']
    refine ⟨fun h ↦ by rw [h, ZMod.val_cast_of_lt hr0], fun h ↦ ?_⟩
    rw [← h, ZMod.natCast_zmod_val]
  rw [mem_shellTree, lowerLevels_box hsm hs, mem_singleton, hlevel]
  refine and_congr_right fun hb ↦ and_congr_right fun _ ↦ ?_
  have hbP := (mem_sdiff.1 hb).1
  simp only [sub_unit_mem_box_iff_val hℓ hbP, add_unit_mem_box_iff_val hℓ hbP]
  have h0 := mem_box_iff_val.1 hbP 0
  refine and_congr (or_congr (by simp) (and_congr_right' (by omega))) Iff.rfl

/-- **The parent bond of a point of `P \ P'` other than the corner of `P` is a bond of the tree** of
`(P, P')`. -/
theorem shellParentBond_mem_shellTree {r s : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m) (hr : ∀ μ, 0 < r μ)
    (hs : ∀ μ, 0 < s μ) (hrs : ∀ μ, r μ + s μ < ℓv μ) {x : Site m}
    (hxS : x ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s) (hne : x ≠ x₀) :
    shellParentBond x₀ ℓv r x ∈ shellTree (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r) s) := by
  have hrm (μ : Fin 4) : r μ + s μ < m := (hrs μ).trans (hℓ μ)
  obtain ⟨hxP, hxP'⟩ := mem_sdiff.1 hxS
  rw [mem_shellTree_box_iff hℓ hs hrs]
  rcases shellParentBond_cases r hxP hne with
    ⟨h0, h1, hlt, he⟩ | ⟨h0, h1, hlt, he⟩ | ⟨hreg, ν, hν, hμ, he⟩ <;> rw [he] <;> dsimp only
  · refine ⟨hxS, mem_sdiff.2 ⟨(add_unit_mem_box_iff_val hℓ hxP 0).2 hlt, fun h ↦ hxP' ?_⟩,
      Or.inl fun μ hμ ↦ absurd hμ (Fin.not_lt_zero μ), fun h ↦ h0.ne' h.2.2⟩
    rw [mem_box_pt_iff_val hrm] at h ⊢
    intro μ
    have := h μ
    have h0' := h 0
    rw [val_add_unit_sub (hlt.trans (hℓ 0))] at this h0'
    rw [ite_eq_left rfl] at h0'
    split_ifs at this with hμ
    · subst hμ; omega
    · omega
  · have hc0 := val_sub_unit_sub h1 0
    rw [ite_eq_right (by decide), Nat.sub_zero] at hc0
    refine ⟨mem_sdiff.2 ⟨(sub_unit_mem_box_iff_val hℓ hxP 1).2 h1, fun h ↦ ?_⟩,
      by rwa [sub_add_cancel], Or.inr ⟨rfl, by rwa [hc0]⟩, by simp⟩
    have := (mem_box_pt_iff_val hrm).1 h 0
    have := hrs 0
    omega
  · have hc := val_sub_unit_sub hν
    refine ⟨mem_sdiff.2 ⟨(sub_unit_mem_box_iff_val hℓ hxP ν).2 hν, fun h ↦ ?_⟩,
      by rwa [sub_add_cancel], Or.inl fun μ hμν ↦ by rw [hc, hμ μ hμν, Nat.zero_sub], ?_⟩
    · rw [mem_box_pt_iff_val hrm] at h
      have h0 := h 0
      have h1 := h 1
      have := hr 0
      have := hr 1
      rw [hc] at h0 h1
      rcases eq_or_ne 0 ν with rfl | h0ν
      · rw [ite_eq_left rfl] at h0
        omega
      · have := hμ 0 (by omega)
        omega
    · rintro ⟨rfl, h1, h0⟩
      rw [hc, ite_eq_right (by decide)] at h1
      rw [hc, ite_eq_left rfl] at h0
      omega

/-- The parent bond of a point joins it to its parent. -/
theorem bondEnds_shellParentBond (r : Fin 4 → ℕ) {x : Site m} (hxP : x ∈ Cubes.box x₀ ℓv)
    (hne : x ≠ x₀) : bondEnds (shellParentBond x₀ ℓv r x) = s(shellParent x₀ ℓv r x, x) := by
  unfold shellParent
  rcases shellParentBond_cases r hxP hne with
    ⟨h0, h1, hlt, he⟩ | ⟨h0, h1, hlt, he⟩ | ⟨hreg, ν, hν, hμ, he⟩ <;> rw [he] <;> dsimp only
  · rw [ite_eq_left rfl, bondEnds_mk, Sym2.eq_swap]
  · rw [ite_eq_right (sub_unit_ne h1), bondEnds_mk, sub_add_cancel]
  · rw [ite_eq_right (sub_unit_ne hν), bondEnds_mk, sub_add_cancel]

/-- **The height decreases to the parent**, in a box shorter than the torus. -/
theorem shellHeight_shellParent_lt (r : Fin 4 → ℕ) (hℓ : ∀ μ, ℓv μ < m) {x : Site m}
    (hxP : x ∈ Cubes.box x₀ ℓv) (hne : x ≠ x₀) :
    shellHeight x₀ ℓv r (shellParent x₀ ℓv r x) < shellHeight x₀ ℓv r x := by
  unfold shellHeight shellParent
  have hx0 := mem_box_iff_val.1 hxP 0
  rcases shellParentBond_cases r hxP hne with
    ⟨h0, h1, hlt, he⟩ | ⟨h0, h1, hlt, he⟩ | ⟨hreg, ν, hν, hμ, he⟩ <;> rw [he] <;> dsimp only
  · rw [ite_eq_left rfl]
    simp only [val_add_unit_sub (hlt.trans (hℓ 0))]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq, add_zero]
    split_ifs <;> omega
  · rw [ite_eq_right (sub_unit_ne h1)]
    simp only [val_sub_unit_sub h1]
    simp only [↓reduceIte, Fin.isValue, zero_ne_one, Fin.reduceEq, Nat.sub_zero]
    split_ifs <;> omega
  · rw [ite_eq_right (sub_unit_ne hν)]
    simp only [val_sub_unit_sub hν]
    obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by omega
    all_goals
      simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, Fin.reduceEq, Nat.sub_zero]
      split_ifs <;> omega

/-- **Every bond of the tree of `(P, P')` is the parent bond** of a point of `P \ P'` other than the
corner of `P`: of its first end if it leads up to the upper face, and else of its second end. -/
theorem exists_shellParentBond_eq {r s : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m) (hr : ∀ μ, 0 < r μ)
    (hs : ∀ μ, 0 < s μ) (hrs : ∀ μ, r μ + s μ < ℓv μ) {b : Fin 4 × Site m}
    (hb : b ∈ shellTree (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r) s)) :
    ∃ x ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s, x ≠ x₀ ∧ shellParentBond x₀ ℓv r x = b := by
  obtain ⟨ν, y⟩ := b
  rw [mem_shellTree_box_iff hℓ hs hrs] at hb
  obtain ⟨hyS, hyS', hrule, hexc⟩ := hb
  dsimp only at hyS hyS' hrule hexc
  have hyP := (mem_sdiff.1 hyS).1
  have hlt := (add_unit_mem_box_iff_val hℓ hyP ν).1 (mem_sdiff.1 hyS').1
  have hc := val_add_unit_sub (hlt.trans (hℓ ν))
  by_cases hreg : ν = 0 ∧ r 0 < (y 0 - x₀ 0).val ∧ 0 < (y 1 - x₀ 1).val
  · -- the bond leads from `y` up to the upper face of `P`: it is the parent bond of `y`
    obtain ⟨rfl, h0, h1⟩ := hreg
    refine ⟨y, hyS, ?_, ?_⟩
    · rintro rfl
      simp at h1
    · unfold shellParentBond
      rw [ite_eq_left ⟨h0, h1⟩, ite_eq_left hlt]
  · -- the bond is the parent bond of its second end
    have hne : y + unit m ν ≠ x₀ := fun he ↦ by
      have := hc ν
      rw [he, ite_eq_left rfl] at this
      simp at this
    refine ⟨y + unit m ν, hyS', hne, ?_⟩
    have := hr 0
    have := hrs 0
    have hc0 := hc 0
    have hc1 := hc 1
    -- if the second end lies above the level of `P'`, then `ν = 1` on the upper face of `P`
    have hup : r 0 < ((y + unit m ν) 0 - x₀ 0).val → 0 < ((y + unit m ν) 1 - x₀ 1).val →
        ν = 1 ∧ (y 0 - x₀ 0).val + 1 = ℓv 0 := fun h0 h1 ↦ by
      rcases eq_or_ne ν 0 with rfl | hν0
      · rw [ite_eq_left rfl] at hc0
        rw [ite_eq_right (by decide)] at hc1
        simp only [true_and] at hexc hreg
        omega
      · rw [ite_eq_right hν0.symm] at hc0
        refine hrule.resolve_left fun h ↦ ?_
        have := h 0 (Fin.pos_of_ne_zero hν0)
        omega
    rcases shellParentBond_cases r (mem_sdiff.1 hyS').1 hne with
      ⟨h0, h1, hlt, he⟩ | ⟨h0, h1, hlt, he⟩ | ⟨hreg', ν', hν', hμ, he⟩
    · obtain ⟨rfl, htop⟩ := hup h0 h1
      rw [ite_eq_right (by decide)] at hc0
      omega
    · obtain ⟨rfl, -⟩ := hup h0 h1
      rw [he, add_sub_cancel_right]
    · obtain rfl : ν' = ν := by
        rcases lt_trichotomy ν' ν with h | h | h
        · have hcν := hc ν'
          rw [ite_eq_right h.ne] at hcν
          rcases hrule with hrule | ⟨rfl, htop⟩
          · have := hrule ν' h
            omega
          · obtain rfl : ν' = 0 := by omega
            rw [ite_eq_left rfl] at hc1
            have := hs 0
            omega
        · exact h
        · have := hμ ν h
          rw [hc, ite_eq_left rfl] at this
          omega
      rw [he, add_sub_cancel_right]

/-- **The tree of a pair of boxes is a tree** which spans `P \ P'` and is rooted at the corner of
`P`. -/
def shellRootedForest {r s : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m) (hr : ∀ μ, 0 < r μ)
    (hs : ∀ μ, 0 < s μ) (hrs : ∀ μ, r μ + s μ < ℓv μ) :
    RootedForest (↑(Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s) \ {x₀} : Set (Site m))
      (shellTree (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r) s)) where
  parent := shellParent x₀ ℓv r
  parentEdge := shellParentBond x₀ ℓv r
  height := shellHeight x₀ ℓv r
  parentEdge_mem _ hx := shellParentBond_mem_shellTree hℓ hr hs hrs (mem_coe.1 hx.1) hx.2
  ends_parentEdge _ hx := bondEnds_shellParentBond r (mem_sdiff.1 (mem_coe.1 hx.1)).1 hx.2
  height_lt _ hx _ := shellHeight_shellParent_lt r hℓ (mem_sdiff.1 (mem_coe.1 hx.1)).1 hx.2
  exists_parentEdge_eq _ hb :=
    let ⟨x, hx, hne, he⟩ := exists_shellParentBond_eq hℓ hr hs hrs (mem_coe.1 hb)
    ⟨x, ⟨mem_coe.2 hx, hne⟩, he⟩

/-! ### Boxes in the interior of boxes -/

/-- **`P'` lies in the interior of `P`**: every bond with an end in `P'` has both ends in `P`.  For
boxes `P = ∏_μ {x⁻_μ, …, x⁺_μ}`, shorter than the torus, and `P' = ∏_μ {y⁻_μ, …, y⁺_μ} ≠ ∅` this is
`x⁻_μ < y⁻_μ` and `y⁺_μ < x⁺_μ` (`IsInteriorIn.exists_eq_box_pt`), the hypothesis of
`def:box-fluctuation`(ii) of the Core.

In terms of the bonds of `P` (`bondsIn P`, both ends in `P`) it says that every bond with an end in
`P'` is one of them.  It is weaker than the distance `DistGE 1 P' Pᶜ`, which is in the `ℓ^∞`-metric
and asks for the diagonal neighbours of the points of `P'` as well. -/
def IsInteriorIn (P' P : Finset (Site m)) : Prop :=
  ∀ b : Fin 4 × Site m, ∀ y ∈ bondEnds b, y ∈ P' → ∀ x ∈ bondEnds b, x ∈ P

namespace IsInteriorIn

variable {P P' : Finset (Site m)}

omit [NeZero m] in
theorem subset (h : IsInteriorIn P' P) : P' ⊆ P := fun x hx ↦
  h (0, x) x (Sym2.mem_mk_left _ _) hx x (Sym2.mem_mk_left _ _)

omit [NeZero m] in
theorem add_unit_mem (h : IsInteriorIn P' P) {x : Site m} (hx : x ∈ P') (μ : Fin 4) :
    x + unit m μ ∈ P :=
  h (μ, x) x (Sym2.mem_mk_left _ _) hx _ (Sym2.mem_mk_right _ _)

omit [NeZero m] in
theorem sub_unit_mem (h : IsInteriorIn P' P) {x : Site m} (hx : x ∈ P') (μ : Fin 4) :
    x - unit m μ ∈ P :=
  h (μ, x - unit m μ) x (by simp) hx _ (Sym2.mem_mk_left _ _)

omit [NeZero m] in
/-- The symmetries of the lattice preserve the relation. -/
theorem image_site (h : IsInteriorIn P' P) (S : LatticeSymm m) :
    IsInteriorIn (P'.image S.site) (P.image S.site) := by
  intro b
  obtain ⟨b, rfl⟩ := S.bondPerm.surjective b
  rw [LatticeSymm.bondPerm_apply, S.bondEnds_imageBond]
  intro y hy hyP x hx
  obtain ⟨y, hy', rfl⟩ := Sym2.mem_map.1 hy
  obtain ⟨x, hx', rfl⟩ := Sym2.mem_map.1 hx
  exact S.site_mem_image_site.2 (h b y hy' (S.site_mem_image_site.1 hyP) x hx')

/-- **A nonempty box in the interior of a box shorter than the torus**, in the coordinates relative
to the corner `x₀` of the latter: its corner is `x₀ + r` and its sides are `s` with `0 < r_μ`,
`0 < s_μ` and `r_μ + s_μ < ℓ_μ`. -/
theorem exists_eq_box_pt (h : IsInteriorIn P' (Cubes.box x₀ ℓv)) (hℓ : ∀ μ, ℓv μ < m)
    (hbox : Cubes.IsBox P') (hne : P'.Nonempty) :
    ∃ r s : Fin 4 → ℕ, (∀ μ, 0 < r μ) ∧ (∀ μ, 0 < s μ) ∧ (∀ μ, r μ + s μ < ℓv μ) ∧
      P' = Cubes.box (pt x₀ r) s := by
  obtain ⟨c, l, rfl⟩ := hbox
  obtain ⟨y, hy⟩ := hne
  have hl (μ : Fin 4) : 0 < l μ := (Nat.zero_le _).trans_lt (mem_box_iff_val.1 hy μ)
  have hc : c ∈ Cubes.box c l := mem_box_iff_val.2 fun μ ↦ by simpa using hl μ
  have hcP := h.subset hc
  have hs (μ : Fin 4) : ∀ t < min (l μ) m, (c μ - x₀ μ).val + t + 1 < ℓv μ := by
    intro t
    induction t with
    | zero => exact fun _ ↦ (add_unit_mem_box_iff_val hℓ hcP μ).1 (h.add_unit_mem hc μ)
    | succ t ih =>
      intro ht
      have hlt := ih (by omega)
      set z : Site m := Function.update c μ (c μ + (t + 1 : ℕ))
      have hzμ : z μ = c μ + (t + 1 : ℕ) := Function.update_self ..
      have hz : z ∈ Cubes.box c l := mem_box_iff_val.2 fun ν ↦ by
        rcases eq_or_ne ν μ with rfl | hν
        · rw [hzμ, add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]
          omega
        · simpa [z, Function.update_of_ne hν] using hl ν
      have hval : (z μ - x₀ μ).val = (c μ - x₀ μ).val + (t + 1) := by
        have : z μ - x₀ μ = (((c μ - x₀ μ).val + (t + 1) : ℕ) : ZMod m) := by
          rw [hzμ, Nat.cast_add (c μ - x₀ μ).val, ZMod.natCast_zmod_val]
          ring
        rw [this, ZMod.val_cast_of_lt (by have := hℓ μ; omega)]
      rw [← hval]
      exact (add_unit_mem_box_iff_val hℓ (h.subset hz) μ).1 (h.add_unit_mem hz μ)
  have hm := NeZero.pos m
  refine ⟨fun μ ↦ (c μ - x₀ μ).val, fun μ ↦ min (l μ) m, fun μ ↦ ?_, fun μ ↦ lt_min (hl μ) hm,
    fun μ ↦ ?_, ?_⟩
  · exact (sub_unit_mem_box_iff_val hℓ hcP μ).1 (h.sub_unit_mem hc μ)
  · have := hs μ (min (l μ) m - 1) (by have := lt_min (hl μ) hm; omega)
    have := lt_min (hl μ) hm
    dsimp only
    omega
  · have : pt x₀ (fun μ ↦ (c μ - x₀ μ).val) = c := funext fun μ ↦ by simp [pt]
    rw [this]
    simp only [Cubes.box, Cubes.arc_min]

end IsInteriorIn

omit [NeZero m] in
/-- **`P'` lies in the interior of `P` iff it lies in `P` with all its neighbours `x ± e_μ`.** -/
theorem isInteriorIn_iff {P P' : Finset (Site m)} :
    IsInteriorIn P' P ↔ P' ⊆ P ∧ ∀ x ∈ P', ∀ μ, x + unit m μ ∈ P ∧ x - unit m μ ∈ P := by
  refine ⟨fun h ↦ ⟨h.subset, fun x hx μ ↦ ⟨h.add_unit_mem hx μ, h.sub_unit_mem hx μ⟩⟩, ?_⟩
  rintro ⟨hsub, h⟩ b y hy hyP x hx
  rcases mem_bondEnds.1 hy with rfl | rfl <;> rcases mem_bondEnds.1 hx with rfl | rfl
  · exact hsub hyP
  · exact (h _ hyP _).1
  · simpa using (h _ hyP b.1).2
  · exact hsub hyP

/-! ### The tree and the bond at its root in the coordinates of a symmetry -/

/-- A nonempty box in a short box is a box with sides shorter than the torus. -/
theorem Cubes.IsBox.exists_eq_box_of_inShortBox {P : Finset (Site m)}
    (hP : Cubes.IsBox P) (hshort : Cubes.InShortBox P) (hne : P.Nonempty) :
    ∃ x₀ ℓv, (∀ μ, 0 < ℓv μ) ∧ (∀ μ, ℓv μ < m) ∧ P = Cubes.box x₀ ℓv := by
  obtain ⟨c', hc'⟩ := Cubes.isSmall_iff_exists_subset_box.1 (Cubes.inShortBox_iff_isSmall.1 hshort)
  obtain ⟨c, l, hl, rfl⟩ := hP.exists_eq_box_of_subset_box hne hc'
  have hm := NeZero.pos m
  exact ⟨c, l, fun μ ↦ (hl μ).1, fun μ ↦ by have := (hl μ).2; omega, rfl⟩

/-- The image of a box under a symmetry of the lattice is a box. -/
theorem Cubes.IsBox.image_site {P : Finset (Site m)}
    (hP : Cubes.IsBox P) (S : LatticeSymm m) : Cubes.IsBox (P.image S.site) := by
  obtain ⟨c, l, rfl⟩ := hP
  exact ⟨_, _, S.image_site_box c l⟩

variable {P P' : Finset (Site m)}

/-- The bonds of the tree of `(P, P')`, in the coordinates of a symmetry `S` of the lattice, have
both ends in `P \ P'`. -/
theorem mem_sdiff_of_mem_pullbackBonds_shellTree (S : LatticeSymm m) {b : Fin 4 × Site m}
    (hb : b ∈ S.pullbackBonds (shellTree (P.image S.site) (P'.image S.site))) {x : Site m}
    (hx : x ∈ bondEnds b) : x ∈ P \ P' := by
  rw [LatticeSymm.mem_pullbackBonds] at hb
  have hx' : S.site x ∈ bondEnds (S.imageBond b) := by
    rw [S.bondEnds_imageBond]
    exact Sym2.mem_map.2 ⟨x, hx, rfl⟩
  have : S.site x ∈ P.image S.site \ P'.image S.site := by
    rcases mem_bondEnds.1 hx' with h | h <;> rw [h]
    exacts [fst_mem_of_mem_shellTree hb, add_unit_mem_of_mem_shellTree hb]
  simpa only [mem_sdiff, S.site_mem_image_site] using this

/-- **The tree of a pair of boxes is a tree** (Core, the remark after `def:box-fluctuation`), in
the coordinates of a symmetry `S` of the lattice: for a box `P` which does not wrap around the torus
and a nonempty box `P'` in its interior, the bonds of the tree of `(P, P')` form a tree which spans
`P \ P'`, with the root at the point which `S` carries to the corner of `S(P)`. -/
theorem exists_rootedForest_pullbackBonds_shellTree (S : LatticeSymm m) (hP : Cubes.IsBox P)
    (hshort : Cubes.InShortBox P) (hP' : Cubes.IsBox P') (hne : P'.Nonempty)
    (hint : IsInteriorIn P' P) :
    ∃ r ∈ P \ P', Nonempty (RootedForest (↑(P \ P') \ {r} : Set (Site m))
      (S.pullbackBonds (shellTree (P.image S.site) (P'.image S.site)) : Set (Fin 4 × Site m))) := by
  obtain ⟨c, l, hl, hlm, rfl⟩ := hP.exists_eq_box_of_inShortBox hshort (hne.mono hint.subset)
  obtain ⟨x₀, ℓv, hℓ, hbox⟩ : ∃ x₀ ℓv, (∀ μ, ℓv μ < m) ∧
      (Cubes.box c l).image S.site = Cubes.box x₀ ℓv :=
    ⟨_, _, fun _ ↦ hlm _, S.image_site_box c l⟩
  have hint' := hint.image_site S
  rw [hbox] at hint'
  obtain ⟨r, s, hr, hs, hrs, hbox'⟩ :=
    hint'.exists_eq_box_pt hℓ (hP'.image_site S) (hne.image _)
  have hS : S.siteEquiv ⁻¹' (↑(Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s) \ {x₀} : Set (Site m)) =
      ↑(Cubes.box c l \ P') \ {S.invSite x₀} := by
    ext x
    rw [← hbox, ← hbox']
    simp only [Set.mem_preimage, LatticeSymm.siteEquiv_apply, coe_sdiff, Set.mem_sdiff, mem_coe,
      S.site_mem_image_site, Set.mem_singleton_iff]
    rw [← S.siteEquiv_symm_apply, Equiv.eq_symm_apply, S.siteEquiv_apply]
  refine ⟨S.invSite x₀, ?_, ⟨((shellRootedForest (x₀ := x₀) hℓ hr hs hrs).comap S.siteEquiv
    S.bondPerm S.bondEnds_imageBond).copy hS.symm ?_⟩⟩
  · have : S.site (S.invSite x₀) ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r) s := by
      rw [S.site_invSite, mem_sdiff, mem_box_pt_iff_val fun μ ↦ (hrs μ).trans (hℓ μ)]
      refine ⟨mem_box_iff_val.2 fun μ ↦ ?_, fun h ↦ ?_⟩
      · have := hrs μ
        simp only [sub_self, ZMod.val_zero]
        omega
      · have h0 := (h 0).1
        rw [sub_self, ZMod.val_zero] at h0
        exact (hr 0).not_ge h0
    rwa [← hbox, ← hbox', mem_sdiff, S.site_mem_image_site, S.site_mem_image_site,
      ← mem_sdiff] at this
  · ext b
    simp [hbox, hbox']

/-- The shell tree in any lattice coordinates spans the shell (Core, the remark after
`def:box-fluctuation`), independently of the choice of a root. -/
theorem isEdgeTree_pullbackBonds_shellTree (S : LatticeSymm m) (hP : Cubes.IsBox P)
    (hshort : Cubes.InShortBox P) (hP' : Cubes.IsBox P') (hne : P'.Nonempty)
    (hint : IsInteriorIn P' P) :
    IsEdgeTree bondEnds (↑(P \ P') : Set (Site m))
      (S.pullbackBonds (shellTree (P.image S.site) (P'.image S.site))) := by
  apply (isEdgeTree_iff_exists_edgeForest (Finset.finite_toSet _)
    (fun _ hb _ hx ↦ mem_sdiff_of_mem_pullbackBonds_shellTree S hb hx)).mpr
  exact exists_rootedForest_pullbackBonds_shellTree S hP hshort hP' hne hint

/-- **The bond at the root of the tree of a box** shorter than the torus is the one bond
`(x₀ - e_0, x₀)`, `x₀` its corner. -/
theorem axialRoot_box (hℓ : ∀ μ, ℓv μ < m) (hpos : ∀ μ, 0 < ℓv μ) :
    axialRoot (Cubes.box x₀ ℓv) = {(0, x₀ - unit m 0)} := by
  have hx : x₀ ∈ Cubes.box x₀ ℓv := mem_box_iff_val.2 fun μ ↦ by simpa using hpos μ
  ext ⟨ν, y⟩
  rw [mem_axialRoot, mem_singleton, Prod.mk.injEq]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hy, h⟩ ↦ ?_, ?_⟩
  · rw [eq_sub_iff_add_eq]
    refine funext fun μ ↦ sub_eq_zero.1 ((ZMod.val_eq_zero _).1 ?_)
    simpa only [sub_unit_mem_box_iff_val hℓ hy, Nat.pos_iff_ne_zero, not_not] using h μ
  · rintro rfl
    simp [hx, sub_unit_mem_box_iff_val hℓ hx]

/-- **The bond at the root of the tree of a box**, in the coordinates of a symmetry `S` of the
lattice, is one bond, which joins a point of the box to a point outside it. -/
theorem exists_pullbackBonds_axialRoot_eq (S : LatticeSymm m) (hP : Cubes.IsBox P)
    (hshort : Cubes.InShortBox P) (hne : P.Nonempty) :
    ∃ b, S.pullbackBonds (axialRoot (P.image S.site)) = {b} ∧
      ∃ x ∈ P, ∃ y ∉ P, bondEnds b = s(x, y) := by
  obtain ⟨c, l, hl, hlm, rfl⟩ := hP.exists_eq_box_of_inShortBox hshort hne
  have hroot := axialRoot_box (x₀ := S.site (c + fun μ ↦ if S.sign μ then 0 else
    ((l μ - 1 : ℕ) : ZMod m))) (ℓv := l ∘ S.perm.symm) (fun _ ↦ hlm _) fun _ ↦ hl _
  rw [← S.image_site_box] at hroot
  set x₀ := S.site (c + fun μ ↦ if S.sign μ then 0 else ((l μ - 1 : ℕ) : ZMod m))
  have hmem : ((0, x₀ - unit m 0) : Fin 4 × Site m) ∈ axialRoot ((Cubes.box c l).image S.site) :=
    hroot ▸ mem_singleton_self _
  obtain ⟨-, h1, h2⟩ := mem_axialRoot.1 hmem
  have h3 := h2 0
  simp only [sub_add_cancel] at h1 h3
  refine ⟨S.bondPerm.symm (0, x₀ - unit m 0), by rw [hroot]; simp [LatticeSymm.pullbackBonds],
    S.invSite x₀, ?_, S.invSite (x₀ - unit m 0), ?_, ?_⟩
  · rwa [← S.site_mem_image_site, S.site_invSite]
  · rwa [← S.site_mem_image_site, S.site_invSite]
  · apply Sym2.map.injective S.site_injective
    rw [← S.bondEnds_imageBond, ← S.bondPerm_apply, Equiv.apply_symm_apply, Sym2.map_mk,
      S.site_invSite, S.site_invSite, bondEnds_mk, sub_add_cancel, Sym2.eq_swap]

end WilsonLoop

end CoreLean
