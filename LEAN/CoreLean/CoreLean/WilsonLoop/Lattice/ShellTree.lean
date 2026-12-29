module

public import CoreLean.Lattice

/-!
# The tree of a pair of boxes

To fix the gauge in a shell `P \ P'` between two boxes `P ⊃ P'` of points of a lattice, the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:box-fluctuation`(ii)) uses a tree which spans the
shell and avoids the inner box.  For `P = ∏_μ {x⁻_μ, …, x⁺_μ}` and `P' = ∏_μ {y⁻_μ, …, y⁺_μ}` with
`x⁻_μ < y⁻_μ` and `y⁺_μ < x⁺_μ`, the *tree of `(P, P')`* is the union, over the points `x` of
`P \ P'`, of the following path from the corner `x⁻` to `x`:

* if `x_0 ≤ y⁻_0`, the path which changes the coordinates in the order `3, 2, 1, 0`;
* if `x_0 > y⁻_0`, the path which changes the coordinates `3` and `2`, then the coordinate `0` to
  the value `x⁺_0`, then the coordinate `1`, and then the coordinate `0` to the value `x_0`.

No path meets `P'`, and the paths form a tree (the remark after `def:box-fluctuation`).

This file defines the tree for every pair of finite sets of sites, by the rule which a bond of
these paths satisfies: both its ends lie in `P \ P'`, and

* a bond of the direction `3` has `x_0 = x⁻_0`, `x_1 = x⁻_1` and `x_2 = x⁻_2`, one of the direction
  `2` has `x_0 = x⁻_0` and `x_1 = x⁻_1` (the tree of `lem:axial-poincare`);
* a bond of the direction `1` has `x_0 = x⁻_0` (the first case) or `x_0 = x⁺_0` (the second);
* every bond of the direction `0` belongs to the tree, but those which join the level
  `x_0 = y⁻_0` of the lower face of `P'` to the level `y⁻_0 + 1` at a point with `x_1 > x⁻_1`:
  below the level `y⁻_0` the bonds of the direction `0` end the paths of the first case, above it
  those of the second, and the paths cross this level only along `x_1 = x⁻_1`.

Here `x_μ = x⁻_μ` is read as `x - e_μ ∉ P`, `x_0 = x⁺_0` as `x + e_0 ∉ P`, and the level `y⁻_0` as
the coordinate `0` of a point `w ∈ P'` with `w - e_0 ∉ P'`.  For boxes which do not wrap around the
torus these are the Core's conditions.

## Main definitions

* `CoreLean.WilsonLoop.lowerLevels`: the levels of the lower face of a set of sites in the
  direction `0`.
* `CoreLean.WilsonLoop.shellTree`: the tree of `(P, P')`.

## Main statements

* `CoreLean.WilsonLoop.mem_shellTree`: the rule of the bonds of the tree.
* `CoreLean.WilsonLoop.fst_mem_of_mem_shellTree`, `add_unit_mem_of_mem_shellTree`: the bonds of the
  tree have both ends in `P \ P'`; no bond of the tree meets `P'`.

## Implementation notes

* As for the tree of `lem:axial-poincare` (`CoreLean.WilsonLoop.axialTree`), the definition makes
  no choice of a corner and reads the boxes through membership only.  That the bonds form a forest
  which spans `P \ P'` and is rooted at the corner of `P`
  (`CoreLean.WilsonLoop.RootedForest`), for boxes shorter than the torus with
  `x⁻_μ < y⁻_μ ≤ y⁺_μ < x⁺_μ`, is the remark after `def:box-fluctuation`; it is proved in
  `Core/ShellForest.lean` (`exists_rootedForest_pullbackBonds_shellTree`).
* The Core's `d = 4` enters through the order `3, 2, 1, 0` of the coordinates and the special
  roles of the coordinates `0` and `1`.

## References

* Core, `def:box-fluctuation`(ii) and the remark after it, `lem:axial-poincare`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

variable {m : ℕ} [NeZero m]

/-- **The levels of the lower face of a set of sites in the direction `0`**: the coordinates `w_0`
of the points `w ∈ Q` with `w - e_0 ∉ Q`.  For a box `∏_μ {y⁻_μ, …, y⁺_μ}` which does not wrap
around the torus in the direction `0` it is the one level `y⁻_0`. -/
def lowerLevels (Q : Finset (Site m)) : Finset (ZMod m) :=
  (Q.filter fun w ↦ w - unit m 0 ∉ Q).image fun w ↦ w 0

omit [NeZero m] in
/-- The levels of the lower face of `Q` are the coordinates `w_0` of its points `w` with
`w - e_0 ∉ Q`. -/
theorem mem_lowerLevels {Q : Finset (Site m)} {t : ZMod m} :
    t ∈ lowerLevels Q ↔ ∃ w ∈ Q, w - unit m 0 ∉ Q ∧ w 0 = t := by
  simp [lowerLevels, and_assoc]

omit [NeZero m] in
/-- The empty set has no lower face. -/
@[simp]
theorem lowerLevels_empty : lowerLevels (∅ : Finset (Site m)) = ∅ := by
  simp [lowerLevels]

/-- **The tree of `(P, P')`** (Core, `def:box-fluctuation`(ii)) of two sets `P`, `P'` of sites: the
positive bonds `(y, y + e_ν)` with both ends in `P \ P'` such that

* `y - e_μ ∉ P` for `μ < ν` (the bonds of the paths which change the coordinates in the order
  `3, 2, 1, 0`), or `ν = 1` and `y + e_0 ∉ P` (the bonds of the direction `1` on the upper face of
  `P` in the direction `0`), and
* not: `ν = 0`, `y - e_1 ∈ P` and `y_0` is the level of the lower face of `P'` in the direction
  `0`.

For boxes `P ⊃ P'` with `P'` nonempty, `x⁻_μ < y⁻_μ ≤ y⁺_μ < x⁺_μ`, which do not wrap around the
torus, these are the bonds of the paths of the Core (see the module docstring), which form a tree.
For `P' = ∅`, or for a box `P` which wraps around the torus, they do not form a tree: the bonds of
the direction `1` on the upper face of `P`, or a full circle of bonds, close cycles. -/
def shellTree (P P' : Finset (Site m)) : Finset (Fin 4 × Site m) :=
  univ.filter fun b ↦ b.2 ∈ P \ P' ∧ b.2 + unit m b.1 ∈ P \ P' ∧
    ((∀ μ < b.1, b.2 - unit m μ ∉ P) ∨ (b.1 = 1 ∧ b.2 + unit m 0 ∉ P)) ∧
    ¬(b.1 = 0 ∧ b.2 - unit m 1 ∈ P ∧ b.2 0 ∈ lowerLevels P')

variable {P P' : Finset (Site m)} {b : Fin 4 × Site m}

/-- The rule of the bonds of the tree of `(P, P')`. -/
theorem mem_shellTree :
    b ∈ shellTree P P' ↔ b.2 ∈ P \ P' ∧ b.2 + unit m b.1 ∈ P \ P' ∧
      ((∀ μ < b.1, b.2 - unit m μ ∉ P) ∨ (b.1 = 1 ∧ b.2 + unit m 0 ∉ P)) ∧
      ¬(b.1 = 0 ∧ b.2 - unit m 1 ∈ P ∧ b.2 0 ∈ lowerLevels P') := by
  simp [shellTree]

/-- The first end of a bond of the tree of `(P, P')` lies in `P \ P'`. -/
theorem fst_mem_of_mem_shellTree (hb : b ∈ shellTree P P') : b.2 ∈ P \ P' :=
  (mem_shellTree.1 hb).1

/-- The second end of a bond of the tree of `(P, P')` lies in `P \ P'`. -/
theorem add_unit_mem_of_mem_shellTree (hb : b ∈ shellTree P P') : b.2 + unit m b.1 ∈ P \ P' :=
  (mem_shellTree.1 hb).2.1

/-- **No bond of the tree of `(P, P')` meets `P'`** (Core, the remark after
`def:box-fluctuation`). -/
theorem notMem_of_mem_shellTree (hb : b ∈ shellTree P P') :
    b.2 ∉ P' ∧ b.2 + unit m b.1 ∉ P' :=
  ⟨(mem_sdiff.1 (fst_mem_of_mem_shellTree hb)).2,
    (mem_sdiff.1 (add_unit_mem_of_mem_shellTree hb)).2⟩

/-- A bond of the direction `0` with both ends in `P \ P'` belongs to the tree of `(P, P')` unless
it starts on the level of the lower face of `P'` at a point `y` with `y - e_1 ∈ P`. -/
theorem mk_zero_mem_shellTree_iff {y : Site m} :
    (0, y) ∈ shellTree P P' ↔ y ∈ P \ P' ∧ y + unit m 0 ∈ P \ P' ∧
      ¬(y - unit m 1 ∈ P ∧ y 0 ∈ lowerLevels P') := by
  simp [mem_shellTree]

/-- A bond of the direction `1` with both ends in `P \ P'` belongs to the tree of `(P, P')` exactly
when it lies on the lower or on the upper face of `P` in the direction `0`. -/
theorem mk_one_mem_shellTree_iff {y : Site m} :
    (1, y) ∈ shellTree P P' ↔ y ∈ P \ P' ∧ y + unit m 1 ∈ P \ P' ∧
      (y - unit m 0 ∉ P ∨ y + unit m 0 ∉ P) := by
  simp [mem_shellTree, Fin.lt_def]

/-- With no inner set, the bonds of the tree of `lem:axial-poincare` (those with `y - e_μ ∉ P` for
`μ` below their direction) belong to the tree of `(P, ∅)`.  The rule is that of the Core only for
a nonempty inner box: `shellTree P ∅` also contains the bonds of the direction `1` on the upper
face of `P`, which close cycles with those of the tree of `lem:axial-poincare`. -/
theorem mem_shellTree_empty_of_forall (h1 : b.2 ∈ P) (h2 : b.2 + unit m b.1 ∈ P)
    (h3 : ∀ μ < b.1, b.2 - unit m μ ∉ P) : b ∈ shellTree P ∅ := by
  exact mem_shellTree.2 ⟨by simpa using h1, by simpa using h2, Or.inl h3, by simp⟩

end WilsonLoop

end CoreLean
