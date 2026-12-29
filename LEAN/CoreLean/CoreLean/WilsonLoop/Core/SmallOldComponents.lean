module

public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.RLabel

/-!
# The data of the operation and the small and old components

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:r-operation`)
integrates out the regions of large fields which have become small on the scale of the step and in
which no new large field has appeared for many steps.  This file formalises the data of the
operation and these regions, the *small and old* components (`sec:treated-regions`,
`def:treated-components`), and connects them with the choice of treated components of the new label
(`Label.RChoice`, `Core/RLabel.lean`).

## The definitions of the Core

The data of the operation, at an order `1 ≤ n ≤ k`: the depth `N ≥ 1`, thresholds `δ'_j > 0`,
`β ∈ (0, 1/4]`, `M₀ > 0`, and the width `c ≥ 3` of `def:treated-components`(v); `h = n - N`.
Here only the depth and the width, which the geometry uses, are recorded.  Let
`h ≥ 1` and let `N₀` be the smallest integer with `2 ≤ N₀ < N` and `L^{N₀-1} = R_{n-N₀+1}`,
`n₀ = n - N₀`.  A connected component `X` of `Z_n` is *small and old* if

* (i) `X` lies in a cube of side `100 M R_n a_n` which is a union of cubes of `𝗋_n`;
* (ii) for `h ≤ j ≤ n`, `Z_j ∩ X` is a product of intervals in a cube of side `100 M R_j a_j`
  which is a union of cubes of `𝗋_j`;
* (iii) for `h ≤ j < n`, with `W_j` the union of the cubes of `𝗋_{j+1}` which meet `Z_j ∩ X` and
  the operations of `𝗋_{j+1}`: `X \ Ω_{j+1} = W_j^{∼8}`, `Z_{j+1} ∩ X = W_j^{∼10}`,
  `S_{j+1} ∩ X = X ∩ (Ω_{j+1} \ Ω_{j+1}^{∼-1})` (`eq:old-component`);
* (iv) for the label of a term of a density of the construction: the operations of the orders
  `h ≤ j < n` have left no small and old component in `X` untreated or of the second class;
* (v) `X` is *free*: with the operations of `𝗋_n`, `X^{∼(2c+2)}` does not meet `X'^{∼c}` for
  any other component `X'` of `Z_n`.

If `h < 1` or there is no such `N₀`, no component is small and old.

## Main definitions

* `CoreLean.WilsonLoop.OperationParams`: the geometric data of the operation.
* `CoreLean.WilsonLoop.OperationParams.oldOrder`, `.IsStartDepth`, `.startDepth`, `.baseOrder`,
  `.IsActive`: the orders `h`, `N₀`, `n₀`, and the condition that some component can be small
  and old.
* `CoreLean.WilsonLoop.CubeSystem.InCube`: a set lies in a cube of side `w M R_j a_j` which is a
  union of cubes of `𝗋_j`; `CubeSystem.isRelicBox_of_isBox`.
* `CoreLean.WilsonLoop.Label.oldCubes`, `CoreLean.WilsonLoop.Label.oldNbhd`: `W_j` and the sets
  `W_j^{∼k}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld`: `def:treated-components` (i)–(iii), (v).
* `CoreLean.WilsonLoop.Label.smallOldComponents`: the small and old components.
* `CoreLean.WilsonLoop.Label.RChoice.ofSmallOld`: the choice of treated components `𝒳₁ ⊂ 𝒳` of
  small and old components, for the new label `Label.rLabel`; `RChoice.TreatsSmallOld`.

## Main results

* `CoreLean.WilsonLoop.Label.IsSmallOld.unionSites_eq_oldNbhd`: `X = W_{n-1}^{∼10}`, so that `X`
  is a union of cubes of `𝗋_n` (`IsSmallOld.isUnion_r`).
* `CoreLean.WilsonLoop.Label.IsSmallOld.distGE_Z_sdiff`: a small and old component is at the
  distance `M R_n a_n` from the rest of `Z_n`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isRelicBox`: a small and old component is a box of at most
  `100` cubes of `𝗋_n` per side (the relic region of the new label, the text after
  `lem:r-integrals`).

## Implementation notes

* **The cube of (i) does not wrap around the torus** (`IsSmallOld.inShortBox`).  This is our
  reading of (i), not the Core's stated content: by the Core's convention a cube larger than the
  torus wraps around it (the remark before `thm:walks`), and `CubeSystem.InCube` admits such
  boxes, but the Core's proof of `lem:box-tests` needs `X` not to wrap.  On a torus longer than
  `100 M R_n a_n` the first part of (i) implies it (`CubeSystem.InCube.inShortBox`); on a shorter
  torus it excludes components which the literal (i) admits (ledger #481, tentative).
* **(iv) is not part of `IsSmallOld`.**  It is a condition on the formation of the label of a
  term of the construction (`Label.Formation`, `Core/History.lean`), stated by the Core for such
  labels only; for a label which is not that of a term of the construction, (i)–(iii) and (v) are
  the definition.  It is to be added along the formation with the operations
  (`def:history`(iii)), which have to record the components left with the factor `1 - P` first.
* **`W_j`.**  The cubes of `𝗋_{j+1}` which have a point in common with `Z_j ∩ X` (the proof of
  `lem:component-sizes`(iii)), a union of cubes of `π_j`: `CubeGrid.meet` of its cubes of `π_j`,
  the operation of `Label.Zp` of a step (`def:step-regions`).
* **Products of intervals** are boxes of sites (`Cubes.IsBox`): the site of a cell stands for the
  cell, and a union of closed cells is a product of intervals iff its sites form a product of arcs.
* **Freeness (v).**  `X'` need not be a union of cubes of `𝗋_n`; its enlargement with the
  operations of `𝗋_n` is that of the cubes of `𝗋_n` which meet it (the Core's reading: "a cube of
  `X` and a cube of `X'` whose coordinates in the grid `𝗋_n` differ by at most `3c + 2`").  `X` is a
  union of cubes of `𝗋_n` (`IsSmallOld.isUnion_r`), so that for `X` the two readings agree.
* **The start depth** `N₀` is `Nat.find` of its condition, and `0` where there is none; `IsActive`
  records that `h ≥ 1` and that `N₀` exists, which `IsSmallOld` asks.
* **The data.**  `OperationParams` records the depth and the width, which the geometry uses;
  the analytic data of the operation (`δ'_j`, `β`, `M₀`, `a_⋆`) are to extend it where they are
  first used.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### The data of the operation -/

/-- **The geometric data of the operation on small regions of large fields** (Core, the
beginning of `sec:treated-regions`): the depth `N ≥ 1` and the width `c ≥ 3` of
`def:treated-components`(v).  The analytic data of the operation (the thresholds `δ'_j`, `β`,
`M₀`, the constant `a_⋆`) are to extend this structure where they are first used. -/
structure OperationParams where
  /-- The depth `N`. -/
  depth : ℕ
  one_le_depth : 1 ≤ depth
  /-- The width `c` of `def:treated-components`(v). -/
  width : ℕ
  three_le_width : 3 ≤ width

namespace OperationParams

variable (P : OperationParams) (C : CubeSystem)

/-- The order `h = n - N` of the old regions of large fields. -/
def oldOrder (n : ℕ) : ℕ := n - P.depth

/-- The old order `h = n - N` is at most `n`. -/
theorem oldOrder_le (n : ℕ) : P.oldOrder n ≤ n :=
  Nat.sub_le _ _

/-- `N₀` is a *start depth* at the order `n` (Core, `def:treated-components`): `2 ≤ N₀ < N` and
`L^{N₀-1} = R_{n-N₀+1}`. -/
def IsStartDepth (n N₀ : ℕ) : Prop :=
  2 ≤ N₀ ∧ N₀ < P.depth ∧ C.L ^ (N₀ - 1) = C.R (n - N₀ + 1)

/-- **Some component can be small and old** at the order `n` (Core, `def:treated-components`, the
last sentence): `h ≥ 1` and a start depth exists. -/
def IsActive (n : ℕ) : Prop := 1 ≤ P.oldOrder n ∧ ∃ N₀, P.IsStartDepth C n N₀

open Classical in
/-- The smallest start depth `N₀` at the order `n`, and `0` if there is none. -/
noncomputable def startDepth (n : ℕ) : ℕ :=
  if h : ∃ N₀, P.IsStartDepth C n N₀ then Nat.find h else 0

/-- The order `n₀ = n - N₀`, the last order whose old region is grown by layers of `𝗋_{n₀+1}`. -/
noncomputable def baseOrder (n : ℕ) : ℕ := n - P.startDepth C n

variable {P C} {n : ℕ}

/-- The smallest start depth is a start depth. -/
theorem IsActive.isStartDepth (h : P.IsActive C n) : P.IsStartDepth C n (P.startDepth C n) := by
  classical
  simp only [startDepth, h.2, ↓reduceDIte]
  exact Nat.find_spec h.2

/-- The smallest start depth is at most every start depth. -/
theorem startDepth_le {N₀ : ℕ} (h : P.IsStartDepth C n N₀) : P.startDepth C n ≤ N₀ := by
  classical
  have hex : ∃ N₀, P.IsStartDepth C n N₀ := ⟨N₀, h⟩
  simp only [startDepth, hex, ↓reduceDIte]
  exact Nat.find_min' _ h

theorem IsActive.depth_lt (h : P.IsActive C n) : P.depth < n := by
  have := h.1
  have := P.one_le_depth
  unfold oldOrder at *
  omega

/-- The scale `h + m` of a stage `m < N` is below `n`, for `N ≤ n`. -/
theorem oldOrder_add_lt (h : P.depth ≤ n) {m : ℕ} (hm : m < P.depth) : P.oldOrder n + m < n := by
  unfold oldOrder
  omega

/-- The scale `h + m` of a stage `m < N` is below `n`. -/
theorem IsActive.oldOrder_add_lt (h : P.IsActive C n) {m : ℕ} (hm : m < P.depth) :
    P.oldOrder n + m < n :=
  P.oldOrder_add_lt h.depth_lt.le hm

/-- `h < n₀`. -/
theorem IsActive.oldOrder_lt_baseOrder (h : P.IsActive C n) :
    P.oldOrder n < P.baseOrder C n := by
  have h1 := h.isStartDepth
  have h2 := h.depth_lt
  unfold oldOrder baseOrder
  obtain ⟨-, h3, -⟩ := h1
  omega

/-- `n₀ + 1 < n`. -/
theorem IsActive.baseOrder_add_one_lt (h : P.IsActive C n) : P.baseOrder C n + 1 < n := by
  have h1 := h.isStartDepth
  have h2 := h.depth_lt
  unfold baseOrder
  obtain ⟨h3, h4, -⟩ := h1
  omega

/-- `1 ≤ h`. -/
theorem IsActive.one_le_oldOrder (h : P.IsActive C n) : 1 ≤ P.oldOrder n := h.1

/-- **`𝗋_{n₀+1} = π_n`** (Core, `def:reduced-regions`): `M R_{n₀+1} a_{n₀+1} = M a_n`, from
`L^{N₀-1} = R_{n₀+1}`. -/
theorem IsActive.r_side_baseOrder (h : P.IsActive C n) (hn : n ≤ C.k) :
    (C.r (P.baseOrder C n + 1) ((h.baseOrder_add_one_lt).le.trans hn)).side =
      (C.pi n hn).side := by
  obtain ⟨h2, h3, hR⟩ := h.isStartDepth
  have h4 := h.depth_lt
  have hb : n - P.startDepth C n + 1 = P.baseOrder C n + 1 := rfl
  rw [CubeSystem.r_side, CubeSystem.pi_side, ← hb, ← hR, mul_assoc, ← pow_add]
  congr 2
  omega

end OperationParams

/-! ### Cubes of side `w M R_j a_j` -/

namespace CubeSystem

variable (C : CubeSystem)

/-- `A` lies in a cube of side `w M R_j a_j` which is a union of cubes of `𝗋_j` (Core,
`def:treated-components`(i), (ii), at `w = 100`). -/
def InCube (j w : ℕ) (A : Finset (Site C.size)) : Prop :=
  ∃ (hj : j ≤ C.k) (c : (C.r j hj).Idx), A ⊆ (C.r j hj).unionSites (box c fun _ ↦ w)

variable {C}

theorem InCube.mono {j w : ℕ} {A B : Finset (Site C.size)} (h : C.InCube j w B) (hAB : A ⊆ B) :
    C.InCube j w A := by
  obtain ⟨hj, c, hc⟩ := h
  exact ⟨hj, c, hAB.trans hc⟩

/-- A set in a cube of side `w M R_j a_j` shorter than the torus lies in a short box. -/
theorem InCube.inShortBox {j w : ℕ} {A : Finset (Site C.size)} (h : C.InCube j w A)
    (hw : w * (C.M * C.R j * C.L ^ j) < C.size) : InShortBox A := by
  obtain ⟨hj, c, hc⟩ := h
  refine (CubeGrid.inShortBox_unionSites_box c fun _ ↦ ?_).mono hc
  rwa [C.r_side hj, mul_comm]

/-- For a union of cubes of `𝗋_j`, lying in a cube of `w` cubes per side is `Cubes.IsSmall w`. -/
theorem inCube_iff_isSmall {j w : ℕ} (hj : j ≤ C.k) {A : Finset (Site C.size)}
    (hA : (C.r j hj).IsUnion A) : C.InCube j w A ↔ IsSmall w ((C.r j hj).inner A) := by
  rw [isSmall_iff_exists_subset_box]
  constructor
  · rintro ⟨_, c, hc⟩
    exact ⟨c, by rwa [← unionSites_subset_unionSites, hA.unionSites_inner]⟩
  · rintro ⟨c, hc⟩
    exact ⟨hj, c, by rwa [← unionSites_subset_unionSites, hA.unionSites_inner] at hc⟩

/-- **A relic box from a product of intervals**: a nonempty union of cubes of `𝗋_m` which is a
product of intervals in a cube of side `100 M R_m a_m` is a box of at most `100` cubes of `𝗋_m`
per side (Core, the relic regions after `def:label`). -/
theorem isRelicBox_of_isBox {m : ℕ} (hm : m ≤ C.k) {A : Finset (Site C.size)}
    (hA : (C.r m hm).IsUnion A) (hne : A.Nonempty) (hbox : IsBox A) (hcube : C.InCube m 100 A) :
    C.IsRelicBox m A := by
  obtain ⟨_, c, hc⟩ := hcube
  have hY : IsBox ((C.r m hm).inner A) := isBox_of_isBox_unionSites (by rwa [hA.unionSites_inner])
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c', l, hl, he⟩ := hY.exists_eq_box_of_subset_box ⟨_, mem_inner.2 (hA x hx)⟩
    (by rwa [← unionSites_subset_unionSites, hA.unionSites_inner])
  exact ⟨hm, c', l, hl, by rw [← he, hA.unionSites_inner]⟩

end CubeSystem

/-! ### The sets `W_j` -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **The set `W_j`** of a component `X` of `Z_n` (Core, `def:treated-components`(iii)): the cubes
of `𝗋_{j+1}` which have a point in common with `Z_j ∩ X` (the proof of `lem:component-sizes`(iii)),
`CubeGrid.meet` of the cubes of `π_j` in `Z_j ∩ X`, as `Label.Zp` for a step. -/
def oldCubes (X : Finset (C.pi n ℓ.ord_le).Idx) {j : ℕ} (hj : j < n) :
    Finset (C.r (j + 1) (hj.trans_le ℓ.ord_le)).Idx :=
  meet (C.pi j (hj.le.trans ℓ.ord_le)) (C.r (j + 1) (hj.trans_le ℓ.ord_le))
    (ℓ.largeCubes j _ ∩ refine (C.pi j (hj.le.trans ℓ.ord_le)) (C.pi n ℓ.ord_le) X)

/-- **The set `W_j^{∼k}`** of a component `X`, with the operations of `𝗋_{j+1}`, as a set of
sites; empty for `j ≥ n`. -/
def oldNbhd (X : Finset (C.pi n ℓ.ord_le).Idx) (j k : ℕ) : Finset (Site C.size) :=
  if hj : j < n then
    (C.r (j + 1) (hj.trans_le ℓ.ord_le)).unionSites (enlargeIter k (ℓ.oldCubes X hj))
  else ∅

variable {ℓ} {X : Finset (C.pi n ℓ.ord_le).Idx}

theorem oldNbhd_of_lt {j : ℕ} (hj : j < n) (k : ℕ) :
    ℓ.oldNbhd X j k =
      (C.r (j + 1) (hj.trans_le ℓ.ord_le)).unionSites (enlargeIter k (ℓ.oldCubes X hj)) := by
  simp only [oldNbhd, hj, ↓reduceDIte]

theorem oldNbhd_mono {j k k' : ℕ} (h : k ≤ k') : ℓ.oldNbhd X j k ⊆ ℓ.oldNbhd X j k' := by
  unfold oldNbhd
  split_ifs
  · exact unionSites_mono (enlargeIter_mono_left h _)
  · exact Subset.rfl

theorem isUnion_oldNbhd {j : ℕ} (hj : j < n) (k : ℕ) :
    (C.r (j + 1) (hj.trans_le ℓ.ord_le)).IsUnion (ℓ.oldNbhd X j k) := by
  rw [oldNbhd_of_lt hj]
  exact isUnion_unionSites _

/-- `Z_j ∩ X` is the union of the cubes of `π_j` in it. -/
theorem unionSites_largeCubes_inter_refine {j : ℕ} (hj : j ≤ n) :
    (C.pi j (hj.trans ℓ.ord_le)).unionSites
        (ℓ.largeCubes j _ ∩ refine (C.pi j (hj.trans ℓ.ord_le)) (C.pi n ℓ.ord_le) X) =
      ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X := by
  have hZ : (C.pi j (hj.trans ℓ.ord_le)).IsUnion (ℓ.Z j) := (ℓ.isUnion_Λ j hj).compl
  rw [unionSites_inter, unionSites_refine (C.pi_side_dvd_pi_of_le hj ℓ.ord_le), largeCubes,
    hZ.unionSites_inner]

/-- **`Z_j ∩ X ⊂ W_j^{∼k}`.** -/
theorem inter_Z_subset_oldNbhd {j : ℕ} (hj : j < n) (k : ℕ) :
    ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.oldNbhd X j k := by
  rw [← unionSites_largeCubes_inter_refine hj.le, oldNbhd_of_lt hj]
  exact (unionSites_subset_meet (C.pi_side_dvd_r_succ (hj.trans_le ℓ.ord_le)) _).trans
    (unionSites_mono (subset_enlargeIter _ _))

/-- **`r` layers of cubes of `𝗋_{j+1}` separate `W_j^{∼k}` from the complement of
`W_j^{∼(k+r)}`.** -/
theorem distGE_oldNbhd {j : ℕ} (hj : j < n) (k r : ℕ) :
    DistGE (r * (C.M * C.R (j + 1) * C.L ^ (j + 1))) (ℓ.oldNbhd X j k)
      (ℓ.oldNbhd X j (k + r))ᶜ := by
  rw [oldNbhd_of_lt hj, oldNbhd_of_lt hj, ← CubeSystem.r_side (hj.trans_le ℓ.ord_le)]
  exact distGE_unionSites_enlargeIter _ _ k r

end Label

/-! ### The small and old components -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **A small and old component** `X` of the region `Z_n` of large fields (Core,
`def:treated-components` (i)–(iii), (v)), for the data `P` of the operation; `h = n - N` is
`P.oldOrder n`.  Condition (iv), on the formation of the label of a term of the construction, is
not part of this predicate (see the module docstring). -/
structure IsSmallOld (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) : Prop where
  /-- `X` is a connected component of `Z_n`. -/
  mem_largeComponents : X ∈ ℓ.largeComponents
  /-- `h ≥ 1` and the start depth `N₀` exists. -/
  isActive : P.IsActive C n
  /-- (i) `X` lies in a cube of side `100 M R_n a_n` which is a union of cubes of `𝗋_n`. -/
  inCube : C.InCube n 100 ((C.pi n ℓ.ord_le).unionSites X)
  /-- (i), our reading: the cube does not wrap around the torus.  We ask only that `X` itself lie
  in a box shorter than the torus (`Cubes.InShortBox`), which is weaker.  The Core's convention
  lets a cube larger than the torus wrap around it, as `CubeSystem.InCube` does, but the Core's
  proof of `lem:box-tests` needs `X` not to wrap; on a torus shorter than `100 M R_n a_n` this
  excludes components which the literal (i) admits (ledger #481, tentative). -/
  inShortBox : InShortBox ((C.pi n ℓ.ord_le).unionSites X)
  /-- (ii) for `h ≤ j ≤ n`, `Z_j ∩ X` is a product of intervals. -/
  isBox_inter : ∀ j, P.oldOrder n ≤ j → j ≤ n →
    IsBox (ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
  /-- (ii) in a cube of side `100 M R_j a_j` which is a union of cubes of `𝗋_j`. -/
  inCube_inter : ∀ j, P.oldOrder n ≤ j → j ≤ n →
    C.InCube j 100 (ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
  /-- (iii) `X \ Ω_{j+1} = W_j^{∼8}` for `h ≤ j < n`. -/
  sdiff_Ω : ∀ j, P.oldOrder n ≤ j → j < n →
    (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (j + 1) = ℓ.oldNbhd X j 8
  /-- (iii) `Z_{j+1} ∩ X = W_j^{∼10}` for `h ≤ j < n`. -/
  Z_inter : ∀ j, P.oldOrder n ≤ j → j < n →
    ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X = ℓ.oldNbhd X j 10
  /-- (iii) `S_{j+1} ∩ X = X ∩ (Ω_{j+1} \ Ω_{j+1}^{∼-1})` for `h ≤ j < n`, with the operation of
  `𝗋_{j+1}`. -/
  S_inter : ∀ j, P.oldOrder n ≤ j → ∀ hj : j < n,
    ℓ.S (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X =
      (C.pi n ℓ.ord_le).unionSites X ∩
        (ℓ.Ω (j + 1) \ (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1)
  /-- (v) `X` is free: `X^{∼(2c+2)}` does not meet `X'^{∼c}` for the other components `X'` of
  `Z_n`, with the operations of `𝗋_n`. -/
  free : ∀ X' ∈ ℓ.largeComponents, X' ≠ X →
    Disjoint (enlargeIter (2 * P.width + 2) (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X))
      (enlargeIter P.width (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X'))

open Classical in
/-- **The small and old components** of `Z_n` (Core, `def:treated-components`). -/
noncomputable def smallOldComponents (P : OperationParams) :
    Finset (Finset (C.pi n ℓ.ord_le).Idx) :=
  ℓ.largeComponents.filter (ℓ.IsSmallOld P)

/-- **The components of `𝒳` are small and old** (Core, `def:treated-components`): the components
which an operation treats (`Label.RChoice.TreatsSmallOld`), and those of the chain
(`sec:chain`). -/
def AreSmallOld (P : OperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) : Prop :=
  ∀ X ∈ 𝒳, ℓ.IsSmallOld P X

variable {ℓ} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

@[simp]
theorem mem_smallOldComponents : X ∈ ℓ.smallOldComponents P ↔ ℓ.IsSmallOld P X := by
  classical
  simp only [smallOldComponents, mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ h.mem_largeComponents

/-- **Without large fields at the order `n` no component is small and old**: there are no
components (`largeComponents_eq_empty_of_Z_eq_empty`). -/
theorem smallOldComponents_eq_empty_of_Z_eq_empty (h : ℓ.Z n = ∅) :
    ℓ.smallOldComponents P = ∅ := by
  classical
  simp [smallOldComponents, largeComponents_eq_empty_of_Z_eq_empty h]

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)
include hX

theorem oldOrder_lt : P.oldOrder n < n := by
  have := hX.isActive.depth_lt
  have := P.one_le_depth
  unfold OperationParams.oldOrder
  omega

/-- A small and old component lies in `Z_n`. -/
theorem unionSites_subset_Z : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.Z n :=
  unionSites_subset_Z_of_mem_largeComponents hX.mem_largeComponents

/-- **`X = W_{n-1}^{∼10}`**: `eq:old-component` at `j = n - 1`. -/
theorem unionSites_eq_oldNbhd :
    (C.pi n ℓ.ord_le).unionSites X = ℓ.oldNbhd X (n - 1) 10 := by
  have h := hX.oldOrder_lt
  have := hX.Z_inter (n - 1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega), inter_eq_right.2 hX.unionSites_subset_Z] at this

/-- **A small and old component is a union of cubes of `𝗋_n`.** -/
theorem isUnion_r : (C.r n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X) := by
  have h := hX.oldOrder_lt
  rw [hX.unionSites_eq_oldNbhd]
  refine (isUnion_oldNbhd (by omega) 10).of_dvd (dvd_of_eq ?_)
  rw [CubeSystem.r_side, CubeSystem.r_side, Nat.sub_add_cancel (by omega)]

/-- **A small and old component is far from the rest of `Z_n`**: at the `ℓ^∞`-distance
`M R_n a_n`, by the freeness (v). -/
theorem distGE_Z_sdiff :
    DistGE (C.M * C.R n * C.L ^ n) ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.Z n \ (C.pi n ℓ.ord_le).unionSites X) := by
  intro x hx y hy
  obtain ⟨hyZ, hyX⟩ := mem_sdiff.1 hy
  have hc : (C.pi n ℓ.ord_le).cubeOf y ∈ ℓ.largeCubes n ℓ.ord_le :=
    ℓ.mem_largeCubes.2 ((ℓ.isUnion_Λ n le_rfl).compl y hyZ)
  obtain ⟨X', hX', hyX'⟩ : ∃ X' ∈ ℓ.largeComponents, (C.pi n ℓ.ord_le).cubeOf y ∈ X' :=
    ⟨_, mem_touchComponents.2 ⟨_, hc, rfl⟩, self_mem_touchComponent hc⟩
  have hne : X' ≠ X := by
    rintro rfl
    exact hyX (mem_unionSites.2 hyX')
  have hfree := hX.free X' hX' hne
  have key := distGE_unionSites (g := C.r n ℓ.ord_le) (r := 1)
    (X := cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X)
    (Y := cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X') fun c hc c' hc' hnear ↦
      disjoint_left.1 hfree (mem_enlargeIter.2 ⟨c, hc, hnear.mono (by omega)⟩)
        (subset_enlargeIter _ _ hc')
  rw [one_mul, CubeSystem.r_side] at key
  exact key x (unionSites_subset_cover (C.pi_side_dvd_r ℓ.ord_le) X hx) y
    (unionSites_subset_cover (C.pi_side_dvd_r ℓ.ord_le) X' (mem_unionSites.2 hyX'))

/-- **A small and old component is a box of at most `100` cubes of `𝗋_n` per side**, by (i),
(ii) at `j = n`, and (iii) at `j = n - 1`: the relic region of the new label when it is of the
second class (Core, the text after `lem:r-integrals`). -/
theorem isRelicBox : C.IsRelicBox n ((C.pi n ℓ.ord_le).unionSites X) := by
  have hbox := hX.isBox_inter n hX.oldOrder_lt.le le_rfl
  rw [inter_eq_right.2 hX.unionSites_subset_Z] at hbox
  obtain ⟨d, hd⟩ := nonempty_of_mem_largeComponents hX.mem_largeComponents
  exact C.isRelicBox_of_isBox ℓ.ord_le hX.isUnion_r
    ⟨(C.pi n ℓ.ord_le).centre d, mem_unionSites.2 (by rwa [cubeOf_centre])⟩ hbox hX.inCube

end IsSmallOld

/-! ### The treated components of the new label -/

namespace RChoice

/-- **The treated components are small and old** (Core, `def:r-operation`(ii)): the property of
the choices of an operation which `Label.RChoice` does not record.  It is reducible, so that the
API of `Label.AreSmallOld` applies to a proof `hρ` by dot notation (`hρ.chainOuterSeq`) with terms
that rewriting sees as well typed. -/
abbrev TreatsSmallOld (ρ : ℓ.RChoice) (P : OperationParams) : Prop :=
  ℓ.AreSmallOld P ρ.treated

/-- **The treated components of an operation** (Core, `def:r-operation`(ii), the new label after
`lem:r-integrals`): a set `𝒳` of small and old components and its subset `𝒳₁` of the components
of the first class, for an operation which may treat the components of `S ⊇ 𝒳`. -/
@[simps]
def ofSmallOld (P : OperationParams) (S 𝒳 𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hS : 𝒳 ⊆ S) (h₁ : 𝒳₁ ⊆ 𝒳) : ℓ.RChoice where
  treatable := S
  treated := 𝒳
  first := 𝒳₁
  subset_treatable := hS
  treated_subset X hX := (h𝒳 X hX).mem_largeComponents
  first_subset := h₁
  isRelicBox X hX := (h𝒳 X (mem_sdiff.1 hX).1).isRelicBox
  distGE X hX := (h𝒳 X hX).distGE_Z_sdiff

theorem treatsSmallOld_ofSmallOld (P : OperationParams)
    (S 𝒳 𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hS : 𝒳 ⊆ S) (h₁ : 𝒳₁ ⊆ 𝒳) : (ofSmallOld P S 𝒳 𝒳₁ h𝒳 hS h₁).TreatsSmallOld P :=
  h𝒳

/-- A choice whose treated components are small and old is the one of its sets. -/
theorem eq_ofSmallOld {ρ : ℓ.RChoice} (h : ρ.TreatsSmallOld P) :
    ρ = ofSmallOld P ρ.treatable ρ.treated ρ.first h ρ.subset_treatable
      ρ.first_subset := by
  ext <;> rfl

/-- The treated components of a choice which treats small and old components are among the
small and old components. -/
theorem TreatsSmallOld.treated_subset {ρ : ℓ.RChoice} (h : ρ.TreatsSmallOld P) :
    ρ.treated ⊆ ℓ.smallOldComponents P :=
  fun X hX ↦ mem_smallOldComponents.2 (h X hX)

end RChoice

end Label

end WilsonLoop

end CoreLean
