module

public import CoreLean.WilsonLoop.Core.Filling
public import CoreLean.WilsonLoop.Core.GridCounts
public import CoreLean.WilsonLoop.Core.Sequence
public import CoreLean.WilsonLoop.Core.TouchGraph

/-!
# Labels

This file formalises the combinatorial part of the labels of the terms of a density in the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:label`, and the paragraphs after it).

## The definitions of the Core

A label of the order `n ∈ [k]₀` consists of sets `Ω_j`, `Λ_j`, `S_j`, `1 ≤ j ≤ n`, such that
(i) `Ω_j` and `Λ_j` are unions of cubes of `π_j` and `Ω₁ ⊃ Λ₁ ⊃ Ω₂ ⊃ ⋯ ⊃ Ω_n ⊃ Λ_n`; (ii) the
sequence `𝕋 ⊃ Ω₁ ⊃ ⋯ ⊃ Ω_n`, continued by empty sets, is a sequence of domains with the block
size `M` and a separation of at least `27`; (iii) `S_j` is a union of cubes of `𝗌_j` contained in
`Ω_j` and in the closure `Z_j` of the complement of `Λ_j`, the region of large fields
(`Z₀ := ∅`).  The label of the order `0` is empty.

* A label is *separated* (the paragraphs after `def:label`) if for `1 ≤ j < n` every point of
  `Ω_{j+1}` has an `ℓ^∞`-distance of at least `8 M R_{j+1} a_{j+1}` from `Z_j`.
* A label may carry finitely many *relic regions* (ibid.): pairs `(X, m)`, `1 ≤ m ≤ n`, with
  `X ⊂ Ω_m ∩ Z_m` a union of cubes of `𝗋_m` and a product of four intervals with sides of at most
  `100 M R_m a_m`; the sets `X` of different relic regions have no cube in common.
* A label has *confined relic regions* (ibid.) if its sets `Λ_j` are unions of cubes of `𝗋_j`
  and for every relic region `(X, m)` and `m < i ≤ n` every point of `Ω_i` has an
  `ℓ^∞`-distance of at least `M R_i a_i` from `X`.

## The model

The sets are `Finset`s of fine sites (`CoreLean.WilsonLoop.Core.SiteSets`), indexed by all
`j : ℕ`, with the conventions `Ω₀ = Λ₀ = 𝕋`, `S₀ = ∅` (so that `Z₀ = ∅`, as in the Core) and
`Ω_j = Λ_j = S_j = ∅` for `j > n`.  The region `Z_j` is described by the complement of the set
of sites of `Λ_j`.  The pending variables of the relic regions and the fields of a label are
data of the analytic part and are not recorded.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.IsRelicBox`: a union of cubes of `𝗋_m` which is a box of at
  most `100` cubes per side.
* `CoreLean.WilsonLoop.Label`: a label of the order `n` with its relic regions.
* `CoreLean.WilsonLoop.Label.Z`: the regions of large fields; `Label.largeCubes`: their cubes.
* `CoreLean.WilsonLoop.Label.toDomainSeq`: the sequence of domains of a label.
* `CoreLean.WilsonLoop.Label.Separated`, `CoreLean.WilsonLoop.Label.ConfinedRelics`.
* `CoreLean.WilsonLoop.Label.innerΛ`, `CoreLean.WilsonLoop.Label.enlargedZ`: `Λ_j^{∼-1}` (with the
  operation of `𝗋_j`) and `Z_j^∼` (with the same operation), the regions of the effective action of a
  term (Core, `def:density`(i), `def:other-terms`(ii)).
* `CoreLean.WilsonLoop.Label.IsCutoff`, `CoreLean.WilsonLoop.Label.AreCutoffs`: the cut-off
  functions `φ_j` of the position-dependent coupling (Core, `def:density`(i)), one and all.
* `CoreLean.WilsonLoop.Label.boundaryDomains`: the domains of the boundary terms (Core,
  `def:other-terms`(ii)).
* `CoreLean.WilsonLoop.Label.support`, `CoreLean.WilsonLoop.Label.supportPlus`: the support
  `W = Ω₁^∼` of a label and the set `W⁺ = W^∼` of Core `def:density`(i); `𝕋` at the order `0`.
* `CoreLean.WilsonLoop.Label.largeComponents`: the connected components of the region `Z_n` of
  large fields, as unions of cubes of `π_n`.
* `CoreLean.WilsonLoop.Label.AgreeIn`: the sets of two labels agree in a set.
* `CoreLean.WilsonLoop.Label.top`: the label of the order `n` without large fields, `Ω_j = Λ_j = 𝕋`
  for `j ≤ n` (the label of the term `ℓ₀` of [WL] `sec:identity`).
* `CoreLean.WilsonLoop.Label.relicsAt`: the relic regions of a given scale.
* `CoreLean.WilsonLoop.Label.relicCores`, `CoreLean.WilsonLoop.Label.densityTestRegion`: the union
  of the sets `Y^{∼-6}` of the relic regions `(Y, n)` of the order `n` of a label, with the
  operation of `𝗋_n`, and `Ω_n` without them, the region of the test function `χ_n(Ω_n)` (Core,
  `def:density`); `Label.mem_inner_densityTestRegion`: its cubes of `𝗌_n` are the cubes of `𝗌_n`
  in `Ω_n` which lie in none of the sets `Y^{∼-6}`.

## Departure from [WL]

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:density`, the paragraph
with `eq:domain-sequences`) calls `Ω_j`
and `Λ_j` "localisation domains `Ω_j, Λ_j ∈ 𝐃_j`", which are connected; the Core requires only
unions of cubes, and the new domain `Ω_{n+1}` of a step (`def:step-regions`(iv)) need not be
connected.  We follow the Core.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace CubeSystem

variable (C : CubeSystem)

/-- `X` is a union of cubes of `𝗋_m` and a product of four intervals with sides of at most
`100 M R_m a_m`: a box of at most `100` cubes of `𝗋_m` per side (Core, the relic regions after
`def:label`). -/
def IsRelicBox (m : ℕ) (X : Finset (Site C.size)) : Prop :=
  ∃ (hm : m ≤ C.k) (c : (C.r m hm).Idx) (l : Fin 4 → ℕ),
    (∀ μ, 1 ≤ l μ ∧ l μ ≤ 100) ∧ X = (C.r m hm).unionSites (Cubes.box c l)

/-- The set of a relic box is nonempty. -/
theorem IsRelicBox.nonempty {C : CubeSystem} {m : ℕ} {X : Finset (Site C.size)}
    (h : C.IsRelicBox m X) : X.Nonempty := by
  obtain ⟨hm, c, l, hl, rfl⟩ := h
  refine ⟨(C.r m hm).centre c, CubeGrid.mem_unionSites.2 ?_⟩
  rw [CubeGrid.cubeOf_centre, Cubes.mem_box]
  exact fun μ ↦ Cubes.mem_arc.2 (by rw [sub_self, ZMod.val_zero]; exact (hl μ).1)

end CubeSystem

/-- A label of the order `ord` (Core, `def:label`), with its relic regions, the sets
described by their fine sites. -/
structure Label (C : CubeSystem) (ord : ℕ) where
  ord_le : ord ≤ C.k
  /-- The domains `Ω_j` of the steps. -/
  Ω : ℕ → Finset (Site C.size)
  /-- The regions `Λ_j` of small fluctuation fields. -/
  Λ : ℕ → Finset (Site C.size)
  /-- The sets `S_j`. -/
  S : ℕ → Finset (Site C.size)
  Ω_zero : Ω 0 = univ
  Λ_zero : Λ 0 = univ
  S_zero : S 0 = ∅
  Ω_of_lt : ∀ j, ord < j → Ω j = ∅
  Λ_of_lt : ∀ j, ord < j → Λ j = ∅
  S_of_lt : ∀ j, ord < j → S j = ∅
  /-- (i) `Ω_j` is a union of cubes of `π_j`. -/
  isUnion_Ω : ∀ j (hj : j ≤ ord), (C.pi j (hj.trans ord_le)).IsUnion (Ω j)
  /-- (i) `Λ_j` is a union of cubes of `π_j`. -/
  isUnion_Λ : ∀ j (hj : j ≤ ord), (C.pi j (hj.trans ord_le)).IsUnion (Λ j)
  /-- (i) `Λ_j ⊂ Ω_j`. -/
  Λ_subset_Ω : ∀ j, Λ j ⊆ Ω j
  /-- (i) `Ω_{j+1} ⊂ Λ_j`. -/
  Ω_succ_subset_Λ : ∀ j, Ω (j + 1) ⊆ Λ j
  /-- (ii) the separation `27`: `dist(Ω_j^c, Ω_{j+1}) > 27 M a_j` for `1 ≤ j < n`. -/
  sep : ∀ j, 1 ≤ j → j < ord → DistGE (27 * C.M * C.L ^ j + 1) (Ω j)ᶜ (Ω (j + 1))
  /-- (iii) `S_j` is a union of cubes of `𝗌_j`. -/
  isUnion_S : ∀ j (hj : j ≤ ord), (C.s j (hj.trans ord_le)).IsUnion (S j)
  /-- (iii) `S_j ⊂ Ω_j`. -/
  S_subset_Ω : ∀ j, S j ⊆ Ω j
  /-- (iii) `S_j ⊂ Z_j`. -/
  disjoint_S_Λ : ∀ j, Disjoint (S j) (Λ j)
  /-- The relic regions `(X, m)`, as the pairs `(m, X)`. -/
  relics : Finset (ℕ × Finset (Site C.size))
  /-- A relic region `(X, m)` has `1 ≤ m ≤ n`. -/
  relic_scale : ∀ p ∈ relics, 1 ≤ p.1 ∧ p.1 ≤ ord
  /-- `X ⊂ Ω_m`. -/
  relic_subset_Ω : ∀ p ∈ relics, p.2 ⊆ Ω p.1
  /-- `X ⊂ Z_m`. -/
  relic_disjoint_Λ : ∀ p ∈ relics, Disjoint p.2 (Λ p.1)
  /-- `X` is a box of at most `100` cubes of `𝗋_m` per side. -/
  relic_box : ∀ p ∈ relics, C.IsRelicBox p.1 p.2
  /-- The sets of different relic regions have no cube in common. -/
  relic_disjoint : ∀ p ∈ relics, ∀ q ∈ relics, p ≠ q → Disjoint p.2 q.2

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- Two labels of the same order with the same sets and the same relic regions are equal. -/
@[ext]
theorem ext {ℓ ℓ' : Label C ord} (hΩ : ℓ.Ω = ℓ'.Ω) (hΛ : ℓ.Λ = ℓ'.Λ) (hS : ℓ.S = ℓ'.S)
    (hr : ℓ.relics = ℓ'.relics) : ℓ = ℓ' := by
  cases ℓ
  cases ℓ'
  congr

/-- The region of large fields `Z_j`, the closure of the complement of `Λ_j`; `Z₀ = ∅`. -/
def Z (j : ℕ) : Finset (Site C.size) := (ℓ.Λ j)ᶜ

@[simp]
theorem Z_zero : ℓ.Z 0 = ∅ := by simp [Z, ℓ.Λ_zero]

theorem Ω_succ_subset (j : ℕ) : ℓ.Ω (j + 1) ⊆ ℓ.Ω j :=
  (ℓ.Ω_succ_subset_Λ j).trans (ℓ.Λ_subset_Ω j)

theorem Λ_succ_subset (j : ℕ) : ℓ.Λ (j + 1) ⊆ ℓ.Λ j :=
  (ℓ.Λ_subset_Ω _).trans (ℓ.Ω_succ_subset_Λ j)

theorem Λ_anti {i j : ℕ} (h : i ≤ j) : ℓ.Λ j ⊆ ℓ.Λ i := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact (ℓ.Λ_succ_subset _).trans ih

/-- The regions of large fields increase. -/
theorem Z_mono {i j : ℕ} (h : i ≤ j) : ℓ.Z i ⊆ ℓ.Z j :=
  compl_subset_compl.2 (ℓ.Λ_anti h)

theorem compl_Ω_subset_Z (j : ℕ) : (ℓ.Ω j)ᶜ ⊆ ℓ.Z j := compl_subset_compl.2 (ℓ.Λ_subset_Ω j)

/-- The region of large fields at a scale `j ≤ n` is a union of cubes of `π_j`. -/
theorem isUnion_Z {j : ℕ} (hj : j ≤ ord) : (C.pi j (hj.trans ℓ.ord_le)).IsUnion (ℓ.Z j) :=
  (ℓ.isUnion_Λ j hj).compl

/-- Above the order of the label the region of large fields is the whole torus. -/
theorem Z_of_lt {j : ℕ} (hj : ord < j) : ℓ.Z j = univ := by
  simp [Z, ℓ.Λ_of_lt j hj]

/-- The sequence of domains of a label (Core, `def:label`(ii)), with the block size `M` and the
separation `27`. -/
def toDomainSeq : DomainSeq C.toScales C.eM C.eM_le_mT 27 where
  Ω := ℓ.Ω
  Ω_zero := ℓ.Ω_zero
  Ω_succ_subset := ℓ.Ω_succ_subset
  Ω_eq_empty j hj := ℓ.Ω_of_lt j (by have := ℓ.ord_le; omega)
  isUnion j hj := by
    rcases le_or_gt j ord with h | h
    · exact ℓ.isUnion_Ω j h
    · rw [ℓ.Ω_of_lt j h]; exact CubeGrid.isUnion_empty
  sep j hj hjk := by
    rcases lt_or_ge j ord with h | h
    · exact ℓ.sep j hj h
    · rw [ℓ.Ω_of_lt (j + 1) (by omega)]; exact fun _ _ _ hy => absurd hy (notMem_empty _)

/-- A label is *separated* (Core, the paragraphs after `def:label`): for `1 ≤ j < n` every point
of `Ω_{j+1}` has an `ℓ^∞`-distance of at least `8 M R_{j+1} a_{j+1}` from `Z_j`. -/
def Separated : Prop :=
  ∀ j, 1 ≤ j → j < ord →
    DistGE (8 * C.M * C.R (j + 1) * C.L ^ (j + 1)) (ℓ.Ω (j + 1)) (ℓ.Z j)

/-- A label has *confined relic regions* (Core, the paragraphs after
`def:label`): its sets `Λ_j` are unions of cubes of
`𝗋_j`, and for every relic region `(X, m)` and `m < i ≤ n` every point of `Ω_i` has an
`ℓ^∞`-distance of at least `M R_i a_i` from `X`. -/
def ConfinedRelics : Prop :=
  (∀ j (hj : j ≤ ord), 1 ≤ j → (C.r j (hj.trans ℓ.ord_le)).IsUnion (ℓ.Λ j)) ∧
    ∀ p ∈ ℓ.relics, ∀ i, p.1 < i → i ≤ ord →
      DistGE (C.M * C.R i * C.L ^ i) (ℓ.Ω i) p.2

/-- The label of the order `0`: `Ω₀ = Λ₀ = 𝕋`, all other sets empty, no relic regions. -/
def zero (C : CubeSystem) : Label C 0 where
  ord_le := Nat.zero_le _
  Ω j := if j = 0 then univ else ∅
  Λ j := if j = 0 then univ else ∅
  S _ := ∅
  Ω_zero := rfl
  Λ_zero := rfl
  S_zero := rfl
  Ω_of_lt j hj := ite_eq_right_iff.2 fun h => absurd h (by omega)
  Λ_of_lt j hj := ite_eq_right_iff.2 fun h => absurd h (by omega)
  S_of_lt _ _ := rfl
  isUnion_Ω j hj := by
    obtain rfl : j = 0 := by omega
    exact CubeGrid.isUnion_univ
  isUnion_Λ j hj := by
    obtain rfl : j = 0 := by omega
    exact CubeGrid.isUnion_univ
  Λ_subset_Ω _ := Subset.rfl
  Ω_succ_subset_Λ j := by simp
  sep _ _ h := absurd h (Nat.not_lt_zero _)
  isUnion_S _ _ := CubeGrid.isUnion_empty
  S_subset_Ω _ := empty_subset _
  disjoint_S_Λ _ := disjoint_empty_left _
  relics := ∅
  relic_scale _ h := absurd h (notMem_empty _)
  relic_subset_Ω _ h := absurd h (notMem_empty _)
  relic_disjoint_Λ _ h := absurd h (notMem_empty _)
  relic_box _ h := absurd h (notMem_empty _)
  relic_disjoint _ h := absurd h (notMem_empty _)

end Label

/-! ### The regions and the cut-off functions of the effective action -/

namespace Label

variable {C : CubeSystem} {m : ℕ} (ℓ : Label C m)

/-- A scale `1 ≤ j + 1 ≤ m` of a label of the order `m` is at most `k`. -/
theorem succ_le_k (ℓ : Label C m) (j : Fin m) : (j : ℕ) + 1 ≤ C.k := by
  have := ℓ.ord_le
  omega

/-- The scale of a relic region of a label is at most `k`. -/
theorem relic_scale_le_k (ℓ : Label C m) {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics) :
    r.1 ≤ C.k :=
  (ℓ.relic_scale r hr).2.trans ℓ.ord_le

/-- `Λ_j^{∼-1}`: the union of the cubes of `𝗋_j` all of whose neighbours lie in `Λ_j` (Core,
`def:density`(i), with the operation of `𝗋_j`, the last sentence of `def:density`). -/
def innerΛ (j : ℕ) (hj : j ≤ C.k) : Finset (Site C.size) :=
  (C.r j hj).shrinkSites (ℓ.Λ j) 1

/-- The cubes of `π_j` of the region `Z_j` of large fields (a union of cubes of `π_j`,
`def:density`(i)). -/
def largeCubes (j : ℕ) (hj : j ≤ C.k) : Finset (C.pi j hj).Idx := (C.pi j hj).inner (ℓ.Z j)

theorem mem_largeCubes {j : ℕ} {hj : j ≤ C.k} {c : (C.pi j hj).Idx} :
    c ∈ ℓ.largeCubes j hj ↔ (C.pi j hj).sites c ⊆ ℓ.Z j :=
  CubeGrid.mem_inner

theorem unionSites_largeCubes_subset (j : ℕ) (hj : j ≤ C.k) :
    (C.pi j hj).unionSites (ℓ.largeCubes j hj) ⊆ ℓ.Z j :=
  CubeGrid.unionSites_inner_subset _

/-- `Z_j^∼`: the region `Z_j` of large fields enlarged by one layer of cubes of `𝗋_j`: the cubes
of `𝗋_j` which touch a cube of `𝗋_j` which is not contained in `Λ_j`.  The operation is that of
`𝗋_j`, as for `Λ_j^{∼-1}`: the proof of `thm:step-density` uses that a domain which does not meet
`Z_j^∼` lies in `Λ_j^{∼-1}` (`compl_innerΛ`), and `lem:boundary-geometry` takes the domains with a
point within `M R_j a_j` of `Z_j`. -/
def enlargedZ (j : ℕ) (hj : j ≤ C.k) : Finset (Site C.size) :=
  (C.r j hj).unionSites (Cubes.enlargeIter 1 ((C.r j hj).inner (ℓ.Λ j))ᶜ)

/-- `Z_j^∼` is the complement of `Λ_j^{∼-1}`. -/
theorem compl_innerΛ (j : ℕ) (hj : j ≤ C.k) : (ℓ.innerΛ j hj)ᶜ = ℓ.enlargedZ j hj := by
  ext x
  rw [mem_compl, innerΛ, enlargedZ, CubeGrid.shrinkSites, CubeGrid.mem_unionSites,
    CubeGrid.mem_unionSites, Cubes.shrink, mem_compl, not_not]

/-- A set which does not meet `Z_j^∼` lies in `Λ_j^{∼-1}`. -/
theorem subset_innerΛ_of_disjoint {j : ℕ} {hj : j ≤ C.k} {X : Finset (Site C.size)}
    (h : Disjoint X (ℓ.enlargedZ j hj)) : X ⊆ ℓ.innerΛ j hj := by
  rw [← ℓ.compl_innerΛ] at h
  exact disjoint_compl_right_iff.1 h

/-- **The cut-off function of the scale `j`** (Core, `def:density`(i); [WL] after
`eq:position-coupling`): `φ_j` has values in `[0, 1]`, vanishes outside `Λ_j`, and equals one on
`Λ_j^{∼-1}`. -/
structure IsCutoff (j : ℕ) (hj : j ≤ C.k) (φ : Site C.size → ℝ) : Prop where
  /-- `φ_j ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ φ x
  /-- `φ_j ≤ 1`. -/
  le_one : ∀ x, φ x ≤ 1
  /-- `φ_j` vanishes outside `Λ_j`. -/
  eq_zero : ∀ x, x ∉ ℓ.Λ j → φ x = 0
  /-- `φ_j` equals one on `Λ_j^{∼-1}`. -/
  eq_one : ∀ x ∈ ℓ.innerΛ j hj, φ x = 1

/-- **The cut-off functions `φ_1, …, φ_m` of a label of the order `m`** (Core, `def:density`(i)):
each `φ_j` is a cut-off function of its scale. -/
def AreCutoffs (φ : ℕ → Site C.size → ℝ) : Prop :=
  ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ m → ℓ.IsCutoff j hj (φ j)

/-- The domains `X ∈ 𝐃_j` of the boundary terms of the scale `j + 1` of a term with the label
`ℓ`: those which meet `Ω_{j+1}` and `Z_{j+1}^∼` (Core, `def:other-terms`(ii)). -/
noncomputable def boundaryDomains (j : Fin m) :
    Finset (Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) :=
  (Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num).filter fun X ↦
    ¬ Disjoint ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X) (ℓ.Ω (j + 1)) ∧
      ¬ Disjoint ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X)
        (ℓ.enlargedZ (j + 1) (ℓ.succ_le_k j))

/-- A label of the order `0` has no relic regions. -/
@[simp]
theorem relics_eq_empty_of_ord_zero (ℓ : Label C 0) : ℓ.relics = ∅ :=
  eq_empty_of_forall_notMem fun r hr ↦ by have := ℓ.relic_scale r hr; omega

end Label

/-! ### The region of the test function of a label -/

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- **The relic regions `(Y, j)` of a label of the scale `j`** (Core, the relic regions after
`def:label`), as the pairs `(j, Y)`; those of the order of the label enter its test function
(`def:density`) and its measure (`def:density`(iv)). -/
def relicsAt (j : ℕ) : Finset (ℕ × Finset (Site C.size)) := ℓ.relics.filter fun r ↦ r.1 = j

variable {ℓ} in
@[simp]
theorem mem_relicsAt {j : ℕ} {r : ℕ × Finset (Site C.size)} :
    r ∈ ℓ.relicsAt j ↔ r ∈ ℓ.relics ∧ r.1 = j :=
  mem_filter

theorem relicsAt_subset (j : ℕ) : ℓ.relicsAt j ⊆ ℓ.relics := filter_subset _ _

/-- A label of the order `0` has no relic regions. -/
@[simp]
theorem relicsAt_of_ord_zero (ℓ : Label C 0) (j : ℕ) : ℓ.relicsAt j = ∅ := by
  simp [relicsAt]

/-- **The sets `Y^{∼-6}` of the relic regions `(Y, n)` of the order of a label** (Core,
`def:density`, `eq:density`): the union, over the relic regions `(Y, n)` of a label of the order
`n`, of the sets `Y^{∼-6}`, the operation `∼` being that of `𝗋_n`: the unions of the cubes of `𝗋_n`
in `Y` none of whose neighbours within the index distance `6` leaves `Y`
(`CubeGrid.shrinkSites`). -/
def relicCores : Finset (Site C.size) :=
  (ℓ.relicsAt ord).biUnion fun r ↦ (C.r ord ℓ.ord_le).shrinkSites r.2 6

variable {ℓ} in
theorem mem_relicCores {x : Site C.size} :
    x ∈ ℓ.relicCores ↔ ∃ r ∈ ℓ.relicsAt ord, x ∈ (C.r ord ℓ.ord_le).shrinkSites r.2 6 :=
  mem_biUnion

/-- The set `Y^{∼-6}` of a relic region `(Y, n)` lies in the set `ℓ.relicCores`. -/
theorem shrinkSites_subset_relicCores {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relicsAt ord) :
    (C.r ord ℓ.ord_le).shrinkSites r.2 6 ⊆ ℓ.relicCores :=
  fun _ hx ↦ mem_relicCores.2 ⟨r, hr, hx⟩

/-- The sets `Y^{∼-6}` form a union of cubes of `𝗋_n`. -/
theorem isUnion_relicCores : (C.r ord ℓ.ord_le).IsUnion ℓ.relicCores := fun x hx ↦ by
  obtain ⟨r, hr, hxr⟩ := mem_relicCores.1 hx
  exact (CubeGrid.isUnion_shrinkSites _ _ x hxr).trans (ℓ.shrinkSites_subset_relicCores hr)

/-- The sets `Y^{∼-6}` lie in the relic regions, hence in the region `Z_n` of large fields. -/
theorem relicCores_subset_Z : ℓ.relicCores ⊆ ℓ.Z ord := fun x hx ↦ by
  obtain ⟨r, hr, hxr⟩ := mem_relicCores.1 hx
  obtain ⟨hr, rfl⟩ := mem_relicsAt.1 hr
  exact mem_compl.2 fun hΛ ↦ disjoint_left.1 (ℓ.relic_disjoint_Λ r hr)
    (CubeGrid.shrinkSites_subset _ _ hxr) hΛ

/-- The sets `Y^{∼-6}` lie in `Ω_n`. -/
theorem relicCores_subset_Ω : ℓ.relicCores ⊆ ℓ.Ω ord := fun x hx ↦ by
  obtain ⟨r, hr, hxr⟩ := mem_relicCores.1 hx
  obtain ⟨hr, rfl⟩ := mem_relicsAt.1 hr
  exact ℓ.relic_subset_Ω r hr (CubeGrid.shrinkSites_subset _ _ hxr)

/-- A label with no relic region of its own order has no sets `Y^{∼-6}`. -/
theorem relicCores_eq_empty (h : ℓ.relicsAt ord = ∅) : ℓ.relicCores = ∅ := by
  rw [relicCores, h, biUnion_empty]

/-- **The region of the test function `χ_n(Ω_n)` of a label** (Core, `def:density`, `eq:density`):
`Ω_n` without the sets `Y^{∼-6}` of the relic regions `(Y, n)` of the order `n` of the label, the
operation `∼` being that of `𝗋_n`.  Its cubes of `𝗌_n` are the cubes of `𝗌_n` in `Ω_n` which lie
in none of the sets `Y^{∼-6}` (`Label.mem_inner_densityTestRegion`), those of the test function of
the Core.  An operation leaves the factor `1 - χ_n(Y^{∼-6})` in the measure of a relic region,
which stands in the place of the factors of the cubes of `Y^{∼-6}` (the remark after
`def:density`, `def:r-operation`(iii)). -/
def densityTestRegion : Finset (Site C.size) := ℓ.Ω ord \ ℓ.relicCores

variable {ℓ} in
theorem mem_densityTestRegion {x : Site C.size} :
    x ∈ ℓ.densityTestRegion ↔
      x ∈ ℓ.Ω ord ∧ ∀ r ∈ ℓ.relicsAt ord, x ∉ (C.r ord ℓ.ord_le).shrinkSites r.2 6 := by
  simp only [densityTestRegion, mem_sdiff, mem_relicCores, not_exists, not_and]

theorem densityTestRegion_subset_Ω : ℓ.densityTestRegion ⊆ ℓ.Ω ord := sdiff_subset

theorem disjoint_densityTestRegion_relicCores : Disjoint ℓ.densityTestRegion ℓ.relicCores :=
  sdiff_disjoint

/-- `Ω_n` is the union of the region of the test function and of the sets `Y^{∼-6}`. -/
theorem densityTestRegion_union_relicCores : ℓ.densityTestRegion ∪ ℓ.relicCores = ℓ.Ω ord :=
  sdiff_union_of_subset ℓ.relicCores_subset_Ω

/-- For a label with no relic region of its own order the region of the test function is
`Ω_n`. -/
theorem densityTestRegion_eq_Ω (h : ℓ.relicsAt ord = ∅) : ℓ.densityTestRegion = ℓ.Ω ord := by
  rw [densityTestRegion, ℓ.relicCores_eq_empty h, sdiff_empty]

/-- The region of the test function of the label of the order `0` is the torus. -/
@[simp]
theorem densityTestRegion_of_ord_zero (ℓ : Label C 0) : ℓ.densityTestRegion = univ := by
  rw [ℓ.densityTestRegion_eq_Ω (relicsAt_of_ord_zero ..), ℓ.Ω_zero]

/-- The region of the test function increases with `Ω_n` and decreases with the relic regions of
the order `n`. -/
theorem densityTestRegion_mono {ℓ' : Label C ord} (hΩ : ℓ.Ω ord ⊆ ℓ'.Ω ord)
    (hr : ℓ'.relicsAt ord ⊆ ℓ.relicsAt ord) : ℓ.densityTestRegion ⊆ ℓ'.densityTestRegion :=
  sdiff_subset_sdiff hΩ (biUnion_subset_biUnion_of_subset_left _ hr)

/-- **The cubes of the test function `χ_n(Ω_n)` of a label** (Core, `def:density`), as a set: the
cubes of `𝗌_n` in `Ω_n` but not in the sets `Y^{∼-6}` of the relic regions `(Y, n)`, the cubes of
`𝗌_n` in `Y^{∼-6}` being those in `Ω^{∼-6}` for the cubes `Ω` of `𝗋_n` in `Y`
(`CubeSystem.inner_shrinkSites`).  The sets `Y^{∼-6}` are unions of cubes of `𝗋_n`, in which the
grid `𝗌_n` is nested. -/
theorem inner_densityTestRegion :
    (C.s ord ℓ.ord_le).inner ℓ.densityTestRegion =
      (C.s ord ℓ.ord_le).inner (ℓ.Ω ord) \ (ℓ.relicsAt ord).biUnion
        fun r ↦ C.shrinkCubes ord ℓ.ord_le 6 ((C.r ord ℓ.ord_le).inner r.2) := by
  rw [densityTestRegion,
    (ℓ.isUnion_relicCores.of_dvd (C.s_side_dvd_r ℓ.ord_le)).inner_sdiff, relicCores,
    CubeGrid.inner_biUnion_of_isUnion fun _ _ ↦
      (CubeGrid.isUnion_shrinkSites _ _).of_dvd (C.s_side_dvd_r ℓ.ord_le)]
  simp only [CubeSystem.inner_shrinkSites]

variable {ℓ} in
/-- **The cubes of the test function `χ_n(Ω_n)` of a label** (Core, `def:density`): the cubes of
`𝗌_n` in the region of the test function are the cubes of `𝗌_n` in `Ω_n` which lie in none of the
sets `Y^{∼-6}` of the relic regions `(Y, n)` (`inner_densityTestRegion`). -/
theorem mem_inner_densityTestRegion {c : (C.s ord ℓ.ord_le).Idx} :
    c ∈ (C.s ord ℓ.ord_le).inner ℓ.densityTestRegion ↔
      c ∈ (C.s ord ℓ.ord_le).inner (ℓ.Ω ord) ∧ ∀ r ∈ ℓ.relicsAt ord,
        c ∉ C.shrinkCubes ord ℓ.ord_le 6 ((C.r ord ℓ.ord_le).inner r.2) := by
  simp only [inner_densityTestRegion, mem_sdiff, mem_biUnion, not_exists, not_and]

end Label

/-! ### The support of a label -/

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- **The support `W = Ω₁^∼` of a label** (Core, `def:label`): the union of `Ω₁` and of the cubes
of `π₁` which touch it; `W = 𝕋` for a label of the order `0`. -/
def support : Finset (Site C.size) :=
  if h : 1 ≤ ord then
    (C.pi 1 (h.trans ℓ.ord_le)).unionSites
      (Cubes.enlarge ((C.pi 1 (h.trans ℓ.ord_le)).inner (ℓ.Ω 1)))
  else univ

/-- **The set `W⁺ = W^∼`** of Core `def:density`(i): the union of the support `W` and of the cubes
of `π₁` which touch it, on which the background of a term is formed; `𝕋` at the order `0`. -/
def supportPlus : Finset (Site C.size) :=
  if h : 1 ≤ ord then
    (C.pi 1 (h.trans ℓ.ord_le)).unionSites
      (Cubes.enlargeIter 2 ((C.pi 1 (h.trans ℓ.ord_le)).inner (ℓ.Ω 1)))
  else univ

/-- At the order `n ≥ 1` the support is `Ω₁^∼`, formed with the grid `π₁`. -/
theorem support_of_one_le (h : 1 ≤ ord) :
    ℓ.support = (C.pi 1 (h.trans ℓ.ord_le)).unionSites
      (Cubes.enlarge ((C.pi 1 (h.trans ℓ.ord_le)).inner (ℓ.Ω 1))) := by
  simp only [support, h, ↓reduceDIte]

/-- At the order `n ≥ 1` the set `W⁺` is `Ω₁^{∼2}`, formed with the grid `π₁`. -/
theorem supportPlus_of_one_le (h : 1 ≤ ord) :
    ℓ.supportPlus = (C.pi 1 (h.trans ℓ.ord_le)).unionSites
      (Cubes.enlargeIter 2 ((C.pi 1 (h.trans ℓ.ord_le)).inner (ℓ.Ω 1))) := by
  simp only [supportPlus, h, ↓reduceDIte]

/-- The support of a label of the order `0` is the torus. -/
theorem support_of_ord_eq_zero (h : ord = 0) : ℓ.support = univ := by
  simp [support, h]

/-- The set `W⁺` of a label of the order `0` is the torus. -/
theorem supportPlus_of_ord_eq_zero (h : ord = 0) : ℓ.supportPlus = univ := by
  simp [supportPlus, h]

/-- `Ω₁ ⊂ W`. -/
theorem Ω_one_subset_support (h : 1 ≤ ord) : ℓ.Ω 1 ⊆ ℓ.support := by
  rw [ℓ.support_of_one_le h]
  conv_lhs => rw [← (ℓ.isUnion_Ω 1 h).unionSites_inner]
  exact CubeGrid.unionSites_mono (Cubes.subset_enlarge _)

/-- `W ⊂ W⁺`. -/
theorem support_subset_supportPlus : ℓ.support ⊆ ℓ.supportPlus := by
  unfold support supportPlus
  split_ifs with h
  · exact CubeGrid.unionSites_mono (Cubes.enlargeIter_mono_left (k := 1) (l := 2) (by norm_num) _)
  · exact Subset.rfl

end Label

/-! ### The components of the region of large fields, and agreement of labels -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **The connected components of the region `Z_n` of large fields** (Core, `def:density`(iv)), as
unions of cubes of `π_n`: `Z_n` is a union of closed cubes, whose components are the maximal unions of cubes joined by chains of touching cubes (Core,
`def:component-weight`(ii); two components have no point in common). -/
noncomputable def largeComponents : Finset (Finset (C.pi n ℓ.ord_le).Idx) :=
  Cubes.touchComponents (ℓ.largeCubes n ℓ.ord_le)

variable {ℓ}

/-- A component of `Z_n` is not empty. -/
theorem nonempty_of_mem_largeComponents {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.largeComponents) : X.Nonempty :=
  Cubes.nonempty_of_mem_touchComponents hX

/-- A component of `Z_n` lies in `Z_n`. -/
theorem unionSites_subset_Z_of_mem_largeComponents {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.largeComponents) : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.Z n := by
  exact (CubeGrid.unionSites_mono (Cubes.subset_of_mem_touchComponents hX)).trans (ℓ.unionSites_largeCubes_subset _ _)

/-- **Distinct components of `Z_n` are disjoint.** -/
theorem disjoint_unionSites_of_mem_largeComponents {X Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.largeComponents) (hY : Y ∈ ℓ.largeComponents) (hXY : X ≠ Y) :
    Disjoint ((C.pi n ℓ.ord_le).unionSites X) ((C.pi n ℓ.ord_le).unionSites Y) := by
  have hd := Cubes.disjoint_of_mem_touchComponents hX hY hXY
  exact disjoint_left.2 fun x hx hx' ↦ disjoint_left.1 hd (CubeGrid.mem_unionSites.1 hx)
    (CubeGrid.mem_unionSites.1 hx')

variable (ℓ) in
/-- **There are no components at the order of the label exactly when there are no large fields
there.** -/
theorem largeComponents_eq_empty_iff : ℓ.largeComponents = ∅ ↔ ℓ.Z n = ∅ := by
  rw [largeComponents, Cubes.touchComponents_eq_empty_iff, largeCubes,
    (ℓ.isUnion_Z le_rfl).inner_eq_empty_iff]

/-- Without large fields at the order `n` there are no components. -/
theorem largeComponents_eq_empty_of_Z_eq_empty (h : ℓ.Z n = ∅) : ℓ.largeComponents = ∅ :=
  (largeComponents_eq_empty_iff ℓ).2 h

/-- **The sets of two labels agree in a set `S`** (Core, `def:local-density`(L)): the domains
`Ω_j`, the sets `Λ_j` and the sets `S_j` of the two labels have the same intersections with `S`. -/
def AgreeIn (ℓ ℓ' : Label C n) (S : Finset (Site C.size)) : Prop :=
  ∀ j, ℓ.Ω j ∩ S = ℓ'.Ω j ∩ S ∧ ℓ.Λ j ∩ S = ℓ'.Λ j ∩ S ∧ ℓ.S j ∩ S = ℓ'.S j ∩ S

theorem AgreeIn.refl (ℓ : Label C n) (S : Finset (Site C.size)) : ℓ.AgreeIn ℓ S :=
  fun _ ↦ ⟨rfl, rfl, rfl⟩

theorem AgreeIn.symm {ℓ ℓ' : Label C n} {S : Finset (Site C.size)} (h : ℓ.AgreeIn ℓ' S) :
    ℓ'.AgreeIn ℓ S :=
  fun j ↦ ⟨(h j).1.symm, (h j).2.1.symm, (h j).2.2.symm⟩

/-- With confined relic regions, the region of large fields at a scale `1 ≤ j ≤ n` is a union of
cubes of `𝗋_j`, so that the cubes of side `M R_j a_j` it contains are the cubes of which it
consists. -/
theorem ConfinedRelics.isUnion_r_Z (h : ℓ.ConfinedRelics) {j : ℕ} (hj : j ≤ n) (h1 : 1 ≤ j) :
    (C.r j (hj.trans ℓ.ord_le)).IsUnion (ℓ.Z j) :=
  (h.1 j hj h1).compl

end Label

/-! ### The label without large fields -/

namespace Label

/-- **The label of the order `n` without large fields**: `Ω_j = Λ_j = 𝕋` for `j ≤ n`, all sets
empty above `n`, `S_j = ∅` and no relic regions.  It is the label of the term `ℓ₀` of [WL]
`sec:identity` ("by the nesting it has `Ω_j = Λ_j = 𝕋` for every `j ≤ K'`"). -/
def top (C : CubeSystem) (n : ℕ) (hn : n ≤ C.k) : Label C n where
  ord_le := hn
  Ω j := if j ≤ n then univ else ∅
  Λ j := if j ≤ n then univ else ∅
  S _ := ∅
  Ω_zero := by simp
  Λ_zero := by simp
  S_zero := rfl
  Ω_of_lt _ hj := ite_eq_right (Nat.not_le.2 hj)
  Λ_of_lt _ hj := ite_eq_right (Nat.not_le.2 hj)
  S_of_lt _ _ := rfl
  isUnion_Ω j hj := by simp only [hj, ite_true]; exact CubeGrid.isUnion_univ
  isUnion_Λ j hj := by simp only [hj, ite_true]; exact CubeGrid.isUnion_univ
  Λ_subset_Ω _ := Subset.rfl
  Ω_succ_subset_Λ j := by
    by_cases h1 : j + 1 ≤ n
    · simp [h1, show j ≤ n by omega]
    · simp [h1]
  sep j _ hj := by simp [show j ≤ n by omega]
  isUnion_S _ _ := CubeGrid.isUnion_empty
  S_subset_Ω _ := empty_subset _
  disjoint_S_Λ _ := disjoint_empty_left _
  relics := ∅
  relic_scale _ h := absurd h (notMem_empty _)
  relic_subset_Ω _ h := absurd h (notMem_empty _)
  relic_disjoint_Λ _ h := absurd h (notMem_empty _)
  relic_box _ h := absurd h (notMem_empty _)
  relic_disjoint _ h := absurd h (notMem_empty _)

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}

@[simp]
theorem top_Ω (j : ℕ) : (top C n hn).Ω j = if j ≤ n then univ else ∅ := rfl

@[simp]
theorem top_Λ (j : ℕ) : (top C n hn).Λ j = if j ≤ n then univ else ∅ := rfl

@[simp]
theorem top_S (j : ℕ) : (top C n hn).S j = ∅ := rfl

@[simp]
theorem top_relics : (top C n hn).relics = ∅ := rfl

/-- The label without large fields has no large fields up to its order. -/
theorem top_Z {j : ℕ} (hj : j ≤ n) : (top C n hn).Z j = ∅ := by
  simp [Z, hj]

/-- The label without large fields has no components. -/
@[simp]
theorem largeComponents_top : (top C n hn).largeComponents = ∅ :=
  largeComponents_eq_empty_of_Z_eq_empty (top_Z le_rfl)

/-- The label without large fields has confined relic regions. -/
theorem confinedRelics_top : (top C n hn).ConfinedRelics :=
  ⟨fun j hj _ ↦ by simp only [top_Λ, hj, ite_true]; exact CubeGrid.isUnion_univ,
    fun _ h ↦ absurd h (notMem_empty _)⟩

end Label

end WilsonLoop

end CoreLean
