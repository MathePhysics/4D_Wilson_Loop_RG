import CoreLean.WilsonLoop.Core.Scales

/-!
# Sequences of domains

This file formalises `def:sequence` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
l.499-519) and the statements of the paragraph after it (l.521), for the domains described by
their sets of fine sites (`CoreLean.WilsonLoop.Core.SiteSets`).

## The definition of the Core

Let `M = L^e ≤ L^{m_𝕋}` and `R ≥ 1`.  A sequence of domains with the block size `M` and the
separation `R` is a sequence `𝕋 = Ω₀ ⊃ Ω₁ ⊃ ⋯ ⊃ Ω_k ⊃ Ω_{k+1} := ∅` such that `Ω_j` is a union of
cubes of `π^M_j` for `j ∈ [k]`, and `dist(Ω_j^c, Ω_{j+1}) > R M a_j` (`eq:separation`) for
`1 ≤ j < k` when neither set is empty.  Its layers are `Γ_j = Ω_j^{(j)} \ Ω_{j+1} ⊂ T^{(j)}`
(`eq:layers`), and its determining set is `𝐁 = ⨆_{j ≤ k} Γ_j`.

## The model

The distance of `eq:separation` is that of the closed unions of cells (in units of `a₀` it is
an integer), so "`> R M a_j`" is `CoreLean.WilsonLoop.DistGE (R M L^j + 1)`.  The complement
`Ω_j^c` is described by the complement of the set of sites of `Ω_j`: its closure, which has the
same distance from `Ω_{j+1}`, is the union of the other cells.  The layer `Γ_j` is a `Finset` of
cubes of the grid `π^1_j` of the cells of scale `j` (`CoreLean.WilsonLoop.Scales.cells`),
indexed by the points of `T^{(j)}`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq`: a sequence of domains.
* `CoreLean.WilsonLoop.DomainSeq.layer`: the layer `Γ_j`.
* `CoreLean.WilsonLoop.DomainSeq.scaleOf`: the scale `j(x)` of a site, the largest `j` with
  `x ∈ Ω_j`.

## Main results

* `CoreLean.WilsonLoop.DomainSeq.existsUnique_mem_sdiff`: the sets `Ω_j \ Ω_{j+1}`, `j ≤ k`, are
  disjoint and cover the torus (l.521).
* `CoreLean.WilsonLoop.DomainSeq.unionSites_layer`: the fine points of `Ω_j \ Ω_{j+1}` are those
  of the blocks `B^j(y)`, `y ∈ Γ_j` (l.521).
* `CoreLean.WilsonLoop.DomainSeq.existsUnique_layer`: the blocks `Δ(y)`, `y ∈ 𝐁`, partition the
  fine lattice (l.521).

## Relation to `CoreLean.Lattices.SeqDom`

`CoreLean/SequencesTorus.lean` formalises the same definition on the continuum torus
`(ℝ / ℓ_𝕋 ℤ)⁴`, with the domains as subsets of the torus and the distance of `eq:separation` as
an infimum of real distances, and proves the same three statements and `lem:summation` for it.
The two descriptions are equivalent (a closed union of cells is determined by its fine sites,
and the distance of two unions of cells is `max (0, |x - y|_∞ - 1)` minimised over their
sites), but the map from `DomainSeq` to `SeqDom` is not formalised here: it needs the
comparison of `CoreLean.WilsonLoop.siteDist` with the real distance of the cells, which is the
bridge to write when `lem:summation` is needed for the sequences of the labels.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

/-- A sequence of domains (Core, `def:sequence`, l.499) with the block size `M = L^e`,
`e ≤ m_𝕋`, and the separation `R`, the domains described by their sets of fine sites. -/
structure DomainSeq (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) where
  /-- The domain `Ω_j`. -/
  Ω : ℕ → Finset (Site S.size)
  Ω_zero : Ω 0 = univ
  Ω_succ_subset : ∀ j, Ω (j + 1) ⊆ Ω j
  Ω_eq_empty : ∀ j, S.k < j → Ω j = ∅
  /-- `Ω_j` is a union of cubes of `π^M_j`. -/
  isUnion : ∀ j (hj : j ≤ S.k), (S.grid (e + j) (by omega)).IsUnion (Ω j)
  /-- `eq:separation`: `dist(Ω_j^c, Ω_{j+1}) > R M a_j` for `1 ≤ j < k`. -/
  sep : ∀ j, 1 ≤ j → j < S.k → DistGE (R * S.L ^ e * S.L ^ j + 1) (Ω j)ᶜ (Ω (j + 1))

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

theorem Ω_anti {i j : ℕ} (h : i ≤ j) : D.Ω j ⊆ D.Ω i := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact (D.Ω_succ_subset _).trans ih

/-- `Ω_j` and `Ω_{j+1}` are unions of cells of scale `j`. -/
theorem isUnion_cells {j : ℕ} (hj : j ≤ S.k) : (S.cells j hj).IsUnion (D.Ω j) :=
  (D.isUnion j hj).of_dvd (Scales.grid_side_dvd _ _ (by omega))

theorem isUnion_cells_succ {j : ℕ} (hj : j ≤ S.k) : (S.cells j hj).IsUnion (D.Ω (j + 1)) := by
  rcases Nat.lt_or_ge j S.k with h | h
  · exact (D.isUnion (j + 1) h).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  · rw [D.Ω_eq_empty _ (by omega)]
    exact CubeGrid.isUnion_empty

/-- The layer `Γ_j = Ω_j^{(j)} \ Ω_{j+1}` (`eq:layers`): the points of `T^{(j)}` in `Ω_j` and
not in `Ω_{j+1}`. -/
def layer (j : ℕ) (hj : j ≤ S.k) : Finset (S.cells j hj).Idx :=
  univ.filter fun y => (S.cells j hj).centre y ∈ D.Ω j \ D.Ω (j + 1)

/-- The fine points of `Ω_j \ Ω_{j+1}` are those of the blocks `B^j(y)`, `y ∈ Γ_j`. -/
theorem unionSites_layer (j : ℕ) (hj : j ≤ S.k) :
    (S.cells j hj).unionSites (D.layer j hj) = D.Ω j \ D.Ω (j + 1) := by
  ext x
  rw [CubeGrid.mem_unionSites, layer, mem_filter,
    ((D.isUnion_cells hj).sdiff (D.isUnion_cells_succ hj)).mem_iff_centre x]
  simp

/-- The sets `Ω_j \ Ω_{j+1}`, `j ≤ k`, are pairwise disjoint and cover the torus. -/
theorem existsUnique_mem_sdiff (x : Site S.size) :
    ∃! j, j ≤ S.k ∧ x ∈ D.Ω j \ D.Ω (j + 1) := by
  classical
  set j := Nat.findGreatest (fun j => x ∈ D.Ω j) S.k
  have hj : x ∈ D.Ω j :=
    Nat.findGreatest_spec (P := fun j => x ∈ D.Ω j) (Nat.zero_le _) (by simp [D.Ω_zero])
  have hjk : j ≤ S.k := Nat.findGreatest_le _
  have hj1 : x ∉ D.Ω (j + 1) := by
    intro h
    rcases Nat.lt_or_ge j S.k with hlt | hge
    · exact Nat.findGreatest_is_greatest (P := fun j => x ∈ D.Ω j) (Nat.lt_succ_self j) hlt h
    · rw [D.Ω_eq_empty _ (by omega)] at h; exact absurd h (notMem_empty _)
  refine ⟨j, ⟨hjk, mem_sdiff.2 ⟨hj, hj1⟩⟩, fun j' ⟨_, hj'⟩ => ?_⟩
  obtain ⟨hj', hj'1⟩ := mem_sdiff.1 hj'
  rcases lt_trichotomy j' j with h | h | h
  · exact absurd (D.Ω_anti (by omega : j' + 1 ≤ j) hj) hj'1
  · exact h
  · exact absurd (D.Ω_anti (by omega : j + 1 ≤ j') hj') hj1

/-- The blocks `Δ(y) = B^j(y)`, `y ∈ 𝐁`, form a partition of the fine lattice: every site lies in
the block of a point of exactly one layer, the point being the centre of its cell of that
scale. -/
theorem existsUnique_layer (x : Site S.size) :
    ∃! j, ∃ hj : j ≤ S.k, (S.cells j hj).cubeOf x ∈ D.layer j hj := by
  have key : ∀ j (hj : j ≤ S.k),
      (S.cells j hj).cubeOf x ∈ D.layer j hj ↔ x ∈ D.Ω j \ D.Ω (j + 1) := fun j hj => by
    rw [← D.unionSites_layer j hj, CubeGrid.mem_unionSites]
  obtain ⟨j, ⟨hjk, hx⟩, hu⟩ := D.existsUnique_mem_sdiff x
  exact ⟨j, ⟨hjk, (key j hjk).2 hx⟩, fun j' ⟨hj', h'⟩ => hu j' ⟨hj', (key j' hj').1 h'⟩⟩

open Classical in
/-- The scale `j(x)` of a site: the largest `j ≤ k` with `x ∈ Ω_j` (Core, l.521 and
`def:distance`, l.527). -/
noncomputable def scaleOf (x : Site S.size) : ℕ := Nat.findGreatest (fun j => x ∈ D.Ω j) S.k

/-- A site lies in `Ω_{j(x)} \ Ω_{j(x)+1}`. -/
theorem mem_sdiff_scaleOf (x : Site S.size) :
    D.scaleOf x ≤ S.k ∧ x ∈ D.Ω (D.scaleOf x) \ D.Ω (D.scaleOf x + 1) := by
  classical
  obtain ⟨j, ⟨hjk, hx⟩, hu⟩ := D.existsUnique_mem_sdiff x
  have : D.scaleOf x = j := by
    unfold scaleOf
    refine le_antisymm ?_ (Nat.le_findGreatest hjk (mem_sdiff.1 hx).1)
    by_contra! hlt
    exact (mem_sdiff.1 hx).2 (D.Ω_anti hlt
      (Nat.findGreatest_spec (P := fun j => x ∈ D.Ω j) (Nat.zero_le _) (by simp [D.Ω_zero])))
  exact this ▸ ⟨hjk, hx⟩

end DomainSeq

end WilsonLoop

end CoreLean
