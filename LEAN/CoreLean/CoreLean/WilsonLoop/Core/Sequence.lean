module

public import CoreLean.WilsonLoop.Core.BlocksPatches
public import CoreLean.WilsonLoop.Core.Scales

@[expose] public section

/-!
# Sequences of domains

This file formalises `def:sequence` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
and the statements of the remark after it, for the domains described by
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

* `CoreLean.WilsonLoop.DomainSeq`: a sequence of domains; `DomainSeq.copy`: the same sequence with
  domains given in another form.
* `CoreLean.WilsonLoop.DomainSeq.toDomSeq`: the same sequence as upstream's
  `CoreLean.Blocks.DomSeq`, so that upstream's API of `def:sequence` (the scale `j(x)`,
  `CoreLean.Blocks.DomSeq.sc`; the determining set `𝐁`, `CoreLean.Blocks.DomSeq.B`; the partition
  of unity `τ_y`, `ζ_y` of `lem:block-partition`) applies to it.
* `CoreLean.WilsonLoop.DomainSeq.layer`: the layer `Γ_j`.
* `CoreLean.WilsonLoop.DomainSeq.inter`: the intersection `Ω_j ∩ Ω'_j` of two sequences of domains,
  a sequence of domains for every block size `L^e` dividing both block sizes and every separation
  `R` with `R L^e` at most both products `R_i L^{e_i}` (the remark after `def:localised-sequence`).
* `CoreLean.WilsonLoop.DomainSeq.reblock`: a sequence with the block size `L^e` regarded with a
  smaller block size `L^{e'}` and the separation `R L^{e - e'}` (the first remark after
  `thm:minimiser`).

## Main results

* `CoreLean.WilsonLoop.DomainSeq.mem_sdiff_iff_eq_sc`: `x ∈ Ω_j \ Ω_{j+1}` iff `j = j(x)`.
* `CoreLean.WilsonLoop.DomainSeq.existsUnique_mem_sdiff`: the sets `Ω_j \ Ω_{j+1}`, `j ≤ k`, are
  disjoint and cover the torus (the remark after `def:sequence`).
* `CoreLean.WilsonLoop.DomainSeq.unionSites_layer`: the fine points of `Ω_j \ Ω_{j+1}` are those
  of the blocks `B^j(y)`, `y ∈ Γ_j` (the remark after `def:sequence`).
* `CoreLean.WilsonLoop.DomainSeq.existsUnique_layer`: the blocks `Δ(y)`, `y ∈ 𝐁`, partition the
  fine lattice (the remark after `def:sequence`).
* `CoreLean.WilsonLoop.DomainSeq.mem_B_iff`: upstream's determining set `𝐁` is the set of the
  centres of the cubes of the layers, `𝐁 = ⨆_{j ≤ k} Γ_j`.

## Relation to upstream

`CoreLean/BlockPartition.lean` formalises `def:sequence` on the same fine lattice as
`CoreLean.Blocks.DomSeq`: the domains are sets of fine points, `Ω_j` is a union of cells of
scale `j` (stated with `CoreLean.Blocks.cen`), and the separation is
`R M L^j < |x - x'|_∞` for `x ∉ Ω_j`, `x' ∈ Ω_{j+1}`, with a real `RM`.  `DomainSeq` records
more: `Ω_j` is a union of cubes of `π^M_j` (not only of cells of scale `j`), and the
separation is that of the closed unions of cells, `R M L^j < |x - x'|_∞ - 1`.  So
`CoreLean.WilsonLoop.DomainSeq.toDomSeq` (with `RM = R L^e`) forgets information, and the facts
of `def:sequence` which hold for upstream's structure are taken from upstream rather than
proved again here.  The cells of the two models agree by
`CoreLean.WilsonLoop.Scales.centre_cubeOf_cells`.

`CoreLean/SequencesTorus.lean` formalises `def:sequence` on the continuum torus
(`CoreLean.Lattices.SeqDom`), and upstream's `CoreLean.Lattices.SeqDom.toDomSeq`
(`SeqDomFine.lean`) maps it to `CoreLean.Blocks.DomSeq` too, so that the two descriptions meet
there.  A map from `DomainSeq` to `SeqDom` (needed to use `lem:summation` and the upstream results
stated on `SeqDom`, such as `CoreLean.SFBounds.Xc`) is not formalised: it needs the comparison of
`CoreLean.Blocks.dinf` with the real distance of the closed cells.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

/-- A sequence of domains (Core, `def:sequence`) with the block size `M = L^e`,
`e ≤ m_𝕋`, and the separation `R`, the domains described by their sets of fine sites. -/
@[ext]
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

/-- **A copy of a sequence of domains with the domains `Ω'` equal to its own**: its domains are
`Ω'`, definitionally, and the proofs are those of `D`.  It is equal to `D` (`DomainSeq.copy_eq`);
it serves to define a sequence whose domains have a prescribed form (Mathlib's `Submodule.copy`). -/
protected def copy (Ω' : ℕ → Finset (Site S.size)) (h : Ω' = D.Ω) : DomainSeq S e he R where
  Ω := Ω'
  Ω_zero := h ▸ D.Ω_zero
  Ω_succ_subset := h ▸ D.Ω_succ_subset
  Ω_eq_empty := h ▸ D.Ω_eq_empty
  isUnion := h ▸ D.isUnion
  sep := h ▸ D.sep

@[simp]
theorem copy_Ω (Ω' : ℕ → Finset (Site S.size)) (h : Ω' = D.Ω) : (D.copy Ω' h).Ω = Ω' :=
  rfl

theorem copy_eq (Ω' : ℕ → Finset (Site S.size)) (h : Ω' = D.Ω) : D.copy Ω' h = D :=
  DomainSeq.ext h

/-- `Ω_j` and `Ω_{j+1}` are unions of cells of scale `j`. -/
theorem isUnion_cells {j : ℕ} (hj : j ≤ S.k) : (S.cells j hj).IsUnion (D.Ω j) :=
  (D.isUnion j hj).of_dvd (Scales.grid_side_dvd _ _ (by omega))

/-! ### Upstream's sequence of domains on the fine lattice -/

/-- The sequence of domains as a sequence of domains `CoreLean.Blocks.DomSeq` of upstream
(`BlockPartition.lean`, `def:sequence` on the fine lattice), with `RM = R M = R L^e`.

The separation of upstream, `R M L^j < |x - x'|_∞` for `x ∉ Ω_j`, `x' ∈ Ω_{j+1}`, is implied by
ours, `R M L^j < |x - x'|_∞ - 1` (the distance of the closed unions of cells, `eq:separation`),
and is weaker by one fine spacing.  The map also forgets that `Ω_j` is a union of cubes of
`π^M_j`: only the fact that it is a union of cells of scale `j` survives, in the field
`CoreLean.Blocks.DomSeq.cells`.  Upstream's `CoreLean.Lattices.SeqDom.toDomSeq`
(`SeqDomFine.lean`) maps the continuum model of `def:sequence` to the same structure, with the
same `RM`. -/
def toDomSeq : Blocks.DomSeq S.size where
  L := S.L
  L_odd := S.odd_L
  three_le_L := S.three_le_L
  k := S.k
  mT := S.mT
  one_le_mT := S.one_le_mT
  N_eq := rfl
  Ω j := D.Ω j
  Ω_zero := by rw [D.Ω_zero, coe_univ]
  Ω_succ j := coe_subset.2 (D.Ω_succ_subset j)
  Ω_top := by rw [D.Ω_eq_empty _ (Nat.lt_succ_self _), coe_empty]
  cells j hj x := by
    simp only [mem_coe]
    rw [(D.isUnion_cells hj).mem_iff_centre x, Scales.centre_cubeOf_cells]
  RM := ((R * S.L ^ e : ℕ) : ℝ)
  sep j hj1 hjk x hx x' hx' := by
    have h := D.sep j hj1 hjk x (mem_compl.2 hx) x' hx'
    have h' : R * S.L ^ e * S.L ^ j < Blocks.dinf x x' := by omega
    exact_mod_cast h'

@[simp] theorem toDomSeq_L : D.toDomSeq.L = S.L := rfl
@[simp] theorem toDomSeq_k : D.toDomSeq.k = S.k := rfl
@[simp] theorem toDomSeq_mT : D.toDomSeq.mT = S.mT := rfl
@[simp] theorem toDomSeq_RM : D.toDomSeq.RM = ((R * S.L ^ e : ℕ) : ℝ) := rfl
@[simp] theorem toDomSeq_Ω (j : ℕ) : D.toDomSeq.Ω j = D.Ω j := rfl

/-- The fine points of the domains of `toDomSeq` are those of the domains. -/
theorem mem_toDomSeq_Ω {j : ℕ} {x : Site S.size} : x ∈ D.toDomSeq.Ω j ↔ x ∈ D.Ω j := Iff.rfl

/-- The domains decrease (upstream's `CoreLean.Blocks.DomSeq.Ω_anti`). -/
theorem Ω_anti {i j : ℕ} (h : i ≤ j) : D.Ω j ⊆ D.Ω i :=
  coe_subset.1 (D.toDomSeq.Ω_anti h)

/-- `Ω_{j+1}` is a union of cells of scale `j` (for `j = k` it is empty). -/
theorem isUnion_cells_succ {j : ℕ} (hj : j ≤ S.k) : (S.cells j hj).IsUnion (D.Ω (j + 1)) := by
  rcases Nat.lt_or_ge j S.k with h | h
  · exact (D.isUnion (j + 1) h).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  · rw [D.Ω_eq_empty _ (by omega)]
    exact CubeGrid.isUnion_empty

/-! ### The scale of a site -/

/-- A site lies in `Ω_j \ Ω_{j+1}` if and only if `j` is its scale `j(x)` (Core, the
remark after `def:sequence`), upstream's `CoreLean.Blocks.DomSeq.sc`. -/
theorem mem_sdiff_iff_eq_sc {j : ℕ} {x : Site S.size} :
    x ∈ D.Ω j \ D.Ω (j + 1) ↔ j = D.toDomSeq.sc x := by
  rw [mem_sdiff, ← mem_toDomSeq_Ω, ← mem_toDomSeq_Ω, D.toDomSeq.mem_iff, D.toDomSeq.mem_iff]
  omega

/-- A site lies in `Ω_{j(x)} \ Ω_{j(x)+1}`. -/
theorem mem_sdiff_sc (x : Site S.size) :
    x ∈ D.Ω (D.toDomSeq.sc x) \ D.Ω (D.toDomSeq.sc x + 1) :=
  D.mem_sdiff_iff_eq_sc.2 rfl

/-- A scale below the scale `j(x)` of a site is below `k`. -/
theorem lt_k_of_lt_sc {x : Site S.size} {n : ℕ} (hn : n < D.toDomSeq.sc x) : n < S.k :=
  hn.trans_le (D.toDomSeq.sc_le x)

/-- The sets `Ω_j \ Ω_{j+1}`, `j ≤ k`, are pairwise disjoint and cover the torus (Core, the
remark after `def:sequence`). -/
theorem existsUnique_mem_sdiff (x : Site S.size) :
    ∃! j, j ≤ S.k ∧ x ∈ D.Ω j \ D.Ω (j + 1) :=
  ⟨_, ⟨D.toDomSeq.sc_le x, D.mem_sdiff_sc x⟩, fun _ h => D.mem_sdiff_iff_eq_sc.1 h.2⟩

/-! ### The layers and the determining set -/

/-- The layer `Γ_j = Ω_j^{(j)} \ Ω_{j+1}` (`eq:layers`): the points of `T^{(j)}` in `Ω_j` and
not in `Ω_{j+1}`. -/
def layer (j : ℕ) (hj : j ≤ S.k) : Finset (S.cells j hj).Idx :=
  univ.filter fun y => (S.cells j hj).centre y ∈ D.Ω j \ D.Ω (j + 1)

/-- A cube of the cells of scale `j` lies in the layer `Γ_j` iff its centre lies in
`Ω_j \ Ω_{j+1}` (`eq:layers`). -/
theorem mem_layer {j : ℕ} {hj : j ≤ S.k} {c : (S.cells j hj).Idx} :
    c ∈ D.layer j hj ↔ (S.cells j hj).centre c ∈ D.Ω j \ D.Ω (j + 1) := by
  simp [layer]

/-- The fine points of `Ω_j \ Ω_{j+1}` are those of the blocks `B^j(y)`, `y ∈ Γ_j` (Core,
the remark after `def:sequence`). -/
theorem unionSites_layer (j : ℕ) (hj : j ≤ S.k) :
    (S.cells j hj).unionSites (D.layer j hj) = D.Ω j \ D.Ω (j + 1) := by
  ext x
  rw [CubeGrid.mem_unionSites, mem_layer,
    ← ((D.isUnion_cells hj).sdiff (D.isUnion_cells_succ hj)).mem_iff_centre x]

/-- A site lies in the block `B^j(y)` of a point `y` of the layer `Γ_j` iff it lies in
`Ω_j \ Ω_{j+1}`. -/
theorem cubeOf_mem_layer_iff_mem_sdiff {j : ℕ} {hj : j ≤ S.k} {x : Site S.size} :
    (S.cells j hj).cubeOf x ∈ D.layer j hj ↔ x ∈ D.Ω j \ D.Ω (j + 1) := by
  rw [← D.unionSites_layer j hj, CubeGrid.mem_unionSites]

/-- A site lies in the block `B^j(y)` of a point `y` of the layer `Γ_j` iff `j` is its scale
`j(x)`. -/
theorem cubeOf_mem_layer_iff {j : ℕ} {hj : j ≤ S.k} {x : Site S.size} :
    (S.cells j hj).cubeOf x ∈ D.layer j hj ↔ j = D.toDomSeq.sc x :=
  D.cubeOf_mem_layer_iff_mem_sdiff.trans D.mem_sdiff_iff_eq_sc

/-- The blocks `Δ(y) = B^j(y)`, `y ∈ 𝐁`, form a partition of the fine lattice: every site lies in
the block of a point of exactly one layer, the point being the centre of its cell of that
scale (Core, the remark after `def:sequence`). -/
theorem existsUnique_layer (x : Site S.size) :
    ∃! j, ∃ hj : j ≤ S.k, (S.cells j hj).cubeOf x ∈ D.layer j hj := by
  obtain ⟨j, ⟨hjk, hx⟩, hu⟩ := D.existsUnique_mem_sdiff x
  exact ⟨j, ⟨hjk, D.cubeOf_mem_layer_iff_mem_sdiff.2 hx⟩,
    fun j' ⟨hj', h'⟩ => hu j' ⟨hj', D.cubeOf_mem_layer_iff_mem_sdiff.1 h'⟩⟩

/-- A cube of the grid of the cells of scale `j` is in the layer `Γ_j` if and only if its centre
is a point of the determining set `𝐁` of upstream (`CoreLean.Blocks.DomSeq.B`) of scale `j`. -/
theorem mem_layer_iff_centre_mem_B {j : ℕ} {hj : j ≤ S.k} {c : (S.cells j hj).Idx} :
    c ∈ D.layer j hj ↔
      (S.cells j hj).centre c ∈ D.toDomSeq.B ∧ D.toDomSeq.sc ((S.cells j hj).centre c) = j := by
  rw [mem_layer, mem_sdiff_iff_eq_sc, Blocks.DomSeq.mem_B]
  exact ⟨fun h => ⟨h ▸ CubeGrid.inLat_centre rfl c, h.symm⟩, fun h => h.2.symm⟩

/-- The determining set `𝐁 = ⨆_{j ≤ k} Γ_j` (`eq:layers`): a site lies in upstream's
`CoreLean.Blocks.DomSeq.B` if and only if it is the centre of a cube of a layer. -/
theorem mem_B_iff {y : Site S.size} :
    y ∈ D.toDomSeq.B ↔ ∃ j, ∃ hj : j ≤ S.k, ∃ c ∈ D.layer j hj, (S.cells j hj).centre c = y := by
  refine ⟨fun hy => ?_, fun ⟨j, hj, c, hc, hcy⟩ => hcy ▸ (D.mem_layer_iff_centre_mem_B.1 hc).1⟩
  have hlat : Blocks.InLat S.L (D.toDomSeq.sc y) y := Blocks.DomSeq.mem_B.1 hy
  have hj : D.toDomSeq.sc y ≤ S.k := D.toDomSeq.sc_le y
  have hcy : (S.cells _ hj).centre ((S.cells _ hj).cubeOf y) = y :=
    CubeGrid.centre_cubeOf_eq_self_iff.2 hlat
  exact ⟨_, hj, _, D.mem_layer.2 (by rw [hcy]; exact D.mem_sdiff_sc y), hcy⟩

end DomainSeq

/-! ### The intersection of two sequences of domains -/

namespace DomainSeq

variable {S : Scales}

section Inter

variable {e₁ e₂ e : ℕ} {he₁ : e₁ ≤ S.mT} {he₂ : e₂ ≤ S.mT} {R₁ R₂ R : ℕ}

/-- **The intersection of two sequences of domains** `Ω_j ∩ Ω'_j`: a sequence of domains with the
block size `L^e` and the separation `R` whenever `L^e` divides the block sizes `L^{e₁}`, `L^{e₂}`
of the two sequences (so that a union of cubes of `π^{L^{e_i}}_j` is one of `π^{L^e}_j`) and
`R L^e ≤ R_i L^{e_i}` (so that the two separations give the new one: the complement of
`Ω_j ∩ Ω'_j` is the union of the complements). -/
def inter (D₁ : DomainSeq S e₁ he₁ R₁) (D₂ : DomainSeq S e₂ he₂ R₂) (he : e ≤ S.mT)
    (h₁ : e ≤ e₁) (h₂ : e ≤ e₂) (hR₁ : R * S.L ^ e ≤ R₁ * S.L ^ e₁)
    (hR₂ : R * S.L ^ e ≤ R₂ * S.L ^ e₂) : DomainSeq S e he R where
  Ω j := D₁.Ω j ∩ D₂.Ω j
  Ω_zero := by rw [D₁.Ω_zero, D₂.Ω_zero, inter_self]
  Ω_succ_subset j := inter_subset_inter (D₁.Ω_succ_subset j) (D₂.Ω_succ_subset j)
  Ω_eq_empty j hj := by rw [D₁.Ω_eq_empty j hj, empty_inter]
  isUnion j hj :=
    ((D₁.isUnion j hj).of_dvd (Scales.grid_side_dvd _ _ (by omega))).inter
      ((D₂.isUnion j hj).of_dvd (Scales.grid_side_dvd _ _ (by omega)))
  sep j hj hjk := by
    rw [compl_inter, distGE_union_left]
    have hm : ∀ {R' e'}, R * S.L ^ e ≤ R' * S.L ^ e' →
        R * S.L ^ e * S.L ^ j + 1 ≤ R' * S.L ^ e' * S.L ^ j + 1 :=
      fun h ↦ Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 1
    exact ⟨(D₁.sep j hj hjk).mono (hm hR₁) le_rfl inter_subset_left,
      (D₂.sep j hj hjk).mono (hm hR₂) le_rfl inter_subset_right⟩

variable (D₁ : DomainSeq S e₁ he₁ R₁) (D₂ : DomainSeq S e₂ he₂ R₂) {he : e ≤ S.mT} {h₁ : e ≤ e₁}
  {h₂ : e ≤ e₂} {hR₁ : R * S.L ^ e ≤ R₁ * S.L ^ e₁} {hR₂ : R * S.L ^ e ≤ R₂ * S.L ^ e₂}

@[simp]
theorem inter_Ω (j : ℕ) : (D₁.inter D₂ he h₁ h₂ hR₁ hR₂).Ω j = D₁.Ω j ∩ D₂.Ω j :=
  rfl

theorem inter_Ω_subset_left (j : ℕ) : (D₁.inter D₂ he h₁ h₂ hR₁ hR₂).Ω j ⊆ D₁.Ω j :=
  inter_subset_left

theorem inter_Ω_subset_right (j : ℕ) : (D₁.inter D₂ he h₁ h₂ hR₁ hR₂).Ω j ⊆ D₂.Ω j :=
  inter_subset_right

end Inter

/-! ### Reblocking -/

section Reblock

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- `R L^{e - e'} M₁ = R M` for `M₁ = L^{e'}`, `M = L^e`, `e' ≤ e`: reblocking keeps the
separation product. -/
theorem reblock_mul_pow (S : Scales) {e e' : ℕ} (he' : e' ≤ e) (R : ℕ) :
    R * S.L ^ (e - e') * S.L ^ e' = R * S.L ^ e := by
  rw [mul_assoc, Nat.pow_sub_mul_pow _ he']

/-- **A sequence regarded with a smaller block size** (Core, the first remark after
`thm:minimiser`): a sequence of domains with the block size `M = L^e` and the separation `R` is
one with the block size `M₁ = L^{e'}`, `e' ≤ e`, and the separation `R L^{e - e'}`, with the same
domains.  It is upstream's `CoreLean.WalkLocal.retainedBaseReblock`
(`CoreLean.WilsonLoop.DomainSeq.toSeqDom_reblock`, `Core/SupportBridge.lean`).

`DomainSeq.inter D D` is the same sequence up to `Ω_j ∩ Ω_j = Ω_j`; `reblock` keeps the field
`Ω` itself, so that every notion which reads a sequence through its domains is unchanged by
reblocking by definition. -/
def reblock (D : DomainSeq S e he R) (e' : ℕ) (he' : e' ≤ e) :
    DomainSeq S e' (he'.trans he) (R * S.L ^ (e - e')) where
  Ω := D.Ω
  Ω_zero := D.Ω_zero
  Ω_succ_subset := D.Ω_succ_subset
  Ω_eq_empty := D.Ω_eq_empty
  isUnion j hj := (D.isUnion j hj).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  sep j h₁ h₂ := by
    rw [reblock_mul_pow S he']
    exact D.sep j h₁ h₂

@[simp]
theorem reblock_Ω (D : DomainSeq S e he R) {e' : ℕ} (he' : e' ≤ e) : (D.reblock e' he').Ω = D.Ω :=
  rfl

end Reblock

end DomainSeq

end WilsonLoop

end CoreLean
