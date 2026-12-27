module

public import CoreLean.WilsonLoop.Core.Sequence

/-!
# Layer bonds and minimal sequences

This file formalises the combinatorial objects of the variational problem of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) which do not involve the fields: the bonds and the
plaquettes of the layers of a sequence of domains, and the minimal sequences of a union of cubes.
The supports of a sequence are in `CoreLean.WilsonLoop.Core.SequenceSupport`, the depth estimate
for the minimal sequences in `CoreLean.WilsonLoop.Core.MinimalSequenceDepth`.

## The definitions of the Core

* The remark after `def:sequence`: the *bonds of the layer* `Γ_j` are the bonds of
  `T^{(j)}` with an end in `Ω_j` and no end in `Ω_{j+1}`.
* `def:regular-data`: a *plaquette of the data* of the layer `Γ_j` is a plaquette of
  `T^{(j)}` with a corner in `Ω_j` and no corner in `Ω_{j+1}`.
* `def:minimal-sequence`: for a union `X` of cubes of `π^{M_c}_j`, `Ω₁(X)` is the
  union of the cubes of `π^{M_c}_1` which lie in `X` at an `ℓ^∞`-distance of at least `M₁ a₀` from
  the complement of `X`, and `Ω_{n+1}(X)` is the union of the cubes of `π^{M_c}_{n+1}` which lie in
  `Ω_n(X)` at an `ℓ^∞`-distance greater than `27 M_c a_n` from the complement of `Ω_n(X)`.  The
  minimal sequence of the order `n` is `𝕋 ⊃ Ω₁(X) ⊃ ⋯ ⊃ Ω_n(X) ⊃ ∅ ⊃ ⋯`, with the block size
  `M_c` and the separation `27`; its determining set is `𝐁_n(X)`.

## The model

All sets are `Finset`s of fine sites, as in `CoreLean.WilsonLoop.Core.SiteSets`.  The points of
`T^{(j)}` are the indices of the cubes of the grid `π^1_j` of the cells
(`CoreLean.WilsonLoop.Scales.cells`), that is the sites of the lattice with
`CoreLean.WilsonLoop.Scales.cellNum j = 2 L^{m_𝕋 + k - j}` sites per side, and a point `y` of
`T^{(j)}` lies in a union of cubes of a coarser grid if and only if its fine site, the centre of
its cell, does.  A positive bond of `T^{(j)}` is a pair `(μ, y)`, the bond from `y` to `y + e_μ`;
a positive plaquette is `(y, μ, ν)` with `μ < ν`, as in `CoreLean.WilsonLoop.plaquettesIn`.

The block size `M_c` is `L^{e}` and `M₁` is a natural number (in the Core a power of `L`).  The
numbers `M_c`, `M₁`, `R₂` of the Core are constants fixed by the analysis
(`eq:layer-condition`, `thm:minimiser`); here they are parameters.

## Main definitions

* `CoreLean.WilsonLoop.Scales.bondCells`: the blocks `B^i(c₋) ∪ B^i(c₊)` of a bond of `T^{(i)}`.
* `CoreLean.WilsonLoop.Scales.bondsMeeting`: the positive bonds of `T^{(j)}` with an end in a set
  of sites (Core, `def:density`(iv)).
* `CoreLean.WilsonLoop.DomainSeq.layerBonds`: the positive bonds of the layer `Γ_j`.
* `CoreLean.WilsonLoop.DomainSeq.IsDataPlaquette`, `CoreLean.WilsonLoop.DomainSeq.layerPlaquettes`:
  the plaquettes of the data of `Γ_j`, and the positive ones.
* `CoreLean.WilsonLoop.CubeGrid.deep`: the cubes of a grid which lie in a set at a given distance
  from its complement.
* `CoreLean.WilsonLoop.minimalSeq`: the minimal sequence of the order `n` of a set `X`
  (`def:minimal-sequence`), a `DomainSeq` with the block size `M_c` and the separation `27`.
* `CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks`: a set contains the blocks of the bonds of
  the layers with both ends in it (the remark after `def:support`).
* `CoreLean.WilsonLoop.DomainSeq.HasCollar`: a set contains the fine sites within the distance
  `2 a₁` of `Ω₁` (`def:support`).

## Main results

* `CoreLean.WilsonLoop.DomainSeq.bondCells_subset_Ω_pred_of_mem_bondsMeeting`,
  `CoreLean.WilsonLoop.DomainSeq.bondCells_subset_Ω_pred`: if `2L ≤ RM`, the blocks of a bond of
  `T^{(i)}` with an end in `Ω_i`, in particular of a bond of the layer `Γ_i`, lie in `Ω_{i-1}`
  (the proof of `prop:sf-vector`; the proof of `prop:unit-linearising`(iv), the step).
* `CoreLean.WilsonLoop.DomainSeq.mem_Ω_of_touch`,
  `CoreLean.WilsonLoop.DomainSeq.bondCells_subset_sdiff`: if `2L ≤ RM`, the cells touching a
  cell of `Ω_{i+1}` lie in `Ω_i` (a case of `lem:layer-bonds`(i)), and the blocks of a bond of a
  plaquette of the data of `Γ_{i+1}` with no end in `Ω_{i+1}` lie in `Ω_i \ Ω_{i+1}` (the remark
  after `def:regular-data`).
* `CoreLean.WilsonLoop.minimalSeq_Ω_one`, `CoreLean.WilsonLoop.distGE_minimalSeq_Ω_one`: `Ω₁(X)`
  lies in `X`, at the distance `M₁` from its complement;
  `CoreLean.WilsonLoop.mem_of_mem_minimalSeq_Ω_one_of_dinf_le`: `X` contains every fine site
  within the distance `M₁` of `Ω₁(X)` (upstream's collar for `M₁ ≥ 2L`, `Core/CubeCollar.lean`).
* `CoreLean.WilsonLoop.CubeGrid.distGE_side_deep`: for a union `X` of cubes of a grid, the deep
  cubes lie a side away from `Xᶜ` (the remark after `def:minimal-sequence`).
* `CoreLean.WilsonLoop.CubeGrid.subset_deep_of_distGE`: conversely, the points at the distance
  `d + s - 1 > 0` from `Xᶜ` lie in the cubes of the grid of side `s` at the distance `d` from
  `Xᶜ`.
* `CoreLean.WilsonLoop.minimalDomain_anti`, `CoreLean.WilsonLoop.minimalDomain_subset`,
  `CoreLean.WilsonLoop.minimalDomain_mono`: the domains `Ω_m(X)` decrease, lie in `X` for `m ≥ 1`,
  and increase with `X`.
* `CoreLean.WilsonLoop.DomainSeq.layerBonds_eq_sdiff`: the layer `Γ_j` has the bonds meeting
  `Ω_j` and not `Ω_{j+1}`; `CoreLean.WilsonLoop.Scales.mem_bondsMeeting_iff_sites`: for a union
  of cells, a bond meets the set iff the cell of an end lies in it.
* `CoreLean.WilsonLoop.DomainSeq.notMem_layerBonds_of_lt`: the layers of the orders `i > j` have
  no bonds when `Ω_{j+1} = ∅`.
* `CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_of_isUnion`,
  `CoreLean.WilsonLoop.DomainSeq.HasCollar.containsLayerBlocks`: a union of cells of `T^{(j)}`
  with `Ω_{j+1} = ∅`, and a set with the collar of the width `2 a₁` about `Ω₁`
  (`CoreLean.WilsonLoop.DomainSeq.HasCollar`, if `2L ≤ RM`), contain the blocks of the bonds of
  the layers they read (the remark after `def:support`).
* `CoreLean.WilsonLoop.Scales.two_le_cellNum`: the lattices `T^{(j)}` have at least two points
  per side; `two_mul_L_le_cellNum`, `three_le_cellNum`: those with `j < m_𝕋 + k` have at least
  `2L ≥ 6`.
* `CoreLean.WilsonLoop.Scales.two_mul_L_add_two_le`: the lattices `T^{(i)}`, `i ≤ k`, have at
  least two points per side.
* `CoreLean.WilsonLoop.Scales.mul_L_le_mul_pow`, `CoreLean.WilsonLoop.Scales.two_mul_L_le_sq`:
  `aL ≤ RL^e` for `a ≤ R`, `e ≥ 1` (the conditions `2L ≤ RM`, `4L ≤ RM`), and `2L ≤ L²`.

-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks in
/-- A coordinate of a unit vector has the circular absolute value at most `1`. -/
theorem cd_unit_apply_le (n : ℕ) [NeZero n] (μ σ : Fin 4) : cd (unit n μ σ) ≤ 1 := by
  rcases eq_or_ne σ μ with rfl | h
  · simpa [unit] using Cubes.cd_one_le (m := n)
  · simp [unit, Pi.single_eq_of_ne h, cd_zero]

open Blocks in
/-- Two corners `u`, `v` of a plaquette `p_{μν}(y)`, `μ ≠ ν`, touch: their coordinates differ by
at most `1` in the circular absolute value. -/
theorem touch_of_corners {n : ℕ} [NeZero n] {μ ν : Fin 4} (hμν : μ ≠ ν) {y u v : Site n}
    (hu : u = y ∨ u = y + unit n μ ∨ u = y + unit n ν ∨ u = y + unit n μ + unit n ν)
    (hv : v = y ∨ v = y + unit n μ ∨ v = y + unit n ν ∨ v = y + unit n μ + unit n ν) :
    Cubes.Touch u v := by
  refine Cubes.near_iff.2 fun σ ↦ ?_
  have h1 := Cubes.cd_one_le (m := n)
  by_cases hσμ : σ = μ
  · subst hσμ
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [unit, Pi.single_eq_of_ne hμν, cd_zero, cd_neg, h1]
  by_cases hσν : σ = ν
  · subst hσν
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [unit, Pi.single_eq_of_ne hσμ, cd_zero, cd_neg, h1]
  · rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [unit, Pi.single_eq_of_ne hσμ, Pi.single_eq_of_ne hσν, cd_zero]

/-! ### The lattices `T^{(j)}` -/

namespace Scales

variable (S : Scales)

/-- The number `ℓ_𝕋 / a_j = 2 L^{m_𝕋 + k - j}` of points per side of the lattice `T^{(j)}`; for
`j ≤ k` it is the number of cubes per side of the grid `π^1_j` of the cells. -/
def cellNum (j : ℕ) : ℕ := 2 * S.L ^ (S.mT + S.k - j)

instance (j : ℕ) : NeZero (S.cellNum j) := ⟨by unfold cellNum; have := S.L_pos; positivity⟩

/-- Every lattice `T^{(j)}` has at least two points per side. -/
theorem two_le_cellNum (j : ℕ) : 2 ≤ S.cellNum j :=
  Nat.le_mul_of_pos_right 2 (Nat.pow_pos S.L_pos)

/-- The lattices `T^{(j)}`, `j < m_𝕋 + k`, have at least `2L` points per side. -/
theorem two_mul_L_le_cellNum {j : ℕ} (hj : j < S.mT + S.k) : 2 * S.L ≤ S.cellNum j :=
  Nat.mul_le_mul_left 2 (Nat.le_self_pow (by omega) _)

/-- The lattices `T^{(j)}`, `j < m_𝕋 + k`, have at least `2L ≥ 6` points per side. -/
theorem three_le_cellNum {j : ℕ} (hj : j < S.mT + S.k) : 3 ≤ S.cellNum j := by
  have := S.two_mul_L_le_cellNum hj
  have := S.three_le_L
  omega

/-- The block lattice `T^{(n+1)}` of a step `n + 1 ≤ k` has at least three points per side. -/
theorem three_le_cellNum_succ {n : ℕ} (hn : n + 1 ≤ S.k) : 3 ≤ S.cellNum (n + 1) :=
  S.three_le_cellNum (by have := S.one_le_mT; omega)

@[simp]
theorem cells_num (j : ℕ) (hj : j ≤ S.k) : (S.cells j hj).num = S.cellNum j := rfl

/-- `T^{(0)}` is the fine lattice. -/
theorem cellNum_zero : S.cellNum 0 = S.size := by simp [cellNum, size]

/-- The lattice `T^{(j)}` has `L` times as many points per side as `T^{(j+1)}`. -/
theorem L_mul_cellNum_succ {j : ℕ} (hj : j < S.mT + S.k) :
    S.L * S.cellNum (j + 1) = S.cellNum j := by
  unfold cellNum
  rw [mul_left_comm, ← pow_succ']
  congr 3
  omega

/-- `L^j` times the number of points per side of `T^{(j)}` is the number of fine sites per
side. -/
theorem L_pow_mul_cellNum {j : ℕ} (hj : j ≤ S.mT + S.k) :
    S.L ^ j * S.cellNum j = S.size := by
  unfold cellNum size
  rw [mul_left_comm, ← pow_add]
  congr 2
  omega

/-- The blocks `B^i(c₋) ∪ B^i(c₊)` of order `i` of the two ends of the bond `c = (μ, y)` of
`T^{(i)}`, as a set of fine sites: the cells of `y` and of `y + e_μ` (the set `B^i(c)` of the
Core, `lem:layer-bonds`).  By the locality of the average (Core, `lem:average`(ii)), `M^i(U)(c)`
depends on `U` only on the bonds with both ends in this set.  Upstream counterparts:
`CoreLean.SFBounds.Xc` (`SFComponentsFine.lean`, the union of the blocks
`CoreLean.SmallFieldBlocks.Blk` of the lattice model `Blocks.DomSeq`, for the sequences
`CoreLean.Lattices.SeqDom` of the continuum model) and `CoreLean.Lattices.SeqDom.blocks`
(`LayerBonds2.lean`, in the continuum model).  The cells of the two lattice models agree
(`CoreLean.WilsonLoop.Scales.centre_cubeOf_cells`), and the map `DomainSeq.toSeqDom` to
`SeqDom` exists (`Core/SeqDomBridge.lean`); the equation `bondCells = Xc` is still to be
proved. -/
def bondCells {i : ℕ} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) : Finset (Site S.size) :=
  (S.cells i hi).unionSites {(b.2 : (S.cells i hi).Idx), b.2 + unit (S.cellNum i) b.1}

variable {S}

theorem mem_bondCells {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    {x : Site S.size} :
    x ∈ S.bondCells hi b ↔ (S.cells i hi).cubeOf x = b.2 ∨
      (S.cells i hi).cubeOf x = b.2 + unit (S.cellNum i) b.1 := by
  rw [bondCells, CubeGrid.mem_unionSites]
  exact mem_insert.trans (or_congr_right mem_singleton)

variable (S)

/-- The blocks of a bond of `T^{(i)}` form a union of cells of `T^{(i)}`. -/
theorem isUnion_bondCells {i : ℕ} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) :
    (S.cells i hi).IsUnion (S.bondCells hi b) :=
  CubeGrid.isUnion_unionSites _

theorem centre_mem_bondCells_left {i : ℕ} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) :
    (S.cells i hi).centre b.2 ∈ S.bondCells hi b :=
  mem_bondCells.2 (Or.inl (CubeGrid.cubeOf_centre _))

theorem centre_mem_bondCells_right {i : ℕ} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) :
    (S.cells i hi).centre (b.2 + unit _ b.1) ∈ S.bondCells hi b :=
  mem_bondCells.2 (Or.inr (CubeGrid.cubeOf_centre _))

/-- The blocks of a bond of `T^{(i)}` whose ends are centres in a union `W` of cells of `T^{(i)}`
lie in `W`. -/
theorem bondCells_subset {i : ℕ} (hi : i ≤ S.k) {W : Finset (Site S.size)}
    (hW : (S.cells i hi).IsUnion W) {b : Fin 4 × Site (S.cellNum i)}
    (hb1 : (S.cells i hi).centre b.2 ∈ W) (hb2 : (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W) :
    S.bondCells hi b ⊆ W := by
  intro x hx
  rcases mem_bondCells.1 hx with h | h
  · exact hW _ hb1 (CubeGrid.mem_sites.2
      (h.trans (CubeGrid.cubeOf_centre (g := S.cells i hi) _).symm))
  · exact hW _ hb2 (CubeGrid.mem_sites.2
      (h.trans (CubeGrid.cubeOf_centre (g := S.cells i hi) _).symm))

open Blocks in
/-- A site in the blocks of a bond of `T^{(i)}` lies within the `ℓ^∞`-distance
`(L^i - 1) / 2 + L^i` of the centre of either end. -/
theorem dinf_centre_le_of_mem_bondCells {i : ℕ} {hi : i ≤ S.k}
    {b : Fin 4 × Site (S.cellNum i)} {x : Site S.size} (hx : x ∈ S.bondCells hi b)
    {y : Site (S.cellNum i)} (hy : y = b.2 ∨ y = b.2 + unit _ b.1) :
    dinf x ((S.cells i hi).centre y) ≤ (S.L ^ i - 1) / 2 + S.L ^ i := by
  refine (CubeGrid.dinf_centre_le (r := 1) fun σ ↦ ?_).trans_eq (by rw [mul_one]; rfl)
  have key : ∀ u v : Site (S.cellNum i), (u = b.2 ∨ u = b.2 + unit _ b.1) →
      (v = b.2 ∨ v = b.2 + unit _ b.1) → cd (u σ - v σ) ≤ 1 := by
    rintro u v (rfl | rfl) (rfl | rfl)
    · simp [cd_zero]
    · rw [Pi.add_apply, sub_add_cancel_left, cd_neg]
      exact cd_unit_apply_le _ _ _
    · rw [Pi.add_apply, add_sub_cancel_left]
      exact cd_unit_apply_le _ _ _
    · simp [cd_zero]
  exact key _ _ (mem_bondCells.1 hx) hy

/-- The lattices `T^{(i)}`, `i ≤ k`, have at least two points per side: `2L + 2 ≤ L ℓ_𝕋/a_i`. -/
theorem two_mul_L_add_two_le {i : ℕ} (hi : i ≤ S.k) :
    2 * S.L + 2 ≤ S.L * S.cellNum i := by
  have hp : S.L ≤ S.L ^ (S.mT + S.k - i) :=
    Nat.le_self_pow (by have := S.one_le_mT; omega) _
  have h3 := S.three_le_L
  unfold Scales.cellNum
  nlinarith

/-- `a L ≤ R L^e` for `a ≤ R` and `e ≥ 1`: the conditions `2L ≤ RM` and `4L ≤ RM` on a sequence
of domains with the block size `M = L^e`.  The block sizes of the Core are powers `L^e` with
`e ≥ 1`; for the minimal sequences `M_c ≥ L R₂ M₁ ≥ L` (`eq:layer-condition`). -/
theorem mul_L_le_mul_pow {a R e : ℕ} (haR : a ≤ R) (he : 0 < e) : a * S.L ≤ R * S.L ^ e :=
  Nat.mul_le_mul haR (Nat.le_self_pow he.ne' _)

/-- `2L ≤ L²`: the Core's condition `M₁ ≥ L²` (`def:support`) gives `M₁ ≥ 2L`. -/
theorem two_mul_L_le_sq : 2 * S.L ≤ S.L ^ 2 := by
  have := S.three_le_L
  nlinarith

/-- The positive bonds `(μ, y)` of `T^{(j)}`, from `y` to `y + e_μ`, with an end in a set `Ω` of
fine sites, the points of `T^{(j)}` being the centres of their cells.  For the domain `Ω_n` of a
label these are the bonds on which the block field `V_n` is a field of the label (Core,
`def:density`(iv)); for a union of cells, an end lies in `Ω` iff its cell does
(`Scales.mem_bondsMeeting_iff_sites`). -/
def bondsMeeting (j : ℕ) (hj : j ≤ S.k) (Ω : Finset (Site S.size)) :
    Finset (Fin 4 × Site (S.cellNum j)) :=
  univ.filter fun b ↦
    (S.cells j hj).centre b.2 ∈ Ω ∨ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ Ω

variable {S}

theorem mem_bondsMeeting {j : ℕ} {hj : j ≤ S.k} {Ω : Finset (Site S.size)}
    {b : Fin 4 × Site (S.cellNum j)} :
    b ∈ S.bondsMeeting j hj Ω ↔
      (S.cells j hj).centre b.2 ∈ Ω ∨ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ Ω := by
  simp [bondsMeeting]

/-- For a union `Ω` of cells of `T^{(j)}`, a bond meets `Ω` iff the cell of one of its ends lies
in `Ω`. -/
theorem mem_bondsMeeting_iff_sites {j : ℕ} {hj : j ≤ S.k} {Ω : Finset (Site S.size)}
    (hΩ : (S.cells j hj).IsUnion Ω) {b : Fin 4 × Site (S.cellNum j)} :
    b ∈ S.bondsMeeting j hj Ω ↔
      (S.cells j hj).sites b.2 ⊆ Ω ∨ (S.cells j hj).sites (b.2 + unit _ b.1) ⊆ Ω := by
  exact mem_bondsMeeting.trans (or_congr (hΩ.centre_mem_iff _) (hΩ.centre_mem_iff _))

theorem bondsMeeting_mono {j : ℕ} {hj : j ≤ S.k} {Ω Ω' : Finset (Site S.size)} (h : Ω ⊆ Ω') :
    S.bondsMeeting j hj Ω ⊆ S.bondsMeeting j hj Ω' := fun _ hb ↦
  mem_bondsMeeting.2 ((mem_bondsMeeting.1 hb).imp (@h _) (@h _))

/-- A bond meets a union iff it meets one of the two sets. -/
theorem bondsMeeting_union {j : ℕ} {hj : j ≤ S.k} (Ω Ω' : Finset (Site S.size)) :
    S.bondsMeeting j hj (Ω ∪ Ω') = S.bondsMeeting j hj Ω ∪ S.bondsMeeting j hj Ω' := by
  ext b
  simp only [mem_union, mem_bondsMeeting]
  tauto

@[simp]
theorem bondsMeeting_univ {j : ℕ} {hj : j ≤ S.k} : S.bondsMeeting j hj univ = univ := by
  ext; simp [bondsMeeting]

variable (S) in
/-- The positive bonds `(μ, y)` of `T^{(j)}` with both ends in a set `Λ` of fine sites, the points
of `T^{(j)}` being the centres of their cells: the bonds of `Λ^{(j)}_b` (Core,
`def:unit-form`(iii)).  It is `bondsIn` of the points of `T^{(j)}` in `Λ`
(`Scales.bondsWithin_eq_bondsIn`). -/
def bondsWithin (j : ℕ) (hj : j ≤ S.k) (Λ : Finset (Site S.size)) :
    Finset (Fin 4 × Site (S.cellNum j)) :=
  univ.filter fun b ↦
    (S.cells j hj).centre b.2 ∈ Λ ∧ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ Λ

theorem mem_bondsWithin {j : ℕ} {hj : j ≤ S.k} {Λ : Finset (Site S.size)}
    {b : Fin 4 × Site (S.cellNum j)} :
    b ∈ S.bondsWithin j hj Λ ↔
      (S.cells j hj).centre b.2 ∈ Λ ∧ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ Λ := by
  simp [bondsWithin]

/-- **All the bonds lie within the whole torus.** -/
@[simp]
theorem bondsWithin_univ (j : ℕ) (hj : j ≤ S.k) : S.bondsWithin j hj univ = univ := by
  ext
  simp [mem_bondsWithin]

theorem bondsWithin_mono {j : ℕ} {hj : j ≤ S.k} {Λ Λ' : Finset (Site S.size)} (h : Λ ⊆ Λ') :
    S.bondsWithin j hj Λ ⊆ S.bondsWithin j hj Λ' := fun _ hb ↦
  mem_bondsWithin.2 ((mem_bondsWithin.1 hb).imp (@h _) (@h _))

/-- A bond with both ends in `Λ` has an end in `Λ`. -/
theorem bondsWithin_subset_bondsMeeting {j : ℕ} {hj : j ≤ S.k} (Λ : Finset (Site S.size)) :
    S.bondsWithin j hj Λ ⊆ S.bondsMeeting j hj Λ := fun _ hb ↦
  mem_bondsMeeting.2 (Or.inl (mem_bondsWithin.1 hb).1)

@[simp]
theorem bondsMeeting_empty {j : ℕ} {hj : j ≤ S.k} : S.bondsMeeting j hj ∅ = ∅ := by
  ext; simp [bondsMeeting]

variable (S)

end Scales


/-! ### Bonds and plaquettes of the layers -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- The positive bonds `(μ, y)`, from `y` to `y + e_μ`, of the layer `Γ_j`: the bonds of `T^{(j)}`
with an end in `Ω_j` and no end in `Ω_{j+1}` (Core, the remark after `def:sequence`). -/
def layerBonds (j : ℕ) (hj : j ≤ S.k) : Finset (Fin 4 × Site (S.cellNum j)) :=
  univ.filter fun b ↦
    ((S.cells j hj).centre b.2 ∈ D.Ω j ∨ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j) ∧
      (S.cells j hj).centre b.2 ∉ D.Ω (j + 1) ∧
      (S.cells j hj).centre (b.2 + unit _ b.1) ∉ D.Ω (j + 1)

theorem mem_layerBonds {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)} :
    b ∈ D.layerBonds j hj ↔
      ((S.cells j hj).centre b.2 ∈ D.Ω j ∨ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j) ∧
        (S.cells j hj).centre b.2 ∉ D.Ω (j + 1) ∧
        (S.cells j hj).centre (b.2 + unit _ b.1) ∉ D.Ω (j + 1) := by
  simp [layerBonds]

/-- The bonds of the layer `Γ_j` are the bonds meeting `Ω_j` which do not meet `Ω_{j+1}`. -/
theorem layerBonds_eq_sdiff (j : ℕ) (hj : j ≤ S.k) :
    D.layerBonds j hj = S.bondsMeeting j hj (D.Ω j) \ S.bondsMeeting j hj (D.Ω (j + 1)) := by
  ext b
  simp [mem_layerBonds, Scales.mem_bondsMeeting, not_or]

/-- The corners `y`, `y + e_μ`, `y + e_ν`, `y + e_μ + e_ν` of the plaquette `p_{μν}(y)` of
`T^{(j)}`, as fine sites. -/
def plaqCornerSites (j : ℕ) (hj : j ≤ S.k) (p : Site (S.cellNum j) × Fin 4 × Fin 4) :
    Finset (Site S.size) :=
  {(S.cells j hj).centre p.1, (S.cells j hj).centre (p.1 + unit _ p.2.1),
    (S.cells j hj).centre (p.1 + unit _ p.2.2),
    (S.cells j hj).centre (p.1 + unit _ p.2.1 + unit _ p.2.2)}

/-- The positive plaquettes `p_{μν}(y)`, `μ < ν`, of the data of the layer `Γ_j`: the plaquettes
of `T^{(j)}` with a corner in `Ω_j` and no corner in `Ω_{j+1}` (Core, `def:regular-data`). -/
def layerPlaquettes (j : ℕ) (hj : j ≤ S.k) : Finset (Site (S.cellNum j) × Fin 4 × Fin 4) :=
  univ.filter fun p ↦ p.2.1 < p.2.2 ∧ (∃ x ∈ plaqCornerSites j hj p, x ∈ D.Ω j) ∧
    ∀ x ∈ plaqCornerSites j hj p, x ∉ D.Ω (j + 1)

theorem mem_layerPlaquettes {j : ℕ} {hj : j ≤ S.k} {p : Site (S.cellNum j) × Fin 4 × Fin 4} :
    p ∈ D.layerPlaquettes j hj ↔ p.2.1 < p.2.2 ∧ (∃ x ∈ plaqCornerSites j hj p, x ∈ D.Ω j) ∧
      ∀ x ∈ plaqCornerSites j hj p, x ∉ D.Ω (j + 1) := by
  simp [layerPlaquettes]

/-- The plaquette `p_{μν}(y)` of `T^{(j)}`, of either orientation, is a *plaquette of the data*
of the layer `Γ_j`: it has a corner in `Ω_j` and no corner in `Ω_{j+1}` (Core,
`def:regular-data`).  The positive ones form `layerPlaquettes`. -/
def IsDataPlaquette (j : ℕ) (hj : j ≤ S.k) (p : Site (S.cellNum j) × Fin 4 × Fin 4) : Prop :=
  (∃ x ∈ plaqCornerSites j hj p, x ∈ D.Ω j) ∧ ∀ x ∈ plaqCornerSites j hj p, x ∉ D.Ω (j + 1)

theorem mem_layerPlaquettes_iff_isDataPlaquette {j : ℕ} {hj : j ≤ S.k}
    {p : Site (S.cellNum j) × Fin 4 × Fin 4} :
    p ∈ D.layerPlaquettes j hj ↔ p.2.1 < p.2.2 ∧ D.IsDataPlaquette j hj p :=
  D.mem_layerPlaquettes

/-- **Some layer has a plaquette of the data** (infrastructure, no label; Core,
`def:minimal-sequence`, `def:regular-fields`): the deepest nonempty domain `Ω_j` (`Ω_0 = 𝕋`,
`Ω_j = ∅` for `j > k`) is a union of cells of `T^{(j)}`, so it contains the centre `y` of a cell,
and the plaquette `p_{01}(y)` has a corner in `Ω_j` and none in `Ω_{j+1} = ∅`. -/
theorem exists_mem_layerPlaquettes : ∃ j, ∃ hj : j ≤ S.k, (D.layerPlaquettes j hj).Nonempty := by
  classical
  have hex : ∃ j, D.Ω (j + 1) = ∅ := ⟨S.k, D.Ω_eq_empty _ S.k.lt_succ_self⟩
  have hj₁ : D.Ω (Nat.find hex + 1) = ∅ := Nat.find_spec hex
  have hne : (D.Ω (Nat.find hex)).Nonempty := by
    rcases h : Nat.find hex with _ | i
    · rw [D.Ω_zero]
      exact univ_nonempty
    · exact nonempty_iff_ne_empty.2 (Nat.find_min hex (h ▸ i.lt_succ_self))
  have hjk : Nat.find hex ≤ S.k := by
    by_contra h
    rw [D.Ω_eq_empty _ (not_le.1 h)] at hne
    exact not_nonempty_empty hne
  obtain ⟨x, hx⟩ := hne
  have hy := ((D.isUnion_cells hjk).centre_mem_iff ((S.cells _ hjk).cubeOf x)).2
    (D.isUnion_cells hjk x hx)
  refine ⟨_, hjk, ((S.cells _ hjk).cubeOf x, 0, 1), D.mem_layerPlaquettes.2
    ⟨Fin.zero_lt_one, ⟨_, by simp [plaqCornerSites], hy⟩, fun z _ ↦ by simp [hj₁]⟩⟩

omit D in
/-- The plaquettes `p_{νμ}(y)` and `p_{μν}(y)` have the same corners. -/
theorem plaqCornerSites_swap (j : ℕ) (hj : j ≤ S.k) (y : Site (S.cellNum j)) (μ ν : Fin 4) :
    plaqCornerSites j hj (y, ν, μ) = plaqCornerSites j hj (y, μ, ν) := by
  have h : (S.cells j hj).centre (y + unit _ ν + unit _ μ) =
      (S.cells j hj).centre (y + unit _ μ + unit _ ν) :=
    congrArg (S.cells j hj).centre (add_right_comm y (unit (S.cellNum j) ν) (unit (S.cellNum j) μ))
  ext x
  simp only [plaqCornerSites, Finset.mem_insert, Finset.mem_singleton, h]
  tauto

theorem isDataPlaquette_swap {j : ℕ} {hj : j ≤ S.k} {y : Site (S.cellNum j)} {μ ν : Fin 4} :
    D.IsDataPlaquette j hj (y, ν, μ) ↔ D.IsDataPlaquette j hj (y, μ, ν) := by
  rw [IsDataPlaquette, IsDataPlaquette, plaqCornerSites_swap]

omit D in
/-- The corners of the plaquette `p_{μν}(y)` lie in `plaqCornerSites`, the last one in either
order of the two steps. -/
theorem centre_mem_plaqCornerSites {j : ℕ} (hj : j ≤ S.k) (y : Site (S.cellNum j))
    (μ ν : Fin 4) :
    (S.cells j hj).centre y ∈ plaqCornerSites j hj (y, μ, ν) ∧
      (S.cells j hj).centre (y + unit _ μ) ∈ plaqCornerSites j hj (y, μ, ν) ∧
      (S.cells j hj).centre (y + unit _ ν) ∈ plaqCornerSites j hj (y, μ, ν) ∧
      (S.cells j hj).centre (y + unit _ μ + unit _ ν) ∈ plaqCornerSites j hj (y, μ, ν) ∧
      (S.cells j hj).centre (y + unit _ ν + unit _ μ) ∈ plaqCornerSites j hj (y, μ, ν) := by
  refine ⟨by simp [plaqCornerSites], by simp [plaqCornerSites], by simp [plaqCornerSites],
    by simp [plaqCornerSites], ?_⟩
  rw [← plaqCornerSites_swap]
  simp [plaqCornerSites]

/-- A plaquette with all corners in `Ω_j \ Ω_{j+1}` is a plaquette of the data of `Γ_j`. -/
theorem isDataPlaquette_of_subset_sdiff {j : ℕ} {hj : j ≤ S.k}
    {p : Site (S.cellNum j) × Fin 4 × Fin 4} (hp : plaqCornerSites j hj p ⊆ D.Ω j \ D.Ω (j + 1)) :
    D.IsDataPlaquette j hj p :=
  ⟨⟨_, Finset.mem_insert_self _ _, (Finset.mem_sdiff.1 (hp (Finset.mem_insert_self _ _))).1⟩,
    fun _ hx ↦ (Finset.mem_sdiff.1 (hp hx)).2⟩

omit D in
/-- Two corners of a plaquette `p_{μν}(y)`, `μ ≠ ν`, of `T^{(j)}` touch: their coordinates differ by
at most `1`. -/
theorem touch_of_mem_plaqCornerSites {j : ℕ} {hj : j ≤ S.k} {y : Site (S.cellNum j)}
    {μ ν : Fin 4} (hμν : μ ≠ ν) {u v : Site (S.cellNum j)}
    (hu : (S.cells j hj).centre u ∈ plaqCornerSites j hj (y, μ, ν))
    (hv : (S.cells j hj).centre v ∈ plaqCornerSites j hj (y, μ, ν)) : Cubes.Touch u v := by
  simp only [plaqCornerSites, Finset.mem_insert, Finset.mem_singleton] at hu hv
  have hc : ∀ {a b : Site (S.cellNum j)}, (S.cells j hj).centre a = (S.cells j hj).centre b →
      a = b := fun h ↦ CubeGrid.centre_injective h
  exact touch_of_corners hμν (hu.imp hc (Or.imp hc (Or.imp hc hc)))
    (hv.imp hc (Or.imp hc (Or.imp hc hc)))

/-- The bonds of the layer `Γ₀` are the bonds of the fine lattice with no end in `Ω₁`. -/
theorem mem_layerBonds_zero {b : Fin 4 × Site (S.cellNum 0)} :
    b ∈ D.layerBonds 0 (Nat.zero_le _) ↔
      (S.cells 0 (Nat.zero_le _)).centre b.2 ∉ D.Ω 1 ∧
        (S.cells 0 (Nat.zero_le _)).centre (b.2 + unit _ b.1) ∉ D.Ω 1 := by
  simp [mem_layerBonds, D.Ω_zero]

/-- **The blocks of a bond meeting `Ω_i` lie in the next finer domain** (Core,
`lem:layer-bonds`(i), for a sequence of domains with `RM ≥ 2L`): the blocks `B^i(c₋) ∪ B^i(c₊)`
of a bond `c` of `T^{(i)}` with an end in `Ω_i` lie in `Ω_{i-1}` (with `Ω_{-1} = Ω₀ = 𝕋`).  The
blocks are within the distance `3L^i/2` of that end, less than the distance `R M a_{i-1}` of `Ω_i`
from the complement of `Ω_{i-1}` (`eq:separation`).  The bonds of the layer `Γ_i`
(`bondCells_subset_Ω_pred`) and the bonds of `𝖼(𝒪)` of a step are such bonds.  Upstream
counterpart: `CoreLean.RetainedUnit.blocks_near_Ω` (`RetainedUnitLinearisingStep.lean`, (S2) of
`prop:unit-linearising`(iv)), for upstream's sequences `SeqDom`, under the same `2L ≤ RM`. -/
theorem bondCells_subset_Ω_pred_of_mem_bondsMeeting (hRM : 2 * S.L ≤ R * S.L ^ e) {i : ℕ}
    (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ S.bondsMeeting i hi (D.Ω i)) :
    S.bondCells hi b ⊆ D.Ω (i - 1) := by
  intro x hx
  obtain _ | m := i
  · rw [D.Ω_zero]; exact mem_univ x
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.add_sub_cancel, D.Ω_zero]; exact mem_univ x
  rw [Nat.add_sub_cancel]
  by_contra hxΩ
  obtain ⟨y, hy, hyΩ⟩ : ∃ y : Site (S.cellNum (m + 1)), (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
      (S.cells (m + 1) hi).centre y ∈ D.Ω (m + 1) := by
    rcases Scales.mem_bondsMeeting.1 hb with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  have hsep := D.sep m hm (by omega) x (mem_compl.2 hxΩ) _ hyΩ
  have hdist := S.dinf_centre_le_of_mem_bondCells hx hy
  have hLm : 2 * S.L ^ (m + 1) ≤ R * S.L ^ e * S.L ^ m := by
    calc 2 * S.L ^ (m + 1) = 2 * S.L * S.L ^ m := by ring
      _ ≤ R * S.L ^ e * S.L ^ m := Nat.mul_le_mul_right _ hRM
  omega

/-- **The blocks of a bond of a layer lie in the next finer domain** (Core, `lem:layer-bonds`(ii),
for a sequence of domains with `RM ≥ 2L`): the blocks `B^i(c₋) ∪ B^i(c₊)` of a bond `c` of the
layer `Γ_i` lie in `Ω_{i-1}` (with `Ω_{-1} = Ω₀ = 𝕋`): an end of `c` lies in `Ω_i`
(`bondCells_subset_Ω_pred_of_mem_bondsMeeting`; this is `lem:layer-bonds`(i)).  Upstream
counterparts: `CoreLean.Lattices.SeqDom.layer_bonds_ii` and `layer_bonds_i` (`LayerBonds2.lean`,
`LayerBonds.lean`, in the continuum model), and `CoreLean.SFBounds.Xc_scale` and
`CoreLean.SFIMSBounds.box_scale_low` (on the lattice `Blocks.DomSeq`). -/
theorem bondCells_subset_Ω_pred (hRM : 2 * S.L ≤ R * S.L ^ e) {i : ℕ} (hi : i ≤ S.k)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D.layerBonds i hi) :
    S.bondCells hi b ⊆ D.Ω (i - 1) :=
  D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi
    (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1)

open Blocks in
/-- **A site next to a cell of `Ω_{i+1}` lies in `Ω_i`** (Core, a case of `lem:layer-bonds`(i),
for a sequence of domains with `RM ≥ 2L`): if the cell of `T^{(i+1)}` of a fine site `x` touches
a cell `q` whose centre lies in `Ω_{i+1}`, then `x` lies in `Ω_i`.  The site lies within the
distance `(L^{i+1} - 1)/2 + L^{i+1} < 2 L^{i+1} ≤ R M a_i` of the centre of `q`, less than the
distance of `Ω_{i+1}` from the complement of `Ω_i` (`eq:separation`). -/
theorem mem_Ω_of_touch (hRM : 2 * S.L ≤ R * S.L ^ e) {i : ℕ} (hi : i + 1 ≤ S.k)
    {q : Site (S.cellNum (i + 1))} (hq : (S.cells (i + 1) hi).centre q ∈ D.Ω (i + 1))
    {x : Site S.size} (hx : Cubes.Touch ((S.cells (i + 1) hi).cubeOf x) q) : x ∈ D.Ω i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [D.Ω_zero]; exact mem_univ x
  by_contra hxΩ
  have hsep := D.sep i hi0 (by omega) x (mem_compl.2 hxΩ) _ hq
  have hdist : dinf x ((S.cells (i + 1) hi).centre q) ≤
      (S.L ^ (i + 1) - 1) / 2 + S.L ^ (i + 1) :=
    (CubeGrid.dinf_centre_le (r := 1) (Cubes.near_iff.1 hx)).trans_eq (by rw [mul_one]; rfl)
  have hLm : 2 * S.L ^ (i + 1) ≤ R * S.L ^ e * S.L ^ i := by
    calc 2 * S.L ^ (i + 1) = 2 * S.L * S.L ^ i := by ring
      _ ≤ R * S.L ^ e * S.L ^ i := Nat.mul_le_mul_right _ hRM
  omega

open Blocks in
/-- **The blocks of a bond next to `Ω_{i+1}` with no end in it lie in `Ω_i \ Ω_{i+1}`** (Core, the
remark after `def:regular-data`, for a sequence of domains with `RM ≥ 2L`): if no end of a bond `c`
of `T^{(i+1)}` lies in `Ω_{i+1}`, and both ends touch a point `q` of `T^{(i+1)}` whose centre lies
in `Ω_{i+1}` (as for a bond with no end in `Ω_{i+1}` of a plaquette of the data of `Γ_{i+1}`),
then the blocks `B^{i+1}(c₋) ∪ B^{i+1}(c₊)` lie in `Ω_i \ Ω_{i+1}`: the bonds of `T^{(i)}` in them
are bonds of the layer `Γ_i`. -/
theorem bondCells_subset_sdiff (hRM : 2 * S.L ≤ R * S.L ^ e) {i : ℕ} (hi : i + 1 ≤ S.k)
    {b : Fin 4 × Site (S.cellNum (i + 1))} (hb₁ : (S.cells (i + 1) hi).centre b.2 ∉ D.Ω (i + 1))
    (hb₂ : (S.cells (i + 1) hi).centre (b.2 + unit _ b.1) ∉ D.Ω (i + 1))
    {q : Site (S.cellNum (i + 1))} (hq : (S.cells (i + 1) hi).centre q ∈ D.Ω (i + 1))
    (hq₁ : Cubes.Touch b.2 q) (hq₂ : Cubes.Touch (b.2 + unit _ b.1) q) :
    S.bondCells hi b ⊆ D.Ω i \ D.Ω (i + 1) := by
  intro x hx
  have hU := D.isUnion_cells hi
  rcases Scales.mem_bondCells.1 hx with h | h
  · refine mem_sdiff.2 ⟨D.mem_Ω_of_touch hRM hi hq (h ▸ hq₁), fun hxΩ ↦ hb₁ ?_⟩
    exact hU x hxΩ (CubeGrid.mem_sites.2 ((CubeGrid.cubeOf_centre _).trans h.symm))
  · refine mem_sdiff.2 ⟨D.mem_Ω_of_touch hRM hi hq (h ▸ hq₂), fun hxΩ ↦ hb₂ ?_⟩
    exact hU x hxΩ (CubeGrid.mem_sites.2 ((CubeGrid.cubeOf_centre _).trans h.symm))

variable {D} in
/-- A bond of a layer of order `i > j` does not exist when `Ω_{j+1} = ∅`. -/
theorem notMem_layerBonds_of_lt {j : ℕ} (hΩ : D.Ω (j + 1) = ∅) {i : ℕ}
    (hi : i ≤ S.k) (hji : j < i) (b : Fin 4 × Site (S.cellNum i)) : b ∉ D.layerBonds i hi :=
  fun hb ↦ by
    have hsub : D.Ω i ⊆ ∅ := hΩ ▸ D.Ω_anti hji
    rcases (D.mem_layerBonds.1 hb).1 with h | h
    · exact Finset.notMem_empty _ (hsub h)
    · exact Finset.notMem_empty _ (hsub h)

/-! ### Sets which contain the blocks of the bonds of the layers they read -/

/-- **`W` contains the blocks of the bonds of the layers with both ends in `W`** (Core, the remark
after `def:support`): for every bond `c` of a layer `Γ_i` with both ends in `W`, the
blocks `B^i(c₋) ∪ B^i(c₊)` (`CoreLean.WilsonLoop.Scales.bondCells`) lie in `W`.  By the locality
of the average (`lem:average`(ii)), `M^i(U)(c)` is then determined by the field on the bonds of
`W`, and the constraints of `𝔙_W(V)` (`def:support`(ii)) read only the field on `W`.
Upstream's parallel, for its `SupportCollar`, is
`CoreLean.RetainedVariational.support_row_inside` (`RetainedSupportGeometry.lean`).

This is what the problem on `W` uses of `W`.  It holds for a union of cells of `T^{(j)}` with
`Ω_{j+1} = ∅` (`containsLayerBlocks_of_isUnion`: the torus, the supports of the cubes), for every
set with the collar of the width `2 a₁` about `Ω₁` (`HasCollar`), if `2L ≤ RM`
(`HasCollar.containsLayerBlocks`), and so for the supports of `def:support` with `R₂ M₁ ≥ 2`
(`CoreLean.WilsonLoop.DomainSeq.Support.containsLayerBlocks`). -/
def ContainsLayerBlocks (W : Finset (Site S.size)) : Prop :=
  ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W →
    (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W → S.bondCells hi b ⊆ W

/-- **`W` has the collar of the width `2 a₁` about `Ω₁`** (Core, `def:support` and the remark
after it): `W` contains the fine sites within the `ℓ^∞`-distance `2 a₁ = 2L a₀` of the sites of
`Ω₁`.  A support of `def:support` with `R₂ M₁ ≥ 2` has it
(`CoreLean.WilsonLoop.DomainSeq.Support.hasCollar`), and it is upstream's `SupportCollar` of the
transported set (`CoreLean.WilsonLoop.DomainSeq.supportCollar_iff`).  It is what the problem on
`W` asks of `W`: with `2L ≤ RM`, `W` contains the blocks of the bonds of the layers which it reads
(`HasCollar.containsLayerBlocks`). -/
def HasCollar (W : Finset (Site S.size)) : Prop :=
  ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ 2 * S.L → x ∈ W

variable {D}

/-- The torus has the collar. -/
theorem hasCollar_univ : D.HasCollar univ := fun _ _ _ _ ↦ mem_univ _

namespace HasCollar

variable {W W' : Finset (Site S.size)}

/-- A larger set has the collar. -/
theorem mono (h : D.HasCollar W) (hW : W ⊆ W') : D.HasCollar W' :=
  fun x y hy hxy ↦ hW (h x y hy hxy)

/-- A set with the collar about `Ω₁` has the collar about every smaller first domain. -/
theorem of_Ω_one_subset {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} {D' : DomainSeq S e' he' R'}
    (h : D.HasCollar W) (hΩ : D'.Ω 1 ⊆ D.Ω 1) : D'.HasCollar W :=
  fun x y hy hxy ↦ h x y (hΩ hy) hxy

/-- `Ω₁` lies in a set with the collar. -/
theorem Ω_one_subset (h : D.HasCollar W) : D.Ω 1 ⊆ W :=
  fun y hy ↦ h y y hy (by rw [Blocks.dinf_self]; exact Nat.zero_le _)

end HasCollar

/-- **A union of cells of `T^{(j)}` contains the blocks of the bonds of the layers**, if
`Ω_{j+1} = ∅`: the layers of the orders `i ≤ j` are the only ones with bonds, and a union of
cells of `T^{(j)}` is a union of cells of `T^{(i)}`. -/
theorem containsLayerBlocks_of_isUnion {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) (hΩ : D.Ω (j + 1) = ∅) : D.ContainsLayerBlocks W :=
  fun i hi b hb hb1 hb2 ↦
    have hij : i ≤ j := not_lt.1 fun h ↦ D.notMem_layerBonds_of_lt hΩ hi h b hb
    S.bondCells_subset hi (hW.of_dvd (Scales.grid_side_dvd _ _ hij)) hb1 hb2

/-- **The blocks of a bond meeting a domain lie in the `2 a₁`-neighbourhood of `Ω₁`** (Core, the
remark after `def:support`), for a sequence with `2L ≤ RM`: if `W` contains the fine sites within
the distance `2 a₁` of `Ω₁`, then the blocks `B^i(c₋) ∪ B^i(c₊)` of a bond `c` of `T^{(i)}` with an
end in `Ω_j`, `1 ≤ j`, `i ≤ j`, lie in `W`.  For `i ≤ 1` they lie within `(L^i - 1)/2 + L^i ≤ 2L`
of that end, which is in `Ω₁`; for `i ≥ 2` they lie in `Ω_{i-1} ⊂ Ω₁`
(`bondCells_subset_Ω_pred_of_mem_bondsMeeting`).  The bonds of the layers `Γ_i`, `i ≥ 1`, and the
bonds of `T^{(n)}` and `T^{(n+1)}` of a step to `Ω_{n+1}` are such bonds. -/
theorem HasCollar.bondCells_subset {W : Finset (Site S.size)} (hW : D.HasCollar W)
    (hRM : 2 * S.L ≤ R * S.L ^ e) {i j : ℕ} (hi : i ≤ S.k)
    (hj : 1 ≤ j) (hij : i ≤ j) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ S.bondsMeeting i hi (D.Ω j)) : S.bondCells hi b ⊆ W := by
  intro x hx
  rcases le_or_gt i 1 with hi1 | hi1
  · obtain ⟨y, hy, hyΩ⟩ : ∃ y : Site (S.cellNum i), (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
        (S.cells i hi).centre y ∈ D.Ω j := by
      rcases Scales.mem_bondsMeeting.1 hb with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, h⟩
    refine hW x _ (D.Ω_anti hj hyΩ) ((S.dinf_centre_le_of_mem_bondCells hx hy).trans ?_)
    have : S.L ^ i ≤ S.L := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi1 with rfl | rfl
      · simp only [pow_zero]; exact S.L_pos
      · simp
    omega
  · have hx' : x ∈ D.Ω (i - 1) := D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi
      (Scales.bondsMeeting_mono (D.Ω_anti hij) hb) hx
    exact hW x x (D.Ω_anti (by omega) hx') (by rw [Blocks.dinf_self]; exact Nat.zero_le _)

/-- **A set which contains the `2 a₁`-neighbourhood of `Ω₁` contains the blocks of the bonds of
the layers** (Core, the remark after `def:support`), for a sequence with `2L ≤ RM`.  The blocks of
a bond of `Γ₀` are its ends; those of a bond of `Γ₁` lie within `3 a₁ / 2` of its end in `Ω₁`;
those of a bond of `Γ_i`, `i ≥ 2`, lie in `Ω_{i-1} ⊂ Ω₁`
(`CoreLean.WilsonLoop.DomainSeq.bondCells_subset_Ω_pred`).  Upstream's parallel is
`CoreLean.RetainedVariational.support_row_inside` (`RetainedSupportGeometry.lean`), for the rows
`SFBounds.Xc` of the retained bonds of a set with its `SupportCollar`. -/
theorem HasCollar.containsLayerBlocks {W : Finset (Site S.size)} (hW : D.HasCollar W)
    (hRM : 2 * S.L ≤ R * S.L ^ e) : D.ContainsLayerBlocks W := by
  intro i hi b hb hb1 hb2
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact S.bondCells_subset hi (CubeGrid.isUnion_of_side_eq_one (by simp) W) hb1 hb2
  · exact hW.bondCells_subset hRM hi hi0 le_rfl
      (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1)

@[deprecated "Use `DomainSeq.HasCollar.bondCells_subset`." (since := "2026-12-23")]
theorem bondCells_subset_of_mem_of_dinf_le (hRM : 2 * S.L ≤ R * S.L ^ e)
    {W : Finset (Site S.size)}
    (hW : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ 2 * S.L → x ∈ W) {i j : ℕ} (hi : i ≤ S.k)
    (hj : 1 ≤ j) (hij : i ≤ j) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ S.bondsMeeting i hi (D.Ω j)) : S.bondCells hi b ⊆ W :=
  HasCollar.bondCells_subset (D := D) hW hRM hi hj hij hb

@[deprecated "Use `DomainSeq.HasCollar.containsLayerBlocks`." (since := "2026-12-23")]
theorem containsLayerBlocks_of_mem_of_dinf_le (hRM : 2 * S.L ≤ R * S.L ^ e)
    {W : Finset (Site S.size)}
    (hW : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ 2 * S.L → x ∈ W) : D.ContainsLayerBlocks W :=
  HasCollar.containsLayerBlocks (D := D) hW hRM

end DomainSeq

/-! ### The cubes of a grid far from the complement of a set -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

open Classical in
/-- The cubes of the grid which lie in `X` at an `ℓ^∞`-distance of at least `d` from the
complement of `X` (in units of the fine spacing; the distance of closed unions of cells,
`CoreLean.WilsonLoop.DistGE`). -/
noncomputable def deepCubes (X : Finset (Site n)) (d : ℕ) : Finset g.Idx :=
  univ.filter fun c ↦ g.sites c ⊆ X ∧ DistGE d Xᶜ (g.sites c)

/-- The union of the cubes of the grid which lie in `X` at an `ℓ^∞`-distance of at least `d` from
the complement of `X`, as a set of sites. -/
noncomputable def deep (X : Finset (Site n)) (d : ℕ) : Finset (Site n) :=
  g.unionSites (g.deepCubes X d)

variable {g}

theorem mem_deepCubes {X : Finset (Site n)} {d : ℕ} {c : g.Idx} :
    c ∈ g.deepCubes X d ↔ g.sites c ⊆ X ∧ DistGE d Xᶜ (g.sites c) := by
  simp [deepCubes]

theorem deep_subset (X : Finset (Site n)) (d : ℕ) : g.deep X d ⊆ X := fun x hx ↦
  (mem_deepCubes.1 (mem_unionSites.1 hx)).1 (mem_sites_cubeOf x)

theorem isUnion_deep (X : Finset (Site n)) (d : ℕ) : g.IsUnion (g.deep X d) :=
  isUnion_unionSites _

/-- The union of the deep cubes has the distance `d` from the complement of the set. -/
theorem distGE_deep (X : Finset (Site n)) (d : ℕ) : DistGE d Xᶜ (g.deep X d) :=
  fun x hx y hy ↦ (mem_deepCubes.1 (mem_unionSites.1 hy)).2 x hx y (mem_sites_cubeOf y)

theorem deep_mono {X Y : Finset (Site n)} (h : X ⊆ Y) (d : ℕ) : g.deep X d ⊆ g.deep Y d :=
  fun x hx ↦ by
    obtain ⟨h1, h2⟩ := mem_deepCubes.1 (mem_unionSites.1 hx)
    exact mem_unionSites.2 (mem_deepCubes.2
      ⟨h1.trans h, h2.mono le_rfl (compl_subset_compl.2 h) Subset.rfl⟩)

/-- **The deep cubes of a union of cubes lie a side away from its complement** (Core, the remark
after `def:minimal-sequence`): for a union `X` of cubes of the grid and `d ≥ 1`, a cube in `X` at
the distance `d` from `Xᶜ` has all the cubes which touch it in `X`, so that the deep cubes lie at
the distance `s`, the side of the grid, from `Xᶜ`. -/
theorem distGE_side_deep {X : Finset (Site n)} (hX : g.IsUnion X) {d : ℕ} (hd : 0 < d) :
    DistGE g.side Xᶜ (g.deep X d) := by
  intro x hx y hy
  have hdist := (mem_deepCubes.1 (mem_unionSites.1 hy)).2
  by_contra hlt
  have htouch : Cubes.Touch (g.cubeOf x) (g.cubeOf y) := by
    by_contra hn
    refine hlt ?_
    simpa using distGE_unionSites (r := 1) (X := {g.cubeOf x}) (Y := {g.cubeOf y})
      (fun c hc c' hc' ↦ by rwa [mem_singleton.1 hc, mem_singleton.1 hc'])
      x (mem_unionSites.2 (mem_singleton_self _)) y (mem_unionSites.2 (mem_singleton_self _))
  obtain ⟨x', hx', y', hy', hxy⟩ := exists_dinf_le_one_of_touch htouch
  have := hdist x' (hX.compl x hx hx') y' hy'
  omega

open Blocks in
/-- **The deep points lie in deep cubes**: if `A` is at the distance `D > 0` from `Xᶜ` and
`d + s ≤ D + 1`, `s` the side of the grid, then the cubes of the points of `A` lie in `X` at the
distance `d` from `Xᶜ`: their points are within `s - 1` of a point of `A`. -/
theorem subset_deep_of_distGE {X A : Finset (Site n)} {d D : ℕ} (hd : d + g.side ≤ D + 1)
    (hD : 0 < D) (h : DistGE D Xᶜ A) : A ⊆ g.deep X d := by
  intro x hx
  have key : ∀ z ∈ Xᶜ, ∀ y ∈ g.sites (g.cubeOf x), d + 1 ≤ dinf z y := fun z hz y hy ↦ by
    have h1 := h z hz x hx
    have h2 := dinf_le_side_sub_one_of_mem_sites hy (mem_sites_cubeOf (g := g) x)
    have h3 := dinf_triangle z y x
    have := g.side_pos
    omega
  refine mem_unionSites.2 (mem_deepCubes.2 ⟨fun y hy ↦ ?_, fun z hz y hy ↦ ?_⟩)
  · by_contra hyX
    have := key y (mem_compl.2 hyX) y hy
    rw [dinf_self] at this
    omega
  · have := key z hz y hy
    omega

end CubeGrid

/-! ### The minimal sequence of a set (`def:minimal-sequence`) -/

section MinimalSequence

variable (S : Scales) (eMc : ℕ) (M₁ : ℕ) (X : Finset (Site S.size))

/-- The domains `Ω_m(X)` of `def:minimal-sequence` for all `m`, before the truncation at the
order: `Ω₀(X) = 𝕋`, `Ω₁(X)` the union of the cubes of `π^{M_c}_1` in `X` at the distance `M₁` from
`Xᶜ`, and `Ω_{m+1}(X)` the union of the cubes of `π^{M_c}_{m+1}` in `Ω_m(X)` at a distance greater
than `27 M_c L^m` from its complement (all in units of `a₀`).  Where the grid `π^{M_c}_m` does not
fit into the torus the set is empty. -/
noncomputable def minimalDomain : ℕ → Finset (Site S.size)
  | 0 => univ
  | 1 => if h : eMc + 1 ≤ S.mT + S.k then (S.grid (eMc + 1) h).deep X M₁ else ∅
  | m + 2 => if h : eMc + (m + 2) ≤ S.mT + S.k then
      (S.grid (eMc + (m + 2)) h).deep (minimalDomain (m + 1)) (27 * S.L ^ eMc * S.L ^ (m + 1) + 1)
    else ∅

variable {S eMc M₁ X}

theorem minimalDomain_succ_subset (m : ℕ) :
    minimalDomain S eMc M₁ X (m + 1) ⊆ minimalDomain S eMc M₁ X m := by
  rcases m with _ | m
  · exact subset_univ _
  · simp only [minimalDomain]
    split_ifs
    · exact CubeGrid.deep_subset _ _
    · exact empty_subset _

theorem isUnion_minimalDomain {m : ℕ} (hm : eMc + m ≤ S.mT + S.k) :
    (S.grid (eMc + m) hm).IsUnion (minimalDomain S eMc M₁ X m) := by
  rcases m with _ | _ | m
  · exact CubeGrid.isUnion_univ
  · simp only [minimalDomain, hm, ↓reduceDIte]
    exact CubeGrid.isUnion_deep _ _
  · simp only [minimalDomain, hm, ↓reduceDIte]
    exact CubeGrid.isUnion_deep _ _

variable {Y : Finset (Site S.size)}

/-- `Ω₀(X)` is the torus. -/
@[simp]
theorem minimalDomain_zero : minimalDomain S eMc M₁ X 0 = univ :=
  rfl

/-- `Ω₁(X)` is the union of the cubes of `π^{M_c}_1` in `X` at the distance `M₁` from `Xᶜ`. -/
theorem minimalDomain_one (h : eMc + 1 ≤ S.mT + S.k) :
    minimalDomain S eMc M₁ X 1 = (S.grid (eMc + 1) h).deep X M₁ := by
  simp [minimalDomain, h]

/-- `Ω_{m+2}(X)` is the union of the cubes of `π^{M_c}_{m+2}` in `Ω_{m+1}(X)` at a distance
greater than `27 M_c a_{m+1}` from its complement. -/
theorem minimalDomain_add_two {m : ℕ} (h : eMc + (m + 2) ≤ S.mT + S.k) :
    minimalDomain S eMc M₁ X (m + 2) = (S.grid (eMc + (m + 2)) h).deep
      (minimalDomain S eMc M₁ X (m + 1)) (27 * S.L ^ eMc * S.L ^ (m + 1) + 1) := by
  simp only [minimalDomain, h, ↓reduceDIte]

/-- Where the grid `π^{M_c}_m` does not fit into the torus, `Ω_m(X)` is empty. -/
theorem minimalDomain_of_lt {m : ℕ} (hm : 0 < m) (h : S.mT + S.k < eMc + m) :
    minimalDomain S eMc M₁ X m = ∅ := by
  obtain _ | _ | m := m
  · omega
  · simp [minimalDomain, show ¬eMc + 1 ≤ S.mT + S.k by omega]
  · simp only [minimalDomain, show ¬eMc + (m + 2) ≤ S.mT + S.k by omega, ↓reduceDIte]

/-- The domains of the minimal sequence decrease. -/
theorem minimalDomain_anti : Antitone (minimalDomain S eMc M₁ X) :=
  antitone_nat_of_succ_le minimalDomain_succ_subset

/-- The domains `Ω_m(X)`, `m ≥ 1`, lie in `X`. -/
theorem minimalDomain_subset {m : ℕ} (hm : 1 ≤ m) : minimalDomain S eMc M₁ X m ⊆ X := by
  refine (minimalDomain_anti hm).trans ?_
  by_cases h : eMc + 1 ≤ S.mT + S.k
  · rw [minimalDomain_one h]
    exact CubeGrid.deep_subset _ _
  · rw [minimalDomain_of_lt one_pos (by omega)]
    exact empty_subset _

/-- The domains of the minimal sequence increase with the set. -/
theorem minimalDomain_mono (hXY : X ⊆ Y) (m : ℕ) :
    minimalDomain S eMc M₁ X m ⊆ minimalDomain S eMc M₁ Y m := by
  induction m with
  | zero => exact subset_univ _
  | succ m ih =>
    by_cases h : eMc + (m + 1) ≤ S.mT + S.k
    · obtain _ | m := m
      · rw [minimalDomain_one h, minimalDomain_one h]
        exact CubeGrid.deep_mono hXY _
      · rw [minimalDomain_add_two h, minimalDomain_add_two h]
        exact CubeGrid.deep_mono ih _
    · rw [minimalDomain_of_lt (Nat.succ_pos m) (by omega)]
      exact empty_subset _

variable (S eMc M₁ X)

/-- The domains of the minimal sequence of the order `n` of `X` (`def:minimal-sequence`):
`Ω_m(X)` for `m ≤ n` and `∅` for `m > n`. -/
noncomputable def minimalΩ (n m : ℕ) : Finset (Site S.size) :=
  if m ≤ n then minimalDomain S eMc M₁ X m else ∅

/-- The minimal sequence of the order `n ≤ k` of a set `X` of fine sites
(`def:minimal-sequence`): the sequence of domains `𝕋 ⊃ Ω₁(X) ⊃ ⋯ ⊃ Ω_n(X) ⊃ ∅ ⊃ ⋯` with the block
size `M_c = L^{eMc}` and the separation `27`.  The Core takes `X` a union of cubes of
`π^{M_c}_j`, `n ≤ j`; the definition does not need it. -/
noncomputable def minimalSeq (heMc : eMc ≤ S.mT) (n : ℕ) (hn : n ≤ S.k) :
    DomainSeq S eMc heMc 27 where
  Ω := minimalΩ S eMc M₁ X n
  Ω_zero := by simp [minimalΩ, minimalDomain]
  Ω_succ_subset j := by
    unfold minimalΩ
    split_ifs with h1 h2
    · exact minimalDomain_succ_subset j
    · omega
    · exact empty_subset _
    · exact empty_subset _
  Ω_eq_empty j hj := by
    unfold minimalΩ
    simp only [show ¬j ≤ n by omega, ↓reduceIte]
  isUnion j hj := by
    unfold minimalΩ
    split_ifs
    · exact isUnion_minimalDomain _
    · exact CubeGrid.isUnion_empty
  sep j hj hjk := by
    unfold minimalΩ
    by_cases h2 : j + 1 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hg : eMc + (m + 2) ≤ S.mT + S.k := by omega
      simp only [h2, show m + 1 ≤ n by omega, ↓reduceIte, minimalDomain, hg, ↓reduceDIte]
      exact CubeGrid.distGE_deep _ _
    · simp only [h2, ↓reduceIte]
      exact fun _ _ _ hy ↦ absurd hy (notMem_empty _)

variable {S eMc M₁ X}

/-- Up to the order, the domains of the minimal sequence are the domains `Ω_m(X)`. -/
theorem minimalΩ_of_le {n m : ℕ} (h : m ≤ n) :
    minimalΩ S eMc M₁ X n m = minimalDomain S eMc M₁ X m := by
  simp [minimalΩ, h]

/-- Above the order, the domains of the minimal sequence are empty. -/
theorem minimalΩ_of_lt {n m : ℕ} (h : n < m) : minimalΩ S eMc M₁ X n m = ∅ := by
  simp [minimalΩ, Nat.not_le.2 h]

theorem minimalSeq_Ω {heMc : eMc ≤ S.mT} {n : ℕ} {hn : n ≤ S.k} (m : ℕ) :
    (minimalSeq S eMc M₁ X heMc n hn).Ω m = minimalΩ S eMc M₁ X n m := rfl

/-- Up to the order, the domains of the minimal sequence are the domains `Ω_m(X)`. -/
theorem minimalSeq_Ω_of_le {heMc : eMc ≤ S.mT} {n : ℕ} {hn : n ≤ S.k} {m : ℕ} (h : m ≤ n) :
    (minimalSeq S eMc M₁ X heMc n hn).Ω m = minimalDomain S eMc M₁ X m :=
  minimalΩ_of_le h

/-- For `n ≥ 1`, `Ω₁(X)` is the union of the cubes of `π^{M_c}_1` which lie in `X` at the
distance `M₁` from `Xᶜ`. -/
theorem minimalSeq_Ω_one {heMc : eMc ≤ S.mT} {n : ℕ} {hn : n ≤ S.k} (h1 : 1 ≤ n) :
    (minimalSeq S eMc M₁ X heMc n hn).Ω 1 =
      (S.grid (eMc + 1) (by omega)).deep X M₁ := by
  rw [minimalSeq_Ω_of_le h1, minimalDomain_one]

/-- For `n = 0`, the minimal sequence has the single domain `Ω₀ = X`, and `Ω₁ = ∅`. -/
@[simp]
theorem minimalSeq_zero_Ω_one {heMc : eMc ≤ S.mT} {hn : 0 ≤ S.k} :
    (minimalSeq S eMc M₁ X heMc 0 hn).Ω 1 = ∅ := by
  rw [minimalSeq_Ω, minimalΩ_of_lt zero_lt_one]

/-- `Ω₁(X)` lies in `X`. -/
theorem minimalSeq_Ω_one_subset {heMc : eMc ≤ S.mT} {n : ℕ} {hn : n ≤ S.k} :
    (minimalSeq S eMc M₁ X heMc n hn).Ω 1 ⊆ X := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · simp
  · rw [minimalSeq_Ω_one h1]
    exact CubeGrid.deep_subset _ _

/-- `Ω₁(X)` has the `ℓ^∞`-distance `M₁ a₀` from the complement of `X`, so that `X` contains every
point within `M₁ a₀` of `Ω₁(X)` (the support `X` of the minimal sequence, `def:minimal-sequence`;
compare `def:support`). -/
theorem distGE_minimalSeq_Ω_one {heMc : eMc ≤ S.mT} {n : ℕ} {hn : n ≤ S.k} :
    DistGE M₁ Xᶜ ((minimalSeq S eMc M₁ X heMc n hn).Ω 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · simp
  · rw [minimalSeq_Ω_one h1]
    exact CubeGrid.distGE_deep _ _

/-- `X` contains every fine site within the `ℓ^∞`-distance `M₁ a₀` of `Ω₁(X)`
(`def:minimal-sequence`; compare `def:support`: a support "contains every point at an
`ℓ^∞`-distance of at most `M₁ a₀` from `Ω₁`").  For `M₁ ≥ 2L` this is upstream's collar
(`CoreLean.WilsonLoop.minimalSeq_supportCollar`). -/
theorem mem_of_mem_minimalSeq_Ω_one_of_dinf_le {heMc : eMc ≤ S.mT} {n : ℕ} {hn : n ≤ S.k}
    {x y : Site S.size} (hy : y ∈ (minimalSeq S eMc M₁ X heMc n hn).Ω 1)
    (hxy : Blocks.dinf x y ≤ M₁) : x ∈ X := by
  by_contra hx
  exact distGE_minimalSeq_Ω_one.notMem_of_dinf_le hy
    (fun h ↦ mem_compl.1 h (minimalSeq_Ω_one_subset hy)) hxy (mem_compl.2 hx)

end MinimalSequence

end WilsonLoop

end CoreLean
