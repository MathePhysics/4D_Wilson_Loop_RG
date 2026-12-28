module

public import CoreLean.WilsonLoop.Core.AverageDomain
public import CoreLean.WilsonLoop.Core.AxialSmallness
public import CoreLean.WilsonLoop.Core.FieldAverageDomain
public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.ParentGrid
public import CoreLean.WilsonLoop.Lattice.BondEnds
public import CoreLean.WilsonLoop.Lattice.ConfigCastSupport

/-!
# The two blocks of a bond of `T^{(n+1)}`, and upstream's coordinates on them

Core `lem:axial-smallness` and `lem:block-bond-comparison` (`Continuum Limit
Drafts/BALABAN_CORE.tex`) bound a field of `T^{(n)}` on the two blocks of order one
`B¹(c) = B¹(c₋) ∪ B¹(c₊)` of a bond `c` of `T^{(n+1)}`.  This file provides those blocks in the
notions of this library (`Scales.blockPts`, `Scales.bondPts`) and the dictionary to upstream's
periodic lattice in the coordinates of the offsets from the centre of the first block
(`RetainedAxialSmallness.twoBlocks`), on which upstream's lattice estimates are stated: the two
blocks are upstream's box, and the average `stepAverage` at the bond is upstream's
`RelativeAverage.avgM` with the series of the logarithm.  The lemmas themselves are in
`Core/AxialSmallnessOp.lean` (one block) and `Core/AxialSmallnessBetweenOp.lean` (two blocks).

## Main statements

* `CoreLean.RelativeAverage.avgM_cast`: upstream's average does not see the transport of the
  lattice along an equality of sizes.
* `CoreLean.WilsonLoop.Scales.centreChild_add_unit`: the centre of the block of the second end of
  a bond of `T^{(n+1)}` is the centre of the first shifted by `L e_μ`.
* `CoreLean.WilsonLoop.Scales.blockPts`: the block of order one `B¹(y)` of a point of
  `T^{(n+1)}`, with `CoreLean.WilsonLoop.Scales.mem_blockPts` and
  `CoreLean.WilsonLoop.Scales.regB_blockCentre_subset_blockPts`.
* `CoreLean.WilsonLoop.Scales.bondPts`: the points of `T^{(n)}` in the two blocks of order one of
  a bond of `T^{(n+1)}`, with `CoreLean.WilsonLoop.Scales.mem_bondPts` and
  `CoreLean.WilsonLoop.Scales.bondPts_eq_union`, `B¹(c) = B¹(c₋) ∪ B¹(c₊)`.
* `CoreLean.WilsonLoop.Scales.parent_add_unit_eq_or_of_mem_bondPts`: a bond of `T^{(n)}` with both
  ends in `B¹(c)` lies in one block or runs from the block of `c₋` to that of `c₊` along `c`.
* `CoreLean.WilsonLoop.Scales.mem_twoBlocks_centreChild_iff`: **upstream's two blocks of a bond
  are the two blocks of order one of its ends.**
* `CoreLean.WilsonLoop.Scales.coe_stepAverage_eq_avgM_centreChild`: at small plaquettes in the two
  blocks of a bond, the average `stepAverage` at the bond is upstream's `avgM` at the centre of the
  first block.

## Implementation notes

* **The two blocks** are the set `Scales.bondPts`, the points of `T^{(i)}` in `Scales.bondCells`;
  the hypotheses and the conclusions of the lemmas on them are stated on it.
* **The average.**  `stepAverage` has the logarithm of the group and upstream's `avgM` the series;
  they agree at a bond when the loops of the average are near `1`
  (`Scales.coe_stepAverage_eq_avgM_centreChild`).
* **Homes.**  `Scales.centreChild_add_unit` belongs to `Core/AxialGauge.lean`,
  `RelativeAverage.avgM_cast` to `Core/MultiscaleBridge.lean`, `Scales.bondPts` next to
  `Scales.bondCells` (`Core/MinimalSequence.lean`), and `Scales.blockPts` next to `Scales.EqOnBlock`
  (`Core/AxialGauge.lean`); they are here because those files have many dependents.

## References

* Core, `def:bonds`, `def:average`, `def:block-paths`, `lem:axial-smallness`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths LatticeKappa BlockPaths BlockHolonomies RelativeAverage

namespace RelativeAverage

/-- **Upstream's average does not see the transport of the lattice** along an equality of
sizes. -/
theorem avgM_cast {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n') (V : Config N n) (y : Site n')
    (μ : Fin 4) (h : ℕ) : avgM (V.cast e) y μ h = avgM V (y.cast e.symm) μ h := by
  subst e
  rfl

end RelativeAverage

namespace WilsonLoop

open CubeGrid

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

variable (S) in
/-- **The block of order one** `B¹(y)` of a point `y` of `T^{(n+1)}` (Core, `def:bonds`): the
points of `T^{(n)}` whose parent is `y`, as a set of points of `T^{(n)}`
(`CubeGrid.children`). -/
def blockPts (y : Site (S.cellNum (n + 1))) : Finset (Site (S.cellNum n)) :=
  children (S.cells n (by omega)) (S.cells (n + 1) hn) y

variable {hn} in
@[simp]
theorem mem_blockPts {y : Site (S.cellNum (n + 1))} {z : Site (S.cellNum n)} :
    z ∈ S.blockPts hn y ↔ parent (S.cells n (by omega)) (S.cells (n + 1) hn) z = y :=
  mem_children

/-- **Upstream's block of the centre of a block of order one lies in the block**: the sites at the
offsets at most `(L - 1)/2` from the centre of the block of order one of `z` lie in that block. -/
theorem regB_blockCentre_subset_blockPts (z : Site (S.cellNum n)) :
    RegB (S.blockCentre n hn z) ((S.L - 1) / 2) ⊆
      (S.blockPts hn (parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) :
        Set (Site (S.cellNum n))) :=
  fun _ hw ↦ mem_blockPts.2 (S.parent_eq_of_mem_regB_blockCentre hn hw)

variable (S) in
/-- **The two blocks of order one of a bond** (Core, `def:bonds`, `B¹(c)`): the points of `T^{(n)}`
in the blocks of order one of the two ends `c₋`, `c₊` of a bond `c` of `T^{(n+1)}`, that is, the
points of `T^{(n)}` in the set `B^{n+1}(c)` of sites of `T_η` (`Scales.bondCells`). -/
def bondPts (c : Fin 4 × Site (S.cellNum (n + 1))) : Finset (Site (S.cellNum n)) :=
  (S.cells n (by omega)).pointsIn (S.bondCells hn c)

variable {hn} in
/-- A point of `T^{(n)}` lies in the two blocks of a bond iff its point of `T^{(n+1)}` is an end of
the bond. -/
theorem mem_bondPts {c : Fin 4 × Site (S.cellNum (n + 1))} {z : Site (S.cellNum n)} :
    z ∈ S.bondPts hn c ↔
      parent (S.cells n (by omega)) (S.cells (n + 1) hn) z = c.2 ∨
      parent (S.cells n (by omega)) (S.cells (n + 1) hn) z =
        c.2 + unit (S.cellNum (n + 1)) c.1 := by
  have h := CubeGrid.cubeOf_centre_eq_parent
    (S.cells_side_dvd_cells (Nat.le_of_succ_le hn) hn n.le_succ) z
  exact mem_pointsIn.trans (mem_bondCells.trans
    (or_congr ⟨h.symm.trans, h.trans⟩ ⟨h.symm.trans, h.trans⟩))

/-- **The two blocks of a bond are the blocks of its ends**: `B¹(c) = B¹(c₋) ∪ B¹(c₊)`. -/
theorem bondPts_eq_union (c : Fin 4 × Site (S.cellNum (n + 1))) :
    S.bondPts hn c = S.blockPts hn c.2 ∪ S.blockPts hn (c.2 + unit _ c.1) := by
  ext z
  rw [Finset.mem_union, mem_bondPts, mem_blockPts, mem_blockPts]

variable {hn} in
/-- **The block of an end of a bond lies in the two blocks of the bond**: `B¹(c₋)` and `B¹(c₊)`
are contained in `B¹(c)`. -/
theorem blockPts_subset_bondPts {c : Fin 4 × Site (S.cellNum (n + 1))}
    {y : Site (S.cellNum (n + 1))} (hy : y = c.2 ∨ y = c.2 + unit _ c.1) :
    S.blockPts hn y ⊆ S.bondPts hn c := by
  rw [bondPts_eq_union]
  rcases hy with rfl | rfl
  exacts [Finset.subset_union_left, Finset.subset_union_right]

/-- **The bonds of the two blocks of a coarse bond** (Core, `def:bonds`, `B¹_c`): a bond
`(x, x + e_μ)` of `T^{(n)}` with both ends in `B¹(c)`, `c = (ρ, c₋)` a bond of `T^{(n+1)}`, has
both ends in one block of order one, or runs from the block of `c₋` to that of `c₊ = c₋ + e_ρ`
in the direction `μ = ρ`: a step `e_μ` moves the parent by `0` or `e_μ`
(`CubeGrid.parent_add_unit`), and a bond of `T^{(n+1)}`, which has at least three points on a
side, is determined by its ends (`bond_eq_of_ends_eq`). -/
theorem parent_add_unit_eq_or_of_mem_bondPts {c : Fin 4 × Site (S.cellNum (n + 1))}
    {μ : Fin 4} {x : Site (S.cellNum n)} (hx : x ∈ S.bondPts hn c)
    (hx' : x + unit _ μ ∈ S.bondPts hn c) :
    parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ) =
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) x ∨
      μ = c.1 ∧ parent (S.cells n (by omega)) (S.cells (n + 1) hn) x = c.2 ∧
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ) =
          c.2 + unit _ c.1 := by
  have hdvd := S.cells_side_dvd_cells (Nat.le_of_succ_le hn) hn n.le_succ
  rcases CubeGrid.parent_add_unit hdvd x μ with h | h
  · exact .inl h
  have h' : (show Site (S.cellNum (n + 1)) from
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ)) =
      (show Site (S.cellNum (n + 1)) from
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) x) + unit (S.cellNum (n + 1)) μ := h
  have hb := bond_eq_of_ends_eq (S.three_le_cellNum_succ hn) (c := c)
    (c' := (μ, show Site (S.cellNum (n + 1)) from
      parent (S.cells n (by omega)) (S.cells (n + 1) hn) x))
    (mem_bondPts.1 hx) ((mem_bondPts.1 hx').imp h'.symm.trans h'.symm.trans)
  obtain ⟨rfl, h1⟩ := Prod.ext_iff.1 hb
  exact .inr ⟨rfl, h1, h'.trans (congrArg (· + unit (S.cellNum (n + 1)) c.1) h1)⟩

/-- **The centres of the two blocks of a bond of `T^{(n+1)}`**: the centre of the block of
`y + e_μ` is the centre of the block of `y` shifted by `L e_μ`. -/
theorem centreChild_add_unit (y : Site (S.cellNum (n + 1))) (μ : Fin 4) :
    S.centreChild n hn (y + unit (S.cellNum (n + 1)) μ) =
      ofs (S.centreChild n hn y) (Pi.single μ (S.L : ℤ)) := by
  refine (S.centreChild_eq_cast_scaleSite hn _).trans ?_
  rw [scaleSite_add_unit, Site.cast_ofs]
  exact congrArg (ofs · _) (S.centreChild_eq_cast_scaleSite hn y).symm

/-- **Upstream's two blocks of a bond are the two blocks of order one of its ends** (Core,
`def:bonds`, `B¹(c)`): a point of `T^{(n)}` lies in upstream's box
`RetainedAxialSmallness.twoBlocks` at the centre of the block of the point `y` of `T^{(n+1)}`, in
the direction `μ`, iff it lies in the two blocks of order one of the bond `(μ, y)`. -/
theorem mem_twoBlocks_centreChild_iff {μ : Fin 4} {y : Site (S.cellNum (n + 1))}
    {z : Site (S.cellNum n)} :
    z ∈ RetainedAxialSmallness.twoBlocks (S.centreChild n hn y) ((S.L - 1) / 2) μ ↔
      z ∈ S.bondPts hn (μ, y) := by
  have hL : 2 * ((S.L - 1) / 2) + 1 = S.L := S.L_eq_two_mul_blockRadius_add_one.symm
  refine Iff.trans ?_ mem_bondPts.symm
  dsimp only
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvμ := hv μ
    simp only [AxialReference.loB, AxialReference.hiB, ite_true] at hvμ
    by_cases hμ : v μ ≤ ((S.L - 1) / 2 : ℕ)
    · left
      rw [← S.blockCentre_centreChild hn y]
      refine (S.parent_ofs_blockCentre hn fun σ ↦ ?_).trans (S.parent_centreChild hn y)
      rcases eq_or_ne σ μ with rfl | hσ
      · omega
      · have := hv σ
        simp only [AxialReference.loB, AxialReference.hiB, ite_eq_right hσ] at this
        omega
    · right
      have e : ofs (S.centreChild n hn y) v =
          ofs (S.blockCentre n hn (S.centreChild n hn (y + unit (S.cellNum (n + 1)) μ)))
            (v - Pi.single μ (S.L : ℤ)) := by
        rw [S.blockCentre_centreChild, S.centreChild_add_unit, ofs_ofs, add_sub_cancel]
      rw [e]
      refine (S.parent_ofs_blockCentre hn fun σ ↦ ?_).trans (S.parent_centreChild hn _)
      rcases eq_or_ne σ μ with rfl | hσ
      · simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      · have := hv σ
        simp only [AxialReference.loB, AxialReference.hiB, ite_eq_right hσ] at this
        simp only [Pi.sub_apply, Pi.single_eq_of_ne hσ, sub_zero]
        omega
  · rintro (h | h)
    · have hz : z = ofs (S.centreChild n hn y) (S.axialOffset hn z) := by
        rw [← h, ← blockCentre_eq_centreChild, ofs_axialOffset]
      rw [hz]
      exact ⟨_, AxialReference.inBox_M (S.inM_axialOffset hn z), rfl⟩
    · have hz : z = ofs (S.centreChild n hn y)
          (Pi.single μ ((2 * ((S.L - 1) / 2) + 1 : ℕ) : ℤ) + S.axialOffset hn z) := by
        rw [hL, ← ofs_ofs, ← S.centreChild_add_unit, ← h, ← blockCentre_eq_centreChild,
          ofs_axialOffset]
      rw [hz]
      exact ⟨_, AxialReference.inBox_P (AxialReference.inP_shift (S.inM_axialOffset hn z)), rfl⟩

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The average at a bond is upstream's `avgM` at the centre of the first block** (Core,
`def:average`, the first branch of `eq:average`; `lem:average-domain`(i)): if the plaquettes of a
gauge field `V` of `T^{(n)}` with corners in the two blocks of a bond `(ρ, y)` of `T^{(n+1)}` are
at most `α` with `√N · 4L² α ≤ r_G`, the average `M(V)(ρ, y)` is upstream's average with the series
of the logarithm, at the centre of the block of `y`. -/
theorem coe_stepAverage_eq_avgM_centreChild (hr : G.IsLogRadius r)
    {V : GField G (S.cellNum n)} {α : ℝ} (hα : 0 ≤ α)
    (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * α) ≤ r) (ρ : Fin 4)
    (y : Site (S.cellNum (n + 1)))
    (hP : ∀ (z : Site (S.cellNum n)) (μ ν : Fin 4), plaqCorners z μ ν ⊆ S.bondPts hn (ρ, y) →
      (plaqDev V (z, μ, ν) : ℝ) ≤ α) :
    ((stepAverage S hr n hn V ρ y : G.carrier) : GLN) =
      avgM V.toConfig (S.centreChild n hn y) ρ ((S.L - 1) / 2) := by
  have hh : S.L / 2 = (S.L - 1) / 2 := S.L_div_two
  have hloops : (V.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig.AvgLoopsAt r S.L ρ y := by
    exact S.avgLoopsAt_of_plaqDev_le hn (S.isUnion_bondCells hn (ρ, y)) le_rfl hα hsmall ρ y
      (S.centre_mem_bondCells_left hn (ρ, y)) (S.centre_mem_bondCells_right hn (ρ, y))
      fun p hp ↦ hP p.1 p.2.1 p.2.2 fun w hw ↦
        mem_pointsIn.2 (hp (DomainSeq.centre_mem_plaqCornerSites_of_mem _ hw))
  calc ((stepAverage S hr n hn V ρ y : G.carrier) : GLN)
      = (stepAverage S hr n hn V).toConfig ρ y := rfl
    _ = (V.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig.blockAverage r S.L ρ y := by
      rw [toConfig_stepAverage]
    _ = avgM (V.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig (scaleSite S.L y) ρ
          (S.L / 2) := Config.blockAverage_eq_avgM S.odd_L hloops
    _ = avgM V.toConfig (S.centreChild n hn y) ρ ((S.L - 1) / 2) := by
      rw [GField.toConfig_cast, avgM_cast, hh]
      exact congrArg (fun x ↦ avgM V.toConfig x ρ ((S.L - 1) / 2))
        (S.centreChild_eq_cast_scaleSite hn y).symm

end Scales

end WilsonLoop

end CoreLean
