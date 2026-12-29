module

public import CoreLean.WilsonLoop.Core.GaugeFixingLink
public import CoreLean.WilsonLoop.Core.MeanTransportDilation
public import CoreLean.WilsonLoop.Core.RetainedTransportRule
public import CoreLean.WilsonLoop.Core.StepWeights
public import CoreLean.WilsonLoop.Core.UnitGaugeFixing

/-!
# The mean transports of `T^{(n)}` are the transports of the blocks of the unit lattice

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) writes the transports of a field `V` of
`T^{(n)}` in two ways.  The gauge-fixing function `𝐆(𝖯, V)` (`eq:gauge-fixing-function`) reads,
at every point `x ≠ y` of the block of order one `B¹(y)` of a point `y ∈ 𝖯 ⊂ T^{(n+1)}`, the
transport `V(y, x)` from the centre of the block to `x`; the form of the unit lattice
(`def:unit-form`, `eq:unit-gauge-fixing`) reads the same transports with `T^{(n)}` seen as the
unit lattice of `T^{(n+1)}`, the point `y` being the site `L y` and `x` a point of the box of
half-side `(L - 1)/2` about it.  In Lean the first are `Scales.meanTrans` (the mean transport of
`def:group-mean`(ii) from `Scales.blockCentre`, with the points of the block as upstream's
`Pts ((L - 1) / 2)`, `Scales.blockPt`) and the second `unitTransport` (from `scaleSite L y`, with
the points as `blockPts L = Pts (L / 2)`); this file identifies them.

## Main definitions

* `CoreLean.WilsonLoop.Scales.blockPoint hn y x`: the point of `T^{(n)}` at the offsets of the
  point `x : blockPts L` of the block of the unit lattice from the centre of the block of order one
  of `y ∈ T^{(n+1)}`.

## Main statements

* `Scales.parent_blockPoint`, `Scales.blockCentre_blockPoint`, `Scales.axialOffset_blockPoint`:
  `blockPoint y x` lies in the block of order one of `y`, at the offsets of `x` from its centre;
  `Scales.blockCentre_blockPoint_eq_iff`: it is the centre iff `x` is the centre.
* `Scales.blockPoint_inj`, `Scales.exists_blockPoint_parent_eq`: `(y, x) ↦ blockPoint y x` is a
  bijection onto `T^{(n)}`, inverse to `z ↦ (parent z, offsets of z)`.
* `Scales.sum_offCentrePoints_blockPoint`: **a sum over the points `𝖯'` of the blocks of `𝖯` but their
  centres is a sum over the pairs `(y, x)`, `y ∈ 𝖯`, `x ∈ B¹(y) \ {y}`** of `eq:unit-gauge-fixing`.
* `Scales.meanTrans_cast_blockPoint`: **the mean transport `V(y, x)` of a configuration of
  `T^{(n)}` is the transport `unitTransport L V y x` of the unit lattice**;
  `Scales.meanDomain_cast_blockPoint_iff`: the domains of the mean agree.

## Implementation notes

* The two readings of the points of a block differ in the half-side, `(L - 1)/2` against `L / 2`:
  equal numbers for the odd `L` of the scales (`Scales.L_div_two`), not the same type.  The
  points are compared through their offsets (`CoreLean.RelativeAverage.trans_congr_offP`).

## References

* Core, `def:group-mean`(ii), `eq:gauge-fixing-function`, `lem:gauge-fixing`, `def:unit-form`(i),
  `eq:unit-gauge-fixing`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open BlockPaths LatticePaths

variable {N : ℕ}

namespace Scales

variable {S : Scales}

/-- The offsets of a point of a block of the unit lattice are at most `(L - 1) / 2`. -/
theorem natAbs_offP_le (S : Scales) (x : blockPts S.L) (μ : Fin 4) :
    (offP (S.L / 2) x μ).natAbs ≤ (S.L - 1) / 2 := by
  have := offP_inM (S.L / 2) x μ
  have : S.L / 2 = (S.L - 1) / 2 := S.L_div_two
  omega

variable {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **The point `x` of the block of order one of `y`**: the point of `T^{(n)}` at the offsets
`offP x ∈ [-(L - 1)/2, (L - 1)/2]⁴` of the point `x` of the block of the unit lattice
(`blockPts L`) from the centre `L y` of the block of order one of `y ∈ T^{(n+1)}`
(`Scales.centreChild`).  The pairs `(y, x)` index the points of `T^{(n)}`
(`Scales.blockPoint_inj`, `Scales.exists_blockPoint_parent_eq`). -/
def blockPoint (y : (S.cells (n + 1) hn).Idx) (x : blockPts S.L) : Site (S.cellNum n) :=
  ofs (S.centreChild n hn y) (offP (S.L / 2) x)

variable {hn}

/-- `blockPoint y x` lies in the block of order one of `y`. -/
@[simp]
theorem parent_blockPoint (y : (S.cells (n + 1) hn).Idx) (x : blockPts S.L) :
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (S.blockPoint hn y x) = y := by
  have h := S.parent_ofs_blockCentre hn (z := S.centreChild n hn y) (S.natAbs_offP_le x)
  rwa [S.blockCentre_centreChild hn y, parent_centreChild] at h

/-- The centre of the block of order one of `blockPoint y x` is that of `y`. -/
@[simp]
theorem blockCentre_blockPoint (y : (S.cells (n + 1) hn).Idx) (x : blockPts S.L) :
    S.blockCentre n hn (S.blockPoint hn y x) = S.centreChild n hn y := by
  rw [blockCentre_eq_centreChild, parent_blockPoint]

/-- The offsets of `blockPoint y x` from the centre of its block are those of `x`. -/
@[simp]
theorem axialOffset_blockPoint (y : (S.cells (n + 1) hn).Idx) (x : blockPts S.L) :
    S.axialOffset hn (S.blockPoint hn y x) = offP (S.L / 2) x := by
  have h := S.axialOffset_ofs_blockCentre hn (z := S.centreChild n hn y) (S.natAbs_offP_le x)
  rwa [S.blockCentre_centreChild hn y] at h

/-- **`blockPoint y x` is the centre of its block iff `x` is the centre**: its offsets vanish. -/
theorem blockCentre_blockPoint_eq_iff {y : (S.cells (n + 1) hn).Idx} {x : blockPts S.L} :
    S.blockCentre n hn (S.blockPoint hn y x) = S.blockPoint hn y x ↔ offP (S.L / 2) x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← axialOffset_blockPoint (hn := hn) y x]
    funext μ
    simp [axialOffset, h]
  · rw [blockCentre_blockPoint, blockPoint, h]
    funext μ
    simp [ofs]

/-- **`blockPoint y x` is not the centre of its block iff `x ∈ B¹(y) \ {y}`.** -/
theorem blockCentre_blockPoint_ne_iff {y : (S.cells (n + 1) hn).Idx} {x : blockPts S.L} :
    S.blockCentre n hn (S.blockPoint hn y x) ≠ S.blockPoint hn y x ↔
      x ∈ blockPtsNonCentre S.L := by
  rw [Ne, blockCentre_blockPoint_eq_iff, mem_blockPtsNonCentre]

/-- The offsets of the point of the block of `blockPoint y x` are those of `x`. -/
@[simp]
theorem offP_blockPt_blockPoint (y : (S.cells (n + 1) hn).Idx) (x : blockPts S.L) :
    offP _ (S.blockPt hn (S.blockPoint hn y x)) = offP (S.L / 2) x := by
  rw [offP_blockPt, axialOffset_blockPoint]

/-- **The pairs `(y, x)` index the points of `T^{(n)}`**: `blockPoint` is injective. -/
theorem blockPoint_inj {y y' : (S.cells (n + 1) hn).Idx} {x x' : blockPts S.L} :
    S.blockPoint hn y x = S.blockPoint hn y' x' ↔ y = y' ∧ x = x' := by
  refine ⟨fun h ↦ ⟨?_, offP_inj _ ?_⟩, fun h ↦ by rw [h.1, h.2]⟩
  · rw [← parent_blockPoint (hn := hn) y x, h, parent_blockPoint]
  · rw [← axialOffset_blockPoint (hn := hn) y x, h, axialOffset_blockPoint]

/-- **Every point of `T^{(n)}` is a point `blockPoint y x`**, with `y` its parent and `x` at its
offsets from the centre of its block. -/
theorem exists_blockPoint_parent_eq (z : Site (S.cellNum n)) :
    ∃ x : blockPts S.L,
      S.blockPoint hn (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) x = z := by
  obtain ⟨x, hx⟩ := offP_surj (S.L / 2) (v := S.axialOffset hn z) fun μ ↦ by
    have := S.natAbs_axialOffset_le hn z μ
    have : S.L / 2 = (S.L - 1) / 2 := S.L_div_two
    omega
  refine ⟨x, ?_⟩
  rw [blockPoint, hx, ← blockCentre_eq_centreChild, ofs_axialOffset]

/-- **The sum over the points `𝖯'` of the blocks of `𝖯` but their centres** (Core,
`lem:gauge-fixing`, `eq:gauge-fixing-function`) **is the sum over the pairs `(y, x)`** of
`eq:unit-gauge-fixing`, `y ∈ 𝖯` and `x ∈ B¹(y) \ {y}` (`blockPtsNonCentre`). -/
theorem sum_offCentrePoints_blockPoint {M : Type*} [AddCommMonoid M] (P : Finset (S.cells (n + 1) hn).Idx)
    (f : Site (S.cellNum n) → M) :
    ∑ z ∈ S.offCentrePoints n hn P, f z =
      ∑ y ∈ P, ∑ x ∈ blockPtsNonCentre S.L, f (S.blockPoint hn y x) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ S.blockPoint hn p.1 p.2) (fun p hp ↦ ?_)
    (fun p _ q _ h ↦ Prod.ext_iff.2 (blockPoint_inj.1 h)) (fun z hz ↦ ?_) fun _ _ ↦ rfl
  · obtain ⟨hy, hx⟩ := Finset.mem_product.1 hp
    exact mem_offCentrePoints.2 ⟨by rwa [parent_blockPoint], blockCentre_blockPoint_ne_iff.2 hx⟩
  · obtain ⟨hP, hne⟩ := mem_offCentrePoints.1 hz
    obtain ⟨x, hx⟩ := exists_blockPoint_parent_eq (hn := hn) z
    rw [← hx] at hne
    exact ⟨(_, x), Finset.mem_product.2 ⟨hP, blockCentre_blockPoint_ne_iff.1 hne⟩, hx⟩

/-! ### The transports -/

/-- **The mean transport of `T^{(n)}` is the transport of the unit lattice** (Core,
`def:group-mean`(ii), `def:unit-form`(i)): for a configuration `U` of the unit lattice of
`T^{(n+1)}`, read on `T^{(n)}` along `L · cellNum (n + 1) = cellNum n`, the mean transport
`U(y, x)` from the centre of the block of order one of `y` to its point `blockPoint y x` is
`unitTransport L U y x`.  Both are upstream's `RelativeAverage.trans` from `L y`, at points of the
same offsets. -/
theorem meanTrans_cast_blockPoint (U : Config N (S.L * S.cellNum (n + 1)))
    (y : (S.cells (n + 1) hn).Idx) (x : blockPts S.L) :
    S.meanTrans hn (U.cast (S.L_mul_cellNum_succ (by omega))) (S.blockPoint hn y x) =
      unitTransport S.L U y x := by
  rw [meanTrans, blockCentre_blockPoint, centreChild_eq_cast_scaleSite,
    RelativeAverage.trans_cast]
  exact RelativeAverage.trans_congr_offP _ _ S.L_div_two.symm
    (offP_blockPt_blockPoint y x)

/-- **The domains of the mean agree** (Core, `def:group-mean`(i)): the configuration `U` of the
unit lattice, read on `T^{(n)}`, lies in the domain of the mean of radius `ρ` at `blockPoint y x`
iff the paths of `𝐆(L y, x)` of the unit lattice do (`RelativeAverage.MeanDomainAt`). -/
theorem meanDomain_cast_blockPoint_iff (ρ : ℝ) (U : Config N (S.L * S.cellNum (n + 1)))
    (y : (S.cells (n + 1) hn).Idx) (x : blockPts S.L) :
    S.MeanDomain hn ρ (U.cast (S.L_mul_cellNum_succ (by omega))) (S.blockPoint hn y x) ↔
      RelativeAverage.MeanDomainAt U (scaleSite S.L y) (S.L / 2) x ρ := by
  rw [MeanDomain, blockCentre_blockPoint, centreChild_eq_cast_scaleSite,
    RelativeAverage.meanDomainAt_cast_iff]
  exact RelativeAverage.meanDomainAt_congr_offP _ _ S.L_div_two.symm
    (offP_blockPt_blockPoint y x) ρ

end Scales

end CoreLean.WilsonLoop
