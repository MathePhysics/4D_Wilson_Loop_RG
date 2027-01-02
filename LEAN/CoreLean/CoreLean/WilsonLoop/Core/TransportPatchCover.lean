module

public import CoreLean.WilsonLoop.Core.RegularAverageSource
public import CoreLean.WilsonLoop.Core.ScalesShift
public import CoreLean.WilsonLoop.Core.TensorDivergenceDomain
import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
import CoreLean.WilsonLoop.Core.FirstRemainderLocal

/-!
# A fine grid cover of a tensor patch

## Main definitions

The patch is `CubeGrid.tensorPatch` and the collar is `plusCollar`. The cells in the
cover are the inner cells of the block preimage that touch the lifted cell.

## Main statements

* `CubeGrid.IsLift.tensorPatch_blockPreimage` identifies the patch on the lifted grid.
* `IsLocalShift.blockPreimage_eq_siteNbhd_blockCentres` describes the fine sites over
  a set of coarse sites by the distance to their block centres.
* `IsLocalShift.exists_cover_tensorPatch` covers the centres over `N(q)` by fine cells
  whose `5L + 3` neighbourhood lies in the six-block collar of the domain.

## Implementation notes

The lifted patch retains only the cells inside the lifted domain. A neighbour across
the boundary of the domain need not fit in the collar. All distances on the fine
lattice are in units of `a₋₁`.

## References

Supplement `lem:moved-image`, `eq:moved-image-coefficients`, `lem:tensor-divergence` (iii),
`def:regular-families` and Core `def:grids`, `def:localisation`.
-/

public section

namespace CoreLean

open Lattices SequenceAverages MultiscaleAverages PairTerms WilsonLoop

namespace WilsonLoop.CubeGrid.IsLift

/-- The patch of a lifted cell in the preimage of a domain is the full block preimage
of its patch (Supplement `lem:tensor-divergence` (iii), Core `def:localisation`).
The domain can be any set of sites. -/
theorem tensorPatch_blockPreimage {n m L : ℕ} [NeZero n] [NeZero m]
    {g : CubeGrid n} {d : CubeGrid m} (h : IsLift L g d) (Y : Finset (Site n)) (q : g.Idx) :
    d.tensorPatch (blockPreimage L m Y) (h.cubeEquiv q) =
      blockPreimage L m (g.tensorPatch Y q) := by
  have henlarge : Cubes.enlarge {h.cubeEquiv q} =
      (Cubes.enlarge {q}).map h.cubeEquiv.toEmbedding := by
    simpa only [Finset.map_singleton, Equiv.toEmbedding_apply] using
      Cubes.enlarge_map_castEquiv h.num_eq.symm {q}
  rw [tensorPatch, h.inner_blockPreimage, henlarge, ← Finset.map_inter,
    h.unionSites_map, tensorPatch]

end WilsonLoop.CubeGrid.IsLift

namespace Lattices.SeqDom.IsLocalShift

attribute [local instance] ChangeOfBase.neZero_hS ChangeOfBase.neZero_mT

variable {A : SeqDom} {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}

local notation "Fine" => SequenceAverages.N0
local notation "grid[" S "]" => ChangeOfBase.grid (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- Run B has `L` times as many sites per side as run A
(Supplement `def:two-local-sequences`). -/
theorem N0_fine_eq_mul (s : A.IsLocalShift) : Fine s.fine = A.L * Fine A := by
  rw [L_eq A]
  exact (ChangeOfBase.isShift_grid (hS A) A.mT A.k).size_eq

/-- The site of run B corresponding to a site of run A is the centre of its
side-`L` block (Supplement `def:two-local-sequences`, Core `def:grids`). -/
theorem fineBase_eq_centre (s : A.IsLocalShift) (y : Site (Fine A)) :
    s.fineBase y = (CubeGrid.ofMul A.L (Fine A) A.L_odd s.N0_fine_eq_mul.symm).centre y := by
  obtain ⟨x, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) y
  rw [fineBase_cast]
  funext μ
  change _ = (blockCtr A.L (x μ) : ZMod (Fine s.fine))
  rw [L_eq A]
  rfl

/-- The blocks over `Y` are exactly the sites within `(L - 1) / 2` fine steps of a
centre over `Y` (Core `def:grids`, Supplement `lem:moved-image`). -/
theorem blockPreimage_eq_siteNbhd_blockCentres (s : A.IsLocalShift) (Y : Finset (Site (Fine A))) :
    blockPreimage A.L (Fine s.fine) Y =
      siteNbhd (s.blockCentres Y) ((A.L - 1) / 2) := by
  let g := CubeGrid.ofMul A.L (Fine A) A.L_odd s.N0_fine_eq_mul.symm
  ext z
  rw [mem_blockPreimage, blockSite_eq_cubeOf A.L_odd s.N0_fine_eq_mul.symm]
  constructor
  · intro hz
    exact mem_siteNbhd.2 ⟨_, mem_blockCentres.2 ⟨_, hz, s.fineBase_eq_centre _⟩,
      g.dinf_centre_cubeOf_le z⟩
  · intro hz
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
    obtain ⟨y, hy, rfl⟩ := mem_blockCentres.1 hw
    rw [s.fineBase_eq_centre] at hzw
    have hzy : g.cubeOf z = y := by
      apply Cubes.near_zero.1
      apply CubeGrid.near_cubeOf_iff_dinf_centre_le.2
      rw [mul_zero, add_zero]
      exact hzw
    exact hzy.symm ▸ hy

/-- A neighbourhood of the blocks over any subset of the coarse sites of `X` lies in
the collar of `def:regular-families` if its radius plus the block radius is at most
six coarse steps (Supplement `lem:moved-image`). -/
theorem siteNbhd_blockPreimage_subset_plusCollar (s : A.IsLocalShift)
    {Y : Finset (Site (Fine A))} (hY : Y ⊆ finFine A X) {r : ℕ}
    (hr : (A.L - 1) / 2 + r ≤ 6 * A.L) :
    siteNbhd (blockPreimage A.L (Fine s.fine) Y) r ⊆ plusCollar s X := by
  rw [s.blockPreimage_eq_siteNbhd_blockCentres]
  exact (siteNbhd_siteNbhd_subset _ _ _).trans
    (siteNbhd_mono (Finset.image_mono s.fineBase hY) hr)

/-- **The patch for the gauge of Supplement `lem:moved-image`.** For every inner
scale-`j` cell, the block centres over its patch lie in a union of scale-`j + 1` cells
of run B that touch the lifted cell. The union has room for the
`5L + 3` fine steps used for `eq:moved-image-coefficients` inside the collar of
`def:regular-families`. No decomposition of `X` into cells is required. -/
theorem exists_cover_tensorPatch (s : A.IsLocalShift) (hL : 28 ≤ A.L)
    (hj : 1 ≤ j) (hk : j ≤ A.k)
    {q : (grid[A].cells j hk).Idx} (hq : q ∈ (grid[A].cells j hk).inner (finFine A X)) :
    ∃ (d : CubeGrid (Fine s.fine)) (Q : Finset d.Idx) (q' : d.Idx),
      d.side = A.L ^ (j + 1) ∧ 6 * d.side ≤ Fine s.fine ∧
      Q ⊆ Cubes.enlarge {q'} ∧ q' ∈ Q ∧ 5 * A.L + 3 ≤ d.side ∧
      s.blockCentres ((grid[A].cells j hk).tensorPatch (finFine A X) q) ⊆ d.unionSites Q ∧
      siteNbhd (d.unionSites Q) (5 * A.L + 3) ⊆ plusCollar s X := by
  let d : CubeGrid (Fine s.fine) := grid[s.fine].cells (j + 1) (Nat.succ_le_succ hk)
  have lift : CubeGrid.IsLift A.L (grid[A].cells j hk) d := by
    rw [L_eq A]
    exact (ChangeOfBase.isShift_grid (hS A) A.mT A.k).isLift_cells hk (Nat.succ_le_succ hk)
  let q' := lift.cubeEquiv q
  let Y := blockPreimage A.L (Fine s.fine) (finFine A X)
  let Q := d.inner Y ∩ Cubes.enlarge {q'}
  have hq' : q' ∈ d.inner Y := by
    have hi : d.inner Y = ((grid[A].cells j hk).inner (finFine A X)).map
        lift.cubeEquiv.toEmbedding := lift.inner_blockPreimage _
    rw [hi]
    exact Finset.mem_map.2 ⟨q, hq, rfl⟩
  have hd : d.side = A.L ^ (j + 1) := by
    rw [L_eq A]
    rfl
  have hr : 5 * A.L + 3 ≤ d.side := by
    rw [hd, pow_succ]
    have hpow : 6 ≤ A.L ^ j := (show 6 ≤ A.L by omega).trans (Nat.le_self_pow (by omega) A.L)
    have := Nat.mul_le_mul_right A.L hpow
    omega
  have hpatch : d.unionSites Q =
      blockPreimage A.L (Fine s.fine) ((grid[A].cells j hk).tensorPatch (finFine A X) q) :=
    lift.tensorPatch_blockPreimage _ _
  have hmem : q' ∈ Q :=
    Finset.mem_inter.2 ⟨hq', Cubes.subset_enlarge _ (Finset.mem_singleton_self _)⟩
  refine ⟨d, Q, q', hd, grid[s.fine].six_mul_pow_le_size (Nat.succ_le_succ hk),
    Finset.inter_subset_right, hmem, hr, ?_, ?_⟩
  · rw [hpatch.trans (s.blockPreimage_eq_siteNbhd_blockCentres _)]
    exact subset_siteNbhd _ _
  · rw [hpatch]
    exact s.siteNbhd_blockPreimage_subset_plusCollar TensorDivergence.tensorPatch_subset
      (by omega)

end Lattices.SeqDom.IsLocalShift

end CoreLean
