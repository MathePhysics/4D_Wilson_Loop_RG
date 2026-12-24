module

public import CoreLean.WilsonLoop.Core.AxialGauge
public import CoreLean.WilsonLoop.Lattice.AxialGauge

@[expose] public section

/-!
# The axial transport rule — `def:transports`, the rule `ax`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:transports`) defines the axial
transport `𝐔_ax(y, x)` of a field on `T^{(n)}` from the centre `y` of a block of order one to a
point `x` of the block as the value of the field on the path of `𝐆(y, x)` which traverses the
coordinates in increasing order.  This file defines this path and the transport, and shows that
they form a `CoreLean.WilsonLoop.TransportRule`.

## Main definitions

* `CoreLean.WilsonLoop.Scales.axialOffset`: the offsets of a point of `T^{(n)}` from the centre of
  its block of order one, in `[-(L-1)/2, (L-1)/2]`.
* `CoreLean.WilsonLoop.Scales.axialBlockPath`: the path from the centre of the block to the point
  which changes first the coordinate `0`, then `1`, `2` and `3`: upstream's staircase
  `CoreLean.LatticePaths.stair` (`def:block-paths`(i)).
* `CoreLean.WilsonLoop.TransportRule.ax`: the axial transport rule.

## Main statements

* `CoreLean.WilsonLoop.Scales.blockCentre_eq_cast_scaleSite`: the centre of the block of order one
  of a point is the parent scaled by `L`; `Scales.centreChild_eq_cast_scaleSite`: the centre of
  the block of a point `y` of `T^{(n+1)}` is `L y`.
* `CoreLean.WilsonLoop.Scales.cd_sub_blockCentre_le`: a point of `T^{(n)}` is within `(L - 1) / 2`
  of the centre of its block of order one in every coordinate;
  `CoreLean.WilsonLoop.Scales.parent_eq_of_cd_sub_blockCentre_le`: conversely, a point within
  `(L - 1) / 2` of the centre lies in the block.
* `CoreLean.WilsonLoop.Scales.axialOffset_ofs_blockCentre`,
  `CoreLean.WilsonLoop.Scales.blockCentre_ofs_blockCentre`: the points of a block are the points
  at offsets at most `(L - 1) / 2` from its centre, with those offsets.
* `CoreLean.WilsonLoop.Scales.parent_site_of_mem_stair`,
  `CoreLean.WilsonLoop.Scales.parent_plus_of_mem_stair`: a staircase path from the centre of a
  block, of any order of the coordinates and with offsets at most `(L - 1) / 2`, stays in the
  block; `CoreLean.WilsonLoop.Scales.hol_stair_congr`: its parallel transport reads the
  configuration in the block only.  These serve both rules: the paths of `𝐆(y, x)` are such paths.
* `CoreLean.WilsonLoop.Scales.isPathFromTo_axialBlockPath`: the axial path joins the centre to the
  point; `CoreLean.WilsonLoop.Scales.parent_site_of_mem_axialBlockPath`,
  `CoreLean.WilsonLoop.Scales.parent_plus_of_mem_axialBlockPath`: it stays in the block.

## Implementation notes

* Upstream's `CoreLean.RetainedGauge.blockTransport .axial` is the same transport for the
  configurations of upstream's retained lattice, with the points of a block indexed by
  `CoreLean.BlockPaths.Pts` and the path of the coordinates with a nonzero offset in increasing
  order (the segments of length zero are empty, so the two paths agree); here the points of the
  block are the points of `T^{(n)}` and the values lie in `G`.
* The rule `m` (the group mean of `def:group-mean`(ii), upstream's
  `CoreLean.RelativeAverage.trans`) is covariant only where the mean is defined; it is
  `CoreLean.WilsonLoop.TransportRule.mean` (`Core/MeanTransport.lean`), extended off its domain
  by the rule `ax` of this file.

## References

* Core, `def:transports`, `def:block-paths`(i), `sec:axial-gauge`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open LatticePaths Blocks

variable {N : ℕ}

/-! ### The blocks of order one in `T^{(n)}` -/

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- The block of order one of a point of `T^{(n)}` in coordinates: the arc of `L` points of
`ℤ / L^{…} ℤ` which contains the coordinate. -/
theorem parent_cells_apply (z : Site (S.cellNum n)) (μ : Fin 4) :
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z μ =
      blockIdx S.L (S.cellNum (n + 1)) (z μ) := by
  have e : (S.cells (n + 1) hn).side / (S.cells n (by omega)).side = S.L := by
    simp only [cells, grid_side]
    rw [Nat.pow_div (Nat.le_succ n) S.L_pos]
    simp
  change blockIdx ((S.cells (n + 1) hn).side / (S.cells n (by omega)).side) (S.cellNum (n + 1))
    (z μ) = _
  rw [e]

/-- The centre of the block of order one in coordinates: the centre of the arc. -/
theorem blockCentre_apply (z : Site (S.cellNum n)) (μ : Fin 4) :
    S.blockCentre n hn z μ =
      blockCtr S.L (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z μ) := by
  have h' : S.L * S.cellNum (n + 1) = S.cellNum n := S.L_mul_cellNum_succ (by omega)
  have h : S.L ^ n * S.cellNum n = S.size := S.L_pow_mul_cellNum (by omega)
  change blockIdx (S.L ^ n) (S.cellNum n) (blockCtr (S.L ^ (n + 1))
    (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z μ : ZMod (S.cellNum (n + 1))) :
      ZMod S.size) = _
  generalize (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z μ :
    ZMod (S.cellNum (n + 1))) = P
  have h'' : S.L * (S.cells (n + 1) hn).num = S.cellNum n := h'
  rw [pow_succ, ← blockCtr_blockCtr h'']
  exact blockIdx_blockCtr h S.odd_L.pow _

/-- **The centre of a block of order one is the image of its parent**: the centre of the block
of order one of a point of `T^{(n)}` is the point `L y`, `y ∈ T^{(n+1)}` the parent, read in
`T^{(n)}` through `scaleSite L` and `L · cellNum (n + 1) = cellNum n`. -/
theorem blockCentre_eq_cast_scaleSite (z : Site (S.cellNum n)) :
    S.blockCentre n hn z = (scaleSite S.L (n := S.cellNum (n + 1))
      (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z)).cast
        (S.L_mul_cellNum_succ (by omega)) := by
  rw [show scaleSite S.L (n := S.cellNum (n + 1))
      (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) = fun μ ↦
        ((S.L * (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z μ).val : ℕ) :
          ZMod (S.L * S.cellNum (n + 1))) from rfl, Site.cast_natCast]
  funext μ
  exact S.blockCentre_apply hn z μ

/-- **The centre of the block of order one of a point `y` of `T^{(n+1)}` is `L y`**, read in
`T^{(n)}` through `L · cellNum (n + 1) = cellNum n`. -/
theorem centreChild_eq_cast_scaleSite (y : (S.cells (n + 1) hn).Idx) :
    S.centreChild n hn y = (scaleSite S.L (n := S.cellNum (n + 1)) y).cast
      (S.L_mul_cellNum_succ (by omega)) := by
  have h := blockCentre_eq_cast_scaleSite hn (S.centreChild n hn y)
  rwa [blockCentre_eq_centreChild, parent_centreChild] at h

/-- A point of `T^{(n)}` is within `(L - 1) / 2` of the centre of its block of order one in every
coordinate. -/
theorem cd_sub_blockCentre_le (z : Site (S.cellNum n)) (μ : Fin 4) :
    cd (z μ - S.blockCentre n hn z μ) ≤ (S.L - 1) / 2 := by
  rw [blockCentre_apply, parent_cells_apply]
  exact cd_sub_blockCtr_blockIdx_le (S.L_mul_cellNum_succ (by omega)) S.odd_L (z μ)

/-- A point of `T^{(n)}` within `(L - 1) / 2` of the centre of the block of order one of `z` in
every coordinate lies in that block. -/
theorem parent_eq_of_cd_sub_blockCentre_le {z w : Site (S.cellNum n)}
    (h : ∀ μ, cd (w μ - S.blockCentre n hn z μ) ≤ (S.L - 1) / 2) :
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) w =
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z := by
  funext μ
  have hμ := h μ
  rw [blockCentre_apply] at hμ
  generalize (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z μ :
    ZMod (S.cellNum (n + 1))) = P at hμ ⊢
  exact (parent_cells_apply hn w μ).trans
    ((cd_sub_blockCtr_le_iff_eq (S.L_mul_cellNum_succ (by omega)) S.odd_L _ _).1 hμ)

/-! ### The axial path in a block of order one -/

/-- The offsets `x - y ∈ [-(L-1)/2, (L-1)/2]⁴` of a point `x` of `T^{(n)}` from the centre `y` of
its block of order one. -/
def axialOffset (z : Site (S.cellNum n)) : Fin 4 → ℤ :=
  fun μ ↦ (z μ - S.blockCentre n hn z μ).valMinAbs

/-- **The axial path** (Core, `def:transports`): the path of `𝐆(y, x)` from the centre `y` of the
block of order one of a point `x` of `T^{(n)}` to `x` which traverses the coordinates in increasing
order, upstream's staircase `CoreLean.LatticePaths.stair` (`def:block-paths`(i)). -/
def axialBlockPath (z : Site (S.cellNum n)) : List (Bond (S.cellNum n)) :=
  stair (S.blockCentre n hn z) (S.axialOffset hn z) LatticeBox.axialOrder 0

/-- The offsets of a point from the centre of its block are at most `(L - 1) / 2`. -/
theorem natAbs_axialOffset_le (z : Site (S.cellNum n)) (μ : Fin 4) :
    (S.axialOffset hn z μ).natAbs ≤ (S.L - 1) / 2 :=
  S.cd_sub_blockCentre_le hn z μ

/-- The centre plus the offsets is the point. -/
theorem ofs_axialOffset (z : Site (S.cellNum n)) :
    ofs (S.blockCentre n hn z) (S.axialOffset hn z) = z := by
  funext μ
  simp [ofs, axialOffset, ZMod.coe_valMinAbs]

/-- A point at offsets at most `(L - 1) / 2` from the centre of the block of order one of `z`
lies in that block. -/
theorem parent_ofs_blockCentre {z : Site (S.cellNum n)} {m : Fin 4 → ℤ}
    (hm : ∀ μ, (m μ).natAbs ≤ (S.L - 1) / 2) :
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (ofs (S.blockCentre n hn z) m) =
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z :=
  S.parent_eq_of_cd_sub_blockCentre_le hn fun μ ↦ by
    have h : cd ((m μ : ZMod (S.cellNum n))) ≤ (S.L - 1) / 2 := (cd_intCast_le _).trans (hm μ)
    exact (congrArg cd (add_sub_cancel_left (S.blockCentre n hn z μ) _)).trans_le h

/-- **Upstream's block of the centre of a block of order one is the block**: a site of upstream's
block `CoreLean.BlockHolonomies.RegB y h` of half-width `h = (L - 1)/2` about the centre `y` of the
block of order one of `z` lies in that block. -/
theorem parent_eq_of_mem_regB_blockCentre {z w : Site (S.cellNum n)}
    (hw : w ∈ BlockHolonomies.RegB (S.blockCentre n hn z) ((S.L - 1) / 2)) :
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) w =
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z := by
  obtain ⟨v, hv, rfl⟩ := hw
  exact S.parent_ofs_blockCentre hn fun μ ↦ by have := hv μ; omega

/-- The centre of a site of upstream's block of the centre of the block of order one of `z`, as a
fine site, lies in the cell of scale `n + 1` of the parent of `z`. -/
theorem centre_mem_sites_parent_of_mem_regB_blockCentre {z w : Site (S.cellNum n)}
    (hw : w ∈ BlockHolonomies.RegB (S.blockCentre n hn z) ((S.L - 1) / 2)) :
    (S.cells n (by omega)).centre w ∈ (S.cells (n + 1) hn).sites
      (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) :=
  S.parent_eq_of_mem_regB_blockCentre hn hw ▸
    CubeGrid.centre_mem_sites_parent (S.cells_side_dvd_cells _ hn n.le_succ) w

/-- A point at offsets at most `(L - 1) / 2` from the centre of the block of order one of `z` has
the same centre. -/
theorem blockCentre_ofs_blockCentre {z : Site (S.cellNum n)} {m : Fin 4 → ℤ}
    (hm : ∀ μ, (m μ).natAbs ≤ (S.L - 1) / 2) :
    S.blockCentre n hn (ofs (S.blockCentre n hn z) m) = S.blockCentre n hn z :=
  congrArg (S.centreChild n hn) (S.parent_ofs_blockCentre hn hm)

/-- **The offsets from the centre of a block are the coordinates of its points**: the point at the
offsets `m`, at most `(L - 1) / 2`, from the centre of the block of order one of `z` has the
offsets `m`. -/
theorem axialOffset_ofs_blockCentre {z : Site (S.cellNum n)} {m : Fin 4 → ℤ}
    (hm : ∀ μ, (m μ).natAbs ≤ (S.L - 1) / 2) :
    S.axialOffset hn (ofs (S.blockCentre n hn z) m) = m := by
  have hL : S.L ≤ S.cellNum n := by
    rw [← S.L_mul_cellNum_succ (by omega)]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))
  funext μ
  rw [axialOffset, blockCentre_ofs_blockCentre hn hm, ZMod.valMinAbs_spec,
    show ofs (S.blockCentre n hn z) m μ = S.blockCentre n hn z μ + (m μ : ZMod _) from rfl,
    add_sub_cancel_left, Set.mem_Ioc]
  have := hm μ
  have := S.L_pos
  exact ⟨rfl, by omega, by omega⟩

/-- The axial path joins the centre of the block to the point. -/
theorem isPathFromTo_axialBlockPath (z : Site (S.cellNum n)) :
    IsPathFromTo (S.blockCentre n hn z) (S.axialBlockPath hn z) z := by
  obtain ⟨hc, he⟩ := chain_endpt_stair (S.blockCentre n hn z) (S.axialOffset hn z)
    LatticeBox.axialOrder 0
  rw [ofs_zero, zero_add, LatticeBox.offs_axialOrder, ofs_axialOffset] at he
  rw [ofs_zero] at hc
  have h := hc.isPathFromTo_endpt
  rwa [he] at h

/-- At the centre of the block the axial path is empty. -/
theorem axialBlockPath_of_blockCentre_eq {z : Site (S.cellNum n)}
    (h : S.blockCentre n hn z = z) : S.axialBlockPath hn z = [] := by
  have h0 : S.axialOffset hn z = 0 := by
    funext μ
    simp [axialOffset, h]
  simp [axialBlockPath, h0, LatticeBox.axialOrder, stair, segZ, seg]

/-! ### Staircase paths from the centre of a block -/

/-- The points of a staircase path from the centre of the block of order one of `z`, with offsets
`m` at most `(L - 1) / 2` and any list of coordinates, lie within `(L - 1) / 2` of the centre in
every coordinate. -/
theorem cd_sub_blockCentre_le_of_partial {z : Site (S.cellNum n)} {m : Fin 4 → ℤ}
    (hm : ∀ μ, (m μ).natAbs ≤ (S.L - 1) / 2) {l : List (Fin 4)} {v : Fin 4 → ℤ}
    (hv : Partial 0 m l v) (μ : Fin 4) :
    cd (ofs (S.blockCentre n hn z) v μ - S.blockCentre n hn z μ) ≤ (S.L - 1) / 2 := by
  have hle : (v μ).natAbs ≤ (m μ).natAbs := by
    by_cases hμ : μ ∈ l
    · have hb := (hv μ).2 hμ
      rw [Pi.zero_apply, sub_zero] at hb
      obtain ⟨h1, h2⟩ := hb
      rcases le_total 0 (m μ) with h | h
      · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2; omega
      · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2; omega
    · rw [(hv μ).1 hμ, Pi.zero_apply, Int.natAbs_zero]
      exact Nat.zero_le _
  simp only [ofs, Pi.add_apply, add_sub_cancel_left]
  exact (cd_intCast_le _).trans (hle.trans (hm μ))

/-- **A staircase path from the centre of a block stays in the block, first ends** (Core,
`def:block-paths`(i)): the bonds of the path `stair y m l` from the centre `y` of the block of
order one of `z`, for offsets `m` at most `(L - 1) / 2` and any list `l` of distinct coordinates,
start in the block.  The paths of `𝐆(y, x)` of every order are of this form. -/
theorem parent_site_of_mem_stair {z : Site (S.cellNum n)} {m : Fin 4 → ℤ}
    (hm : ∀ μ, (m μ).natAbs ≤ (S.L - 1) / 2) {l : List (Fin 4)} (hl : l.Nodup)
    {b : Bond (S.cellNum n)} (hb : b ∈ stair (S.blockCentre n hn z) m l 0) :
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) b.site =
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z := by
  obtain ⟨v, -, hv, -, hs, -⟩ := mem_stair _ _ _ _ hl b hb
  rw [hs]
  exact S.parent_eq_of_cd_sub_blockCentre_le hn (S.cd_sub_blockCentre_le_of_partial hn hm hv)

/-- **A staircase path from the centre of a block stays in the block, second ends**: the bonds of
the path `stair y m l` from the centre `y` of the block of order one of `z`, for offsets `m` at
most `(L - 1) / 2` and any list `l` of distinct coordinates, end in the block. -/
theorem parent_plus_of_mem_stair {z : Site (S.cellNum n)} {m : Fin 4 → ℤ}
    (hm : ∀ μ, (m μ).natAbs ≤ (S.L - 1) / 2) {l : List (Fin 4)} (hl : l.Nodup)
    {b : Bond (S.cellNum n)} (hb : b ∈ stair (S.blockCentre n hn z) m l 0) :
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) b.plus =
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z := by
  obtain ⟨-, v, -, hv, -, hp⟩ := mem_stair _ _ _ _ hl b hb
  rw [hp]
  exact S.parent_eq_of_cd_sub_blockCentre_le hn (S.cd_sub_blockCentre_le_of_partial hn hm hv)

/-- The bonds of the axial path start in the block. -/
theorem parent_site_of_mem_axialBlockPath {z : Site (S.cellNum n)} {b : Bond (S.cellNum n)}
    (hb : b ∈ S.axialBlockPath hn z) :
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) b.site =
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z :=
  S.parent_site_of_mem_stair hn (S.natAbs_axialOffset_le hn z) LatticeBox.nodup_axialOrder hb

/-- The bonds of the axial path end in the block. -/
theorem parent_plus_of_mem_axialBlockPath {z : Site (S.cellNum n)} {b : Bond (S.cellNum n)}
    (hb : b ∈ S.axialBlockPath hn z) :
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) b.plus =
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z :=
  S.parent_plus_of_mem_stair hn (S.natAbs_axialOffset_le hn z) LatticeBox.nodup_axialOrder hb

/-- **A staircase path from the centre of a block reads the field in the block**: two
configurations which agree on the block of order one of `z` (`Scales.EqOnBlock`) have the same
parallel transport along every staircase path from the centre of the block with offsets at most
`(L - 1) / 2` and distinct coordinates. -/
theorem hol_stair_congr {U U' : Config N (S.cellNum n)} {z : Site (S.cellNum n)}
    (h : S.EqOnBlock hn z U U') {m : Fin 4 → ℤ} (hm : ∀ μ, (m μ).natAbs ≤ (S.L - 1) / 2)
    {l : List (Fin 4)} (hl : l.Nodup) :
    U.hol (stair (S.blockCentre n hn z) m l 0) = U'.hol (stair (S.blockCentre n hn z) m l 0) :=
  congrArg List.prod (List.map_congr_left fun _ hb ↦ Config.val_eq_of_forall_pos
    (S.parent_site_of_mem_stair hn hm hl hb) (S.parent_plus_of_mem_stair hn hm hl hb)
    ((S.eqOnBlock_iff hn).1 h))

end Scales

/-! ### The axial transport rule -/

namespace TransportRule

variable {G : GaugeGroup N} {S : Scales}

variable (G S) in
/-- **The axial transport rule** (Core, `def:transports`, the rule `ax`): the transport from the
centre `y` of the block of order one of a point `x` of `T^{(n)}` to `x` is the value of the field
on the path of `𝐆(y, x)` which traverses the coordinates in increasing order
(`CoreLean.WilsonLoop.Scales.axialBlockPath`). -/
def ax : TransportRule G S where
  transport n hn V z := V.hol (S.axialBlockPath hn z)
  transport_gauge n hn V u z := by
    rw [GField.gauge_eq_smul, GField.hol_smul _ _ (S.isPathFromTo_axialBlockPath hn z)]
    rfl
  transport_of_blockCentre_eq n hn V z h := by
    rw [S.axialBlockPath_of_blockCentre_eq hn h]
    rfl
  transport_congr n hn V V' z h := Subtype.ext <|
    S.hol_stair_congr hn ((S.eqOnBlock_toConfig_iff hn).2 h) (S.natAbs_axialOffset_le hn z)
      LatticeBox.nodup_axialOrder
  measurable_transport n hn z := (GField.continuous_hol _).measurable

/-- The axial transport is the value of the field on the axial path. -/
theorem ax_transport {n : ℕ} (hn : n + 1 ≤ S.k) (V : GField G (S.cellNum n))
    (z : Site (S.cellNum n)) : (ax G S).transport n hn V z = V.hol (S.axialBlockPath hn z) :=
  rfl

/-- **The axial transports of the trivial field are trivial.** -/
@[simp]
theorem ax_transport_one {n : ℕ} (hn : n + 1 ≤ S.k) (z : Site (S.cellNum n)) :
    (ax G S).transport n hn 1 z = 1 :=
  Subtype.ext (Config.hol_one _)

/-- **The axial rule transports the trivial field trivially.** -/
theorem ax_transportsOne : (ax G S).TransportsOne :=
  fun _ ↦ ax_transport_one

end TransportRule

end WilsonLoop

end CoreLean
