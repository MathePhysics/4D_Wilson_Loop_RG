module

public import CoreLean.WilsonLoop.Core.AxialGauge
public import CoreLean.WilsonLoop.Core.GridSymmetry
public import CoreLean.WilsonLoop.Core.MinimalSequence
public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.VariationalCovariance

/-!
# The centres of the cells of the scales, on upstream's tower

Core `def:lattices`: the lattice `T^{(j)}` of the scales is the lattice of the cells of the order
`j`, and a point of a coarser lattice `T^{(i)}`, `j ≤ i`, is read on `T^{(j)}` as the cell at the
centre of its cell, the point `L^{i-j} a`.  This file defines this map as an additive map
(`Scales.cellCentreHom`, from the cubes at the centres of the cubes of a coarser grid,
`CubeGrid.centreIdx`), with its API: the identity on the diagonal, the composition along
`k ≤ j ≤ i`, and its relation to upstream's `up` on the tower `nn h m k j` of
`MultiscaleAverages` (`up` maps the reading on `T^{(j+1)}` to the reading on `T^{(j)}`).  It also
records that the lattices of the tower below the top hold the boxes of the relative averages.

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.centreIdx h`: the cube of a grid `g` at the centre of a cube of a
  coarser grid, an additive map of the indices, with the same centre (`CubeGrid.centre_centreIdx`).
* `CoreLean.WilsonLoop.Scales.cellCentreHom S hji hi`: the point of `T^{(j)}` at the centre of the
  cell of a point of `T^{(i)}`, `j ≤ i ≤ k`.

## Main statements

* `Scales.eq_cellCentreHom_iff`: `cellCentreHom` is characterised by the centres.
* `Scales.cellCentreHom_injective`: the reading of the centres is injective.
* `Scales.cellCentreHom_self`, `Scales.cellCentreHom_comp_cellCentreHom`: the identity and the
  composition.
* `Scales.up_cast_cellCentreHom_succ`: **upstream's `up` maps the reading on `T^{(j+1)}` to the
  reading on `T^{(j)}`**.
* `Scales.four_mul_blockRadius_add_four_le_nn`: `nn i ≥ 4h + 4` below the top.

## References

* Core `def:lattices`, `def:average`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open MultiscaleAverages

/-! ### The cubes at the centres of the cubes of a coarser grid -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g g' : CubeGrid n}

/-- **The cube of `g` at the centre of a cube of a coarser grid `g'`**, an additive map of the
indices: the shift of the refinement of the translation by `c` (`CubeGrid.refineSymm`).  The
centres of the cubes of both grids are additive
(`CubeGrid.centre_add`), and those of `g'` are centres of cubes of `g`
(`CubeGrid.centre_cubeOf_centre`). -/
def centreIdx (h : g.side ∣ g'.side) : g'.Idx →+ g.Idx :=
  AddMonoidHom.mk' (fun c ↦ g.cubeOf (g'.centre c)) fun c c' ↦ centre_injective <| by
    rw [g.centre_add, centre_cubeOf_centre (g := g) h, centre_cubeOf_centre (g := g) h,
      centre_cubeOf_centre (g := g) h, g'.centre_add]

theorem centreIdx_apply (h : g.side ∣ g'.side) (c : g'.Idx) :
    centreIdx h c = g.cubeOf (g'.centre c) :=
  rfl

/-- The centre of the cube `centreIdx h c` of `g` is the centre of the cube `c` of `g'`. -/
@[simp]
theorem centre_centreIdx (h : g.side ∣ g'.side) (c : g'.Idx) :
    g.centre (centreIdx h c) = g'.centre c :=
  centre_cubeOf_centre (g := g) h c

end CubeGrid

/-! ### The centres of the cells of the levels -/

namespace Scales

variable (S : Scales) {i j k : ℕ}

/-- **The point of `T^{(j)}` at the centre of the cell of a point of `T^{(i)}`**, `j ≤ i ≤ k`
(Core `def:lattices`): the cell of the grid of `T^{(j)}` which contains the centre of the cell of
`a` (`CubeGrid.centreIdx`), the point `L^{i-j} a`, an additive map. -/
def cellCentreHom (hji : j ≤ i) (hi : i ≤ S.k) : Site (S.cellNum i) →+ Site (S.cellNum j) :=
  -- `show` gives the map the type of the sites rather than that of the indices of the grids
  show Site _ →+ Site _ from CubeGrid.centreIdx (g := S.cells j (hji.trans hi))
    (g' := S.cells i hi) (S.cells_side_dvd_cells _ _ hji)

/-- The cell of `cellCentreHom hji hi a` has the centre of the cell of `a`. -/
@[simp]
theorem centre_cellCentreHom (hji : j ≤ i) (hi : i ≤ S.k) (a : Site (S.cellNum i)) :
    (S.cells j (hji.trans hi)).centre (S.cellCentreHom hji hi a) = (S.cells i hi).centre a :=
  CubeGrid.centre_centreIdx (g := S.cells j (hji.trans hi)) (g' := S.cells i hi)
    (S.cells_side_dvd_cells _ _ hji) a

/-- **`cellCentreHom hji hi a` is the point of `T^{(j)}` whose cell has the centre of the cell
of `a`.** -/
theorem eq_cellCentreHom_iff {hji : j ≤ i} {hi : i ≤ S.k} {a : Site (S.cellNum i)}
    {x : Site (S.cellNum j)} :
    x = S.cellCentreHom hji hi a ↔ (S.cells j (hji.trans hi)).centre x = (S.cells i hi).centre a :=
  ⟨fun h ↦ h ▸ S.centre_cellCentreHom hji hi a,
    fun h ↦ CubeGrid.centre_injective (h.trans (S.centre_cellCentreHom hji hi a).symm)⟩

/-- **The reading of the centres is injective**: distinct cells of `T^{(i)}` have distinct
centres, which lie in distinct cells of `T^{(j)}`. -/
theorem cellCentreHom_injective (hji : j ≤ i) (hi : i ≤ S.k) :
    Function.Injective (S.cellCentreHom hji hi) := fun a b h ↦
  CubeGrid.centre_injective (g := S.cells i hi) (by
    rw [← S.centre_cellCentreHom hji hi a, h, centre_cellCentreHom])

/-- On its own lattice the reading of the centres is the identity. -/
@[simp]
theorem cellCentreHom_self (hi : i ≤ S.k) : S.cellCentreHom le_rfl hi = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun _ ↦ (S.eq_cellCentreHom_iff.2 rfl).symm

/-- **The readings of the centres compose**: reading a point of `T^{(i)}` on `T^{(j)}` and then on
`T^{(k)}`, `k ≤ j ≤ i`, is reading it on `T^{(k)}`. -/
@[simp]
theorem cellCentreHom_comp_cellCentreHom (hkj : k ≤ j) (hji : j ≤ i) (hi : i ≤ S.k) :
    (S.cellCentreHom hkj (hji.trans hi)).comp (S.cellCentreHom hji hi) =
      S.cellCentreHom (hkj.trans hji) hi :=
  AddMonoidHom.ext fun a ↦ S.eq_cellCentreHom_iff.2 <| by
    rw [AddMonoidHom.comp_apply, centre_cellCentreHom, centre_cellCentreHom]

/-- **Upstream's `up` maps the reading on `T^{(j+1)}` to the reading on `T^{(j)}`**: for a point
`a` of `T^{(i)}`, `j + 1 ≤ i ≤ k`, `L` times the point of `T^{(j+1)}` at the centre of the cell of
`a` is the point of `T^{(j)}` at that centre, on upstream's lattices `nn j`, `nn (j + 1)`; the
point `L y` has the centre of the cell of `y` (`centre_scaleSite`). -/
theorem up_cast_cellCentreHom_succ (hji : j + 1 ≤ i) (hi : i ≤ S.k) (a : Site (S.cellNum i)) :
    up S.blockRadius S.mT S.k j
        ((S.cellCentreHom hji hi a).cast (S.cellNum_eq_nn (hji.trans hi))) =
      (S.cellCentreHom (Nat.le_of_succ_le hji) hi a).cast
        (S.cellNum_eq_nn ((Nat.le_of_succ_le hji).trans hi)) := by
  have hj1 : j + 1 ≤ S.k := hji.trans hi
  have hL : S.L * S.cellNum (j + 1) = S.cellNum j := S.L_mul_cellNum_succ (by omega)
  have hj : S.cellNum j = nn S.blockRadius S.mT S.k j := S.cellNum_eq_nn (by omega)
  rw [up_cast_eq_cast_scaleSite hj1 _ (hL.trans hj), ← Site.cast_cast hL hj,
    Site.cast_eq_natCast_val hL, Site.cast_inj, S.eq_cellCentreHom_iff,
    centre_scaleSite j hj1]
  exact S.centre_cellCentreHom _ _ a

/-! ### The sizes of the lattices of the tower -/

/-- **The lattices of the levels below the top hold the boxes of the relative averages**: on the
scales of a run, `nn i ≥ 4h + 4` for `i < k`, with `h` the half-width of the blocks. -/
theorem four_mul_blockRadius_add_four_le_nn (hi : i < S.k) :
    4 * S.blockRadius + 4 ≤ nn S.blockRadius S.mT S.k i := by
  have hL := S.L_eq_two_mul_blockRadius_add_one
  have h3 := S.three_le_L
  have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - i)) :=
    Nat.pow_le_pow_right (by omega) (by have := S.one_le_mT; omega)
  unfold nn
  rw [← hL]
  nlinarith

end Scales

end CoreLean.WilsonLoop
