module

public import CoreLean.WilsonLoop.Core.GridLift
public import CoreLean.WilsonLoop.Core.MinimalSequence

/-!
# Scales with one more step on the same torus

The Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `def:equal-data`) compares two
runs on lattices of the same torus: run A on `T^{(0)}, …, T^{(k)}`, run B on `T^{(-1)}, T^{(0)}, …,
T^{(k)}`. The scales of run B are counted from `0` here, so its scale `j + 1` is the scale `j` of
run A. This file defines this relation of the scales `S'` of run B to the scales `S` of run A, and
identifies the lattices, the grids, the cells and their centres.

## Main definitions

* `CoreLean.WilsonLoop.Scales.IsShift S S'`: `S'` has one more step than `S`, on the same torus;
  `Scales.succ S` is the one such `S'` (`Scales.IsShift.eq_succ`), and the scales of a shifted cube
  system are shifted (`CubeSystem.IsShift.scales`).

## Main statements

* `Scales.IsShift.cellNum_succ`, `Scales.IsShift.spacing_succ`: the lattice of the scale `j + 1` of
  `S'` is that of the scale `j` of `S`; `Scales.IsShift.spacing_zero`: `a_{-1} = a₀/L`.
* `Scales.spacing_zero_div_spacing`, `Scales.two_mul_spacing_zero_le`, `Scales.two_lt_size`: the
  units `a₀/a_j = L^{-j}`, `2a₀ ≤ a_j` for `j ≥ 1`, and the side of the torus.
* `Scales.IsShift.isLift_grid`, `Scales.IsShift.isLift_cells`: the grids of `S'` are the lifts of
  those of `S` (`CubeGrid.IsLift`).
* `Scales.IsShift.blockSite_centre_cast`: the block of the centre of a cell is the centre.

## Implementation notes

Six lemmas have counterparts with the same names for `CubeSystem.IsShift`, in
`Core/LabelShift.lean`, `Core/GridLift.lean` and `Core/StepLift.lean`; they do not use the grids of
the cube system, and those here are the general form (`CubeSystem.IsShift.scales`).

## References

* Supplement, `def:equal-data`; Core, `def:lattices`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace Scales

/-- The unit `a_j` is at least the spacing `a_0`. -/
theorem spacing_zero_div_le_one (S : Scales) (j : ℕ) : S.spacing 0 / S.spacing j ≤ 1 :=
  (div_le_one (S.spacing_pos _)).2 (S.spacing_monotone (Nat.zero_le _))

/-- `0 ≤ a₀/a_j`. -/
theorem spacing_zero_div_nonneg (S : Scales) (j : ℕ) : 0 ≤ S.spacing 0 / S.spacing j :=
  div_nonneg (S.spacing_pos 0).le (S.spacing_pos j).le

/-- The spacing ratio for a gap of `m` steps (Core `eq:spacings`). -/
theorem spacing_div_spacing_add (S : Scales) (j m : ℕ) :
    S.spacing j / S.spacing (j + m) = ((S.L : ℝ) ^ m)⁻¹ := by
  rw [S.spacing_div_spacing, Nat.cast_add, sub_add_cancel_left, zpow_neg, zpow_natCast]

/-- The fine spacing in the units of the scale `n`, `a₀ / a_n = L^{-n}` (Core `eq:spacings`). -/
theorem spacing_zero_div_spacing (S : Scales) (n : ℕ) :
    S.spacing 0 / S.spacing n = ((S.L : ℝ) ^ n)⁻¹ := by
  simpa only [zero_add] using S.spacing_div_spacing_add 0 n

/-- `2a₀ ≤ a_j` for `j ≥ 1`. -/
theorem two_mul_spacing_zero_le (S : Scales) {j : ℕ} (hj : 1 ≤ j) :
    2 * S.spacing 0 ≤ S.spacing j := by
  have h₁ := S.spacing_monotone hj
  rw [S.spacing_succ 0] at h₁
  have : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  nlinarith [S.spacing_pos 0]

/-- A grid has more than two sites per side. -/
theorem two_lt_size (S : Scales) : 2 < S.size := by
  have := S.four_mul_pow_lt_size (Nat.zero_le _)
  rw [pow_zero] at this
  omega

/-- **The scales of run B for those of run A** (Supplement, `def:equal-data`): one more step, the
same blocking factor and the same torus.  The lattice `T^{(j)}` of `S` is the lattice `T^{(j+1)}` of
`S'` (`IsShift.cellNum_succ`, `IsShift.spacing_succ`). -/
structure IsShift (S S' : Scales) : Prop where
  /-- The same blocking factor. -/
  L_eq : S'.L = S.L
  /-- One more step. -/
  k_eq : S'.k = S.k + 1
  /-- The same torus. -/
  mT_eq : S'.mT = S.mT

/-- **The scales with one more step** on the same torus: the fine lattice is refined by `L`. -/
def succ (S : Scales) : Scales := { S with k := S.k + 1 }

theorem isShift_succ (S : Scales) : S.IsShift S.succ := ⟨rfl, rfl, rfl⟩

namespace IsShift

variable {S S' : Scales} {j : ℕ}

/-- The scales of run B are determined by those of run A. -/
theorem eq_succ (h : S.IsShift S') : S' = S.succ := by
  obtain ⟨L, _, _, k, mT, _⟩ := S'
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

variable (h : S.IsShift S')
include h

/-- The scale `j + 1` is a scale of run B iff `j` is one of run A. -/
theorem succ_le_k_iff : j + 1 ≤ S'.k ↔ j ≤ S.k := by
  rw [h.k_eq, Nat.succ_le_succ_iff]

/-- The fine lattice of run B has `L` times as many sites per side. -/
theorem size_eq : S'.size = S.L * S.size := by
  rw [size, size, h.L_eq, h.mT_eq, h.k_eq, ← add_assoc, pow_succ]
  ring

/-- **The lattice `T^{(j+1)}` of run B is the lattice `T^{(j)}` of run A.** -/
theorem cellNum_succ (j : ℕ) : S'.cellNum (j + 1) = S.cellNum j := by
  rw [cellNum, cellNum, h.L_eq, h.mT_eq, h.k_eq, ← add_assoc, Nat.add_sub_add_right]

/-- The spacing of the scale `j + 1` of run B is that of the scale `j` of run A. -/
theorem spacing_succ (j : ℕ) : S'.spacing (j + 1) = S.spacing j := by
  rw [spacing, spacing, h.L_eq, h.k_eq]
  congr 1
  push_cast
  ring

/-- `a_{-1} = a_0 / L`. -/
theorem spacing_zero : S'.spacing 0 = S.spacing 0 / S.L := by
  rw [← h.spacing_succ 0, S'.spacing_succ 0, h.L_eq,
    mul_div_cancel_left₀ _ (by exact_mod_cast S.L_pos.ne')]

/-- `a_{-1} ≤ a₀`. -/
theorem spacing_zero_le : S'.spacing 0 ≤ S.spacing 0 := by
  rw [h.spacing_zero]
  exact div_le_self (S.spacing_pos 0).le (by exact_mod_cast S.L_pos)

/-- The units of the two runs: `a_{-1}/a_{j-1} = a_0/a_j`. -/
theorem spacing_zero_div (j : ℕ) :
    S'.spacing 0 / S'.spacing j = S.spacing 0 / S.spacing j := by
  have hL : (S'.L : ℝ) ≠ 0 := by exact_mod_cast S'.L_pos.ne'
  rw [← mul_div_mul_left _ _ hL, ← S'.spacing_succ, ← S'.spacing_succ, h.spacing_succ,
    h.spacing_succ]

/-- The grid of run B of the side `L^{e+1}` is the lift of the grid of run A of the side `L^e`. -/
theorem isLift_grid {e e' : ℕ} (he : e ≤ S.mT + S.k) (he' : e' ≤ S'.mT + S'.k) (hee : e' = e + 1) :
    CubeGrid.IsLift S.L (S.grid e he) (S'.grid e' he') := by
  subst hee
  obtain rfl := h.eq_succ
  exact ⟨pow_succ' _ _, congrArg (2 * S.L ^ ·) (Nat.add_sub_add_right _ 1 _)⟩

/-- The cells of run B of the scale `j + 1` are the lifts of those of run A of the scale `j`. -/
theorem isLift_cells (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k) :
    CubeGrid.IsLift S.L (S.cells j hj) (S'.cells (j + 1) hj') :=
  h.isLift_grid _ _ rfl

/-- **The block of the point of `T^{(j+1)}` of run B of a point of `T^{(j)}` of run A** is the
point. -/
theorem blockSite_centre_cast (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k) (y : Site (S.cellNum j)) :
    blockSite S.L S.size ((S'.cells (j + 1) hj').centre
        (y.cast (h.cellNum_succ j).symm : Site (S'.cellNum (j + 1)))) = (S.cells j hj).centre y :=
  (h.isLift_cells hj hj').blockSite_centre_cubeEquiv y

/-- The block of the other end of a transported bond is the other end of the bond. -/
theorem blockSite_centre_cast_add_unit (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k)
    (y : Site (S.cellNum j)) (μ : Fin 4) :
    blockSite S.L S.size ((S'.cells (j + 1) hj').centre
        ((y.cast (h.cellNum_succ j).symm : Site (S'.cellNum (j + 1))) + unit _ μ)) =
      (S.cells j hj).centre (y + unit _ μ) := by
  exact (congrArg (blockSite S.L S.size <| (S'.cells (j + 1) hj').centre ·)
    (Site.cast_add_unit (h.cellNum_succ j).symm y μ).symm).trans (h.blockSite_centre_cast hj hj' _)

/-- The block of the corner `y + e_μ + e_ν` of a transported plaquette is the corner. -/
theorem blockSite_centre_cast_add_unit_add_unit (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k)
    (y : Site (S.cellNum j)) (μ ν : Fin 4) :
    blockSite S.L S.size ((S'.cells (j + 1) hj').centre
        ((y.cast (h.cellNum_succ j).symm : Site (S'.cellNum (j + 1))) + unit _ μ + unit _ ν)) =
      (S.cells j hj).centre (y + unit _ μ + unit _ ν) := by
  have e : (y.cast (h.cellNum_succ j).symm : Site (S'.cellNum (j + 1))) + unit _ μ + unit _ ν =
      (y + unit _ μ + unit _ ν).cast (h.cellNum_succ j).symm := by
    rw [Site.cast_add_unit, Site.cast_add_unit]
  exact (congrArg (blockSite S.L S.size <| (S'.cells (j + 1) hj').centre ·) e).trans
    (h.blockSite_centre_cast hj hj' _)

/-- The blocks of the corners of a transported plaquette are the corners of the plaquette. -/
theorem image_plaqCornerSites_cast (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k) (y : Site (S.cellNum j))
    (μ ν : Fin 4) :
    (DomainSeq.plaqCornerSites (j + 1) hj' (y.cast (h.cellNum_succ j).symm, μ, ν)).image
        (blockSite S.L S.size) = DomainSeq.plaqCornerSites j hj (y, μ, ν) := by
  simp only [DomainSeq.plaqCornerSites, image_insert, image_singleton,
    h.blockSite_centre_cast hj hj', h.blockSite_centre_cast_add_unit hj hj',
    h.blockSite_centre_cast_add_unit_add_unit hj hj']

end IsShift

end Scales

/-- The scales of two shifted cube systems ([WL] `lem:shared-parameters`) are shifted. -/
theorem CubeSystem.IsShift.scales {C C' : CubeSystem} (h : C.IsShift C') :
    C.toScales.IsShift C'.toScales :=
  ⟨h.L_eq, h.k_eq, h.mT_eq⟩

end WilsonLoop

end CoreLean
