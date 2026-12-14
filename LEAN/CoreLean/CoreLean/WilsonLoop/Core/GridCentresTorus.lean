import CoreLean.WilsonLoop.Core.SeqDomBridge
import CoreLean.WilsonLoop.Core.TorusLatticesPatches

/-!
# The centres of the cubes of a grid on the torus

The cube of index `y` of the grid `S.grid e` of side `L^e` (in units of `a₀`) has its centre at
the fine site `L^e y`, which is the point `y a_e` of the torus (`CoreLean.WilsonLoop.Scales.emb`).
This file states the coordinates of these points and the step across a wall: the centre of the
neighbour `y + e_μ` is the centre of `y` moved by `a_e e_μ` (Core, `def:grids`).  The grids of the
cells `Δ_j(y)` (`Scales.cells`, `e = j`) and of the localisation cubes (`CubeSystem.pi`,
`e = e_M + j`) are the two cases used.

## Main statements

* `CoreLean.WilsonLoop.Scales.emb_grid_centre_apply`: a coordinate of the centre of a cube.
* `CoreLean.WilsonLoop.Scales.emb_grid_centre_add_single`: the centre of the neighbour across a
  wall.

## References

* Core, `def:lattices`, `def:grids`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices

namespace Scales

variable {S : Scales} {e : ℕ}

/-- **A coordinate of the centre of a cube of the grid of side `L^e`**: `L^e t a₀ = t a_e` for any
integer representative `t` of the index `y_ν`. -/
theorem emb_grid_centre_apply (he : e ≤ S.mT + S.k) (y : (S.grid e he).Idx) (ν : Fin 4) {t : ℤ}
    (ht : (t : ZMod (S.grid e he).num) = y ν) :
    S.emb ((S.grid e he).centre y) ν =
      (((t : ℝ) * sp S.L S.k e : ℝ) : AddCircle (ellT S.L S.mT)) := by
  refine (coe_val_mul_eta S.L_pos rfl
    (blockCtr_eq_intCast (S.grid e he).side_mul_num ht).symm).trans ?_
  rw [sp, grid_side]
  push_cast
  ring_nf

/-- **The centre of the neighbour across a wall**: the cube `y + e_μ` of the grid of side `L^e`
has its centre at the centre of `y` moved by `a_e e_μ`. -/
theorem emb_grid_centre_add_single (he : e ≤ S.mT + S.k) (y : (S.grid e he).Idx) (μ : Fin 4) :
    S.emb ((S.grid e he).centre (y + Pi.single μ 1)) =
      S.emb ((S.grid e he).centre y) +
        Pi.single μ ((sp S.L S.k e : ℝ) : AddCircle (ellT S.L S.mT)) := by
  funext ν
  have h0 := emb_grid_centre_apply he y ν (t := (y ν).val) (by simp)
  rw [Pi.add_apply, h0]
  by_cases hν : ν = μ
  · subst hν
    refine (emb_grid_centre_apply he (y + Pi.single ν 1) ν (t := (y ν).val + 1)
      (by simp)).trans ?_
    rw [Pi.single_eq_same, ← AddCircle.coe_add]
    push_cast
    ring_nf
  · refine (emb_grid_centre_apply he (y + Pi.single μ 1) ν (t := (y ν).val)
      (by simp [Pi.single_eq_of_ne hν])).trans ?_
    rw [Pi.single_eq_of_ne hν, add_zero]

end Scales

end WilsonLoop

end CoreLean
