module

public import CoreLean.WilsonLoop.Core.AverageSquare
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.TwoRunAverages

/-!
# One-step means of affine fields

Supplement `lem:difference-trivial-base` (iii), `prop:theorem-two-pullback` (i) and
`lem:affine-two-runs`. The blocks of `MultiscaleAverages.Qstep` are centred, so the
potential correction is zero.

* `BlockPaths.sum_offP_eq_zero` pairs offsets by reflection.
* `MultiscaleAverages.Qstep_one_constCurvatureForm` evaluates the mean of
  `lem:curl-average` on the affine fields of `lem:cell-identity` in physical units.
  The longitudinal displacement drops out because the diagonal entry vanishes.
  Only the centre of the starting block has to avoid the cut of the coordinates.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open AverageHolo BlockPaths Blocks LatticePaths WilsonLoop

/-- The mean offset of a centred block vanishes in every coordinate
(Supplement `lem:affine-two-runs`). -/
theorem BlockPaths.sum_offP_eq_zero (h : ℕ) (κ : Fin 4) :
    ∑ x : Pts h, offP h x κ = 0 := by
  have e := Equiv.sum_comp (eRefl κ h) (fun x ↦ offP h x κ)
  simp only [offP_reflPt, reflV, ↓reduceIte, sum_neg_distrib] at e
  omega

namespace MultiscaleAverages

variable {h m k j N : ℕ} {y x₀ : Site (nn h m k (j + 1))}

/-- The signed displacement at a point in the block is the scaled coarse displacement
plus the offset, away from the cut (Supplement `lem:difference-trivial-base` (iii)). -/
theorem valMinAbs_ofs_up_sub (hj : j < k) (hy : 2 * dinf y x₀ < nn h m k (j + 1))
    (x : Pts h) (κ : Fin 4) :
    (ofs (up h m k j y) (offP h x) κ - up h m k j x₀ κ).valMinAbs =
      ((2 * h + 1 : ℕ) : ℤ) * (y κ - x₀ κ).valMinAbs + offP h x κ := by
  have hn := (nn_succ h m k j hj).symm
  have he : ofs (up h m k j y) (offP h x) κ - up h m k j x₀ κ =
      blockCtr (2 * h + 1) (y κ - x₀ κ) + (offP h x κ : ZMod (nn h m k j)) := by
    rw [blockCtr_sub hn, ofs, Pi.add_apply, add_sub_right_comm]
    rfl
  rw [he, blockCtr_eq_intCast hn (ZMod.coe_valMinAbs _), ← Int.cast_add]
  have hd := cd_le_dinf y x₀ κ
  unfold cd at hd
  have hb : 2 * |(y κ - x₀ κ).valMinAbs| + 1 ≤ (nn h m k (j + 1) : ℤ) := by
    rw [← Int.natCast_natAbs]
    omega
  have hL := mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg (2 * h + 1))
  have hN : ((2 * h + 1 : ℕ) : ℤ) * nn h m k (j + 1) = nn h m k j := by
    exact_mod_cast hn
  rw [hN] at hL
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (y κ - x₀ κ).valMinAbs)
    (Int.natCast_nonneg (2 * h + 1))
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (y κ - x₀ κ).valMinAbs)
    (Int.natCast_nonneg (2 * h + 1))
  obtain ⟨hmin, hmax⟩ := offP_inM h x κ
  apply valMinAbs_intCast <;> push_cast at hL h₁ h₂ ⊢ <;> linarith

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Along a line the field is constant. Its deviation from the coarse value is linear
in the block offset (Supplement `lem:difference-trivial-base` (iii)). -/
theorem constCurvatureForm_ofs_up_add_nsmul (hj : j < k)
    (hy : 2 * dinf y x₀ < nn h m k (j + 1)) (a : ℝ)
    {F : Fin 4 → Fin 4 → Mat} {ν : Fin 4} (hF : F ν ν = 0) (x : Pts h) (t : ℕ) :
    constCurvatureForm a (up h m k j x₀) F ν
        (ofs (up h m k j y) (offP h x) + t • unit _ ν) =
      constCurvatureForm ((2 * h + 1 : ℕ) * a) x₀ F ν y +
        (2 : ℂ)⁻¹ • ∑ κ, ((a : ℂ) * offP h x κ) • F κ ν := by
  rw [constCurvatureForm_apply, constCurvatureForm_apply, ← smul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun κ _ ↦ ?_
  by_cases e : κ = ν
  · simp [e, hF]
  rw [Pi.add_apply, Pi.smul_apply, unit, Pi.single_eq_of_ne e, smul_zero, add_zero,
    valMinAbs_ofs_up_sub hj hy, ← add_smul]
  congr 1
  push_cast
  ring

/-- At the trivial configuration the linearised average preserves affine fields in
physical units (Supplement `lem:difference-trivial-base` (iii) and
`prop:theorem-two-pullback` (i)). The centre condition follows in particular if the
blocks lie within radius `R` of the origin of the field and `2 (R + 2) < n`. -/
theorem Qstep_one_constCurvatureForm (hj : j < k)
    (hy : 2 * dinf (up h m k j y) (up h m k j x₀) < nn h m k j) (a : ℝ)
    {F : Fin 4 → Fin 4 → Mat} {ν : Fin 4} (hF : F ν ν = 0) :
    Qstep h m k j 1 (constCurvatureForm a (up h m k j x₀) F) ν y =
      constCurvatureForm ((2 * h + 1 : ℕ) * a) x₀ F ν y := by
  have hd : dinf (up h m k j y) (up h m k j x₀) = (2 * h + 1) * dinf y x₀ :=
    dinf_blockCtr (nn_succ h m k j hj).symm y x₀
  rw [hd, mul_left_comm, nn_succ h m k j hj] at hy
  have hc := Nat.lt_of_mul_lt_mul_left hy
  have hsum : ∑ x : Pts h, ∑ κ, ((a : ℂ) * offP h x κ) • F κ ν = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun κ _ ↦ ?_
    rw [← sum_smul, ← mul_sum, ← Int.cast_sum, sum_offP_eq_zero, Int.cast_zero,
      mul_zero, zero_smul]
  rw [Qstep_one_apply_sum, sum_product_right]
  simp only [constCurvatureForm_ofs_up_add_nsmul hj hc a hF, sum_add_distrib,
    ← smul_sum, hsum, smul_zero, add_zero, sum_const, card_univ, card_range]
  rw [smul_smul, show Fintype.card (Pts h) * (2 * h + 1) = (2 * h + 1) ^ 5 by
    simp [Pts, pow_succ], ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr (by positivity)

/-- The first relative average from run B to run A fixes the physical affine field
(Supplement `lem:affine-two-runs`, `prop:theorem-two-pullback` (i)). -/
theorem firstQ_one_constCurvatureForm {y x₀ : Site (nn h m k 0)}
    (hy : 2 * dinf (up h m (k + 1) 0 y) (up h m (k + 1) 0 x₀) < nn h m (k + 1) 0)
    (a : ℝ) {F : Fin 4 → Fin 4 → Mat} {ν : Fin 4} (hF : F ν ν = 0) :
    firstQ (h := h) (m := m) (k := k) 1
        (constCurvatureForm a (up h m (k + 1) 0 x₀) F) ν y =
      constCurvatureForm ((2 * h + 1 : ℕ) * a) x₀ F ν y := by
  rw [firstQ_apply, Form1.castₗ_apply]
  exact Qstep_one_constCurvatureForm (h := h) (m := m) (k := k + 1) (j := 0)
    (y := y) (x₀ := x₀) (Nat.succ_pos k) hy a hF

end MultiscaleAverages

end CoreLean
