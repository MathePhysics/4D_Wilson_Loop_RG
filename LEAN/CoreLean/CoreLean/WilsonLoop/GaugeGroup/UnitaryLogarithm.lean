module

public import CoreLean.WilsonLoop.GaugeGroup.ExpUnitary
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# The logarithm of a unitary on the series domain

## Main statements

* `CoreLean.isSelfAdjoint_neg_I_smul_logM`: `(1/i) log W` is self-adjoint for a unitary `W`,
  wherever the series converges.
* `CoreLean.norm_sub_one_le_norm_logM` bounds the distance of a unitary to the
  identity by the norm of its logarithm, wherever the series converges.

## Implementation notes

Upstream's `conjTranspose_neg_I_smul_LogM` also assumes `‖log W‖ < 1/4`. Here
`A = log W` commutes with its adjoint by the logarithm series. The self-adjoint
matrix `A* + A` has exponential `1`, hence vanishes by `CFC.log_exp`.

## References

* Core, `lem:logarithm`(i), (iii), `prop:box-denominator`.
-/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The series logarithm of a unitary is skew-adjoint on the whole ball of
Core `lem:logarithm`(i). -/
theorem star_logM_eq_neg {W : Mat} (hu : W ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hW : ‖W - 1‖ < 1) : star (LogM W) = -LogM W := by
  have hw : Commute (star W) W :=
    (Matrix.mem_unitaryGroup_iff'.mp hu).trans (Matrix.mem_unitaryGroup_iff.mp hu).symm
  have ha : Commute (star W) (LogM W) := (hw.sub_right (Commute.one_right _)).log1p_right
  have hc : Commute (star (LogM W)) (LogM W) :=
    (ha.star_right.symm.sub_right (Commute.one_right _)).log1p_right
  have he : exp (star (LogM W) + LogM W) = 1 := by
    rw [Matrix.exp_add_of_commute _ _ hc, Matrix.star_eq_conjTranspose,
      Matrix.exp_conjTranspose, exp_LogM hW, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hu]
  apply eq_neg_of_add_eq_zero_left
  rw [← CFC.log_exp _ (IsSelfAdjoint.star_add_self (LogM W)), he, CFC.log_one]

/-- **`(1/i) log W` is self-adjoint for a unitary `W` on the series domain** (Core,
`lem:logarithm`(i)): `log W` is skew-adjoint (`star_logM_eq_neg`). -/
theorem isSelfAdjoint_neg_I_smul_logM {W : Mat} (hu : W ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hW : ‖W - 1‖ < 1) : IsSelfAdjoint ((-Complex.I) • LogM W) := by
  rw [isSelfAdjoint_iff, star_smul, star_logM_eq_neg hu hW, Complex.star_def, map_neg,
    Complex.conj_I, neg_neg, smul_neg, neg_smul]

/-- The distance to the identity of a unitary is bounded by the norm of its logarithm
on the series domain (Core, `lem:logarithm`(i), (iii)). -/
theorem norm_sub_one_le_norm_logM {W : Mat} (hu : W ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hW : ‖W - 1‖ < 1) : ‖W - 1‖ ≤ ‖LogM W‖ := by
  have hs : IsSelfAdjoint ((1 / Complex.I : ℂ) • LogM W) := by
    rw [one_div, Complex.inv_I]
    exact isSelfAdjoint_neg_I_smul_logM hu hW
  have h := norm_expU_I_smul_sub_one_le hs
  rw [expU_val, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM hW,
    norm_smul_logM] at h
  exact h

end CoreLean
