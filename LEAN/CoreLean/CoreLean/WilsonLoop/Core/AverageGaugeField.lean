module

public import CoreLean.WilsonLoop.Core.SequenceMeanTransports
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryLogarithm
public import Mathlib.Analysis.PSeries

/-!
# The averages of a gauge field are unitary

The averages `M(V)` of Core `eq:average` are formed with the logarithm series. For a unitary
matrix outside the disc of convergence the sum of the series is `0` by convention, so that
`M(V)` is a gauge field for every gauge field `V`, without a condition on the plaquettes.

## Main statements

* `star_logM_of_mem_unitary`: `Log W` is skew-adjoint for every unitary `W`.
* `MultiscaleAverages.isGaugeField_Mcfg`: `M(V)` is a gauge field if `V` is one.

## References

Core `def:chart`, `eq:average`, `lem:average`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Outside the disc of convergence the logarithm series of a unitary matrix has the value `0`. -/
theorem logM_eq_zero_of_one_le {W : Mat} (hu : W ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hW : 1 ≤ ‖W - 1‖) : LogM W = 0 := by
  have hc : Commute (star W) W := by
    rw [commute_iff_eq, (Matrix.mem_unitaryGroup_iff'.1 hu), (Matrix.mem_unitaryGroup_iff.1 hu)]
  have : IsStarNormal (W - 1) := ⟨by
    rw [star_sub, star_one]
    exact (hc.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)⟩
  rw [LogM, BakerCampbellHausdorff.log1p_eq_tsum]
  refine tsum_eq_zero_of_not_summable fun hs ↦ Real.not_summable_natCast_inv ?_
  refine (summable_nat_add_iff 1).1 (((summable_nat_add_iff 1).2 hs.norm).of_nonneg_of_le
    (fun n ↦ by positivity) fun n ↦ ?_)
  rw [norm_smul, BakerCampbellHausdorff.norm_logCoeff_succ, Nat.cast_add_one]
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [CFC.norm_pow ℂ (W - 1) (n + 1) (by omega)]
  exact one_le_pow₀ hW

/-- The logarithm series is skew-adjoint at every unitary matrix (Core `def:chart`). -/
theorem star_logM_of_mem_unitary {W : Mat} (hu : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    star (LogM W) = -LogM W := by
  obtain h | h := lt_or_ge ‖W - 1‖ 1
  · exact star_logM_eq_neg hu h
  · rw [logM_eq_zero_of_one_le hu h, star_zero, neg_zero]

namespace MultiscaleAverages

open RelativeAverage AverageHolo LatticePaths BlockPaths

variable {h m k j : ℕ}

/-- **The averages of a gauge field form a gauge field** (Core `eq:average`), the logarithms
being given by the series. -/
theorem isGaugeField_Mcfg {V : Config N (nn h m k j)} (hV : V.IsGaugeField) :
    (Mcfg h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) j V).IsGaugeField := by
  intro κ y
  rw [Mcfg_apply_eq_avgM_of_loopsIn (fun _ _ _ ↦ trivial) fun _ _ ↦ rfl]
  refine IsU.mul ?_ (hol_isU hV _)
  have hβ : IsSelfAdjoint (betaLog V (up h m k j y) κ (2 * h + 1) (offP h) (ordG h)) := by
    refine isSelfAdjoint_sum _ fun x _ ↦ isSelfAdjoint_sum _ fun Γ _ ↦
      isSelfAdjoint_sum _ fun Γ' _ ↦ ?_
    rw [IsSelfAdjoint, star_smul, star_smul, star_logM_of_mem_unitary (hol_isU hV _)]
    simp [Average.wt]
  exact isU_expU_I_smul hβ

end MultiscaleAverages

end CoreLean
