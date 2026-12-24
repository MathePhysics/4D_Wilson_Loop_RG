module

public import CoreLean.RetainedLandauGaugeData
public import CoreLean.RetainedAverageWeightedBounds

@[expose] public section

/-! The constraint term of the a priori estimate, using the existing transpose bound. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Q[" U "]" => Qseq S (fun _ => True) logUnit U
local notation "C[" U "," c "]" => RemainderLink.Cseq S (fun _ => True) logUnit U c

omit [NeZero N] in
/-- Isolate \(a_c QA(c)\) in the definition of the relative average. -/
theorem linear_average_le_of_relative (U : Cfg) (A : Forms) (c : LBond S) :
    c.ac * ‖Q[U] A c‖ ≤ c.ac * ‖relativeAverage S U A c‖ + ‖C[U,c] A‖ := by
  have ha : (c.ac : ℂ) ≠ 0 := by exact_mod_cast c.ac_pos.ne'
  have eq : (c.ac : ℂ) • Q[U] A c = (c.ac : ℂ) • relativeAverage S U A c - C[U,c] A := by
    simp only [relativeAverage, smul_add, smul_smul, mul_inv_cancel₀ ha,
      one_smul, add_sub_cancel_right]
  have h := (norm_sub_le ((c.ac : ℂ) • relativeAverage S U A c) (C[U,c] A))
  rw [← eq] at h
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le] using h

/-- The constraint operator sends a bound on \(a_c QA(c)\) to the
source norm of order \(-3\). -/
theorem constraintOp_order_three (U : Cfg) (A : Forms) {C_Q M : ℝ}
    (hLocal : RetainedAverageLocalBounds S U C_Q)
    (hRM : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hM : 0 ≤ M) (hA : ∀ c : LBond S, c.ac * ‖Q[U] A c‖ ≤ M) :
    ∀ i x, vectorBlockSpacing S x ^ 3 *
      ‖constraintOp S (fun _ => True) logUnit U 1 A i x‖ ≤
        16 * N * C_Q * (S.L : ℝ) ^ 3 * M := by
  let w : Bp S → ℝ := fun _ => 1
  let ν : LBond S → Mat := fun c => ((c.ac : ℂ) ^ 2)⁻¹ • Q[U] A c
  have hw : RetainedAverageWeight S 0 w := by
    constructor
    · intro p
      exact zero_lt_one
    · intro p q
      simp [w]
  have hν (c : LBond S) : retainedAverageLayerWeight S w (-3) c * ‖ν c‖ ≤ M := by
    simp only [ν, retainedAverageLayerWeight, w, one_mul, neg_neg, Real.rpow_ofNat,
      norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le]
    exact (show c.ac ^ 3 * ((c.ac ^ 2)⁻¹ * ‖Q[U] A c‖) ≤ M from
      (by field_simp [c.ac_pos.ne']; exact hA c))
  have h := (retainedAverage_weighted_bounds U (δ₀ := 0) (by norm_num) hRM hLocal hw
    (by norm_num : |(-3 : ℝ)| ≤ 3)).2 ν M hM hν
  intro i x
  simpa only [constraintOp, LinearMap.comp_apply, mulW, LinearMap.coe_mk, AddHom.coe_mk,
    one_mul, ν, retainedAverageFineWeight, w, neg_neg, Real.rpow_ofNat,
    retainedAverageWeightLoss, zero_mul, Real.exp_zero, mul_one] using h i x

end

end CoreLean.RetainedGauge
