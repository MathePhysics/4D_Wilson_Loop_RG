module

public import CoreLean.RAF7

@[expose] public section

/-! # `prop:action-fluctuation`, RAF8: the hypotheses of `lem:nearby-critical` for the moved data, and the action

* `constraintQuotient_moved`: the constraint quotient of the moved data is `e^{iB'}` at scale `n` and `id` below.
* `constraintDefined_moved`: its spectrum lies in the slit plane (`‖e^{iB'} − id‖ < 1`).
* `layerNorm_moved`: `‖𝔟‖_{∞,(-1)} = max_c a_c‖𝔟(c)‖ ≤ ‖B'‖_∞` (the remark before the proof: `‖𝔟‖_{∞,(-1)} = ‖B'‖_∞`).
* `action_im_zero`, `action_eq_of_orbit`: two configurations of the same data fibre, one minimal and one critical and
  regular, have the same action (the orbit clause of `thm:minimiser`, `lem:action`(ii)). -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RetainedInteriorStraddling
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The constraint quotient of the moved data.** -/
theorem constraintQuotient_moved (S : SeqDom) {n : ℕ} (U : Config N (SequenceAverages.N0 S))
    (B' : Form1 N (nn (hS S) S.mT S.k n)) (c : LBond (oldSeq S n)) :
    constraintQuotientWithFactor (oldSeq S n) (principalConstraintFactor (oldSeq S n) (layerData (oldSeq S n) U))
        (oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B')) (layerData (oldSeq S n) U) c =
      if c.scale = n then expU (Complex.I • B' c.val.2.2 (crd S n c.val.2.1)) else 1 := by
  classical
  have hR5 := layerData_oldSeq S n U
  have hagree : ∀ d : LBond (oldSeq S n), d.scale < n →
      oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B') d = layerData (oldSeq S n) U d := by
    intro d hd
    rw [hR5, oldData_scale_lt S n _ _ d hd, oldData_scale_lt S n _ _ d hd]
  have hc := scale_oldSeq_le S c
  have hf1 := principalConstraintFactor_eq_one (oldSeq S n) hagree hc c.val.2.1
  have hf2 := principalConstraintFactor_eq_one (oldSeq S n) hagree hc
    ((oldSeq S n).bend c.scale c.val.2.1 c.val.2.2)
  unfold constraintQuotientWithFactor
  rw [hf1, hf2, inv_one, one_mul, mul_one]
  by_cases hsn : c.scale = n
  · rw [if_pos hsn]
    have hlt : ¬ c.scale < n := by omega
    rw [hR5, oldData_scale_n S n _ _ c hlt, oldData_scale_n S n _ _ c hlt]
    simp only [AverageHolo.moveC, mul_inv_cancel_right]
  · rw [if_neg hsn, hagree c (lt_of_le_of_ne hc hsn), mul_inv_cancel]

/-- **The constraint of the moved data is defined.** -/
theorem constraintDefined_moved [NeZero N] (S : SeqDom) {n : ℕ} (U : Config N (SequenceAverages.N0 S))
    (B' : Form1 N (nn (hS S) S.mT S.k n)) (hB' : ∀ μ x, ‖B' μ x‖ < Real.log 2) :
    RetainedNearbyConstraintDefined (oldSeq S n)
      (oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B')) (layerData (oldSeq S n) U) := by
  intro c
  rw [constraintQuotient_moved]
  split_ifs
  · apply Logarithm.principalLog_domain_of_norm_lt_one
    rw [expU_val]
    exact norm_exp_sub_one_lt_one (by rw [norm_smul, Complex.norm_I, one_mul]; exact hB' _ _)
  · apply Logarithm.principalLog_domain_of_norm_lt_one
    simp only [Units.val_one, sub_self, norm_zero, zero_lt_one]

/-- **`‖𝔟‖_{∞,(-1)} ≤ ‖B'‖_∞`.** -/
theorem layerNorm_moved [NeZero N] (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (U : Config N (SequenceAverages.N0 S))
    (B' : Form1 N (nn (hS S) S.mT S.k n)) (hB' : ∀ μ x, ‖B' μ x‖ < Real.log 2) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ μ x, ‖B' μ x‖ ≤ b) :
    nearbyCriticalLayerNorm (oldSeq S n)
      (principalConstraintField (oldSeq S n) (oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B'))
        (layerData (oldSeq S n) U)) ≤ b := by
  unfold nearbyCriticalLayerNorm
  refine Real.sSup_le (fun t ⟨c, hc⟩ => ?_) hb0
  rw [← hc]
  beta_reduce
  rw [principalConstraintField_moved S hn U B' hB' c]
  have hac := LBond.ac_pos c
  split_ifs
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hac.le, ← mul_assoc,
      mul_inv_cancel₀ hac.ne', one_mul]
    exact hb _ _
  · rw [norm_zero, mul_zero]; exact hb0

theorem action_im_zero {G : GaugeGroup N} [NeZero N] {n : ℕ} [NeZero n] {U : Config N n} (hU : LatticeKappa.IsGField G U) :
    (action U).im = 0 := by
  rw [(action_gaugeField (NeZero.pos N) hU.gauge).1, Complex.ofReal_im]

/-- **Two configurations of a data fibre, one minimal and one critical and regular, have the same action.** -/
theorem action_eq_of_orbit {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} {T : SeqDom} {L m₁ R₂ : ℕ}
    {aV0 aV1 B₃ ε₁ : ℝ} {V : LBond T → GLN} {CI : ℝ → ℝ}
    (hOrb : RetainedMinimalOrbitAt hG T L m₁ R₂ aV0 aV1 B₃ ε₁ V CI) {W Un : Config N (SequenceAverages.N0 T)}
    (hW : W ∈ DataFibre T G V) (hWr : RegularField T hG W aV0) (hWc : CriticalField T hG W)
    (hUn : MinimalField T hG aV0 V Un) : action Un = action W := by
  have hm := minimal_of_orbit hOrb hW hWr hWc
  have h1 := hUn.2.2 W hW hWr
  have h2 := hm.2.2 Un hUn.1 hUn.2.1
  apply Complex.ext
  · linarith
  · rw [action_im_zero hUn.1.1, action_im_zero hW.1]

end

end RetainedUnit
end CoreLean
