module

public import CoreLean.RetainedRegularTerms
public import CoreLean.RAF7

@[expose] public section

/-! # `prop:action-fluctuation`, RAF8: the hypotheses of `lem:nearby-critical` for the moved data, and the action

* `constraintQuotient_moved`: the constraint quotient of the moved data is `e^{iB'}` at scale `n` and `id` below.
* `constraintDefined_moved`: its spectrum lies in the slit plane (`‖e^{iB'} − id‖ < 1`).
* `layerNorm_moved`: `‖𝔟‖_{∞,(-1)} = max_c a_c‖𝔟(c)‖ ≤ ‖B'‖_∞` (the remark before the proof: `‖𝔟‖_{∞,(-1)} = ‖B'‖_∞`).
* `constraint_moved_chart`: the constraint field of the moved data in the chart of the logarithm.
* `action_im_zero`: the action of a gauge field is real. -/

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

/-- The factors of the constraint at the ends of a bond are `id` for data which agree below its scale. -/
theorem constraintFactor_eq_one (T : SeqDom) {V V₀ : LBond T → GLN} {n : ℕ}
    (hV : ∀ c : LBond T, c.scale < n → V c = V₀ c) {j : ℕ} (hj : j ≤ n) (y : Tor (ellT T.L T.mT)) :
    constraintFactor T .mean V V₀ j y = 1 := by
  have e0 : expU (0 : Mat) = 1 := Units.ext (by simp [expU_val, NormedSpace.exp_zero])
  cases j with
  | zero => rfl
  | succ m =>
    simp only [constraintFactor]
    split_ifs
    · rfl
    · rw [layerConfig_congr T m (V := V) (V' := V₀) fun c hc => hV c (by omega)]
      simp only [expMeanLog, mul_inv_cancel, Units.val_one, LogM_one, Finset.sum_const_zero, smul_zero, e0]

/-- **The constraint of the moved data in the chart of the logarithm**: the constraint field is the principal one, it has
values in `𝔤`, and its exponential is the quotient of the data. -/
theorem constraint_moved_chart [NeZero N] {G : GaugeGroup N} (S : SeqDom) {n : ℕ} (hn : n ≤ S.k)
    (U : Config N (SequenceAverages.N0 S)) (B' : Form1 N (nn (hS S) S.mT S.k n))
    (hB' : ∀ μ x, ‖B' μ x‖ < Real.log 2) (hBl : ∀ μ x, B' μ x ∈ G.lie) (c : LBond (oldSeq S n)) :
    principalConstraintField (oldSeq S n) (oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B'))
        (layerData (oldSeq S n) U) c =
      constraintField (oldSeq S n) .mean (oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B'))
        (layerData (oldSeq S n) U) c ∧
    expU (LogM (constraintDataQuotient (oldSeq S n)
        (oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B')) (layerData (oldSeq S n) U) c : Mat)) =
      constraintDataQuotient (oldSeq S n)
        (oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B')) (layerData (oldSeq S n) U) c ∧
    constraintField (oldSeq S n) .mean (oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B'))
        (layerData (oldSeq S n) U) c ∈ G.lie := by
  classical
  set V := oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B') with hV
  set V₀ := layerData (oldSeq S n) U with hV₀
  have hagree : ∀ d : LBond (oldSeq S n), d.scale < n → V d = V₀ d := by
    intro d hd
    rw [hV, hV₀, layerData_oldSeq S n U, oldData_scale_lt S n _ _ d hd, oldData_scale_lt S n _ _ d hd]
  have hc := scale_oldSeq_le S c
  have hf (y : Tor (ellT (oldSeq S n).L (oldSeq S n).mT)) :
      principalConstraintFactor (oldSeq S n) V₀ V c.scale y = constraintFactor (oldSeq S n) .mean V V₀ c.scale y :=
    (principalConstraintFactor_eq_one (oldSeq S n) hagree hc y).trans
      (constraintFactor_eq_one (oldSeq S n) hagree hc y).symm
  have hq : constraintDataQuotient (oldSeq S n) V V₀ c =
      constraintQuotientWithFactor (oldSeq S n) (principalConstraintFactor (oldSeq S n) V₀) V V₀ c := by
    unfold constraintDataQuotient constraintQuotientWithFactor
    rw [hf, hf]
  have hq1 : ‖((constraintDataQuotient (oldSeq S n) V V₀ c : GLN) : Mat) - 1‖ < 1 := by
    rw [hq, constraintQuotient_moved]
    split_ifs
    · rw [expU_val]
      exact norm_exp_sub_one_lt_one (by rw [norm_smul, Complex.norm_I, one_mul]; exact hB' _ _)
    · simp only [Units.val_one, sub_self, norm_zero, zero_lt_one]
  have he := principalConstraintField_eq_on_chart (oldSeq S n) V V₀ c (hf _) (hf _) hq1
  refine ⟨he, ?_, ?_⟩
  · apply Units.ext
    rw [expU_val, ← Logarithm.principalLog_eq_LogM hq1]
    exact Logarithm.exp_principalLog (Logarithm.principalLog_domain_of_norm_lt_one hq1)
  · rw [← he, principalConstraintField_moved S hn U B' hB' c]
    split_ifs
    · rw [← Complex.ofReal_inv]; exact G.smul_mem_lie (hBl _ _) _
    · exact G.zero_mem_lie

end

end RetainedUnit
end CoreLean
