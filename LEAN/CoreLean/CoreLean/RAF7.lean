module

public import CoreLean.RAF4
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `prop:action-fluctuation`, RAF7: the constraint field of the moved data

The remark after `prop:action-fluctuation`: "On the bonds of `𝒪` the constraint field is `a_n^{-1}B'`; on the bonds of
`𝖻(𝒪)` with one end outside `𝒪` it is the same". The data `V_o` (with `e^{iB'}V^{(n)}` at scale `n`) and `V^{(n)}_o` (the
averages of `U_{n+1}`) agree below the scale `n`, so that every endpoint factor is `id` and the constraint field is
`(ia_c)^{-1}log(V_o(c)V^{(n)}_o(c)^{-1})`: zero below the scale `n`, and `a_n^{-1}B'` at the scale `n` for `‖B'‖ < log 2`.
* `oldData_scale_lt`, `principalConstraintFactor_eq_one`, `principalConstraintField_moved`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RetainedInteriorStraddling
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem oldData_scale_lt (S : SeqDom) (n : ℕ) (V' : LBond S → GLN) (Vn : Config N (nn (hS S) S.mT S.k n))
    (c : LBond (oldSeq S n)) (hc : c.scale < n) :
    oldData S n V' Vn c = V' ⟨c.val, isLayerBond_of_oldSeq_lt S c.val c.property hc⟩ := by
  unfold oldData
  exact dif_pos hc

/-- The endpoint factors of data which agree below the scale `n` are `id` at the scales `≤ n`. -/
theorem principalConstraintFactor_eq_one (T : SeqDom) {V V₀ : LBond T → GLN} {n : ℕ}
    (hV : ∀ c : LBond T, c.scale < n → V c = V₀ c) {j : ℕ} (hj : j ≤ n) (y : Tor (ellT T.L T.mT)) :
    principalConstraintFactor T V₀ V j y = 1 := by
  have e0 : expU (0 : Mat) = 1 := Units.ext (by simp [expU_val, NormedSpace.exp_zero])
  cases j with
  | zero => rfl
  | succ m =>
    simp only [principalConstraintFactor]
    split_ifs
    · rfl
    · rw [layerConfig_congr T m (V := V) (V' := V₀) fun c hc => hV c (by omega)]
      simp only [mul_inv_cancel, Units.val_one, Logarithm.principalLog_one, Finset.sum_const_zero, smul_zero, e0]

/-- **The constraint field of the moved data.** -/
theorem principalConstraintField_moved [NeZero N] (S : SeqDom) {n : ℕ} (hn : n ≤ S.k)
    (U : Config N (SequenceAverages.N0 S)) (B' : Form1 N (nn (hS S) S.mT S.k n))
    (hB' : ∀ μ x, ‖B' μ x‖ < Real.log 2) (c : LBond (oldSeq S n)) :
    principalConstraintField (oldSeq S n) (oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B'))
        (layerData (oldSeq S n) U) c =
      if c.scale = n then (((c.ac : ℝ) : ℂ))⁻¹ • B' c.val.2.2 (crd S n c.val.2.1) else 0 := by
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
  unfold principalConstraintField constraintQuotientWithFactor
  rw [hf1, hf2, inv_one, one_mul, mul_one]
  by_cases hsn : c.scale = n
  · rw [if_pos hsn]
    have hlt : ¬ c.scale < n := by omega
    rw [hR5, oldData_scale_n S n _ _ c hlt, oldData_scale_n S n _ _ c hlt]
    have hq : AverageHolo.moveC (averaged S U n) B' c.val.2.2 (crd S n c.val.2.1) *
        (averaged S U n c.val.2.2 (crd S n c.val.2.1))⁻¹ = expU (Complex.I • B' c.val.2.2 (crd S n c.val.2.1)) := by
      simp only [AverageHolo.moveC, mul_inv_cancel_right]
    rw [hq]
    set X := B' c.val.2.2 (crd S n c.val.2.1)
    have hIX : ‖Complex.I • X‖ < Real.log 2 := by rw [norm_smul, Complex.norm_I, one_mul]; exact hB' _ _
    have hlog : Logarithm.principalLog (((expU (Complex.I • X)) : GLN) : Mat) = Complex.I • X := by
      rw [expU_val, Logarithm.principalLog_eq_LogM (norm_exp_sub_one_lt_one hIX), LogM_exp hIX]
    beta_reduce
    rw [hlog, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
  · rw [if_neg hsn]
    have hlt : c.scale < n := lt_of_le_of_ne hc hsn
    rw [hagree c hlt, mul_inv_cancel]
    beta_reduce
    rw [Units.val_one, Logarithm.principalLog_one, smul_zero]

end

end RetainedUnit
end CoreLean
