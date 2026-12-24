module

public import CoreLean.RetainedDivergenceFixedFieldNorm
public import CoreLean.SliceConvexity

@[expose] public section

/-! The contraction gives the derivative bound even at the sphere. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages Metric
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- Transfer the checked boundary derivative estimate to the actual
retained field norm. -/
theorem retainedCritical_slice_fderiv_bound (hG : G.LieInput) (V : Cfg)
    (Φ : Lie[hG] → Lie[hG]) {a : ℝ} (ha : 0 < a) :
    let n := landauFieldNorm V (fun _ => 1)
    (∀ x : Lie[hG], n x.val ≤ a → AnalyticAt ℂ Φ x) →
    (∀ x y : Lie[hG], n x.val ≤ a → n y.val ≤ a →
      n ((Φ x).val - (Φ y).val) ≤ 1 / 2 * n (x.val - y.val)) →
    ∀ x : Lie[hG], n x.val ≤ a → ∀ h : Lie[hG],
      n ((fderiv ℂ Φ x h).val) ≤ 1 / 2 * n h.val := by
  intro n hA hLip
  let T := retainedDivergenceFixedFieldEquiv hG V
  let X := ↥(retainedDivergenceFixedFieldGraph hG V).range
  let Ψ (x : X) := T (Φ (T.symm x))
  have hT (z : Lie[hG]) : ‖T z‖ = n z.val := retainedDivergenceFixedFieldEquiv_norm hG V z
  have hS (z : X) : n (T.symm z).val = ‖z‖ := by rw [← hT,T.apply_symm_apply]
  have hΨ (z : X) (hz : ‖z‖ ≤ a) : AnalyticAt ℂ Ψ z := by
    have hFor := hA (T.symm z) ((hS z).trans_le hz)
    have hBefore := T.symm.toContinuousLinearMap.analyticAt z
    exact (T.toContinuousLinearMap.analyticAt _).comp (hFor.comp hBefore)
  let D (z : X) := (fderiv ℂ Ψ z).restrictScalars ℝ
  have hD (z : X) (hz : z ∈ ball 0 a) : HasFDerivAt Ψ (D z) z :=
    ((hΨ z (mem_ball_zero_iff.1 hz).le).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have hC : ContinuousOn D (closedBall (0 : X) a) := by
    let R := ContinuousLinearMap.restrictScalarsL ℂ X X ℝ ℝ
    intro z hz
    have h := (hΨ z (mem_closedBall_zero_iff.1 hz)).fderiv.continuousAt
    exact (R.continuous.continuousAt.comp h).continuousWithinAt
  have hL : LipschitzOnWith (1 / 2 : NNReal) Ψ (ball (0 : X) a) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm,dist_eq_norm]
    change ‖T (Φ (T.symm x)) - T (Φ (T.symm y))‖ ≤ (↑(1 / 2 : NNReal) : ℝ) * ‖x-y‖
    rw [← map_sub T,hT,← hS,map_sub T.symm]
    exact hLip _ _ ((hS x).trans_le (mem_ball_zero_iff.1 hx).le)
      ((hS y).trans_le (mem_ball_zero_iff.1 hy).le)
  intro x hx h
  have hStroke := SliceConvexity.fderiv_le_closedBall ha.ne' hD hL hC (T x)
    (mem_closedBall_zero_iff.2 ((hT x).trans_le hx))
  have hComp : fderiv ℂ Ψ (T x) (T h) = T (fderiv ℂ Φ x h) := by
    have hΦ : HasFDerivAt Φ (fderiv ℂ Φ x) (T.symm (T x)) := by
      rw [T.symm_apply_apply]
      exact (hA x hx).differentiableAt.hasFDerivAt
    have hComp := T.toContinuousLinearMap.hasFDerivAt.comp (T x)
      (hΦ.comp (T x) T.symm.toContinuousLinearMap.hasFDerivAt)
    change (fderiv ℂ (⇑T.toContinuousLinearMap ∘ Φ ∘ ⇑T.symm) (T x)) (T h) = _
    rw [hComp.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,T.symm_apply_apply]
  have hN := ((D (T x)).le_opNorm (T h)).trans
    (mul_le_mul_of_nonneg_right hStroke (norm_nonneg _))
  change ‖fderiv ℂ Ψ (T x) (T h)‖ ≤ _ at hN
  rwa [hComp,hT,hT] at hN

end

end CoreLean.WalkLocal
