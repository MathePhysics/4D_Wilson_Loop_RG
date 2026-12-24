module

public import CoreLean.RetainedPotentialGradient
public import CoreLean.RetainedConstraintRemainder

@[expose] public section

/-! The cubic local norm estimate for the physical relative-average remainder. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete BlockFormDirichlet PotentialOrders Metric
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- The actual quadratic part in the space of continuous bilinear maps. -/
def retainedConstraintQuadraticL (ΩD : Set Torus) (U : Cfg) : Forms →L[ℂ] Forms →L[ℂ] Rows[ΩD] :=
  ((C2 S (fun _ => True) LogU U).compr₂ (retainedLayerRestrictL ΩD)).toContinuousBilinearMap

theorem retainedConstraintQuadraticL_apply (ΩD : Set Torus) (U : Cfg) (A B : Forms) :
    retainedConstraintQuadraticL ΩD U A B = retainedConstraintQuadratic ΩD U A B := rfl

theorem retainedConstraintQuadratic_analytic (ΩD : Set Torus) (U : Cfg) (A : Forms) :
    AnalyticAt ℂ (fun B => retainedConstraintQuadratic ΩD U B B) A := by
  let Q := retainedConstraintQuadraticL ΩD U
  have hDiag : AnalyticAt ℂ (fun B : Forms => (B,B)) A := analyticAt_id.prod analyticAt_id
  exact (Q.analyticAt_bilinear (A,A)).comp (f := fun B : Forms => (B,B)) hDiag

theorem retainedConstraintCubic_analytic (ΩD : Set Torus) {U : Cfg} {A : Forms}
    (hC : AnalyticAt ℂ (retainedConstraintRemainder ΩD U) A) :
    AnalyticAt ℂ (retainedConstraintCubic ΩD U) A :=
  hC.sub (retainedConstraintQuadratic_analytic ΩD U A)

/-- The fine and layer physical norms compare with the ambient norms
through the already constructed spacing isomorphisms. -/
theorem retainedPotential_fine_norm_le (A : Forms) :
    V[A] ≤ ‖(retainedLinearisingFineScale (N := N) S).toContinuousLinearMap‖ * ‖A‖ := by
  rw [← retainedLinearisingFineScale_norm A]
  exact (retainedLinearisingFineScale (N := N) S).toContinuousLinearMap.le_opNorm A

theorem retainedPotential_layer_norm_le (ΩD : Set Torus) (ν : Rows[ΩD]) :
    ‖ν‖ ≤ ‖(retainedLinearisingLayerScale (N := N) ΩD).symm.toContinuousLinearMap‖ *
      retainedLinearisingLayerNorm ΩD (fun _ => 1) ν := by
  let Y := retainedLinearisingLayerScale (N := N) ΩD
  rw [← retainedLinearisingLayerScale_norm ΩD ν]
  have h := Y.symm.toContinuousLinearMap.le_opNorm (Y ν)
  change ‖Y.symm (Y ν)‖ ≤ _ at h
  rwa [Y.symm_apply_apply] at h

/-- Integrate the checked cubic derivative estimate in the physical row norm. -/
theorem retainedConstraintCubic_order (ΩD : Set Torus) {U : Cfg} {δ c₄ η C₂ C₃ C_Q C_K : ℝ}
    (hδ : 0 ≤ δ) (hc₄ : 0 < c₄) (hC₃ : 0 ≤ C₃)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ η C₂ C₃ C_Q C_K) :
    Order (retainedConstraintCubic ΩD U) 3 := by
  let X := (retainedLinearisingFineScale (N := N) S).toContinuousLinearMap
  let Y := (retainedLinearisingLayerScale (N := N) ΩD).symm.toContinuousLinearMap
  let K := (2 * (S.L : ℝ) / c₄) * (C₃ * S.L * retainedAverageWeightLoss S δ)
  let r := c₄ / (2 * (S.L : ℝ) * (‖X‖ + 1))
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hr : 0 < r := div_pos hc₄ (by positivity)
  have hK : 0 ≤ K := by dsimp only [K,retainedAverageWeightLoss]; positivity
  have hSmall (A : Forms) (hA : ‖A‖ < r) : (S.L : ℝ) * V[A] ≤ c₄ / 2 := by
    have hb := mul_le_mul_of_nonneg_left (retainedPotential_fine_norm_le A) hL.le
    have h := (le_div_iff₀ (show 0 < 2 * (S.L : ℝ) * (‖X‖ + 1) by positivity)).1 hA.le
    nlinarith only [hb,h,mul_nonneg hL.le (norm_nonneg A)]
  have hAn : AnalyticOnNhd ℂ (retainedConstraintCubic ΩD U) (ball 0 r) := by
    intro A hA
    have h := hSmall A (mem_ball_zero_iff.1 hA)
    exact retainedConstraintCubic_analytic ΩD (hR.analytic A (h.trans_lt (by linarith)))
  have hV0 : V[(0 : Forms)] = 0 := by
    rw [← retainedLinearisingFineScale_norm (0 : Forms), map_zero, norm_zero]
  have hC0 : retainedConstraintRemainder ΩD U 0 = 0 := by
    have h := hR.value_bound 0 (by simpa only [hV0,mul_zero] using hc₄)
    have h' : RetainedPairLayerBound ΩD (fun _ => 1) (-1) (retainedConstraintRemainder ΩD U 0) 0 := by
      simpa only [hV0,zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero] using h
    have hz := (retainedLinearisingLayerNorm_le ΩD _ _ (le_refl (0 : ℝ))).2 h'
    exact norm_le_zero_iff.1 ((retainedPotential_layer_norm_le ΩD _).trans
      (by simpa only [mul_zero] using mul_le_mul_of_nonneg_left hz (norm_nonneg Y)))
  have h0 : retainedConstraintCubic ΩD U 0 = 0 := by
    change retainedConstraintRemainder ΩD U 0 - retainedConstraintQuadratic ΩD U 0 0 = 0
    rw [hC0,← retainedConstraintQuadraticL_apply,map_zero,sub_zero]
  have hW : RetainedAverageWeight S δ (fun _ => 1) := retainedLinearisingWeight_one (δ / 8) (by positivity)
  refine order_three_of_derivative (C := ‖Y‖ * K * ‖X‖^3) (by positivity) hr h0 hAn ?_
  intro A hA
  refine (fderiv ℂ (retainedConstraintCubic ΩD U) A).opNorm_le_bound (by positivity) fun B => ?_
  let ν := fderiv ℂ (retainedConstraintCubic ΩD U) A B
  have hBound := hR.third_bound (fun _ => 1) hW A B (hSmall A hA)
  have hVA := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) A
  have hVB := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) B
  have hν : retainedLinearisingLayerNorm ΩD (fun _ => 1) ν ≤ K * V[A]^2 * V[B] :=
    (retainedLinearisingLayerNorm_le ΩD _ ν (mul_nonneg (mul_nonneg hK (sq_nonneg _)) hVB)).2 hBound
  calc
    ‖ν‖ ≤ ‖Y‖ * retainedLinearisingLayerNorm ΩD (fun _ => 1) ν := retainedPotential_layer_norm_le ΩD ν
    _ ≤ ‖Y‖ * (K * V[A]^2 * V[B]) := mul_le_mul_of_nonneg_left hν (norm_nonneg Y)
    _ ≤ ‖Y‖ * (K * (‖X‖ * ‖A‖)^2 * (‖X‖ * ‖B‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hVA (retainedPotential_fine_norm_le A) 2) hK)
        (retainedPotential_fine_norm_le B) hVB (by positivity)) (norm_nonneg Y)
    _ = (‖Y‖ * K * ‖X‖^3) * ‖A‖^2 * ‖B‖ := by ring

end

end CoreLean.WalkLocal
