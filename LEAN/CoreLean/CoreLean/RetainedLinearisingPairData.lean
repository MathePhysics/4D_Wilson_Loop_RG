module

public import CoreLean.RetainedLinearisingPairNorms

@[expose] public section

/-! The physical estimates give the data of the existing contraction theorem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "Rows[" ΩD "]" => (Layer[ΩD] → Mat)

theorem retainedLinearisingWeight_mono (w : Bp S → ℝ) {θ δ : ℝ}
    (hθ : θ ≤ δ / 8) (hw : landauWeightOfRate θ w) : RetainedAverageWeight S δ w := by
  refine ⟨hw.1, fun y z => (hw.2 y z).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right hθ (S.dF_nonneg y.val z.val))) (hw.1 z).le

theorem retainedLinearisingRadius_conditions {B c₄ κ κ' : ℝ}
    (hB : 0 ≤ B) (hc₄ : 0 < c₄) (hκ : 0 < κ) (hκ' : 0 < κ') :
    let a := retainedLinearisingRadius S.L c₄ κ κ' B
    0 < a ∧ (1 + B) * a ≤ c₄ / (2 * S.L) ∧
    κ * (1 + B)^2 * a ≤ 1 ∧ 2 * κ' * (1 + B)^2 * a ≤ 1 := by
  dsimp only [retainedLinearisingRadius]
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hB' : 0 < 1 + B := by linarith
  constructor
  · exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  split_ands
  · rw [mul_comm, ← le_div_iff₀ hB', div_div]
    exact min_le_left _ _
  · rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < κ * (1 + B)^2)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 2 * κ' * (1 + B)^2)]
    exact (min_le_right _ _).trans (min_le_right _ _)

/-- Formula for the nonlinear term in spacing-scaled coordinates. -/
def retainedLinearisingScaledRemainder (ΩD : Set Torus) (U : Cfg) (A : Forms) : Rows[ΩD] :=
  retainedLinearisingLayerScale ΩD (retainedConstraintRemainder ΩD U
    ((retainedLinearisingFineScale S).symm A))

theorem retainedLinearisingScaledRemainder_analytic (ΩD : Set Torus) {U : Cfg}
    {δ c₄ c₄''' C₂ C₃ C_Q C_K : ℝ}
    (hRem : RetainedConstraintRemainderAt ΩD U δ c₄ c₄''' C₂ C₃ C_Q C_K)
    {A : Forms} (hA : (S.L : ℝ) * ‖A‖ < c₄) :
    AnalyticAt ℂ (retainedLinearisingScaledRemainder ΩD U) A := by
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedLinearisingLayerScale (N := N) ΩD
  have hFine : landauValueNorm (fun _ => 1) (-1) (X.symm A) = ‖A‖ := by
    rw [← retainedLinearisingFineScale_norm, show X (X.symm A) = A from X.apply_symm_apply A]
  have ha := hRem.analytic (X.symm A) (by simpa only [Set.mem_setOf_eq, hFine] using hA)
  exact (Y.toContinuousLinearMap.analyticAt _).comp
    (ha.comp (f := (X.symm : Forms → Forms)) (X.symm.toContinuousLinearMap.analyticAt A))

theorem retainedLinearisingScaledRemainder_fderiv (ΩD : Set Torus) {U : Cfg} {A : Forms}
    (hA : AnalyticAt ℂ (retainedConstraintRemainder ΩD U) ((retainedLinearisingFineScale S).symm A))
    (B : Forms) :
    fderiv ℂ (retainedLinearisingScaledRemainder ΩD U) A B =
      retainedLinearisingLayerScale ΩD (fderiv ℂ (retainedConstraintRemainder ΩD U)
        ((retainedLinearisingFineScale S).symm A) ((retainedLinearisingFineScale S).symm B)) := by
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedLinearisingLayerScale (N := N) ΩD
  have h := Y.toContinuousLinearMap.hasFDerivAt.comp A
    (hA.differentiableAt.hasFDerivAt.comp A X.symm.toContinuousLinearMap.hasFDerivAt)
  exact congrArg (fun D : Forms →L[ℂ] Rows[ΩD] => D B) h.fderiv

private theorem layerNorm_derivative_bound (ΩD : Set Torus) {U : Cfg} (A B : Forms)
    {δ c₄ c₄''' C₂ C₃ C_Q C_K θ : ℝ} (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 8) (hC₃ : 0 ≤ C₃)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ c₄''' C₂ C₃ C_Q C_K)
    (hA : (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) A < c₄) :
    retainedLinearisingLayerNorm ΩD (fun _ => 1) (fderiv ℂ (retainedConstraintRemainder ΩD U) A B) ≤
      ((C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ) *
        landauValueNorm (fun _ => 1) (-1) A * landauValueNorm (fun _ => 1) (-1) B := by
  have hL : 0 ≤ (S.L : ℝ) := Nat.cast_nonneg _
  have hLoss : 0 ≤ retainedAverageWeightLoss S δ := by unfold retainedAverageWeightLoss; positivity
  have hCoeff : 0 ≤ (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ :=
    mul_nonneg (mul_nonneg (add_nonneg hC₃ zero_le_one) hL) hLoss
  have hAn := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) A
  have hBn := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) B
  apply (retainedLinearisingLayerNorm_le ΩD _ _ (mul_nonneg (mul_nonneg hCoeff hAn) hBn)).2
  have hOne : RetainedAverageWeight S δ (fun _ => 1) :=
    retainedLinearisingWeight_mono (fun _ => 1) hθδ (retainedLinearisingWeight_one (S := S) θ hθ)
  have h := hR.derivative_bound (fun _ => 1) hOne A B hA
  intro c
  exact (h c).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hL) hLoss)
    hAn) hBn)

theorem retainedLinearisingScaledRemainder_fderiv_le (ΩD : Set Torus) {U : Cfg} {A : Forms}
    {δ c₄ c₄''' C₂ C₃ C_Q C_K θ : ℝ} (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 8) (hC₃ : 0 ≤ C₃)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ c₄''' C₂ C₃ C_Q C_K)
    (hA : (S.L : ℝ) * ‖A‖ < c₄) :
    ‖fderiv ℂ (retainedLinearisingScaledRemainder ΩD U) A‖ ≤
      ((C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ) * ‖A‖ := by
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedLinearisingLayerScale (N := N) ΩD
  let K := (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
  have hFine (Z : Forms) : landauValueNorm (fun _ => 1) (-1) (X.symm Z) = ‖Z‖ :=
    (retainedLinearisingFineScale_norm (X.symm Z)).symm.trans
      (congrArg (fun V : Forms => ‖V‖) (X.apply_symm_apply Z))
  have hChart : (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) (X.symm A) < c₄ := by rw [hFine A]; exact hA
  have hAn := hR.analytic (X.symm A) hChart
  have hK : 0 ≤ K := by dsimp only [K, retainedAverageWeightLoss]; positivity
  let F' : Forms →L[ℂ] Rows[ΩD] := fderiv ℂ (retainedLinearisingScaledRemainder ΩD U) A
  change ‖F'‖ ≤ K * ‖A‖
  refine F'.opNorm_le_bound (mul_nonneg hK (norm_nonneg A)) fun B => ?_
  let z := fderiv ℂ (retainedConstraintRemainder ΩD U) (X.symm A) (X.symm B)
  calc
    ‖fderiv ℂ (retainedLinearisingScaledRemainder ΩD U) A B‖ = ‖Y z‖ :=
      congrArg (fun ν : Rows[ΩD] => ‖ν‖) (retainedLinearisingScaledRemainder_fderiv ΩD (A := A) hAn B)
    _ = retainedLinearisingLayerNorm ΩD (fun _ => 1) z := retainedLinearisingLayerScale_norm ΩD z
    _ ≤ K * landauValueNorm (fun _ => 1) (-1) (X.symm A) * landauValueNorm (fun _ => 1) (-1) (X.symm B) :=
      layerNorm_derivative_bound ΩD (X.symm A) (X.symm B) hθ hθδ hC₃ hR hChart
    _ = K * ‖A‖ * ‖B‖ := congrArg₂ (fun s t : ℝ => K * s * t) (hFine A) (hFine B)

/-- Build the existing contraction data from the physical weighted bounds. -/
def retainedLinearisingData (ΩD : Set Torus) {U : Cfg} (H : Rows[ΩD] →ₗ[ℂ] Forms)
    {B θ δ c₄ c₄''' C₂ C₃ C_Q C_K : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 8)
    (hc₄ : 0 < c₄) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hH : RetainedLinearisingHBound ΩD U H B θ)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ c₄''' C₂ C₃ C_Q C_K) :
    Linearising.Data Forms Rows[ΩD] := by
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedLinearisingLayerScale (N := N) ΩD
  let κ := (C₂ + 1) * (S.L : ℝ)^2
  let κ' := (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hLoss : 0 < retainedAverageWeightLoss S δ := by unfold retainedAverageWeightLoss; positivity
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hκ' : 0 < κ' := by dsimp only [κ']; positivity
  let a := retainedLinearisingRadius S.L c₄ κ κ' B
  obtain ⟨ha, h₁, h₂, h₃⟩ := retainedLinearisingRadius_conditions (S := S) hB hc₄ hκ hκ'
  let r := c₄ / (2 * S.L)
  have hab (A : Forms) (hA : ‖A‖ ≤ r) : (S.L : ℝ) * ‖A‖ < c₄ := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (S.L : ℝ))).1 hA
    nlinarith
  have hFine (A : Forms) : landauValueNorm (fun _ => 1) (-1) (X.symm A) = ‖A‖ := by
    rw [← retainedLinearisingFineScale_norm, show X (X.symm A) = A from X.apply_symm_apply A]
  have hLayer (ν : Rows[ΩD]) : retainedLinearisingLayerNorm ΩD (fun _ => 1) (Y.symm ν) = ‖ν‖ := by
    rw [← retainedLinearisingLayerScale_norm, show Y (Y.symm ν) = ν from Y.apply_symm_apply ν]
  let HC := X.toContinuousLinearMap.comp (H.toContinuousLinearMap.comp Y.symm.toContinuousLinearMap)
  let C := retainedLinearisingScaledRemainder ΩD U
  refine ⟨HC, C, fderiv ℂ C, B, κ, κ', r, a, hB, hκ.le, hκ'.le, ha, ?_, ?_, ?_, ?_, h₁, h₂, h₃⟩
  · intro ν
    change ‖X (H (Y.symm ν))‖ ≤ B * ‖ν‖
    rw [retainedLinearisingFineScale_norm, ← hLayer ν]
    exact (le_max_left _ _).trans (hH _ (retainedLinearisingWeight_one θ hθ) _)
  · intro A hA
    change ‖Y (retainedConstraintRemainder ΩD U (X.symm A))‖ ≤ κ * ‖A‖^2
    rw [retainedLinearisingLayerScale_norm]
    apply (retainedLinearisingLayerNorm_le _ _ _ (by positivity)).2
    have h := hR.value_bound (X.symm A) (by rw [hFine]; exact hab A hA)
    intro c
    refine (h c).trans ?_
    rw [hFine]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  · intro A hA
    exact (retainedLinearisingScaledRemainder_analytic ΩD hR (hab A hA)).differentiableAt.hasFDerivAt
  · intro A hA
    exact retainedLinearisingScaledRemainder_fderiv_le ΩD hθ hθδ hC₃ hR (hab A hA)

end

end CoreLean.WalkLocal
