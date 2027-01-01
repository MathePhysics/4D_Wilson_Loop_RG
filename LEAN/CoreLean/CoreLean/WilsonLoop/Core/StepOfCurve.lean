module

public import CoreLean.WilsonLoop.Core.FlowDatum
public import CoreLean.WilsonLoop.Core.MinimiserSecondOrder
public import CoreLean.WilsonLoop.Core.ProductFormDifference

/-!
# The form of a step along a holomorphic curve

Core, `lem:collar-flow`, `eq:flow-equation`.  At one bond, let `u(σ)` be a holomorphic curve, and let
`W = g u(0) g'⁻¹`.  If the derivative of `g u(σ) g'⁻¹` at `σ = 0` is `ia(ℓ - D_Wκ)W`, then the
transformation by `e^{-iσκ}` removes the gauge term, and the curve is `e^{iX}W` with
`X = σaℓ + O(σ²)`.

## Main statements

* `CoreLean.WilsonLoop.exists_form_of_curve`.

## References

* Core `lem:collar-flow`, `eq:flow-gauge-equation`, `eq:flow-equation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Metric LatticePaths

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The form of a step at one bond** (Core, `eq:flow-gauge-equation`, `eq:flow-equation`).  Let `u(σ)`,
`|σ| < ϱ`, be a holomorphic curve of invertible matrices which together with their inverses are at most
`3`, let `W = g u(0) g'⁻¹` with `‖Ad_g X‖ ≤ 3‖X‖`, and let `κ`, `κ'` with `ϱ‖κ‖, ϱ‖Ad_Wκ'‖ ≤ 1/4` be the
values of a gauge function at the ends of the bond.  If `g u(σ) g'⁻¹` has the derivative
`ia(ℓ - a⁻¹(Ad_Wκ' - κ))W` at `σ = 0`, then for `864|h| ≤ ρ₁ϱ`, where `0 < ρ₁ ≤ 1/2`, the matrix
`F = e^{-ihκ} g u(h) g'⁻¹ e^{ihκ'} W⁻¹` is within `ρ₁` of `1`, and `F = e^{iX}` with
`‖X - haℓ‖ ≤ 10⁶(|h|/(ρ₁ϱ))²`. -/
theorem exists_form_of_curve {u : ℂ → (Mat)ˣ} {g g' W : (Mat)ˣ} {κ κ' ℓ : Mat} {a : ℂ} {ϱ ρ₁ : ℝ}
    (ha : a ≠ 0) (hϱ : 0 < ϱ) (hρ₁ : 0 < ρ₁) (hρ₁' : ρ₁ ≤ 1 / 2)
    (hu : DifferentiableOn ℂ (fun σ ↦ (u σ : Mat)) (ball 0 ϱ))
    (hu₃ : ∀ σ ∈ ball (0 : ℂ) ϱ, ‖(u σ : Mat)‖ ≤ 3) (hu₀ : ‖((u 0)⁻¹ : (Mat)ˣ).val‖ ≤ 3)
    (hW : W = g * u 0 * g'⁻¹) (hg : ∀ X : Mat, ‖Ad g X‖ ≤ 3 * ‖X‖) (hκ : ϱ * ‖κ‖ ≤ 1 / 4)
    (hκ' : ϱ * ‖Ad W κ'‖ ≤ 1 / 4)
    (hd : HasDerivAt (fun σ ↦ ((g * u σ * g'⁻¹ : (Mat)ˣ) : Mat))
      ((Complex.I * a) • (ℓ - a⁻¹ • (Ad W κ' - κ)) * (W : Mat)) 0) {h : ℂ}
    (hh : 864 * ‖h‖ ≤ ρ₁ * ϱ) :
    ‖((expU (h • (-Complex.I) • κ) * (g * u h * g'⁻¹) * (expU (h • (-Complex.I) • κ'))⁻¹ * W⁻¹ :
      (Mat)ˣ) : Mat) - 1‖ ≤ ρ₁ ∧
    ∃ X : Mat, X = (-Complex.I) • LogM ((expU (h • (-Complex.I) • κ) * (g * u h * g'⁻¹) *
        (expU (h • (-Complex.I) • κ'))⁻¹ * W⁻¹ : (Mat)ˣ) : Mat) ∧
      expU (Complex.I • X) * W =
        expU (h • (-Complex.I) • κ) * (g * u h * g'⁻¹) * (expU (h • (-Complex.I) • κ'))⁻¹ ∧
      ‖X - (h * a) • ℓ‖ ≤ 10 ^ 6 * (‖h‖ / (ρ₁ * ϱ)) ^ 2 := by
  obtain ⟨F, hF⟩ : ∃ F : ℂ → (Mat)ˣ, F = fun σ ↦ expU (σ • (-Complex.I) • κ) * (g * u σ * g'⁻¹) *
    (expU (σ • (-Complex.I) • κ'))⁻¹ * W⁻¹ := ⟨_, rfl⟩
  have hF₀ : F 0 = 1 := by
    rw [hF]
    simp only [zero_smul, expU_zero, one_mul, inv_one, mul_one]
    rw [← hW, mul_inv_cancel]
  have hneg (σ : ℂ) : (expU (σ • (-Complex.I) • κ'))⁻¹ = expU (σ • Complex.I • κ') := by
    rw [expU_inv]
    congr 1
    rw [← smul_neg, neg_smul, neg_neg]
  -- the curve as a product of bounded factors
  have hFeq (σ : ℂ) : F σ = expU (σ • (-Complex.I) • κ) * (g * (u σ * (u 0)⁻¹) * g⁻¹) *
      expU (σ • Complex.I • Ad W κ') := by
    have h₁ : expU (σ • Complex.I • Ad W κ') = W * (expU (σ • (-Complex.I) • κ'))⁻¹ * W⁻¹ := by
      have h₂ : σ • Complex.I • Ad W κ' = Ad W (σ • Complex.I • κ') := by rw [Ad_smul, Ad_smul]
      rw [h₂, RelativeAverage.expU_Ad, hneg]
    rw [h₁, hF, hW]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  have hexp {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) ϱ) {c : ℂ} (hc : ‖c‖ = 1) {Y : Mat}
      (hY : ϱ * ‖Y‖ ≤ 1 / 4) : ‖(expU (σ • c • Y) : Mat)‖ ≤ 2 := by
    have hσ' : ‖σ‖ ≤ ϱ := (mem_ball_zero_iff.1 hσ).le
    have h₁ : ‖σ • c • Y‖ ≤ 1 / 4 := by
      rw [norm_smul, norm_smul, hc, one_mul]
      exact (mul_le_mul_of_nonneg_right hσ' (norm_nonneg Y)).trans hY
    have h₂ : ‖(expU (σ • c • Y) : Mat) - 1‖ ≤ 2 * ‖σ • c • Y‖ := by
      rw [expU_val]
      exact RetainedSmallField.norm_exp_sub_one_le_two (h₁.trans (by norm_num))
    have h₃ : ‖(expU (σ • c • Y) : Mat)‖ ≤ 1 + 2 * ‖σ • c • Y‖ :=
      RetainedSmallField.norm_le_one_add_of_sub h₂
    linarith only [h₁, h₃]
  have hF108 (σ : ℂ) (hσ : σ ∈ ball (0 : ℂ) ϱ) : ‖(F σ : Mat)‖ ≤ 108 := by
    have h₁ := hexp hσ (c := -Complex.I) (by rw [norm_neg, Complex.norm_I]) hκ
    have h₂ := hexp hσ (c := Complex.I) Complex.norm_I hκ'
    have h₃ : ‖((g * (u σ * (u 0)⁻¹) * g⁻¹ : (Mat)ˣ) : Mat)‖ ≤ 27 := by
      have h₄ : ((g * (u σ * (u 0)⁻¹) * g⁻¹ : (Mat)ˣ) : Mat) = Ad g ((u σ * (u 0)⁻¹ : (Mat)ˣ) : Mat) := by
        rw [Ad, Units.val_mul, Units.val_mul]
      rw [h₄]
      refine (hg _).trans ?_
      have h₅ : ‖((u σ * (u 0)⁻¹ : (Mat)ˣ) : Mat)‖ ≤ 3 * 3 := by
        rw [Units.val_mul]
        exact (norm_mul_le _ _).trans (mul_le_mul (hu₃ σ hσ) hu₀ (norm_nonneg _) (by norm_num))
      linarith only [h₅]
    rw [hFeq, Units.val_mul, Units.val_mul]
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul h₁ h₃ (norm_nonneg _) (by norm_num))) h₂ (norm_nonneg _) (by norm_num)).trans ?_)
    norm_num
  have hFd : DifferentiableOn ℂ (fun σ ↦ (F σ : Mat)) (ball 0 ϱ) := by
    have he (c : ℂ) (Y : Mat) : Differentiable ℂ (fun σ : ℂ ↦ (expU (σ • c • Y) : Mat)) := fun σ ↦
      (analyticAt_expU (N := N) (f := fun σ : ℂ ↦ σ • (c • Y)) (e := σ)
        (analyticAt_id.smul analyticAt_const) 1).differentiableAt.congr_of_eventuallyEq
        (.of_forall fun z ↦ by simp only [one_smul])
    have h₁ : (fun σ ↦ (F σ : Mat)) = fun σ ↦ (expU (σ • (-Complex.I) • κ) : Mat) *
        ((g : Mat) * ((u σ : Mat) * (((u 0)⁻¹ : (Mat)ˣ) : Mat)) * ((g⁻¹ : (Mat)ˣ) : Mat)) *
          (expU (σ • Complex.I • Ad W κ') : Mat) := by
      funext σ
      rw [hFeq]
      simp only [Units.val_mul]
    rw [h₁]
    exact ((he _ κ).differentiableOn.mul (((hu.mul_const _).const_mul _).mul_const _)).mul
      (he _ _).differentiableOn
  -- the derivative of the curve
  have hFder : HasDerivAt (fun σ ↦ (F σ : Mat)) ((Complex.I * a) • ℓ) 0 := by
    have h₁ := ((hasDerivAt_expU_smul ((-Complex.I) • κ)).mul hd).mul
      (hasDerivAt_expU_smul (Complex.I • κ'))
    have h₂ := h₁.mul_const ((W⁻¹ : (Mat)ˣ) : Mat)
    refine (h₂.congr_of_eventuallyEq (.of_forall fun σ ↦ ?_)).congr_deriv ?_
    · rw [hF]
      simp only [hneg, Units.val_mul, Pi.mul_apply]
    · have h₃ : ((g * u 0 * g'⁻¹ : (Mat)ˣ) : Mat) = (W : Mat) := congrArg Units.val hW.symm
      simp only [Pi.mul_apply, zero_smul, expU_zero, Units.val_one, one_mul, mul_one, h₃]
      have h₄ : a⁻¹ • (Ad W κ' - κ) = a⁻¹ • (Ad W κ' - κ) := rfl
      have h₅ : (Complex.I * a) • (ℓ - a⁻¹ • (Ad W κ' - κ)) =
          (Complex.I * a) • ℓ - Complex.I • (Ad W κ' - κ) := by
        rw [smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ ha, mul_one]
      have h₆ : (W : Mat) * (Complex.I • κ') * ((W⁻¹ : (Mat)ˣ) : Mat) = Complex.I • Ad W κ' := by
        rw [Ad, mul_smul_comm, smul_mul_assoc]
      rw [h₅, add_mul, h₆, add_mul, mul_assoc, mul_assoc, Units.mul_inv, mul_one, mul_one]
      module
  -- the curve is near `1`
  have hσ₁ (σ : ℂ) (hσ : 432 * ‖σ‖ ≤ ρ₁ * ϱ) : ‖(F σ : Mat) - 1‖ ≤ ρ₁ := by
    have hq : ‖σ‖ ≤ ϱ / 2 := by
      have h₁ : ρ₁ * ϱ ≤ 1 / 2 * ϱ := mul_le_mul_of_nonneg_right hρ₁' hϱ.le
      linarith only [h₁, hσ, norm_nonneg σ]
    have h₁ := norm_sub_le_of_scaling (f := fun z : ℂ ↦ (F (z * σ) : Mat)) (q := ‖σ‖) (c := ϱ / 2)
      (M := 108) (norm_nonneg σ) hq (by positivity) fun z hz ↦ by
        have hz' : z * σ ∈ ball (0 : ℂ) ϱ := by
          rw [mem_ball_zero_iff, norm_mul]; linarith only [hz, hϱ]
        refine ⟨?_, hF108 _ hz'⟩
        exact DifferentiableAt.comp (𝕜 := ℂ) (g := fun σ ↦ (F σ : Mat)) (f := fun z : ℂ ↦ z * σ) z
          (hFd.differentiableAt (isOpen_ball.mem_nhds hz')) (differentiableAt_id.mul_const σ)
    simp only [one_mul, zero_mul, hF₀, Units.val_one] at h₁
    refine h₁.trans ?_
    rw [div_div_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hϱ]
    linarith only [hσ]
  obtain ⟨ϱ₁, hϱ₁⟩ : ∃ ϱ₁ : ℝ, ϱ₁ = ρ₁ * ϱ / 432 := ⟨_, rfl⟩
  have hϱ₁p : 0 < ϱ₁ := by rw [hϱ₁]; positivity
  have hball {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) ϱ₁) : 432 * ‖σ‖ ≤ ρ₁ * ϱ := by
    have h₁ := (mem_ball_zero_iff.1 hσ).le
    rw [hϱ₁, le_div_iff₀ (by norm_num)] at h₁
    linarith only [h₁]
  have hsub : ball (0 : ℂ) ϱ₁ ⊆ ball 0 ϱ := ball_subset_ball (by
    rw [hϱ₁, div_le_iff₀ (by norm_num)]
    have h₁ : ρ₁ * ϱ ≤ 1 / 2 * ϱ := mul_le_mul_of_nonneg_right hρ₁' hϱ.le
    linarith only [h₁, hϱ])
  have h1 {σ : ℂ} (hσ : 432 * ‖σ‖ ≤ ρ₁ * ϱ) : ‖(F σ : Mat) - 1‖ < 1 :=
    (hσ₁ σ hσ).trans_lt (by linarith only [hρ₁'])
  -- the logarithm of the curve
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ → Mat, Y = fun σ ↦ (-Complex.I) • LogM (F σ : Mat) := ⟨_, rfl⟩
  have hYd : DifferentiableOn ℂ Y (ball 0 ϱ₁) := fun σ hσ ↦ by
    rw [hY]
    have h₁ : DifferentiableAt ℂ (fun σ ↦ LogM (F σ : Mat)) σ :=
      DifferentiableAt.comp (𝕜 := ℂ) (g := LogM (N := N)) (f := fun σ ↦ (F σ : Mat)) σ
        (analyticOnNhd_LogM (F σ : Mat) (h1 (hball hσ))).differentiableAt
        (hFd.differentiableAt (isOpen_ball.mem_nhds (hsub hσ)))
    exact (h₁.const_smul (-Complex.I)).differentiableWithinAt
  have hYb (σ : ℂ) (hσ : σ ∈ ball (0 : ℂ) ϱ₁) : ‖Y σ‖ ≤ 1 := by
    have h₁ := (hσ₁ σ (hball hσ)).trans hρ₁'
    have h₂ := RegularAverages.norm_LogM_le h₁
    rw [hY, norm_smul, norm_neg, Complex.norm_I, one_mul]
    linarith only [h₁, h₂]
  have hYder : HasDerivAt Y (a • ℓ) 0 := by
    have h₁ : HasDerivAt (fun σ ↦ LogM (F σ : Mat)) ((Complex.I * a) • ℓ) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (l := LogM (N := N)) (f := fun σ ↦ (F σ : Mat)) (0 : ℂ)
        (RelativeAverage.hasFDerivAt_LogM_one (N := N)) hFder (by rw [hF₀, Units.val_one])
    have h₂ := h₁.const_smul (-Complex.I)
    rw [hY]
    refine h₂.congr_deriv ?_
    rw [smul_smul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hY₀ : Y 0 = 0 := by rw [hY]; simp only [hF₀, Units.val_one, LogM_one, smul_zero]
  have h₂ : 2 * ‖h‖ ≤ ϱ₁ := by
    rw [hϱ₁, le_div_iff₀ (by norm_num)]; linarith only [hh]
  have h₃ : 432 * ‖h‖ ≤ ρ₁ * ϱ := by linarith only [hh, norm_nonneg h]
  have key := norm_sub_sub_smul_le_of_ball (f := Y) (M := 1) hϱ₁p hYd hYb hYder h₂
  have hFh : F h = expU (h • (-Complex.I) • κ) * (g * u h * g'⁻¹) *
    (expU (h • (-Complex.I) • κ'))⁻¹ * W⁻¹ := by rw [hF]
  rw [← hFh]
  refine ⟨hσ₁ h h₃, Y h, by rw [hY], ?_, ?_⟩
  · have h₄ : expU (Complex.I • Y h) = F h := Units.ext (by
      rw [expU_val, hY]
      simp only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      exact exp_LogM (h1 h₃))
    rw [h₄, hFh, inv_mul_cancel_right]
  · rw [hY₀, sub_zero, smul_smul] at key
    refine key.trans ?_
    have h₅ : ‖h‖ / ϱ₁ = 432 * (‖h‖ / (ρ₁ * ϱ)) := by
      rw [hϱ₁]
      have := hρ₁.ne'
      have := hϱ.ne'
      field_simp
    rw [h₅, mul_pow]
    have h₆ : 0 ≤ (‖h‖ / (ρ₁ * ϱ)) ^ 2 := sq_nonneg _
    linarith only [h₆]

end CoreLean.WilsonLoop
