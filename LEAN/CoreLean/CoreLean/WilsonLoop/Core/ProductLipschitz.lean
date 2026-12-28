module

public import CoreLean.Psi
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzLipschitz

/-!
# The product of exponentials on the domain of the Core

The function `Ψ(X, Y) = i⁻¹ log(e^{iX}e^{iY})` (`CoreLean.psi`) of `lem:product`, for matrices of
the sizes of the Core: `Ψ` lies in `𝔤ᶜ` for `X, Y ∈ 𝔤ᶜ` with `‖X‖, ‖Y‖ < 1/4`, and the estimate
`eq:product-lipschitz` holds with `C_Ψ = 64` for matrices of norm at most `1/8`.  Upstream has both
for smaller matrices: `CoreLean.psi_mem` for `‖X‖ + ‖Y‖ < 1/10`, and `CoreLean.psi_lipschitz` for
norms at most `1/32`, with the constant `256`.

## Main statements

* `norm_psi_le_of_lt`: `‖Ψ(X, Y)‖ ≤ log 3 ≤ 3/2` for `‖X‖, ‖Y‖ < 1/4`.
* `psi_mem_lieC`: `Ψ(X, Y) ∈ 𝔤ᶜ`.
* `norm_psi_sub_psi_sub_sub_le`: `eq:product-lipschitz`.
* `norm_inv_smul_psi_sub_sub_sub_le`: the same for `a⁻¹Ψ(aX, aY)`, the form of the product
  `e^{iaX}e^{iaY}` at the spacing `a`.
* `expU_inv_smul_psi`: `e^{ia·a⁻¹Ψ(aX, aY)} = e^{iaX}e^{iaY}`.

## References

* Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:product`, `eq:product-lipschitz`.
-/

public section

open Metric Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {X Y X' Y' : Matrix (Fin N) (Fin N) ℂ}

/-- `‖X‖ + ‖Y‖ < 1/2 < log 2` for `‖X‖, ‖Y‖ < 1/4`: the domain of `Ψ` in the Core. -/
theorem norm_add_norm_lt_log_two (hX : ‖X‖ < 1 / 4) (hY : ‖Y‖ < 1 / 4) :
    ‖X‖ + ‖Y‖ < Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this
  linarith

/-- **The size of `Ψ`** (Core, the proof of `lem:product`): `‖Ψ(X, Y)‖ ≤ log 3 ≤ 3/2` for
`‖X‖, ‖Y‖ < 1/4`. -/
theorem norm_psi_le_of_lt (hX : ‖X‖ < 1 / 4) (hY : ‖Y‖ < 1 / 4) : ‖psi X Y‖ ≤ 3 / 2 := by
  have hb := BakerCampbellHausdorff.norm_bch_le (𝕂 := ℂ) (X := Complex.I • X) (Y := Complex.I • Y)
    (by simpa only [CoreLean.norm_I_smul] using norm_add_norm_lt_log_two hX hY)
  rw [psi, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine hb.trans ?_
  rw [CoreLean.norm_I_smul, CoreLean.norm_I_smul]
  -- `e^{‖X‖ + ‖Y‖} ≤ e^{1/2} < 5/3`
  have h₁ : Real.exp (‖X‖ + ‖Y‖) ≤ 5 / 3 := by
    refine (Real.exp_le_exp.2 (by linarith : ‖X‖ + ‖Y‖ ≤ 1 / 2)).trans ?_
    have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have := Real.exp_one_lt_d9
    exact le_of_sq_le_sq (by norm_num at h ⊢; linarith) (by norm_num)
  have h₂ := Real.log_le_log (by norm_num) (by linarith : 1 / 3 ≤ 2 - Real.exp (‖X‖ + ‖Y‖))
  have h₃ : -Real.log (1 / 3) ≤ 3 / 2 := by
    rw [one_div, Real.log_inv, neg_neg, Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    have := Real.exp_one_gt_d9
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith
  linarith

/-- `Ψ` is holomorphic on the product of the balls of the radius `1/4`. -/
theorem differentiableOn_psi : DifferentiableOn ℂ
    (fun w : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ↦ psi w.1 w.2)
      (ball 0 (1 / 4) ×ˢ ball 0 (1 / 4)) := fun w hw ↦
  (analyticOnNhd_psi w (norm_add_norm_lt_log_two (mem_ball_zero_iff.1 hw.1)
    (mem_ball_zero_iff.1 hw.2))).differentiableAt.differentiableWithinAt

/-- **`Ψ` takes its values in `𝔤ᶜ`** (Core `lem:product`): `Ψ(X, Y) ∈ 𝔤ᶜ` for `X, Y ∈ 𝔤ᶜ` with
`‖X‖, ‖Y‖ < 1/4`.  For small matrices this is `CoreLean.psi_mem`, and `t ↦ Ψ(tX, tY)` modulo `𝔤ᶜ` is
an analytic function of `t` near the unit disc. -/
theorem psi_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) (hX : X ∈ G.lieC) (hY : Y ∈ G.lieC)
    (hX' : ‖X‖ < 1 / 4) (hY' : ‖Y‖ < 1 / 4) : psi X Y ∈ G.lieC := by
  set V := G.lieCSubmodule hG
  have : IsClosed (V : Set (Matrix (Fin N) (Fin N) ℂ)) := V.isClosed_of_finiteDimensional
  set f : ℂ → Matrix (Fin N) (Fin N) ℂ ⧸ V := fun t ↦ V.mkQL (psi (t • X) (t • Y))
  have hf : AnalyticOnNhd ℂ f (closedBall 0 1) := fun t ht ↦ by
    have ht' : ‖t‖ ≤ 1 := mem_closedBall_zero_iff.1 ht
    refine (V.mkQL.analyticAt _).comp ((analyticOnNhd_psi (t • X, t • Y) ?_).comp
      (f := fun t : ℂ ↦ (t • X, t • Y)) ((analyticAt_id.smul analyticAt_const).prod
        (analyticAt_id.smul analyticAt_const)))
    refine norm_add_norm_lt_log_two ?_ ?_ <;> rw [norm_smul] <;>
      exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans_lt ‹_›
  have h0 : f =ᶠ[nhds 0] 0 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 10)] with t ht
    have ht' := mem_ball_zero_iff.1 ht
    refine (Submodule.Quotient.mk_eq_zero V).2 (psi_mem hG (V.smul_mem t hX) (V.smul_mem t hY) ?_)
    rw [norm_smul, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg X, norm_nonneg Y]
  have h := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
    (mem_closedBall_self zero_le_one) h0 (by simp : (1 : ℂ) ∈ closedBall 0 1)
  have h' : psi X Y ∈ V := by simpa [f] using (Submodule.Quotient.mk_eq_zero V).1 h
  exact h'

/-- **`eq:product-lipschitz`** (Core `lem:product`), with `C_Ψ = 64`, for matrices of norm at most
`1/8`:
`‖Ψ(X', Y') - Ψ(X, Y) - (X' - X) - (Y' - Y)‖ ≤ 64 (‖Y'‖‖X' - X‖ + ‖X‖‖Y' - Y‖)`. -/
theorem norm_psi_sub_psi_sub_sub_le (hX : ‖X‖ ≤ 1 / 8) (hY : ‖Y‖ ≤ 1 / 8) (hX' : ‖X'‖ ≤ 1 / 8)
    (hY' : ‖Y'‖ ≤ 1 / 8) :
    ‖psi X' Y' - psi X Y - (X' - X) - (Y' - Y)‖ ≤
      64 * (‖Y'‖ * ‖X' - X‖ + ‖X‖ * ‖Y' - Y‖) := by
  have hr : (1 / 4 : ℝ) = 1 / 8 + 1 / 8 := by norm_num
  -- `Φ(X, Y) = Ψ(X, Y) - X - Y` vanishes for `Y = 0` and for `X = 0`
  set Φ : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ :=
    fun w ↦ psi w.1 w.2 - w.1 - w.2
  have hd : DifferentiableOn ℂ Φ (ball 0 (1 / 4) ×ˢ ball 0 (1 / 4)) :=
    (differentiableOn_psi.sub differentiableOn_fst).sub differentiableOn_snd
  have hB : ∀ w ∈ ball 0 (1 / 4) ×ˢ ball 0 (1 / 4), ‖Φ w‖ ≤ 2 := fun w hw ↦ by
    have h₁ := mem_ball_zero_iff.1 hw.1
    have h₂ := mem_ball_zero_iff.1 hw.2
    have h := norm_psi_le_of_lt h₁ h₂
    have := norm_sub_le (psi w.1 w.2 - w.1) w.2
    have := norm_sub_le (psi w.1 w.2) w.1
    simp only [Φ]
    linarith
  have k₁ := Complex.norm_sub_le_mul_norm_sub_snd_mul_norm_sub_fst
    (f := Φ) (a := 0) (b := 0) (R := 1 / 8) (r := 1 / 8) (s := 1 / 4) (B := 2)
    (by norm_num) (by rwa [← hr]) (by rwa [← hr])
    (fun Z hZ ↦ by
      rw [← hr, mem_ball_zero_iff] at hZ
      simp [Φ, psi_zero_right hZ])
    (mem_closedBall_zero_iff.2 hX) (mem_closedBall_zero_iff.2 hX')
    (mem_ball_zero_iff.2 (hY'.trans_lt (by norm_num)))
  have k₂ := Complex.norm_sub_le_mul_norm_sub_snd_mul_norm_sub_fst
    (f := Φ ∘ Prod.swap) (a := 0) (b := 0) (R := 1 / 8)
    (r := 1 / 8) (s := 1 / 4) (B := 2) (by norm_num)
    (by
      rw [← hr]
      exact hd.comp (differentiable_snd.prodMk differentiable_fst).differentiableOn
        fun w hw ↦ ⟨hw.2, hw.1⟩)
    (by
      rw [← hr]
      exact fun w hw ↦ hB _ ⟨hw.2, hw.1⟩)
    (fun Z hZ ↦ by
      rw [← hr, mem_ball_zero_iff] at hZ
      simp [Φ, psi_zero_left hZ])
    (mem_closedBall_zero_iff.2 hY) (mem_closedBall_zero_iff.2 hY')
    (mem_ball_zero_iff.2 (hX.trans_lt (by norm_num)))
  have e : psi X' Y' - psi X Y - (X' - X) - (Y' - Y) =
      (Φ (X', Y') - Φ (X, Y')) + (Φ (X, Y') - Φ (X, Y)) := by
    simp only [Φ]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add k₁ k₂).trans_eq ?_)
  simp only [sub_zero]
  ring

/-- **`eq:product-lipschitz` for the form of a product** at the spacing `a > 0`:
`a⁻¹Ψ(aX', aY') - a⁻¹Ψ(aX, aY)` is `(X' - X) + (Y' - Y)` up to
`64 a (‖Y'‖‖X' - X‖ + ‖X‖‖Y' - Y‖)`, for matrices of norm at most `1/(8a)`. -/
theorem norm_inv_smul_psi_sub_sub_sub_le {a : ℝ} (ha : 0 < a) (hX : a * ‖X‖ ≤ 1 / 8)
    (hY : a * ‖Y‖ ≤ 1 / 8) (hX' : a * ‖X'‖ ≤ 1 / 8) (hY' : a * ‖Y'‖ ≤ 1 / 8) :
    ‖(a : ℂ)⁻¹ • psi ((a : ℂ) • X') ((a : ℂ) • Y') - (a : ℂ)⁻¹ • psi ((a : ℂ) • X) ((a : ℂ) • Y) -
        (X' - X) - (Y' - Y)‖ ≤ 64 * a * (‖Y'‖ * ‖X' - X‖ + ‖X‖ * ‖Y' - Y‖) := by
  have nsm (M : Matrix (Fin N) (Fin N) ℂ) : ‖(a : ℂ) • M‖ = a * ‖M‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h := norm_psi_sub_psi_sub_sub_le (X := (a : ℂ) • X) (Y := (a : ℂ) • Y) (X' := (a : ℂ) • X')
    (Y' := (a : ℂ) • Y') ((nsm X).trans_le hX) ((nsm Y).trans_le hY) ((nsm X').trans_le hX')
    ((nsm Y').trans_le hY')
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : (a : ℂ)⁻¹ • psi ((a : ℂ) • X') ((a : ℂ) • Y') -
      (a : ℂ)⁻¹ • psi ((a : ℂ) • X) ((a : ℂ) • Y) - (X' - X) - (Y' - Y) =
        (a : ℂ)⁻¹ • (psi ((a : ℂ) • X') ((a : ℂ) • Y') - psi ((a : ℂ) • X) ((a : ℂ) • Y) -
          ((a : ℂ) • X' - (a : ℂ) • X) - ((a : ℂ) • Y' - (a : ℂ) • Y)) := by
    simp only [smul_sub, inv_smul_smul₀ ha']
  rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha]
  refine h.trans_eq ?_
  rw [← smul_sub, ← smul_sub, nsm, nsm, nsm, nsm]
  ring

/-- `e^{ia·a⁻¹Ψ(aX, aY)} = e^{iaX}e^{iaY}` at the spacing `a > 0`, for `a‖X‖, a‖Y‖ < 1/4`. -/
theorem expU_inv_smul_psi {a : ℝ} (ha : 0 < a) (hX : a * ‖X‖ < 1 / 4) (hY : a * ‖Y‖ < 1 / 4) :
    expU ((Complex.I * (a : ℂ)) • (a : ℂ)⁻¹ • psi ((a : ℂ) • X) ((a : ℂ) • Y)) =
      expU ((Complex.I * (a : ℂ)) • X) * expU ((Complex.I * (a : ℂ)) • Y) := by
  have nsm (M : Matrix (Fin N) (Fin N) ℂ) : ‖(a : ℂ) • M‖ = a * ‖M‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  apply Units.ext
  rw [Units.val_mul, expU_val, expU_val, expU_val, mul_smul, mul_smul, mul_smul,
    smul_inv_smul₀ (by exact_mod_cast ha.ne')]
  exact exp_I_psi (norm_add_norm_lt_log_two ((nsm X).trans_lt hX) ((nsm Y).trans_lt hY))

end CoreLean.WilsonLoop
