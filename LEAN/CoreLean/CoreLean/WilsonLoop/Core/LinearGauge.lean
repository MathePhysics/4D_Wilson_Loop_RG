module

public import CoreLean.WilsonLoop.Core.FlatNumbers
public import CoreLean.WilsonLoop.Core.ConstantShift
public import CoreLean.Psi
public import CoreLean.ChartLocal

/-!
# A gauge transformation with a linear exponent

`lem:linear-gauge` (Core, `BALABAN_CORE.tex`): the transformation `g = e^{iμ}` with `μ(x) = Σ_ν C_ν(x - x₀)_ν`, for
matrices `C_ν` in `𝔤^c`, changes the constant field `C` by terms of the second order, and acts on the other forms by an
adjoint action which varies slowly.

* `AdE`: the map `y ↦ Ad_{e^{iy}}`; `norm_AdE_second_diff_le` (`eq:adjoint-second-difference`).
* `upsilon`: `Υ(y, c, β) = i⁻¹ log(e^{iy}e^{i(c + β)}e^{-i(y + c)})` with its bounds.
* `LinChart`: coordinates of the sites of a set; `linExp`, `linGauge`: the function `μ` and the transformation `g`.
* `mult_linGauge`: the action on forms; `gaugedForm`: the form `𝐁^g`; `norm_gaugedForm_le`,
  `norm_gaugedForm_sub_le` (`eq:linear-gauge`); `norm_Ds2_expMul_sub_le` (`eq:divergence-difference`).
-/

@[expose] public section

open Set Metric NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete
  LatticePaths RelativeAverage RegularAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The adjoint action of an exponential -/

/-- The linear map `Ad_{e^{iy}}`. -/
def AdE (y : Mat) : Mat →L[ℂ] Mat := AdL (expU (Complex.I • y))

omit [NeZero N] in
lemma AdE_apply (y Z : Mat) : AdE y Z = exp (Complex.I • y) * Z * exp (-(Complex.I • y)) := by
  show Ad (expU (Complex.I • y)) Z = _
  rw [Ad, expU_inv, expU_val, expU_val]

omit [NeZero N] in
lemma norm_AdE_apply_le {y : Mat} (hy : ‖y‖ ≤ 1 / 4) (Z : Mat) : ‖AdE y Z‖ ≤ 2 * ‖Z‖ := by
  have hn : ‖Complex.I • y‖ = ‖y‖ := CoreLean.norm_I_smul y
  have h1 : ‖exp (Complex.I • y)‖ ≤ Real.exp ‖y‖ := by rw [← hn]; exact norm_exp_le' _
  have h2 : ‖exp (-(Complex.I • y))‖ ≤ Real.exp ‖y‖ := by
    have := norm_exp_le' (-(Complex.I • y)); rwa [norm_neg, hn] at this
  have h3 : Real.exp ‖y‖ * Real.exp ‖y‖ ≤ 2 := by
    rw [← Real.exp_add]
    have h4 : Real.exp (‖y‖ + ‖y‖) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith only [hy])
    exact h4.trans ((Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)).trans
      (by norm_num))
  rw [AdE_apply]
  have he := (Real.exp_pos ‖y‖).le
  calc _ ≤ Real.exp ‖y‖ * ‖Z‖ * Real.exp ‖y‖ := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) h2 (norm_nonneg _) (mul_nonneg he (norm_nonneg _)))
    _ = Real.exp ‖y‖ * Real.exp ‖y‖ * ‖Z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

omit [NeZero N] in
theorem norm_AdE_le {y : Mat} (hy : ‖y‖ ≤ 1 / 4) : ‖AdE y‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (norm_AdE_apply_le hy)

theorem norm_AdE_sub_le {y y' : Mat} (hy : ‖y‖ ≤ 1 / 32) (hy' : ‖y'‖ ≤ 1 / 32) : ‖AdE y' - AdE y‖ ≤ 8 * ‖y' - y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Z => norm_Ad_exp_sub_Ad_exp_le hy hy' Z

omit [NeZero N] in
/-- **`eq:adjoint-second-difference`**. -/
theorem norm_AdE_second_diff_le {y u w : Mat} (hy : ‖y‖ ≤ 1 / 16) (hu : ‖u‖ < 1 / 16) (hw : ‖w‖ < 1 / 16) :
    ‖(AdE (y + u + w) - AdE (y + u)) - (AdE (y + w) - AdE y)‖ ≤ 2 ^ 11 * ‖u‖ * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Z => ?_
  have he : ∀ {f : Mat × Mat → Mat}, Differentiable ℂ f → Differentiable ℂ fun p => AdE (f p) Z := fun {f} hf => by
    have e : (fun p => AdE (f p) Z) = fun p => exp (Complex.I • f p) * Z * exp (-(Complex.I • f p)) :=
      funext fun p => AdE_apply _ _
    rw [e]
    have h1 : Differentiable ℂ fun p => Complex.I • f p := fun p => (hf p).fun_const_smul _
    exact fun p => (((exp_analytic (𝕂 := ℂ) _).differentiableAt.comp p (h1 p)).mul_const Z).mul
      ((exp_analytic (𝕂 := ℂ) _).differentiableAt.comp p (h1 p).neg)
  have hc : Differentiable ℂ fun _ : Mat × Mat => y := differentiable_const y
  have d1 := he ((hc.add differentiable_fst).add differentiable_snd)
  have d2 := he (hc.add differentiable_fst)
  have d3 := he (hc.add differentiable_snd)
  have d4 := he hc
  obtain ⟨h1, -, -⟩ := holomorphic_estimates (X := Mat) (Y := Mat) (Z := Mat)
    (f := fun p => (AdE (y + p.1 + p.2) Z - AdE (y + p.1) Z) - (AdE (y + p.2) Z - AdE y Z))
    (r₁ := 1 / 16) (r₂ := 1 / 16) (M := 8 * ‖Z‖) (by norm_num) (by norm_num)
    (Differentiable.differentiableOn fun p => ((d1 p).sub (d2 p)).sub ((d3 p).sub (d4 p)))
    (fun u hu w hw => by
      have hu' := (mem_ball_zero_iff.1 hu).le
      have hw' := (mem_ball_zero_iff.1 hw).le
      have b1 := norm_AdE_apply_le (y := y + u + w) (norm_add₃_le.trans (by linarith only [hy, hu', hw'])) Z
      have b2 := norm_AdE_apply_le (y := y + u) ((norm_add_le _ _).trans (by linarith only [hy, hu'])) Z
      have b3 := norm_AdE_apply_le (y := y + w) ((norm_add_le _ _).trans (by linarith only [hy, hw'])) Z
      have b4 := norm_AdE_apply_le (y := y) (hy.trans (by norm_num)) Z
      have c1 := norm_sub_le (AdE (y + u + w) Z - AdE (y + u) Z) (AdE (y + w) Z - AdE y Z)
      have c2 := norm_sub_le (AdE (y + u + w) Z) (AdE (y + u) Z)
      have c3 := norm_sub_le (AdE (y + w) Z) (AdE y Z)
      show ‖(AdE (y + u + w) Z - AdE (y + u) Z) - (AdE (y + w) Z - AdE y Z)‖ ≤ _
      linarith only [b1, b2, b3, b4, c1, c2, c3])
  have h2 := h1 (fun u => by simp only [add_zero]; abel) (fun w => by simp only [add_zero]; abel) u
    (mem_ball_zero_iff.2 hu) w (mem_ball_zero_iff.2 hw)
  exact h2.trans_eq (by ring)

/-! ### The function `Υ` -/

/-- **`Υ(y, c, β) = i⁻¹ log(e^{iy}e^{i(c + β)}e^{-i(y + c)})`**, formed with the function `Ψ`. -/
def upsilon (y c β : Mat) : Mat := psi y (psi (c + β) (-(y + c)))

lemma psi_neg_self (X : Mat) : psi X (-X) = 0 := by
  have h : exp (Complex.I • X) * exp (Complex.I • -X) = 1 := by
    have h1 : ((expU (Complex.I • X) * (expU (Complex.I • X))⁻¹ : GLN) : Mat) = 1 := by
      rw [mul_inv_cancel, Units.val_one]
    rwa [Units.val_mul, expU_inv, expU_val, expU_val, ← smul_neg] at h1
  rw [psi_eq_Log, h, CoreLean.LogM_one, smul_zero]

lemma psi_zero_zero : psi (0 : Mat) 0 = 0 := by have := psi_neg_self (0 : Mat); rwa [neg_zero] at this

/-- The arguments of `Υ`: the two values of `Ψ` are defined and small. -/
lemma upsilon_args {y c β : Mat} (hy : ‖y‖ ≤ 1 / 64) (hc : ‖c‖ ≤ 1 / 64) (hβ : ‖β‖ ≤ 1 / 64) :
    ‖c + β‖ + ‖-(y + c)‖ ≤ 1 / 16 ∧ ‖y‖ + ‖psi (c + β) (-(y + c))‖ ≤ 7 / 64 := by
  have h1 : ‖c + β‖ + ‖-(y + c)‖ ≤ 1 / 16 := by
    rw [norm_neg]
    have a1 := norm_add_le c β
    have a2 := norm_add_le y c
    linarith only [a1, a2, hy, hc, hβ]
  have h2 := norm_psi_le_mul (h1.trans (by norm_num))
  exact ⟨h1, by linarith only [h1, h2, hy]⟩

theorem norm_upsilon_le {y c β : Mat} (hy : ‖y‖ ≤ 1 / 64) (hc : ‖c‖ ≤ 1 / 64) (hβ : ‖β‖ ≤ 1 / 64) :
    ‖upsilon y c β‖ ≤ 1 / 4 := by
  obtain ⟨-, h2⟩ := upsilon_args hy hc hβ
  have h3 := norm_psi_le_mul (X := y) (Y := psi (c + β) (-(y + c))) (h2.trans (by norm_num))
  exact h3.trans (by linarith only [h2])

/-- `e^{iΥ(y, c, β)} = e^{iy}e^{i(c + β)}e^{-i(y + c)}`. -/
theorem exp_upsilon {y c β : Mat} (hy : ‖y‖ ≤ 1 / 64) (hc : ‖c‖ ≤ 1 / 64) (hβ : ‖β‖ ≤ 1 / 64) :
    exp (Complex.I • upsilon y c β) = exp (Complex.I • y) * exp (Complex.I • (c + β)) * exp (-(Complex.I • (y + c))) := by
  obtain ⟨h1, h2⟩ := upsilon_args hy hc hβ
  have hl := log_two_gt_eighth
  rw [upsilon, exp_I_psi (h2.trans_lt (by linarith only [hl])), exp_I_psi (h1.trans_lt (by linarith only [hl])),
    smul_neg, mul_assoc]

/-- `Ψ` is holomorphic in its arguments. -/
theorem differentiableAt_psi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → Mat} {e : E}
    (hf : DifferentiableAt ℂ f e) (hg : DifferentiableAt ℂ g e) (h : ‖f e‖ + ‖g e‖ ≤ 1 / 8) :
    DifferentiableAt ℂ (fun e => psi (f e) (g e)) e := by
  have key : ∀ Φ : Mat × Mat → Mat, DifferentiableAt ℂ Φ (f e, g e) → DifferentiableAt ℂ (fun e => Φ (f e, g e)) e :=
    fun Φ hΦ => DifferentiableAt.comp e hΦ (hf.prodMk hg)
  exact key (fun w => psi w.1 w.2) (analyticOnNhd_psi (f e, g e) (h.trans_lt log_two_gt_eighth)).differentiableAt

/-- `Υ` is holomorphic in its arguments. -/
theorem differentiableAt_upsilon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {y c β : E → Mat} {e : E}
    (hy' : DifferentiableAt ℂ y e) (hc' : DifferentiableAt ℂ c e) (hβ' : DifferentiableAt ℂ β e)
    (hy : ‖y e‖ ≤ 1 / 64) (hc : ‖c e‖ ≤ 1 / 64) (hβ : ‖β e‖ ≤ 1 / 64) :
    DifferentiableAt ℂ (fun e => upsilon (y e) (c e) (β e)) e := by
  obtain ⟨h1, h2⟩ := upsilon_args hy hc hβ
  unfold upsilon
  exact differentiableAt_psi hy' (differentiableAt_psi (hc'.add hβ') (hy'.add hc').neg (h1.trans (by norm_num)))
    (h2.trans (by norm_num))

lemma upsilon_zero_left (c : Mat) : upsilon 0 c 0 = 0 := by
  rw [upsilon, add_zero, zero_add, psi_neg_self, psi_zero_zero]

lemma upsilon_zero_right {y : Mat} (hy : ‖y‖ < 1 / 4) : upsilon y 0 0 = 0 := by
  rw [upsilon, add_zero, add_zero, psi_zero_left (by rwa [norm_neg]), psi_neg_self]

/-- `‖Υ(y, c, 0)‖ ≤ 2^{12}‖y‖‖c‖`. -/
theorem norm_upsilon_zero_le {y c : Mat} (hy : ‖y‖ < 1 / 64) (hc : ‖c‖ < 1 / 64) :
    ‖upsilon y c 0‖ ≤ 2 ^ 12 * ‖y‖ * ‖c‖ := by
  have hz : ‖(0 : Mat)‖ ≤ 1 / 64 := by rw [norm_zero]; norm_num
  obtain ⟨h1, -, -⟩ := holomorphic_estimates (X := Mat) (Y := Mat) (Z := Mat)
    (f := fun p => (upsilon p.1 p.2 0 - upsilon p.1 0 0) - (upsilon 0 p.2 0 - upsilon 0 0 0))
    (r₁ := 1 / 64) (r₂ := 1 / 64) (M := 1) (by norm_num) (by norm_num)
    (fun p hp => by
      have p1 := (mem_ball_zero_iff.1 hp.1).le
      have p2 := (mem_ball_zero_iff.1 hp.2).le
      exact (((differentiableAt_upsilon differentiableAt_fst differentiableAt_snd (differentiableAt_const _) p1 p2 hz).sub
        (differentiableAt_upsilon differentiableAt_fst (differentiableAt_const _) (differentiableAt_const _) p1 hz hz)).sub
        ((differentiableAt_upsilon (differentiableAt_const _) differentiableAt_snd (differentiableAt_const _) hz p2 hz).sub
          (differentiableAt_const _))).differentiableWithinAt)
    (fun x hx y hy => by
      have p1 := (mem_ball_zero_iff.1 hx).le
      have p2 := (mem_ball_zero_iff.1 hy).le
      have b1 := norm_upsilon_le p1 p2 hz
      have b2 := norm_upsilon_le p1 hz hz
      have b3 := norm_upsilon_le hz p2 hz
      have b4 := norm_upsilon_le hz hz hz
      have c1 := norm_sub_le (upsilon x y 0 - upsilon x 0 0) (upsilon 0 y 0 - upsilon 0 0 0)
      have c2 := norm_sub_le (upsilon x y 0) (upsilon x 0 0)
      have c3 := norm_sub_le (upsilon 0 y 0) (upsilon 0 0 0)
      linarith only [b1, b2, b3, b4, c1, c2, c3])
  have h2 := h1 (fun x => by simp only [sub_self]) (fun x => by simp only [sub_self]) y
    (mem_ball_zero_iff.2 hy) c (mem_ball_zero_iff.2 hc)
  simp only [upsilon_zero_left, upsilon_zero_right (hy.trans (by norm_num)), sub_zero] at h2
  exact h2.trans_eq (by ring)

/-- `Υ` is Lipschitz continuous in its last argument, with the constant `2^5`. -/
theorem norm_upsilon_sub_le {y c β β' : Mat} (hy : ‖y‖ < 1 / 64) (hc : ‖c‖ < 1 / 64) (hβ : ‖β‖ ≤ 1 / 128)
    (hβ' : ‖β'‖ ≤ 1 / 128) : ‖upsilon y c β - upsilon y c β'‖ ≤ 2 ^ 5 * ‖β - β'‖ := by
  have h := lip_half_ball (f := fun β => upsilon y c β) (R := 1 / 64) (K := 1 / 4) (by norm_num)
    (fun p hp => (differentiableAt_upsilon (differentiableAt_const _) (differentiableAt_const _) differentiableAt_id
      hy.le hc.le (mem_ball_zero_iff.1 hp).le).differentiableWithinAt)
    (fun p hp => norm_upsilon_le hy.le hc.le (mem_ball_zero_iff.1 hp).le) (hβ.trans (by norm_num))
    (hβ'.trans (by norm_num))
  exact h.trans_eq (by ring)

/-- The increment of `Υ` in its first argument: `‖Υ(y + w, c, β) - Υ(y, c, β)‖ ≤ 2^{13}‖w‖ max(‖c‖, ‖β‖)`. -/
theorem norm_upsilon_add_sub_le {y w c β : Mat} (hy : ‖y‖ ≤ 1 / 128) (hw : ‖w‖ < 1 / 128) (hc : ‖c‖ < 1 / 64)
    (hβ : ‖β‖ < 1 / 64) : ‖upsilon (y + w) c β - upsilon y c β‖ ≤ 2 ^ 13 * ‖w‖ * max ‖c‖ ‖β‖ := by
  have hz : ‖(0 : Mat)‖ ≤ 1 / 64 := by rw [norm_zero]; norm_num
  have hy' : ‖y‖ ≤ 1 / 64 := hy.trans (by norm_num)
  obtain ⟨h1, -, -⟩ := holomorphic_estimates (X := Mat) (Y := Mat × Mat) (Z := Mat)
    (f := fun p => (upsilon (y + p.1) p.2.1 p.2.2 - upsilon y p.2.1 p.2.2) - (upsilon (y + p.1) 0 0 - upsilon y 0 0))
    (r₁ := 1 / 128) (r₂ := 1 / 64) (M := 1) (by norm_num) (by norm_num)
    (fun p hp => by
      have p1 := (mem_ball_zero_iff.1 hp.1).le
      have p2 := (mem_ball_zero_iff.1 hp.2).le
      have p3 : ‖p.2.1‖ ≤ 1 / 64 := (norm_fst_le _).trans p2
      have p4 : ‖p.2.2‖ ≤ 1 / 64 := (norm_snd_le _).trans p2
      have p5 : ‖y + p.1‖ ≤ 1 / 64 := (norm_add_le _ _).trans (by linarith only [hy, p1])
      have q1 : DifferentiableAt ℂ (fun p : Mat × Mat × Mat => y + p.1) p :=
        (differentiableAt_const y).add differentiableAt_fst
      have q3 : DifferentiableAt ℂ (fun p : Mat × Mat × Mat => p.2.1) p := differentiableAt_snd.fst
      have q4 : DifferentiableAt ℂ (fun p : Mat × Mat × Mat => p.2.2) p := differentiableAt_snd.snd
      exact (((differentiableAt_upsilon q1 q3 q4 p5 p3 p4).sub
        (differentiableAt_upsilon (differentiableAt_const _) q3 q4 hy' p3 p4)).sub
        ((differentiableAt_upsilon q1 (differentiableAt_const _) (differentiableAt_const _) p5 hz hz).sub
          (differentiableAt_const _))).differentiableWithinAt)
    (fun x hx q hq => by
      have p1 := (mem_ball_zero_iff.1 hx).le
      have p2 := (mem_ball_zero_iff.1 hq).le
      have p3 : ‖q.1‖ ≤ 1 / 64 := (norm_fst_le _).trans p2
      have p4 : ‖q.2‖ ≤ 1 / 64 := (norm_snd_le _).trans p2
      have p5 : ‖y + x‖ ≤ 1 / 64 := (norm_add_le _ _).trans (by linarith only [hy, p1])
      have b1 := norm_upsilon_le p5 p3 p4
      have b2 := norm_upsilon_le hy' p3 p4
      have b3 := norm_upsilon_le p5 hz hz
      have b4 := norm_upsilon_le hy' hz hz
      have c1 := norm_sub_le (upsilon (y + x) q.1 q.2 - upsilon y q.1 q.2) (upsilon (y + x) 0 0 - upsilon y 0 0)
      have c2 := norm_sub_le (upsilon (y + x) q.1 q.2) (upsilon y q.1 q.2)
      have c3 := norm_sub_le (upsilon (y + x) 0 0) (upsilon y 0 0)
      show ‖(upsilon (y + x) q.1 q.2 - upsilon y q.1 q.2) - (upsilon (y + x) 0 0 - upsilon y 0 0)‖ ≤ 1
      linarith only [b1, b2, b3, b4, c1, c2, c3])
  have hyw : ‖y + w‖ < 1 / 4 := (norm_add_le _ _).trans_lt (by linarith only [hy, hw])
  have h2 := h1 (fun x => by simp only [Prod.fst_zero, Prod.snd_zero, sub_self])
    (fun q => by simp only [add_zero, sub_self]) w (mem_ball_zero_iff.2 hw) (c, β)
    (mem_ball_zero_iff.2 (max_lt hc hβ))
  simp only [upsilon_zero_right hyw, upsilon_zero_right (hy.trans_lt (by norm_num : (1 : ℝ) / 128 < 1 / 4)),
    sub_zero] at h2
  exact h2.trans_eq (by rw [Prod.norm_def]; ring)

/-! ### The transformation -/

/-- **Coordinates of the sites of `W`**: integers which change by the unit vector on the bonds of `W`, vanish at `x₀`, and
have a sum of absolute values of at most `D` on `W`. They exist for a set which is the injective image of a set of the
covering space, any site of which is joined to `x₀` by a path of at most `D` bonds. -/
structure LinChart {n : ℕ} [NeZero n] (W : Set (Site n)) (x₀ : Site n) (crd : Site n → Fin 4 → ℤ) (D : ℝ) : Prop where
  zero : crd x₀ = 0
  step : ∀ κ, ∀ x ∈ bondsOf W κ, crd (x + unit n κ) = crd x + Pi.single κ 1
  bound : ∀ x ∈ W, ∑ ν, |((crd x ν : ℤ) : ℝ)| ≤ D

section Lattice

variable {n : ℕ} [NeZero n] {a : ℝ}

/-- **The linear function** `μ(x) = Σ_ν C_ν(x - x₀)_ν`. -/
def linExp (a : ℝ) (C : Fin 4 → Mat) (crd : Site n → Fin 4 → ℤ) (x : Site n) : Mat :=
  ∑ ν, ((a * (crd x ν : ℝ) : ℝ) : ℂ) • C ν

/-- **The gauge transformation** `g = e^{iμ}`. -/
def linGauge (a : ℝ) (C : Fin 4 → Mat) (crd : Site n → Fin 4 → ℤ) (x : Site n) : GLN :=
  expU (Complex.I • linExp a C crd x)

omit [NeZero N] in
theorem linExp_step {W : Set (Site n)} {x₀ : Site n} {crd : Site n → Fin 4 → ℤ} {D : ℝ} (hW : LinChart W x₀ crd D)
    (C : Fin 4 → Mat) {κ : Fin 4} {x : Site n} (hx : x ∈ bondsOf W κ) :
    linExp a C crd (x + unit n κ) = linExp a C crd x + (a : ℂ) • C κ := by
  have h1 : (a : ℂ) • C κ = ∑ ν, ((a * ((Pi.single κ 1 : Fin 4 → ℤ) ν : ℝ) : ℝ) : ℂ) • C ν := by
    rw [Finset.sum_eq_single κ]
    · simp
    · intro ν _ hν; simp [Pi.single_eq_of_ne hν]
    · intro h; exact absurd (Finset.mem_univ κ) h
  rw [h1, linExp, linExp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hW.step κ x hx, Pi.add_apply, ← add_smul]
  congr 1
  push_cast
  ring

omit [NeZero N] in
theorem norm_linExp_le (ha : 0 ≤ a) {W : Set (Site n)} {x₀ : Site n} {crd : Site n → Fin 4 → ℤ} {D : ℝ}
    (hW : LinChart W x₀ crd D) {C : Fin 4 → Mat} {M : ℝ} (hC : ∀ ν, ‖C ν‖ ≤ M) {x : Site n} (hx : x ∈ W) :
    ‖linExp a C crd x‖ ≤ a * M * D := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hC 0)
  calc ‖linExp a C crd x‖ ≤ ∑ ν, a * M * |((crd x ν : ℤ) : ℝ)| := norm_sum_le_of_le _ fun ν _ => by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
        have := mul_le_mul_of_nonneg_left (hC ν) (mul_nonneg ha (abs_nonneg ((crd x ν : ℤ) : ℝ)))
        linarith only [this]
    _ = a * M * ∑ ν, |((crd x ν : ℤ) : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hW.bound x hx) (mul_nonneg ha hM)

/-- **The form `𝐁^g`** of the transform of `e^{ia(C + b')}` by `g`. -/
def gaugedForm (a : ℝ) (C : Fin 4 → Mat) (crd : Site n → Fin 4 → ℤ) (b' : Form1 N n) : Form1 N n :=
  fun ρ x => (a : ℂ)⁻¹ • upsilon (linExp a C crd x) ((a : ℂ) • C ρ) ((a : ℂ) • b' ρ x)

/-- **`e^{ia𝐁^g(b)} = g(b₋)e^{ia𝐁(b)}g(b₊)⁻¹`** with `𝐁 = C + b'`. -/
theorem expU_gaugedForm (ha : 0 < a) {W : Set (Site n)} {x₀ : Site n} {crd : Site n → Fin 4 → ℤ} {D : ℝ}
    (hW : LinChart W x₀ crd D) {C : Fin 4 → Mat} {b' : Form1 N n} {ρ : Fin 4} {x : Site n} (hx : x ∈ bondsOf W ρ)
    (h1 : ‖linExp a C crd x‖ ≤ 1 / 64) (h2 : a * ‖C ρ‖ ≤ 1 / 64) (h3 : a * ‖b' ρ x‖ ≤ 1 / 64) :
    expU ((Complex.I * (a : ℂ)) • gaugedForm a C crd b' ρ x) =
      linGauge a C crd x * expU ((Complex.I * (a : ℂ)) • (C ρ + b' ρ x)) * (linGauge a C crd (x + unit n ρ))⁻¹ := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  ext1
  rw [Units.val_mul, Units.val_mul, linGauge, linGauge, expU_inv, expU_val, expU_val, expU_val, expU_val,
    linExp_step hW C hx, gaugedForm, smul_smul, mul_assoc Complex.I, mul_inv_cancel₀ ha', mul_one,
    exp_upsilon h1 (by rwa [norm_real_smul ha.le]) (by rwa [norm_real_smul ha.le]), ← smul_add, smul_smul]

/-- **The divergences of `K` at `e^{ia𝐆}` and at the trivial configuration**, `eq:divergence-difference`. -/
theorem norm_Ds2_expMul_sub_le (ha : 0 < a) {G' : Form1 N n} {K : Form2 N n} {γ k : ℝ} {μ : Fin 4} {x : Site n}
    (hγ : a * γ ≤ 1 / 32) (hG : ∀ ν, ν ≠ μ → ‖G' ν (x - unit n ν)‖ ≤ γ) (hK : ∀ ν, ν ≠ μ → ‖K ν μ (x - unit n ν)‖ ≤ k) :
    ‖Ds2 (a : ℂ) (expMul (a : ℂ) G' 1) K μ x - Ds2 (a : ℂ) 1 K μ x‖ ≤ 24 * γ * k := by
  obtain ⟨ν₀, hν₀⟩ : ∃ ν : Fin 4, ν ≠ μ := exists_ne μ
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans (hG ν₀ hν₀)
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hK ν₀ hν₀)
  have key : ∀ ν, ν ≠ μ → ‖Dbw (a : ℂ) (expMul (a : ℂ) G' 1) ν (K ν μ) x - Dbw (a : ℂ) 1 ν (K ν μ) x‖ ≤ 6 * γ * k :=
    fun ν hν => by
      have v1 : (expMul (a : ℂ) G' 1).val ⟨x, ν, false⟩ = expU (Complex.I • -((a : ℂ) • G' ν (x - unit n ν))) := by
        show (expMul (a : ℂ) G' 1 ν (x - unit n ν))⁻¹ = _
        rw [expMul_one_apply, expU_inv, smul_neg]
      have v2 : (1 : Config N n).val ⟨x, ν, false⟩ = 1 := inv_one
      have nX : ‖-((a : ℂ) • G' ν (x - unit n ν))‖ ≤ a * γ := by
        rw [norm_neg, norm_real_smul ha.le]; exact mul_le_mul_of_nonneg_left (hG ν hν) ha.le
      have h1 := norm_Ad_exp_sub_le (nX.trans hγ) (K ν μ (x - unit n ν))
      rw [Dbw, Dbw, v1, v2, Ad_one, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha]
      refine h1.trans ?_
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left nX (by norm_num : (0 : ℝ) ≤ 6)) (hK ν hν) (norm_nonneg _)
        (by positivity)
      linarith only [h2]
  have e : Ds2 (a : ℂ) (expMul (a : ℂ) G' 1) K μ x - Ds2 (a : ℂ) 1 K μ x = ∑ ν, if ν ≠ μ then
      Dbw (a : ℂ) (expMul (a : ℂ) G' 1) ν (K ν μ) x - Dbw (a : ℂ) 1 ν (K ν μ) x else 0 := by
    simp only [Ds2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · rfl
    · exact sub_zero _
  rw [e]
  refine (norm_sum_le_of_le _ (f := fun ν => if ν ≠ μ then Dbw (a : ℂ) (expMul (a : ℂ) G' 1) ν (K ν μ) x -
    Dbw (a : ℂ) 1 ν (K ν μ) x else 0) (n := fun _ => 6 * γ * k) fun ν _ => ?_).trans ?_
  · split_ifs with h
    · exact key ν h
    · rw [norm_zero]; positivity
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by push_cast; ring)

end Lattice

/-! ### The estimates at a scale -/

section Scale

variable {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {x₀ : Site (SequenceAverages.N0 S)}
  {crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ} {δ m : ℝ} {C : Fin 4 → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
/-- The two suprema: `‖μ‖ ≤ δm` on `X`, and `a₀‖C_ν‖ ≤ m/L^j`. -/
lemma linExp_bounds (hW : LinChart (fineSet S X) x₀ crd (δ * (S.L : ℝ) ^ j)) (hC : ∀ ν, sp S.L S.k j * ‖C ν‖ ≤ m) :
    (∀ x ∈ fineSet S X, ‖linExp (a0 S) C crd x‖ ≤ δ * m) ∧ ∀ ν, a0 S * ‖C ν‖ ≤ m / (S.L : ℝ) ^ j := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have haLj : a0 S * (S.L : ℝ) ^ j = sp S.L S.k j := by simp only [sp, a0]; ring
  refine ⟨fun x hx => ?_, fun ν => ?_⟩
  · refine (norm_linExp_le (a0_pos S).le hW (M := m / sp S.L S.k j) (fun ν => (le_div_iff₀' hs).2 (hC ν)) hx).trans_eq ?_
    rw [← haLj]
    have := (a0_pos S).ne'
    field_simp
  · rw [le_div_iff₀ hLj]
    have e : a0 S * ‖C ν‖ * (S.L : ℝ) ^ j = sp S.L S.k j * ‖C ν‖ := by rw [← haLj]; ring
    rw [e]; exact hC ν

/-- **The adjoint action of `g` is a multiplier** with the bounds `2` and `8m` (`lem:linear-gauge`(i)). -/
theorem mult_linGauge (hW : LinChart (fineSet S X) x₀ crd (δ * (S.L : ℝ) ^ j)) (hC : ∀ ν, sp S.L S.k j * ‖C ν‖ ≤ m)
    (hδm : δ * m ≤ 1 / 256) (hm : m ≤ 1 / 256) :
    Mult S X j 2 (8 * m) fun x => AdL (linGauge (a0 S) C crd x) := by
  obtain ⟨h1, h2⟩ := linExp_bounds hW hC
  have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hLj0 : (0 : ℝ) < (S.L : ℝ) ^ j := zero_lt_one.trans_le hLj
  have hm0 : 0 ≤ m := (mul_nonneg (Lattices.sp_pos (k := S.k) S.Lpos j).le (norm_nonneg _)).trans (hC 0)
  have hmL : m / (S.L : ℝ) ^ j ≤ m := div_le_self hm0 hLj
  have hn : ∀ ν, ‖((a0 S : ℝ) : ℂ) • C ν‖ ≤ m / (S.L : ℝ) ^ j := fun ν => by
    rw [norm_real_smul (a0_pos S).le]; exact h2 ν
  have hsm : ∀ x ∈ fineSet S X, ‖linExp (a0 S) C crd x‖ ≤ 1 / 256 := fun x hx => (h1 x hx).trans hδm
  refine ⟨fun x hx => norm_AdE_le ((hsm x hx).trans (by norm_num)), fun κ x hx hx' => ?_, fun κ ρ x hx => ?_⟩
  · have h := norm_AdE_sub_le ((hsm x hx).trans (by norm_num)) ((hsm _ hx').trans (by norm_num))
    refine h.trans ?_
    rw [linExp_step hW C ⟨hx, hx'⟩, add_sub_cancel_left, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hn κ) (by norm_num)
  · obtain ⟨y1, y2, y3, y4⟩ := hx
    have h := norm_AdE_second_diff_le (y := linExp (a0 S) C crd x) (u := ((a0 S : ℝ) : ℂ) • C κ)
      (w := ((a0 S : ℝ) : ℂ) • C ρ) ((hsm x y1).trans (by norm_num))
      ((hn κ).trans_lt (by linarith only [hmL, hm])) ((hn ρ).trans_lt (by linarith only [hmL, hm]))
    have e1 := linExp_step (a := a0 S) hW C (κ := κ) ⟨y1, y2⟩
    have e2 := linExp_step (a := a0 S) hW C (κ := ρ) ⟨y1, y3⟩
    have e3 := linExp_step (a := a0 S) hW C (κ := ρ) ⟨y2, y4⟩
    show ‖(AdE (linExp (a0 S) C crd (x + unit _ κ + unit _ ρ)) - AdE (linExp (a0 S) C crd (x + unit _ κ))) -
      (AdE (linExp (a0 S) C crd (x + unit _ ρ)) - AdE (linExp (a0 S) C crd x))‖ ≤ _
    rw [e3, e1, e2]
    refine h.trans ?_
    have h5 := mul_le_mul (mul_le_mul_of_nonneg_left (hn κ) (by norm_num : (0 : ℝ) ≤ 2 ^ 11)) (hn ρ) (norm_nonneg _)
      (by positivity)
    refine h5.trans ?_
    have e : 2 ^ 11 * (m / (S.L : ℝ) ^ j) * (m / (S.L : ℝ) ^ j) = 2 ^ 11 * (m * m) / ((S.L : ℝ) ^ j) ^ 2 := by field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hm hm0
    linarith only [this]

/-- **The form `𝐁^g`**, `eq:linear-gauge`: `a_j‖𝐁^g‖ ≤ 2^{12}(δm)m + 2^5s` and
`a_j²‖∇𝐁^g‖ ≤ 2^5s' + 2^{13}m(m + s)` for a form `b'` with `a_j‖b'‖ ≤ s` and `a_j²‖∇b'‖ ≤ s'`. -/
theorem norm_gaugedForm_le (hW : LinChart (fineSet S X) x₀ crd (δ * (S.L : ℝ) ^ j)) (hC : ∀ ν, sp S.L S.k j * ‖C ν‖ ≤ m)
    (hδm : δ * m ≤ 1 / 256) (hm : m ≤ 1 / 256) {b' : Form1 N (SequenceAverages.N0 S)} {s s' : ℝ} (hs : s ≤ 1 / 128)
    (hb : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, sp S.L S.k j * ‖b' ν x‖ ≤ s)
    (hb' : ∀ κ ν x, PlaqIn (fineSet S X) κ ν x → sp S.L S.k j ^ 2 * ‖dF S b' κ ν x‖ ≤ s') :
    (∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν,
      sp S.L S.k j * ‖gaugedForm (a0 S) C crd b' ν x‖ ≤ 2 ^ 12 * (δ * m) * m + 2 ^ 5 * s) ∧
    ∀ κ ν x, PlaqIn (fineSet S X) κ ν x →
      sp S.L S.k j ^ 2 * ‖dF S (gaugedForm (a0 S) C crd b') κ ν x‖ ≤ 2 ^ 5 * s' + 2 ^ 13 * m * (m + s) := by
  obtain ⟨h1, h2⟩ := linExp_bounds hW hC
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hLj0 : (0 : ℝ) < (S.L : ℝ) ^ j := zero_lt_one.trans_le hLj
  have haLj : a0 S * (S.L : ℝ) ^ j = sp S.L S.k j := by simp only [sp, a0]; ring
  have hm0 : 0 ≤ m := (mul_nonneg hsp.le (norm_nonneg _)).trans (hC 0)
  have hmL : m / (S.L : ℝ) ^ j ≤ m := div_le_self hm0 hLj
  have hn : ∀ ν, ‖((a0 S : ℝ) : ℂ) • C ν‖ ≤ m / (S.L : ℝ) ^ j := fun ν => by
    rw [norm_real_smul ha.le]; exact h2 ν
  have hsm : ∀ x ∈ fineSet S X, ‖linExp (a0 S) C crd x‖ ≤ 1 / 256 := fun x hx => (h1 x hx).trans hδm
  have hβ : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, ‖((a0 S : ℝ) : ℂ) • b' ν x‖ ≤ s / (S.L : ℝ) ^ j := fun ν x hx => by
    rw [norm_real_smul ha.le, le_div_iff₀ hLj0]
    have e : a0 S * ‖b' ν x‖ * (S.L : ℝ) ^ j = sp S.L S.k j * ‖b' ν x‖ := by rw [← haLj]; ring
    rw [e]; exact hb ν x hx
  have na : ∀ M : Mat, ‖((a0 S : ℝ) : ℂ)⁻¹ • M‖ = (a0 S)⁻¹ * ‖M‖ := fun M => by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  refine ⟨fun ν x hx => ?_, fun κ ν x hx => ?_⟩
  · have hs0 : 0 ≤ s := (mul_nonneg hsp.le (norm_nonneg _)).trans (hb ν x hx)
    have hsL : s / (S.L : ℝ) ^ j ≤ s := div_le_self hs0 hLj
    have k1 := norm_upsilon_zero_le (y := linExp (a0 S) C crd x) (c := ((a0 S : ℝ) : ℂ) • C ν)
      ((hsm x hx.1).trans_lt (by norm_num)) ((hn ν).trans_lt (by linarith only [hmL, hm]))
    have k2 := norm_upsilon_sub_le (y := linExp (a0 S) C crd x) (c := ((a0 S : ℝ) : ℂ) • C ν)
      (β := ((a0 S : ℝ) : ℂ) • b' ν x) (β' := 0) ((hsm x hx.1).trans_lt (by norm_num))
      ((hn ν).trans_lt (by linarith only [hmL, hm])) ((hβ ν x hx).trans (hsL.trans hs)) (by rw [norm_zero]; norm_num)
    rw [sub_zero] at k2
    have k3 : ‖upsilon (linExp (a0 S) C crd x) (((a0 S : ℝ) : ℂ) • C ν) (((a0 S : ℝ) : ℂ) • b' ν x)‖ ≤
        2 ^ 12 * (δ * m) * (m / (S.L : ℝ) ^ j) + 2 ^ 5 * (s / (S.L : ℝ) ^ j) := by
      have e : ∀ A B : Mat, ‖A‖ ≤ ‖B‖ + ‖A - B‖ := fun A B => by
        have := norm_add_le B (A - B); rwa [add_sub_cancel] at this
      have k4 := mul_le_mul (mul_le_mul_of_nonneg_left (h1 x hx.1) (by norm_num : (0 : ℝ) ≤ 2 ^ 12)) (hn ν)
        (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans (h1 x hx.1)))
      have k5 := mul_le_mul_of_nonneg_left (hβ ν x hx) (by norm_num : (0 : ℝ) ≤ 2 ^ 5)
      exact (e _ _).trans (add_le_add (k1.trans k4) (k2.trans k5))
    have e : gaugedForm (a0 S) C crd b' ν x =
        ((a0 S : ℝ) : ℂ)⁻¹ • upsilon (linExp (a0 S) C crd x) (((a0 S : ℝ) : ℂ) • C ν) (((a0 S : ℝ) : ℂ) • b' ν x) := rfl
    rw [e, na, ← haLj]
    have e2 : a0 S * (S.L : ℝ) ^ j * ((a0 S)⁻¹ * ‖upsilon (linExp (a0 S) C crd x) (((a0 S : ℝ) : ℂ) • C ν)
        (((a0 S : ℝ) : ℂ) • b' ν x)‖) = (S.L : ℝ) ^ j * ‖upsilon (linExp (a0 S) C crd x) (((a0 S : ℝ) : ℂ) • C ν)
        (((a0 S : ℝ) : ℂ) • b' ν x)‖ := by field_simp
    rw [e2]
    refine (mul_le_mul_of_nonneg_left k3 hLj0.le).trans_eq ?_
    field_simp
  · obtain ⟨y1, y2, y3, y4⟩ := hx
    have e4 : x + unit _ κ + unit _ ν = x + unit _ κ + unit _ ν := rfl
    have hs0 : 0 ≤ s := (mul_nonneg hsp.le (norm_nonneg _)).trans (hb ν x ⟨y1, y3⟩)
    have hsL : s / (S.L : ℝ) ^ j ≤ s := div_le_self hs0 hLj
    set y := linExp (a0 S) C crd x with hy
    set c := ((a0 S : ℝ) : ℂ) • C ν with hc
    set β := ((a0 S : ℝ) : ℂ) • b' ν x with hβd
    set β' := ((a0 S : ℝ) : ℂ) • b' ν (x + unit _ κ) with hβd'
    have nβ : ‖β‖ ≤ s / (S.L : ℝ) ^ j := hβ ν x ⟨y1, y3⟩
    have nβ' : ‖β'‖ ≤ s / (S.L : ℝ) ^ j := hβ ν _ ⟨y2, y4⟩
    have k1 := norm_upsilon_add_sub_le (y := y) (w := ((a0 S : ℝ) : ℂ) • C κ) (c := c) (β := β')
      ((hsm x y1).trans (by norm_num)) ((hn κ).trans_lt (by linarith only [hmL, hm]))
      ((hn ν).trans_lt (by linarith only [hmL, hm])) (nβ'.trans_lt (by linarith only [hsL, hs]))
    have k2 := norm_upsilon_sub_le (y := y) (c := c) (β := β') (β' := β) ((hsm x y1).trans_lt (by norm_num))
      ((hn ν).trans_lt (by linarith only [hmL, hm])) (nβ'.trans (hsL.trans hs)) (nβ.trans (hsL.trans hs))
    have k3 : ‖β' - β‖ ≤ s' / ((S.L : ℝ) ^ j) ^ 2 := by
      have h5 := hb' κ ν x ⟨y1, y2, y3, y4⟩
      have e : dF S b' κ ν x = ((a0 S : ℝ) : ℂ)⁻¹ • (b' ν (x + unit _ κ) - b' ν x) := rfl
      rw [e, na, ← haLj] at h5
      rw [hβd, hβd', ← smul_sub, norm_real_smul ha.le, le_div_iff₀ (by positivity)]
      refine le_of_eq_of_le ?_ h5
      field_simp
    have k4 : max ‖c‖ ‖β'‖ ≤ (m + s) / (S.L : ℝ) ^ j := by
      rw [add_div]
      have p1 : 0 ≤ m / (S.L : ℝ) ^ j := div_nonneg hm0 hLj0.le
      have p2 : 0 ≤ s / (S.L : ℝ) ^ j := div_nonneg hs0 hLj0.le
      exact max_le ((hn ν).trans (by linarith only [p2])) (nβ'.trans (by linarith only [p1]))
    have e5 : dF S (gaugedForm (a0 S) C crd b') κ ν x = ((a0 S : ℝ) : ℂ)⁻¹ • (((a0 S : ℝ) : ℂ)⁻¹ •
        (upsilon (y + ((a0 S : ℝ) : ℂ) • C κ) c β' - upsilon y c β)) := by
      show ((a0 S : ℝ) : ℂ)⁻¹ • (gaugedForm (a0 S) C crd b' ν (x + unit _ κ) - gaugedForm (a0 S) C crd b' ν x) = _
      rw [gaugedForm, gaugedForm, linExp_step hW C ⟨y1, y2⟩, ← smul_sub]
    have k5 : ‖upsilon (y + ((a0 S : ℝ) : ℂ) • C κ) c β' - upsilon y c β‖ ≤
        2 ^ 13 * (m / (S.L : ℝ) ^ j) * ((m + s) / (S.L : ℝ) ^ j) + 2 ^ 5 * (s' / ((S.L : ℝ) ^ j) ^ 2) := by
      have e6 : upsilon (y + ((a0 S : ℝ) : ℂ) • C κ) c β' - upsilon y c β =
          (upsilon (y + ((a0 S : ℝ) : ℂ) • C κ) c β' - upsilon y c β') + (upsilon y c β' - upsilon y c β) := by abel
      rw [e6]
      refine (norm_add_le _ _).trans (add_le_add (k1.trans ?_) (k2.trans (mul_le_mul_of_nonneg_left k3 (by norm_num))))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hn κ) (by norm_num)) k4 (le_max_of_le_left (norm_nonneg _))
        (mul_nonneg (by norm_num) (div_nonneg hm0 hLj0.le))
    rw [e5, na, na, ← haLj]
    have e7 : (a0 S * (S.L : ℝ) ^ j) ^ 2 * ((a0 S)⁻¹ * ((a0 S)⁻¹ *
        ‖upsilon (y + ((a0 S : ℝ) : ℂ) • C κ) c β' - upsilon y c β‖)) =
        ((S.L : ℝ) ^ j) ^ 2 * ‖upsilon (y + ((a0 S : ℝ) : ℂ) • C κ) c β' - upsilon y c β‖ := by field_simp
    rw [e7]
    refine (mul_le_mul_of_nonneg_left k5 (by positivity)).trans_eq ?_
    field_simp
    ring

end Scale

end CoreLean.WilsonLoop

end
