module

public import CoreLean.WilsonLoop.Core.ComplexGaugeTransformField
public import CoreLean.WilsonLoop.Core.ProductRemainder

/-!
# The form of a configuration after a complex gauge transformation, relative to the form before

For a configuration `𝐔 = e^{iaA'}U` and a complex gauge transformation `s = e^{iλ}` the transform is
`𝐔^s = e^{iaA''}U`.  Core `lem:membership-twist`(ii) bounds `A''`
(`isFieldOfSizeOn_movedForm_twistField`).  Here the difference `A'' - A'` is bounded, with its
covariant differences, by the size of `λ`: this is the estimate in the proof of [WL]
`lem:anchor-extension`(ii), `eq:anchor-step`, where `A'` need not be small against `λ`.

## Main definitions

* `twistedExponent X P Y = Ψ(Ψ(X, -Ad_{e^{iY}}P), Y)`: the exponent of `e^{iX} e^{iY} e^{-iP}`.
* `twistedForm a U λ A'`: the form `A''`.

## Main statements

* `gauge_expMul_eq_expMul_twistedForm`: `(e^{iaA'}U)^s = e^{iaA''}U`.
* `norm_twistedForm_sub_le_mul`, `norm_twistedForm_sub_le`, `norm_Dfw_twistedForm_sub_le`: the
  bounds of `A'' - A'`, by the size of `λ` alone, and by that of its covariant differences.
* `twistedForm_mem_lieC`: `A''` has its values in `𝔤^c`.

## Implementation notes

The bounds are pointwise, on a torus of any size, and the unit of length enters through a real
number `q` (the quotient of the spacing and the unit).

## References

* [WL] `lem:anchor-extension`, `eq:anchor-step`; Core `lem:membership-twist`, `lem:product`.
-/

@[expose] public section

open Complex Metric NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The function `Ψ` for a second argument which is not small -/

/-- `Ψ(0, Y) = Y` on the whole ball `‖Y‖ < log 2`; `psi_zero_left` has the radius `1/4`. -/
theorem psi_zero_left_of_lt_log_two {Y : Mat} (hY : ‖Y‖ < Real.log 2) : psi 0 Y = Y := by
  rw [psi_eq_Log, smul_zero, NormedSpace.exp_zero, one_mul,
    LogM_exp (by rwa [CoreLean.norm_I_smul]), inv_smul_smul₀ I_ne_zero]

/-- `5/8 < log 2`. -/
theorem five_eighths_lt_log_two : (5 / 8 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

/-- `‖Ψ(X, Y)‖ ≤ 3` for `‖X‖ + ‖Y‖ ≤ 5/8`. -/
theorem norm_psi_le_three {X Y : Mat} (h : ‖X‖ + ‖Y‖ ≤ 5 / 8) : ‖psi X Y‖ ≤ 3 := by
  have hb := BakerCampbellHausdorff.norm_bch_le (𝕂 := ℂ) (X := I • X) (Y := I • Y)
    (by simpa only [CoreLean.norm_I_smul] using h.trans_lt five_eighths_lt_log_two)
  rw [psi, norm_smul, norm_neg, norm_I, one_mul]
  refine hb.trans ?_
  rw [CoreLean.norm_I_smul, CoreLean.norm_I_smul]
  have h₁ : Real.exp (‖X‖ + ‖Y‖) ≤ 19 / 10 := by
    refine (Real.exp_le_exp.2 h).trans (le_of_pow_le_pow_left₀ (n := 8) (by norm_num)
      (by norm_num) ?_)
    rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (5 / 8) = (5 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 5).trans (by norm_num)
  have h₂ : Real.exp (-3) ≤ 2 - Real.exp (‖X‖ + ‖Y‖) := by
    have h3 : (10 : ℝ) ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (10 : ℝ) ≤ 2.7 ^ 3).trans (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) 3)
    rw [Real.exp_neg]
    linarith [inv_anti₀ (by norm_num) h3]
  have h₃ := Real.log_le_log (Real.exp_pos _) h₂
  rw [Real.log_exp] at h₃
  linarith

/-- **`Ψ(X, Y)` is close to `Y` for a small `X`**, by the lemma of Schwarz: for `‖X‖ ≤ 1/16` and
`‖Y‖ ≤ 1/2`, `‖Ψ(X, Y) - Y‖ ≤ 32 ‖X‖`. -/
theorem norm_psi_sub_right_le {X Y : Mat} (hX : ‖X‖ ≤ 1 / 16) (hY : ‖Y‖ ≤ 1 / 2) :
    ‖psi X Y - Y‖ ≤ 32 * ‖X‖ := by
  have hs {Z : Mat} (hZ : Z ∈ ball (0 : Mat) (1 / 8)) : ‖Z‖ + ‖Y‖ ≤ 5 / 8 := by
    linarith [mem_ball_zero_iff.1 hZ]
  have h0 : psi 0 Y = Y := psi_zero_left_of_lt_log_two (by linarith [five_eighths_lt_log_two])
  have hd : DifferentiableOn ℂ (fun Z : Mat ↦ psi Z Y) (ball 0 (1 / 8)) := fun Z hZ ↦
    ((analyticOnNhd_psi (Z, Y) ((hs hZ).trans_lt five_eighths_lt_log_two)).comp
      (f := fun Z : Mat ↦ (Z, Y))
      (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
  have h := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 4) hd (fun Z hZ ↦ by
    rw [h0, mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (psi Z Y) Y, norm_psi_le_three (hs hZ)])
    (mem_ball_zero_iff.2 (by linarith) : X ∈ ball (0 : Mat) (1 / 8))
  rw [h0, dist_eq_norm, dist_zero_right] at h
  linarith

/-- **`Ψ(X, Y) ∈ 𝔤^c`** for `X, Y ∈ 𝔤^c` with `‖X‖ ≤ 1/1024` and `‖Y‖ ≤ 1/3`: the product with
`e^{iY}` is made in two steps, `Ψ(X, Y) = Ψ(Ψ(X, Y/2), Y/2)`. -/
theorem psi_mem_lieC_of_le_third {G : GaugeGroup N} (hG : G.LieInput) {X Y : Mat}
    (hX : X ∈ G.lieC) (hY : Y ∈ G.lieC) (hX' : ‖X‖ ≤ 1 / 1024) (hY' : ‖Y‖ ≤ 1 / 3) :
    psi X Y ∈ G.lieC := by
  set Z : Mat := (1 / 2 : ℂ) • Y with hZ
  have hZn : ‖Z‖ ≤ 1 / 6 := by
    rw [hZ, norm_smul]
    norm_num
    linarith
  have hZC : Z ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).smul_mem _ hY
  have h1 := norm_psi_sub_right_le (hX'.trans (by norm_num)) (hZn.trans (by norm_num))
  have h2 : ‖psi X Z‖ < 1 / 4 := by linarith [norm_le_insert' (psi X Z) Z]
  have h3 := psi_mem_lieC hG hX hZC (hX'.trans_lt (by norm_num)) (hZn.trans_lt (by norm_num))
  have e : psi X Y = psi (psi X Z) Z := by
    have hc : Commute (I • Z) (I • Z) := Commute.refl _
    rw [psi_eq_Log X Y, psi_eq_Log (psi X Z) Z,
      exp_I_psi (by linarith [five_eighths_lt_log_two]), mul_assoc,
      ← Matrix.exp_add_of_commute _ _ hc, ← smul_add, hZ, ← add_smul]
    norm_num
  rw [e]
  exact psi_mem_lieC hG h3 hZC h2 (hZn.trans_lt (by norm_num))

/-- `‖Ad_{e^{iY}} Z‖ ≤ 2 ‖Z‖` for a matrix with `‖Y‖ ≤ 1/3`. -/
theorem norm_Ad_expU_le_two {Y : Mat} (hY : ‖Y‖ ≤ 1 / 3) (Z : Mat) :
    ‖Ad (expU (I • Y)) Z‖ ≤ 2 * ‖Z‖ := by
  have hexp : Real.exp (1 / 3) ≤ 7 / 5 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have h {W : Mat} (hW : ‖W‖ ≤ 1 / 3) : ‖NormedSpace.exp (I • W)‖ ≤ 7 / 5 := by
    have h1 := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (I • W)
    have h2 := norm_le_insert' (NormedSpace.exp (I • W)) 1
    rw [CoreLean.norm_I_smul] at h1
    linarith [Real.exp_le_exp.2 hW, norm_one_mat_le (N := N)]
  rw [Ad, expU_inv, ← smul_neg, expU_val, expU_val]
  calc _ ≤ 7 / 5 * ‖Z‖ * (7 / 5) := (norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (by gcongr; exact h hY)) (h (by rwa [norm_neg]))
        (norm_nonneg _) (by positivity))
    _ ≤ 2 * ‖Z‖ := by linarith [norm_nonneg Z]

/-! ### The exponent at a bond -/

/-- **The exponent of a transformed bond variable** ([WL] `eq:anchor-step`):
`Ψ(Ψ(X, -Ad_{e^{iY}}P), Y)`, the exponent of `e^{iX} e^{iY} e^{-iP}` (`expU_twistedExponent`).  At a
bond `b` from `x` to `x'` with `𝐔(b) = e^{iY}U(b)` it is read at `X = λ(x)`,
`P = Ad_{U(b)}λ(x')`. -/
def twistedExponent (X P Y : Mat) : Mat := psi (psi X (-Ad (expU (I • Y)) P)) Y

/-- The covariance of the exponent. -/
theorem Ad_twistedExponent (W : GLN) (X P Y : Mat) :
    Ad W (twistedExponent X P Y) = twistedExponent (Ad W X) (Ad W P) (Ad W Y) := by
  have e : Ad W (Ad (expU (I • Y)) P) = Ad (expU (I • Ad W Y)) (Ad W P) := by
    rw [← Ad_smul, ← expU_conj, ← Ad_mul, ← Ad_mul, inv_mul_cancel_right]
  rw [twistedExponent, twistedExponent, Ad_psi, Ad_psi, Ad_neg, e]

section Exponent

variable {X P Y X' P' Y' : Matrix (Fin N) (Fin N) ℂ} {q m : ℝ}

/-- The first factor `Ψ(X, -Ad_{e^{iY}}P)` is small with `X` and `P`. -/
theorem norm_psi_neg_Ad_expU_le (hm : m ≤ 1 / 256) (hX : ‖X‖ ≤ m) (hP : ‖P‖ ≤ m)
    (hY : ‖Y‖ ≤ 1 / 3) :
    ‖X‖ + ‖-Ad (expU (I • Y)) P‖ ≤ 3 * m ∧
      ‖psi X (-Ad (expU (I • Y)) P)‖ ≤ 9 / 2 * m := by
  have h1 := norm_Ad_expU_le_two hY P
  have h2 : ‖X‖ + ‖-Ad (expU (I • Y)) P‖ ≤ 3 * m := by rw [norm_neg]; linarith
  exact ⟨h2, (norm_psi_le_mul (by linarith)).trans (by linarith)⟩

/-- `e^{i twistedExponent X P Y} = e^{iX} e^{iY} e^{-iP}`, for `‖X‖, ‖P‖ ≤ 1/256`, `‖Y‖ ≤ 1/3`. -/
theorem expU_twistedExponent (hX : ‖X‖ ≤ 1 / 256) (hP : ‖P‖ ≤ 1 / 256) (hY : ‖Y‖ ≤ 1 / 3) :
    expU (I • twistedExponent X P Y) = expU (I • X) * expU (I • Y) * (expU (I • P))⁻¹ := by
  obtain ⟨h1, h2⟩ := norm_psi_neg_Ad_expU_le le_rfl hX hP hY
  have hlog := five_eighths_lt_log_two
  rw [twistedExponent, ← LatticeKappa.expU_mul_expU (by linarith),
    ← LatticeKappa.expU_mul_expU (by linarith), smul_neg, ← expU_inv, ← Ad_smul, ← expU_conj]
  group

/-- The exponent lies in `𝔤^c`. -/
theorem twistedExponent_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) (hX : X ∈ G.lieC)
    (hP : P ∈ G.lieC) (hY : Y ∈ G.lieC) (hX' : ‖X‖ ≤ 1 / 2 ^ 13) (hP' : ‖P‖ ≤ 1 / 2 ^ 13)
    (hY' : ‖Y‖ ≤ 1 / 3) : twistedExponent X P Y ∈ G.lieC := by
  obtain ⟨h1, h2⟩ := norm_psi_neg_Ad_expU_le (by norm_num) hX' hP' hY'
  have h3 := norm_nonneg X
  have h4 := norm_nonneg (-Ad (expU (I • Y)) P)
  exact psi_mem_lieC_of_le_third hG (psi_mem_lieC hG hX
    ((GaugeGroup.lieCSubmodule hG).neg_mem (GaugeGroup.Ad_expU_mem hG hY hP)) (by linarith)
    (by linarith)) hY (by linarith) hY'

/-- **The exponent differs from `Y` by at most the size of `X` and `P`.** -/
theorem norm_twistedExponent_sub_le_mul (hm : m ≤ 1 / 256) (hX : ‖X‖ ≤ m) (hP : ‖P‖ ≤ m)
    (hY : ‖Y‖ ≤ 1 / 3) : ‖twistedExponent X P Y - Y‖ ≤ 144 * m := by
  have h2 := (norm_psi_neg_Ad_expU_le hm hX hP hY).2
  exact (norm_psi_sub_right_le (h2.trans (by linarith)) (hY.trans (by norm_num))).trans
    (by linarith)

/-- **The first bound of [WL] `lem:anchor-extension`(ii) at a bond**: the exponent differs from `Y`
by at most `12 q m`, if `X` is of the size `m` and `P - X` and `Y` are of the first order `q`. -/
theorem norm_twistedExponent_sub_le (hq : q ≤ 1 / 2) (hm : m ≤ 1 / 256) (hX : ‖X‖ ≤ m)
    (hP : ‖P - X‖ ≤ q * m) (hY : ‖Y‖ ≤ q / 32) : ‖twistedExponent X P Y - Y‖ ≤ 12 * (q * m) := by
  have hm0 := (norm_nonneg X).trans hX
  have hqm0 : 0 ≤ q * m := (norm_nonneg _).trans hP
  have hT := norm_psi_twist_le (hq.trans (by norm_num)) (hm.trans (by norm_num)) hX hP hY
  have hqm : q * m ≤ 1 / 512 := by nlinarith
  calc _ ≤ (1 + 64 * ‖Y‖) * ‖psi X (-Ad (expU (I • Y)) P)‖ :=
        norm_psi_sub_right_le_mul (by linarith) (by linarith)
    _ ≤ 3 * (4 * (q * m)) := mul_le_mul (by linarith) hT (norm_nonneg _) (by norm_num)
    _ = 12 * (q * m) := by ring

/-- **The second bound of [WL] `lem:anchor-extension`(ii) at two neighbouring bonds**: the
difference of the numbers `twistedExponent X P Y - Y` is at most `2⁸ q² m`; the primed matrices are
those of the translated bond, transported to the first one. -/
theorem norm_twistedExponent_sub_sub_le (hq : q ≤ 1 / 2) (hm : m ≤ 1 / 256) (hX : ‖X‖ ≤ m)
    (hX' : ‖X'‖ ≤ m) (hXX : ‖X' - X‖ ≤ q * m) (hP : ‖P - X‖ ≤ q * m) (hP' : ‖P' - X'‖ ≤ q * m)
    (hPP : ‖P' - X' - (P - X)‖ ≤ q ^ 2 * m) (hY : ‖Y‖ ≤ q / 32) (hY' : ‖Y'‖ ≤ q / 32)
    (hYY : ‖Y' - Y‖ ≤ q ^ 2 / 64) :
    ‖(twistedExponent X' P' Y' - Y') - (twistedExponent X P Y - Y)‖ ≤ 2 ^ 8 * (q ^ 2 * m) := by
  have hm0 := (norm_nonneg X).trans hX
  have hq0 : 0 ≤ q := by linarith [norm_nonneg Y]
  have hq1 : q ≤ 1 := hq.trans (by norm_num)
  have hm1 : m ≤ 1 / 128 := hm.trans (by norm_num)
  have hqm : q * m ≤ 1 / 512 := by nlinarith
  have hT := norm_psi_twist_le hq1 hm1 hX hP hY
  have hT' := norm_psi_twist_le hq1 hm1 hX' hP' hY'
  have hTT := norm_psi_twist_sub_le hq1 hm1 hX hX' hXX hP hP' hPP hY hY' hYY
  set T := psi X (-Ad (expU (I • Y)) P)
  set T' := psi X' (-Ad (expU (I • Y')) P')
  have h := NearDataPsi.psi_second_diff_of_le (w₁ := ((0 : Mat), Y)) (w₂ := (T, Y))
    (w₃ := ((0 : Mat), Y')) (w₄ := (T', Y'))
    (by rw [Prod.norm_def, norm_zero]; exact max_le (by norm_num) (by linarith))
    (max_le (by linarith) (by linarith))
    (by rw [Prod.norm_def, norm_zero]; exact max_le (by norm_num) (by linarith))
    (max_le (by linarith) (by linarith))
  have e1 : (T, Y) - ((0 : Mat), Y) = (T, 0) := by simp
  have e2 : (T', Y') - ((0 : Mat), Y') = (T', 0) := by simp
  have e3 : (T', Y') - (T, Y) - ((0 : Mat), Y') + ((0 : Mat), Y) = (T' - T, 0) := by
    ext1 <;> simp
  have n0 (Z : Mat) : ‖(Z, (0 : Mat))‖ = ‖Z‖ := by simp [Prod.norm_def]
  rw [e3, e1, e2, n0, n0, n0] at h
  simp only [NearDataPsi.psiP] at h
  rw [psi_zero_left (by linarith), psi_zero_left (by linarith)] at h
  have hw : ‖(T', Y') - (T, Y)‖ ≤ q ^ 2 * (17 / 256) := by
    refine max_le (hTT.trans ?_) (hYY.trans ?_) <;> nlinarith [sq_nonneg q]
  rw [twistedExponent, twistedExponent, show psi T' Y' - Y' - (psi T Y - Y) =
    psi T' Y' - psi T Y - Y' + Y by abel]
  calc _ ≤ 288 * (4 * (q * m)) * (q ^ 2 * (17 / 256)) + 6 * (17 * (q ^ 2 * m)) :=
        h.trans (by gcongr; exact max_le hT hT')
    _ = (153 / 2 * q + 102) * (q ^ 2 * m) := by ring
    _ ≤ 2 ^ 8 * (q ^ 2 * m) := by gcongr; linarith

end Exponent

/-! ### The form -/

/-- **The form `A''` of the transform of `e^{iaA'}U` by `e^{iλ}`** (Core `lem:membership-twist`(ii),
[WL] `lem:anchor-extension`(ii)): the form of the product of `e^{ia𝐀}`, with the field `𝐀` of the
transform (`twistField`), and of `e^{iaA'}`. -/
def twistedForm {n : ℕ} (a : ℝ) (U : Config N n) (lam : Form0 N n) (A' : Form1 N n) : Form1 N n :=
  movedForm a (twistField a (expMul (a : ℂ) A' U) lam) A'

section Form

variable {n : ℕ} {a q m : ℝ} {U : Config N n} {lam : Form0 N n} {A' : Form1 N n} {μ ν : Fin 4}
  {x : Site n} {G : GaugeGroup N}

/-- `aA''` is the exponent `twistedExponent` of the bond. -/
theorem ofReal_smul_twistedForm (ha : a ≠ 0) :
    (a : ℂ) • twistedForm a U lam A' μ x =
      twistedExponent (lam x) (Ad (U μ x) (lam (x + unit n μ))) ((a : ℂ) • A' μ x) := by
  rw [twistedForm, movedForm_apply, smul_inv_smul₀ (by exact_mod_cast ha),
    ofReal_smul_twistField ha, twistedExponent, expMul, Ad_mul, mul_smul]

private theorem norm_ofReal_smul_eq (ha : 0 < a) (Z : Mat) : ‖(a : ℂ) • Z‖ = a * ‖Z‖ := by
  rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le]

/-- **`(e^{iaA'}U)^s = e^{iaA''}U`** with `s = e^{iλ}`, at a bond on which `U` is in `G`,
`a‖A'‖ ≤ 1/3`, and at whose ends `‖λ‖ ≤ 1/256`. -/
theorem gauge_expMul_eq_expMul_twistedForm (ha : 0 < a) (hU : U μ x ∈ G.carrier)
    (hx : ‖lam x‖ ≤ 1 / 256) (hx' : ‖lam (x + unit n μ)‖ ≤ 1 / 256)
    (hA : a * ‖A' μ x‖ ≤ 1 / 3) :
    (expMul (a : ℂ) A' U).gauge (fun z ↦ expU (I • lam z)) μ x =
      expMul (a : ℂ) (twistedForm a U lam A') U μ x := by
  rw [expMul, mul_smul, ofReal_smul_twistedForm ha.ne',
    expU_twistedExponent hx (by rwa [GaugeGroup.opNorm_Ad hU])
      (by rwa [norm_ofReal_smul_eq ha]), ← Ad_smul, ← expU_conj, Config.gauge, expMul, mul_smul]
  group

/-- The form `A''` has its values in `𝔤^c` if `λ` and `A'` have. -/
theorem twistedForm_mem_lieC (hG : G.LieInput) (ha : 0 < a) (hU : U μ x ∈ G.carrier)
    (hlam : ∀ z, lam z ∈ G.lieC) (hA' : A' μ x ∈ G.lieC) (hx : ‖lam x‖ ≤ 1 / 2 ^ 13)
    (hx' : ‖lam (x + unit n μ)‖ ≤ 1 / 2 ^ 13) (hA : a * ‖A' μ x‖ ≤ 1 / 3) :
    twistedForm a U lam A' μ x ∈ G.lieC := by
  have h := twistedExponent_mem_lieC hG (hlam x)
    (GaugeGroup.Ad_mem_lieC_of_mem_carrier G hU (hlam (x + unit n μ)))
    ((GaugeGroup.lieCSubmodule hG).smul_mem (a : ℂ) hA') hx (by rwa [GaugeGroup.opNorm_Ad hU])
    (by rwa [norm_ofReal_smul_eq ha])
  rw [← ofReal_smul_twistedForm ha.ne'] at h
  have h' := (GaugeGroup.lieCSubmodule hG).smul_mem (a : ℂ)⁻¹ h
  rwa [inv_smul_smul₀ (by exact_mod_cast ha.ne')] at h'

/-- **The difference `A'' - A'` by the size of `λ`**, for a form with `a‖A'‖ ≤ 1/3`. -/
theorem norm_twistedForm_sub_le_mul (ha : 0 < a) (hU : U μ x ∈ G.carrier) (hm : m ≤ 1 / 256)
    (hx : ‖lam x‖ ≤ m) (hx' : ‖lam (x + unit n μ)‖ ≤ m) (hA : a * ‖A' μ x‖ ≤ 1 / 3) :
    a * ‖twistedForm a U lam A' μ x - A' μ x‖ ≤ 144 * m := by
  rw [← norm_ofReal_smul_eq ha, smul_sub, ofReal_smul_twistedForm ha.ne']
  exact norm_twistedExponent_sub_le_mul hm hx (by rwa [GaugeGroup.opNorm_Ad hU])
    (by rwa [norm_ofReal_smul_eq ha])

/-- **The difference `A'' - A'` by the first covariant difference of `λ`.** -/
theorem norm_twistedForm_sub_le (ha : 0 < a) (hq : q ≤ 1 / 2) (hm : m ≤ 1 / 256)
    (hx : ‖lam x‖ ≤ m) (hD : ‖Ad (U μ x) (lam (x + unit n μ)) - lam x‖ ≤ q * m)
    (hA : a * ‖A' μ x‖ ≤ q / 32) :
    a * ‖twistedForm a U lam A' μ x - A' μ x‖ ≤ 12 * (q * m) := by
  rw [← norm_ofReal_smul_eq ha, smul_sub, ofReal_smul_twistedForm ha.ne']
  exact norm_twistedExponent_sub_le hq hm hx hD (by rwa [norm_ofReal_smul_eq ha])

/-- **The covariant differences of `A'' - A'` by the first and second covariant differences of
`λ`** ([WL], the proof of `lem:anchor-extension`(ii)). -/
theorem norm_Dfw_twistedForm_sub_le (ha : 0 < a) (hU : U μ x ∈ G.carrier) (hq : q ≤ 1 / 2)
    (hm : m ≤ 1 / 256) (hx : ‖lam x‖ ≤ m) (hx' : ‖lam (x + unit n μ)‖ ≤ m)
    (hDμ : ‖Ad (U μ x) (lam (x + unit n μ)) - lam x‖ ≤ q * m)
    (hD : ‖Ad (U ν x) (lam (x + unit n ν)) - lam x‖ ≤ q * m)
    (hD' : ‖Ad (U ν (x + unit n μ)) (lam (x + unit n μ + unit n ν)) - lam (x + unit n μ)‖ ≤ q * m)
    (hDD : ‖Ad (U μ x) (Ad (U ν (x + unit n μ)) (lam (x + unit n μ + unit n ν)) -
      lam (x + unit n μ)) - (Ad (U ν x) (lam (x + unit n ν)) - lam x)‖ ≤ q ^ 2 * m)
    (hA : a * ‖A' ν x‖ ≤ q / 32) (hA₂ : a * ‖A' ν (x + unit n μ)‖ ≤ q / 32)
    (hAA : a ^ 2 * ‖Dfw (a : ℂ) U μ (A' ν) x‖ ≤ q ^ 2 / 64) :
    a ^ 2 * ‖Dfw (a : ℂ) U μ (fun y ↦ twistedForm a U lam A' ν y - A' ν y) x‖ ≤
      2 ^ 8 * (q ^ 2 * m) := by
  have nu (Z : Mat) : ‖Ad (U μ x) Z‖ = ‖Z‖ := GaugeGroup.opNorm_Ad hU Z
  have two (l : Form0 N n) : a ^ 2 * ‖Dfw (a : ℂ) U μ l x‖ =
      ‖Ad (U μ x) ((a : ℂ) • l (x + unit n μ)) - (a : ℂ) • l x‖ := by
    rw [Ad_smul, ← smul_sub, Ad_sub_eq_smul_Dfw ha.ne', norm_ofReal_smul_eq ha,
      norm_ofReal_smul_eq ha]
    ring
  rw [two] at hAA ⊢
  have main := norm_twistedExponent_sub_sub_le (X := lam x)
    (P := Ad (U ν x) (lam (x + unit n ν))) (Y := (a : ℂ) • A' ν x)
    (X' := Ad (U μ x) (lam (x + unit n μ)))
    (P' := Ad (U μ x) (Ad (U ν (x + unit n μ)) (lam (x + unit n μ + unit n ν))))
    (Y' := Ad (U μ x) ((a : ℂ) • A' ν (x + unit n μ))) hq hm hx ((nu _).trans_le hx') hDμ hD
    (by rw [← Ad_sub, nu]; exact hD') (by rw [← Ad_sub]; exact hDD)
    ((norm_ofReal_smul_eq ha _).trans_le hA)
    ((nu _).trans_le ((norm_ofReal_smul_eq ha _).trans_le hA₂)) hAA
  rw [← Ad_twistedExponent, ← ofReal_smul_twistedForm ha.ne', ← ofReal_smul_twistedForm ha.ne',
    ← Ad_sub, ← smul_sub, ← smul_sub] at main
  exact main

end Form

end CoreLean.WilsonLoop
