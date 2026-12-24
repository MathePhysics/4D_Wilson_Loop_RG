module

public import CoreLean.Psi
public import CoreLean.Algebra
public import CoreLean.LieAlgebra

@[expose] public section

/-! # `e^{i(X+ε)}e^{-iX} = e^{iZ}` with `Z ∈ 𝔤^c` small

For `X ∈ 𝔤^c` of any size and `ε ∈ 𝔤^c` small, the product `e^{i(X+ε)}e^{-iX}` is `e^{iZ}` with `Z ∈ 𝔤^c` and
`‖Z‖ ≤ 10e^{2(‖X‖+1)}‖ε‖` (`exp_perturb`). The function `Ψ` of `lem:product` (`psi`) applies to small arguments only;
for a large `X` we write `e^{i(X+ε)} = aᵐ`, `e^{iX} = bᵐ` with `a = e^{i(X+ε)/m}`, `b = e^{iX/m}` small, and
`aⁿ⁺¹b⁻⁽ⁿ⁺¹⁾ = Ad_{aⁿ}(ab⁻¹)·aⁿb⁻ⁿ`, `ab⁻¹ = e^{iW}` with `W = Ψ((X+ε)/m, -X/m) ∈ 𝔤^c`, `‖W‖ ≤ 5‖ε‖/m`
(`psi_lipschitz` at `Ψ(X/m, -X/m) = 0`), `Ad_{aⁿ}` preserving `𝔤^c` and enlarging norms by at most `e^{2‖X+ε‖}`; the
factors are composed with `Ψ` (`psi_mem`, `psi_lipschitz` at `Ψ(0, Z) = Z`). This is used for the openness of the local
domains among the `𝔤^c`-valued pairs (`IsLocalDomains`). -/

open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N}

/-- `Ψ(x, -x) = 0`. -/
lemma psi_neg_self {x : Mat} (hx : ‖x‖ < 1 / 8) : psi x (-x) = 0 := by
  rw [psi, smul_neg, BakerCampbellHausdorff.bch_neg_right (by rwa [CoreLean.norm_I_smul]), smul_zero]

/-- `‖Ψ(W, Z)‖ ≤ ‖Z‖ + 2‖W‖` for `‖W‖ ≤ 1/32`, `‖Z‖ ≤ 1/256`. -/
lemma norm_psi_le_add {W Z : Mat} (hW : ‖W‖ ≤ 1 / 32) (hZ : ‖Z‖ ≤ 1 / 256) : ‖psi W Z‖ ≤ ‖Z‖ + 2 * ‖W‖ := by
  have h0 : ‖(0 : Mat)‖ ≤ 1 / 32 := by rw [norm_zero]; norm_num
  have hZ' : ‖Z‖ ≤ 1 / 32 := hZ.trans (by norm_num)
  have h := psi_lipschitz h0 hZ' hW hZ'
  rw [psi_zero_left (by linarith), sub_self, sub_zero, norm_zero, mul_zero, add_zero, sub_zero] at h
  have h1 := norm_sub_le (psi W Z - Z) W
  have h2 := norm_sub_le (psi W Z) Z
  have h3 : ‖psi W Z‖ ≤ ‖psi W Z - Z - W‖ + ‖W‖ + ‖Z‖ := by
    have e : psi W Z = (psi W Z - Z - W) + W + Z := by abel
    calc ‖psi W Z‖ = ‖(psi W Z - Z - W) + W + Z‖ := by rw [← e]
      _ ≤ ‖(psi W Z - Z - W) + W‖ + ‖Z‖ := norm_add_le _ _
      _ ≤ ‖psi W Z - Z - W‖ + ‖W‖ + ‖Z‖ := by linarith [norm_add_le (psi W Z - Z - W) W]
  have h4 : 256 * (‖Z‖ * ‖W‖) ≤ ‖W‖ := by
    have := mul_le_mul_of_nonneg_right hZ (norm_nonneg W)
    nlinarith
  linarith

/-- `‖yⁿ‖ ≤ ‖y‖ⁿ` for matrices (`‖1‖ ≤ 1`). -/
lemma norm_pow_le_mat (y : Mat) : ∀ n : ℕ, ‖y ^ n‖ ≤ ‖y‖ ^ n
  | 0 => by rw [pow_zero, pow_zero]; exact norm_one_mat_le
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le_mat y n) (norm_nonneg _))

/-- `‖e^{y}ⁿ‖ ≤ e^{n‖y‖}`. -/
lemma norm_exp_pow_le (y : Mat) (n : ℕ) : ‖exp y ^ n‖ ≤ Real.exp (n * ‖y‖) := by
  refine (norm_pow_le_mat _ n).trans ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_exp_le_of_one norm_one_mat_le y) n

/-- **The chart of `G^c` along a line**: for `X, ε ∈ 𝔤^c` with `‖ε‖ ≤ 1` and
`10e^{2(‖X‖+1)}‖ε‖ ≤ 1/256`, `e^{i(X+ε)}e^{-iX} = e^{iZ}` with `Z ∈ 𝔤^c`, `‖Z‖ ≤ 10e^{2(‖X‖+1)}‖ε‖`. -/
theorem exp_perturb (hG : G.LieInput) {X ε : Mat} (hX : X ∈ G.lieC) (hε : ε ∈ G.lieC) (hε1 : ‖ε‖ ≤ 1)
    (hsm : 10 * Real.exp (2 * (‖X‖ + 1)) * ‖ε‖ ≤ 1 / 256) :
    ∃ Z ∈ G.lieC, ‖Z‖ ≤ 10 * Real.exp (2 * (‖X‖ + 1)) * ‖ε‖ ∧
      exp (Complex.I • (X + ε)) * exp (Complex.I • -X) = exp (Complex.I • Z) := by
  set K : ℝ := Real.exp (2 * (‖X‖ + 1)) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  -- the number of factors
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 64 * (‖X‖ + 1) ≤ m := ⟨⌈64 * (‖X‖ + 1)⌉₊, Nat.le_ceil _⟩
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hmR : (m : ℝ) ≠ 0 := hm0.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hmR
  have hXe : ‖X + ε‖ ≤ ‖X‖ + 1 := (norm_add_le _ _).trans (by linarith)
  set c : ℂ := ((m : ℝ) : ℂ)⁻¹ with hc
  have hcn : ‖c‖ = (m : ℝ)⁻¹ := by rw [hc, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
  set x' : Mat := c • (X + ε) with hx'
  set x : Mat := c • X with hx
  have hsmall : (‖X‖ + 1) / m ≤ 1 / 64 := by rw [div_le_iff₀ hm0]; linarith
  have hnx' : ‖x'‖ ≤ 1 / 64 := by
    rw [hx', norm_smul, hcn, ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right hXe hm0.le).trans hsmall
  have hnx : ‖x‖ ≤ 1 / 64 := by
    rw [hx, norm_smul, hcn, ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (by linarith) hm0.le).trans hsmall
  have hlx' : x' ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).smul_mem _ ((GaugeGroup.lieCSubmodule hG).add_mem hX hε)
  have hlx : -x ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).neg_mem ((GaugeGroup.lieCSubmodule hG).smul_mem _ hX)
  -- `ab⁻¹ = e^{iW}`
  set W : Mat := psi x' (-x) with hW
  have hWl : W ∈ G.lieC := psi_mem hG hlx' hlx (by rw [norm_neg]; linarith)
  have hab : exp (Complex.I • x') * exp (Complex.I • -x) = exp (Complex.I • W) :=
    (exp_I_psi (by rw [norm_neg]; linarith [log_two_gt_eighth])).symm
  have hWn : ‖W‖ ≤ 5 * ‖ε‖ / m := by
    have h0 : ‖(-x : Mat)‖ ≤ 1 / 32 := by rw [norm_neg]; linarith
    have h := psi_lipschitz (X := x) (Y := -x) (X' := x') (Y' := -x) (by linarith) h0 (by linarith) h0
    rw [psi_neg_self (by linarith), sub_self, norm_zero, mul_zero, add_zero, sub_zero, sub_zero] at h
    have hd : x' - x = c • ε := by rw [hx', hx, smul_add, add_sub_cancel_left]
    have hdn : ‖x' - x‖ = ‖ε‖ / m := by rw [hd, norm_smul, hcn, div_eq_inv_mul]
    rw [norm_neg] at h
    have h1 : ‖W‖ ≤ ‖W - (x' - x)‖ + ‖x' - x‖ := by
      have := norm_add_le (W - (x' - x)) (x' - x)
      rwa [sub_add_cancel] at this
    have h2 : 256 * (‖x‖ * ‖x' - x‖) ≤ 4 * ‖x' - x‖ := by
      have := mul_le_mul_of_nonneg_right hnx (norm_nonneg (x' - x))
      nlinarith
    rw [hdn] at h h1 h2
    have : ‖W‖ ≤ 5 * (‖ε‖ / m) := by linarith
    rwa [mul_div_assoc]
  -- the telescoping product
  have key : ∀ n : ℕ, n ≤ m → ∃ Z ∈ G.lieC, ‖Z‖ ≤ 2 * n * K * (5 * ‖ε‖ / m) ∧
      exp (Complex.I • x') ^ n * exp (Complex.I • -x) ^ n = exp (Complex.I • Z) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨0, (GaugeGroup.lieCSubmodule hG).zero_mem, by simp, ?_⟩
      simp
    | succ n ih =>
      intro hn
      obtain ⟨Z, hZl, hZn, hZe⟩ := ih (by omega)
      -- `Ad_{aⁿ}W`
      set g : GLN := (expU (Complex.I • x')) ^ n with hg
      have hgv : ((g : GLN) : Mat) = exp (Complex.I • x') ^ n := by rw [hg, Units.val_pow_eq_pow_val, expU_val]
      have hgiv : (((g⁻¹ : GLN)) : Mat) = exp (-(Complex.I • x')) ^ n := by
        rw [hg, ← inv_pow, Units.val_pow_eq_pow_val, expU_inv, expU_val]
      have hgexp : g = expU (Complex.I • ((n : ℂ) • x')) := Units.ext (by
        rw [hgv, expU_val, smul_comm Complex.I (n : ℂ) x', Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul])
      set Wn : Mat := Ad g W with hWn'
      have hWnl : Wn ∈ G.lieC := by
        rw [hWn', hgexp]
        exact GaugeGroup.Ad_expU_mem hG ((GaugeGroup.lieCSubmodule hG).smul_mem _ hlx') hWl
      have hnK : ↑n * ‖Complex.I • x'‖ ≤ ‖X‖ + 1 := by
        rw [CoreLean.norm_I_smul, hx', norm_smul, hcn]
        have hnm : (n : ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
        calc (n : ℝ) * ((m : ℝ)⁻¹ * ‖X + ε‖) ≤ m * ((m : ℝ)⁻¹ * ‖X + ε‖) :=
              mul_le_mul_of_nonneg_right hnm (by positivity)
          _ = ‖X + ε‖ := by field_simp
          _ ≤ ‖X‖ + 1 := hXe
      have hWnn : ‖Wn‖ ≤ K * ‖W‖ := by
        rw [hWn', Ad, hgv, hgiv]
        have h1 := norm_exp_pow_le (Complex.I • x') n
        have h2 := norm_exp_pow_le (-(Complex.I • x')) n
        rw [norm_neg] at h2
        have h3 : Real.exp (↑n * ‖Complex.I • x'‖) * Real.exp (↑n * ‖Complex.I • x'‖) ≤ K := by
          rw [← Real.exp_add, hK]
          exact Real.exp_le_exp.2 (by linarith)
        calc ‖exp (Complex.I • x') ^ n * W * exp (-(Complex.I • x')) ^ n‖
            ≤ ‖exp (Complex.I • x') ^ n‖ * ‖W‖ * ‖exp (-(Complex.I • x')) ^ n‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ Real.exp (↑n * ‖Complex.I • x'‖) * ‖W‖ * Real.exp (↑n * ‖Complex.I • x'‖) := by
              gcongr
          _ = Real.exp (↑n * ‖Complex.I • x'‖) * Real.exp (↑n * ‖Complex.I • x'‖) * ‖W‖ := by ring
          _ ≤ K * ‖W‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      -- the smallness
      have hεm : 5 * ‖ε‖ / m ≤ 5 * ‖ε‖ := div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ m))
      have hWn32 : ‖Wn‖ ≤ 1 / 32 := by
        have : K * ‖W‖ ≤ K * (5 * ‖ε‖) := mul_le_mul_of_nonneg_left (hWn.trans hεm) (by positivity)
        nlinarith
      have hZ256 : ‖Z‖ ≤ 1 / 256 := by
        have hnm : (n : ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
        have : 2 * ↑n * K * (5 * ‖ε‖ / m) ≤ 10 * K * ‖ε‖ := by
          rw [mul_div_assoc']
          rw [div_le_iff₀ hm0]
          have := mul_le_mul_of_nonneg_left hnm (by positivity : (0 : ℝ) ≤ 10 * K * ‖ε‖)
          nlinarith
        linarith
      refine ⟨psi Wn Z, psi_mem hG hWnl hZl (by linarith), ?_, ?_⟩
      · have := norm_psi_le_add hWn32 hZ256
        have h6 := mul_le_mul_of_nonneg_left hWn (by positivity : (0 : ℝ) ≤ K)
        have h5 : 2 * ‖Wn‖ ≤ 2 * K * (5 * ‖ε‖ / m) := by linarith
        push_cast
        linarith
      · rw [exp_I_psi (by linarith [log_two_gt_eighth])]
        -- `aⁿ⁺¹b⁻⁽ⁿ⁺¹⁾ = (aⁿ(ab⁻¹)a⁻ⁿ)(aⁿb⁻ⁿ)`
        have hconj : exp (Complex.I • Wn) = exp (Complex.I • x') ^ n * exp (Complex.I • W) *
            exp (-(Complex.I • x')) ^ n := by
          rw [hWn', ← Ad_smul, Ad, ← hgv, ← hgiv]
          exact Matrix.exp_units_conj g (Complex.I • W)
        rw [hconj, ← hZe, ← hab]
        have hcomm : exp (-(Complex.I • x')) ^ n * exp (Complex.I • x') ^ n = 1 := by
          rw [← hgv, ← hgiv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc exp (Complex.I • x') ^ (n + 1) * exp (Complex.I • -x) ^ (n + 1)
            = exp (Complex.I • x') ^ n * (exp (Complex.I • x') * exp (Complex.I • -x)) *
                exp (Complex.I • -x) ^ n := by
              rw [pow_succ, pow_succ']; simp only [mul_assoc]
          _ = exp (Complex.I • x') ^ n * (exp (Complex.I • x') * exp (Complex.I • -x)) *
                (exp (-(Complex.I • x')) ^ n * exp (Complex.I • x') ^ n) * exp (Complex.I • -x) ^ n := by
              rw [hcomm, mul_one]
          _ = _ := by simp only [mul_assoc]
  obtain ⟨Z, hZl, hZn, hZe⟩ := key m le_rfl
  refine ⟨Z, hZl, ?_, ?_⟩
  · have : 2 * (m : ℝ) * K * (5 * ‖ε‖ / m) = 10 * K * ‖ε‖ := by field_simp; ring
    linarith
  · rw [← hZe]
    have hmc : (m : ℂ) * Complex.I * c = Complex.I := by
      rw [hc]; push_cast; field_simp
    have e1 : Complex.I • (X + ε) = m • (Complex.I • x') := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, hx', smul_smul, smul_smul, hmc]
    have e2 : Complex.I • -X = m • (Complex.I • -x) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, hx, ← smul_neg, smul_smul, smul_smul, hmc]
    rw [e1, e2, Matrix.exp_nsmul, Matrix.exp_nsmul]

end CoreLean

end
