module

public import CoreLean.HessianExpansion
public import CoreLean.RelativeAverageRef

@[expose] public section

/-! # The action near the trivial configuration

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:action-coefficient`, "The second derivative": "Since
`1 − tr re e^{iY} = ½tr Y² + O(|Y|⁴)` and the plaquettes carry the weight `a₀⁴` in (`eq:pairing`),
`A(e^{ia₀X}) = ½⟨∂X, ∂X⟩ + R(X)` (`eq:action-second-order`), with a holomorphic function `R` which vanishes to the
third order at `X = 0`."

At the trivial configuration the plaquettes are `id`, the current and the term `β` of `eq:hessian-form` vanish, and
the bound of `actionTerm_expansion_le` at `s = 1` gives, uniformly in the form `X`,
`|A(e^{iaX}) − ½Σ_{x, μ<ν}a⁴tr((∂X)_{μν}(x)²)| ⩽ 16|T|(4|a|‖X‖)³e^{4|a|‖X‖}` (`action_one_expansion`), `|T|` the number of
the sites.
* `curvEnergy`, `action_oneC`, `action_one_expansion`. -/

open NormedSpace Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open RelativeAverage

/-- `⟨∂X, ∂X⟩ = Σ_xΣ_{μ<ν}a⁴tr((∂X)_{μν}(x)²)` at the trivial configuration. -/
def curvEnergy (A : Form1 N n) : ℂ :=
  ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then a ^ 4 * ntr (D1 a oneC A μ ν x ^ 2) else 0

lemma plaq_oneC (μ ν : Fin 4) (x : Site n) : plaq (oneC (N := N)) μ ν x = 1 := by
  unfold plaq; exact hol_oneC _

lemma reW_one [NeZero N] : reW (N := N) 1 = 1 := by
  unfold reW
  simp only [_root_.inv_one, Units.val_one]
  rw [← two_smul ℂ (1 : Mat), smul_smul]
  norm_num

lemma imW_one : imW (N := N) 1 = 0 := by
  unfold imW
  simp only [_root_.inv_one, Units.val_one, sub_self, smul_zero]

lemma ntr_one' [NeZero N] : ntr (1 : Mat) = 1 := by
  unfold ntr
  rw [Matrix.trace_one, Fintype.card_fin]
  have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

lemma actionTerm_oneC [NeZero N] (μ ν : Fin 4) (x : Site n) : actionTerm (oneC (N := N)) μ ν x = 0 := by
  unfold actionTerm; rw [plaq_oneC, reW_one, ntr_one', sub_self]

lemma action_oneC [NeZero N] : action (oneC (N := N) (n := n)) = 0 := by
  unfold action
  simp only [actionTerm_oneC, ite_self, Finset.sum_const_zero]

/-- **The action near the trivial configuration**, with a cubic remainder uniform in the form. -/
theorem action_one_expansion [NeZero N] (ha : a ≠ 0) (A : Form1 N n) :
    ‖action (expMul a A oneC) - 1 / 2 * curvEnergy a A‖ ≤
      (Fintype.card (Site n) * 16 : ℝ) * ((4 * ‖a‖ * ‖A‖) ^ 3 * Real.exp (4 * ‖a‖ * ‖A‖)) := by
  have hcomp : ∀ μ x, ‖A μ x‖ ≤ ‖A‖ := fun μ x => (norm_le_pi_norm (A μ) x).trans (norm_le_pi_norm A μ)
  have hone : ‖(1 : Mat)‖ ≤ 1 := by
    rcases eq_or_ne N 0 with h | h
    · subst h; simp [norm_eq_zero.2 (Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) ℂ) 0)]
    · have : NeZero N := ⟨h⟩; rw [norm_one]
  -- the summand of one plaquette
  have hterm : ∀ μ ν x, ‖actionTerm (expMul a A oneC) μ ν x - 1 / 2 * (a ^ 4 * ntr (D1 a oneC A μ ν x ^ 2))‖ ≤
      (4 * ‖a‖ * ‖A‖) ^ 3 * Real.exp (4 * ‖a‖ * ‖A‖) := fun μ ν x => by
    have h := actionTerm_expansion_le a ha A oneC μ ν x 1 (by norm_num)
    have hH : hessTerm a A oneC μ ν x = 0 := by
      unfold hessTerm; rw [plaq_oneC, reW_one, imW_one, sub_self]; simp [ntr]
    simp only [one_smul, plaq_oneC, _root_.inv_one, Units.val_one, one_pow, one_mul, actionTerm_oneC, imW_one,
      hH, sub_zero, zero_mul, add_zero] at h
    rw [show ntr (0 : Mat) = 0 by simp [ntr], mul_zero, sub_zero] at h
    -- the norms of the exponents
    have hp : ∀ k, ‖pexp A oneC μ ν x k‖ ≤ ‖A‖ := fun k => by
      fin_cases k <;> simp [pexp, Ad, oneC, hcomp, norm_neg]
    have hc : ‖a‖ * (‖pexp A oneC μ ν x 2‖ + ‖pexp A oneC μ ν x 3‖ + ‖pexp A oneC μ ν x 0‖ +
        ‖pexp A oneC μ ν x 1‖) ≤ 4 * ‖a‖ * ‖A‖ := by
      have := hp 0; have := hp 1; have := hp 2; have := hp 3
      nlinarith [norm_nonneg a]
    have hc0 : 0 ≤ ‖a‖ * (‖pexp A oneC μ ν x 2‖ + ‖pexp A oneC μ ν x 3‖ + ‖pexp A oneC μ ν x 0‖ +
        ‖pexp A oneC μ ν x 1‖) := by positivity
    have key2 : ∀ m : ℝ, m ≤ 1 → 0 ≤ m → ∀ c : ℝ, 0 ≤ c → c ≤ 4 * ‖a‖ * ‖A‖ →
        (m + m) / 2 * (c ^ 3 * Real.exp c) * ‖(1 : ℂ)‖ ^ 3 ≤ (4 * ‖a‖ * ‖A‖) ^ 3 * Real.exp (4 * ‖a‖ * ‖A‖) :=
      fun m hm1 hm0 c hc0 hc => by
        have h1 : (m + m) / 2 ≤ 1 := by linarith
        have h2 : c ^ 3 * Real.exp c ≤ (4 * ‖a‖ * ‖A‖) ^ 3 * Real.exp (4 * ‖a‖ * ‖A‖) :=
          mul_le_mul (pow_le_pow_left₀ hc0 hc 3) (Real.exp_le_exp.2 hc) (by positivity) (by positivity)
        calc (m + m) / 2 * (c ^ 3 * Real.exp c) * ‖(1 : ℂ)‖ ^ 3 ≤ 1 * (c ^ 3 * Real.exp c) := by
              rw [norm_one, one_pow, mul_one]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ _ := by rw [one_mul]; exact h2
    have h' := h.trans (key2 _ hone (norm_nonneg _) _ hc0 hc)
    simpa using h'
  -- the sum over the plaquettes
  have key : action (expMul a A oneC) - 1 / 2 * curvEnergy a A = ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
      if μ < ν then actionTerm (expMul a A oneC) μ ν x - 1 / 2 * (a ^ 4 * ntr (D1 a oneC A μ ν x ^ 2)) else 0 := by
    unfold action curvEnergy
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    split_ifs <;> ring
  rw [key]
  set K := (4 * ‖a‖ * ‖A‖) ^ 3 * Real.exp (4 * ‖a‖ * ‖A‖)
  have hK : 0 ≤ K := by positivity
  calc _ ≤ ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, ‖if μ < ν then actionTerm (expMul a A oneC) μ ν x -
        1 / 2 * (a ^ 4 * ntr (D1 a oneC A μ ν x ^ 2)) else 0‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun μ _ => norm_sum_le _ _))
    _ ≤ ∑ _x : Site n, ∑ _μ : Fin 4, ∑ _ν : Fin 4, K := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
        split_ifs
        · exact hterm μ ν x
        · simpa using hK
    _ = (Fintype.card (Site n) * 16 : ℝ) * K := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end CoreLean

end
