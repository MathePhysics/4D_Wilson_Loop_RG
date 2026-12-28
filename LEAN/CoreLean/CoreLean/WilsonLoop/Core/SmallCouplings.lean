module

public import CoreLean.WilsonLoop.Core.AdmissibleParams
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Conditions which hold for small couplings

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`, "The conditions which hold for small `γ`": the radii and thresholds are `ĝ(log ĝ^{-2})^p` times a
number and tend to zero with `ĝ`, and so do the negative powers of the logarithm, also after multiplication with the square of the number of the scales.

* `exists_gamma_of_eventually`: a condition on `log x^{-2}` which holds near infinity holds for `0 < x ≤ γ₀`.
* `eventually_radius_le`, `eventually_power_le`, `eventually_count_le`: the three kinds.
* `exists_gamma_sizes`: the thresholds and radii of a step of an admissible system are small for small `γ`.
-/

open Filter

noncomputable section

namespace CoreLean.WilsonLoop

/-- A number is a power of its logarithm. -/
theorem eq_exp_logInv {x : ℝ} (hx : 0 < x) : x = Real.exp (-(1 / 2) * logInv x) := by
  rw [logInv_eq, show -(1 / 2) * -(2 * Real.log x) = Real.log x by ring, Real.exp_log hx]

/-- **A condition on `log x^{-2}` near infinity** holds for all small `x`. -/
theorem exists_gamma_of_eventually {P : ℝ → Prop} (h : ∀ᶠ ℓ in atTop, P ℓ) : ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ < 1 ∧ ∀ x, 0 < x → x ≤ γ₀ → P (logInv x) := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  refine ⟨Real.exp (-(max X 1 / 2)), Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith only [le_max_right X 1]), fun x hx hxγ => hX _ ?_⟩
  have h1 := Real.log_le_log hx hxγ
  rw [Real.log_exp] at h1
  rw [logInv_eq]
  linarith only [h1, le_max_left X 1]

/-- The radii `ĝ(log ĝ^{-2})^p` are small. -/
theorem eventually_radius_le (p : ℝ) {τ : ℝ} (hτ : 0 < τ) : ∀ᶠ ℓ : ℝ in atTop, Real.exp (-(1 / 2) * ℓ) * ℓ ^ p ≤ τ := by
  filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (1 / 2) (by norm_num)).eventually_le_const hτ] with ℓ h
  rwa [mul_comm]

/-- The powers `ĝ^κ` are small. -/
theorem eventually_power_le {κ : ℝ} (hκ : 0 < κ) {τ : ℝ} (hτ : 0 < τ) : ∀ᶠ ℓ : ℝ in atTop, Real.exp (-(1 / 2) * ℓ) ^ κ ≤ τ := by
  filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (κ / 2) (by linarith only [hκ])).eventually_le_const hτ] with ℓ h
  rw [Real.rpow_zero, one_mul] at h
  rw [← Real.exp_mul, show -(1 / 2) * ℓ * κ = -(κ / 2) * ℓ by ring]
  exact h

/-- A negative power of the logarithm beats the square of the number of the scales. -/
theorem eventually_count_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : q < -2) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ ℓ : ℝ in atTop, (a + b * ℓ) ^ 2 * ℓ ^ q ≤ τ := by
  have h1 : Tendsto (fun ℓ : ℝ => (a + b) ^ 2 * ℓ ^ (-(-2 - q))) atTop (nhds ((a + b) ^ 2 * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith only [hq])).const_mul _
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const hτ, eventually_ge_atTop 1] with ℓ h hℓ
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have h2 : a + b * ℓ ≤ (a + b) * ℓ := by linarith only [mul_le_mul_of_nonneg_left hℓ ha]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2) (Real.rpow_nonneg hℓ0.le q)).trans (le_trans (le_of_eq ?_) h)
  rw [show -(-2 - q) = 2 + q by ring, Real.rpow_add hℓ0, Real.rpow_two]
  ring

/-- **The thresholds and the radii of a step are small for small `γ`**: for a number `τ > 0` there is `γ₅ > 0` such that for every admissible system of parameters
with `γ ≤ γ₅` and every step the numbers `ϑ_n`, `ϑ_n(ϑ_n/g_n)²`, the radii `α_{i,n}`, `α_{i,n+1}`, the quotient `ϑ_n/α_{0,n}`, also with the square of the number
of the scales, and `ĝ_{n+1}^{κ₀}` are at most `τ`. -/
theorem exists_gamma_sizes (D : ThresholdData) (hp₀ : 0 ≤ D.p₀) (hq : D.p₀ + 2 < D.q₀) (hq₁ : D.q₁ = D.q₀) {a b κ₀ : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hκ₀ : 0 < κ₀) {τ : ℝ} (hτ : 0 < τ) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      ∀ {n : ℕ}, n < C.k →
        (0 < s.ϑ n ∧ 0 < s.α₀ n ∧ 0 < s.α₀ (n + 1) ∧ 0 < s.α₁ (n + 1)) ∧ s.ϑ n = D.A₁ * (s.ĝ n * logInv (s.ĝ n) ^ D.p₀) ∧
        s.α₀ (n + 1) ≤ 2 * s.α₀ n ∧ s.α₁ (n + 1) = D.Cα₁ / D.Cα₀ * s.α₀ (n + 1) ∧
        s.ϑ n ≤ τ ∧ s.ϑ n * (s.ϑ n / s.g n) ^ 2 ≤ τ ∧ s.α₀ n ≤ τ ∧ s.α₀ (n + 1) ≤ τ ∧ s.α₁ (n + 1) ≤ τ ∧ s.ϑ n ≤ τ * s.α₀ n ∧
        (a + b * logInv (s.ĝ n)) ^ 2 * logInv (s.ĝ n) ^ (D.p₀ - D.q₀) ≤ τ ∧ s.ĝ (n + 1) ^ κ₀ ≤ τ := by
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  have hC₀ := D.Cα₀_pos
  have hC₁ := D.Cα₁_pos
  have hq0 : 0 ≤ D.q₀ := by linarith only [hp₀, hq]
  obtain ⟨γ₅, hγ₅, hγ1, H⟩ := exists_gamma_of_eventually ((eventually_ge_atTop (1 : ℝ)).and ((eventually_radius_le D.p₀ (div_pos hτ hA₁)).and
    ((eventually_radius_le (3 * D.p₀) (div_pos hτ (pow_pos hA₁ 3))).and ((eventually_radius_le D.q₀ (div_pos hτ hC₀)).and ((eventually_radius_le D.q₀ (div_pos hτ hC₁)).and
      ((eventually_count_le (zero_le_one.trans ha) hb (show D.p₀ - D.q₀ < -2 by linarith only [hq]) (lt_min hτ (div_pos (mul_pos hτ hC₀) hA₁))).and
        (eventually_power_le hκ₀ hτ)))))))
  refine ⟨γ₅, hγ₅, hγ1, fun γ hγ hγ5 {s C} hs {n} hn => ?_⟩
  have hx := hs.ĝ_pos n hn.le
  have hx' := hs.ĝ_pos (n + 1) hn
  obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := H _ hx ((hs.ĝ_le n hn.le).trans hγ5)
  obtain ⟨h1', -, -, h4', h5', -, h7'⟩ := H _ hx' ((hs.ĝ_le (n + 1) hn).trans hγ5)
  rw [← eq_exp_logInv hx] at h2 h3 h4
  rw [← eq_exp_logInv hx'] at h4' h5' h7'
  have hα : s.α₀ n = D.Cα₀ * (s.ĝ n * logInv (s.ĝ n) ^ D.q₀) := (hs.α₀_eq n hn.le).trans (mul_assoc _ _ _)
  have hα' : s.α₀ (n + 1) = D.Cα₀ * (s.ĝ (n + 1) * logInv (s.ĝ (n + 1)) ^ D.q₀) := (hs.α₀_eq (n + 1) hn).trans (mul_assoc _ _ _)
  have hα₁ : s.α₁ (n + 1) = D.Cα₁ * (s.ĝ (n + 1) * logInv (s.ĝ (n + 1)) ^ D.q₀) := by
    have h := hs.α₁_eq (n + 1) hn
    rw [← hq₁, ← mul_assoc]
    exact h
  have hϑ : s.ϑ n = D.A₁ * (s.ĝ n * logInv (s.ĝ n) ^ D.p₀) := by
    have h8 : s.ε n = D.A₀ * (s.ĝ n * logInv (s.ĝ n) ^ D.p₀) := (hs.ε_eq n hn.le).trans (mul_assoc _ _ _)
    have h9 : s.ϑ n = D.A₁ / D.A₀ * s.ε n := hs.ϑ_eq n hn.le
    rw [h9, h8]; field_simp
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = logInv (s.ĝ n) := ⟨_, rfl⟩
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ, ℓ = logInv (s.ĝ (n + 1)) := ⟨_, rfl⟩
  rw [← hℓ] at h1 h2 h3 h4 h6 hα hϑ ⊢
  rw [← hℓ'] at h1' h4' h5' hα' hα₁
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le h1
  have hℓ0' : 0 < ℓ' := zero_lt_one.trans_le h1'
  have hr0 : 0 < s.ĝ n * ℓ ^ D.p₀ := mul_pos hx (Real.rpow_pos_of_pos hℓ0 _)
  have hr1 : 0 < s.ĝ n * ℓ ^ D.q₀ := mul_pos hx (Real.rpow_pos_of_pos hℓ0 _)
  have hr1' : 0 < s.ĝ (n + 1) * ℓ' ^ D.q₀ := mul_pos hx' (Real.rpow_pos_of_pos hℓ0' _)
  have hϑ0 : 0 < s.ϑ n := by rw [hϑ]; exact mul_pos hA₁ hr0
  have hα0 : 0 < s.α₀ n := by rw [hα]; exact mul_pos hC₀ hr1
  have hα0' : 0 < s.α₀ (n + 1) := by rw [hα']; exact mul_pos hC₀ hr1'
  refine ⟨⟨hϑ0, hα0, hα0', by rw [hα₁]; exact mul_pos hC₁ hr1'⟩, hϑ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h6.trans (min_le_left _ _), h7'⟩
  · have h8 := hs.radius_le (((hγ5.trans_lt hγ1) : γ < 1)) hC₀.le hq0 (Nat.lt_succ_self n) hn
    have h9 : ((n.succ : ℕ) : ℝ) - n = 1 := by push_cast; ring
    rw [h9, Real.sqrt_one, mul_one] at h8
    have e1 : s.α₀ (n + 1) = D.Cα₀ * s.ĝ (n + 1) * logInv (s.ĝ (n + 1)) ^ D.q₀ := hs.α₀_eq (n + 1) hn
    have e2 : s.α₀ n = D.Cα₀ * s.ĝ n * logInv (s.ĝ n) ^ D.q₀ := hs.α₀_eq n hn.le
    have h10 : 1 + D.β₀ ≤ 2 := by
      have h11 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith only [D.β₀_le, h11]
    rw [e1]
    exact h8.trans ((mul_le_mul_of_nonneg_right h10 (e2 ▸ hα0.le)).trans_eq (by rw [e2]))
  · rw [hα₁, hα']; field_simp
  · rw [hϑ]; exact (le_div_iff₀' hA₁).1 h2
  · have hg : s.ĝ n ≤ s.g n := hs.ĝ_le_g n hn.le
    have h8 : s.ϑ n / s.g n ≤ D.A₁ * ℓ ^ D.p₀ := by
      refine (div_le_div_of_nonneg_left hϑ0.le hx hg).trans (le_of_eq ?_)
      rw [hϑ]; field_simp
    have h9 : 0 ≤ s.ϑ n / s.g n := div_nonneg hϑ0.le (hx.le.trans hg)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h9 h8 2) hϑ0.le).trans (le_trans (le_of_eq ?_) ((le_div_iff₀' (pow_pos hA₁ 3)).1 h3))
    rw [hϑ, show 3 * D.p₀ = D.p₀ + D.p₀ + D.p₀ by ring, Real.rpow_add hℓ0, Real.rpow_add hℓ0]
    ring
  · rw [hα]; exact (le_div_iff₀' hC₀).1 h4
  · rw [hα']; exact (le_div_iff₀' hC₀).1 h4'
  · rw [hα₁]; exact (le_div_iff₀' hC₁).1 h5'
  · have h8 : ℓ ^ (D.p₀ - D.q₀) ≤ τ * D.Cα₀ / D.A₁ := by
      refine le_trans ?_ (h6.trans (min_le_right _ _))
      exact le_mul_of_one_le_left (Real.rpow_nonneg hℓ0.le _) (one_le_pow₀ (by linarith only [ha, mul_nonneg hb hℓ0.le]))
    have h9 : ℓ ^ D.p₀ = ℓ ^ (D.p₀ - D.q₀) * ℓ ^ D.q₀ := by rw [← Real.rpow_add hℓ0, sub_add_cancel]
    have h10 := (le_div_iff₀' hA₁).1 h8
    rw [hϑ, hα, h9]
    calc D.A₁ * (s.ĝ n * (ℓ ^ (D.p₀ - D.q₀) * ℓ ^ D.q₀)) = D.A₁ * ℓ ^ (D.p₀ - D.q₀) * (s.ĝ n * ℓ ^ D.q₀) := by ring
      _ ≤ τ * D.Cα₀ * (s.ĝ n * ℓ ^ D.q₀) := mul_le_mul_of_nonneg_right h10 hr1.le
      _ = _ := by ring

end CoreLean.WilsonLoop

end
