module

public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound

/-!
# The exponents of a failed test of a stage

* `AdmissibleConstants.exists_rpow_le_of_stageTest`: the lower bound of `lem:stage-test-action` (Core) in the units of the couplings (Core, `prop:operation-failures`, steps (e) and (i) of the proof).
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop.AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- **The exponents of a failed test of a stage** (Core, `prop:operation-failures`, steps (e) and (i) of the proof): let `(c/4)(δ'_j)² ≤ A + 𝐆 + η` for a scale `j < n` with `n - j ≤ N(n)`, `𝐆 ≥ 0`, and `η ≤ ℓ^{p_⋆}ĝ_n²`, `ℓ = log ĝ_n⁻²`. Then for small couplings
`Tℓ^{p_⋆} ≤ A/(2g_n²) + 𝐆/g_j²`, for every `T > 0`: `(δ'_j/g_n)²` is at least a multiple of `ℓ^{2p₁}/N(n)`, and `N(n)` is at most a multiple of `log ℓ`. -/
theorem exists_rpow_le_of_stageTest (hp₁ : 0 ≤ a.p₁) (hL : 1 < L) {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → ĝ S.k ≤ γ₀ → ∀ n ≤ S.k, ∀ j < n, n - j ≤ S.depth a ĝ n → ∀ A Gj η : ℝ, 0 ≤ Gj →
      c / 4 * a.opThreshold ĝ j ^ 2 ≤ A + Gj + η → η ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) * ĝ n ^ 2 →
      T * Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) ≤ 1 / (2 * S.coupling n ^ 2) * A + 1 / S.coupling j ^ 2 * Gj := by
  have hA₁ := a.A₁_pos
  have hr : 0 < 14 * a.r := by linarith only [a.two_le_r]
  obtain ⟨γ₀, hγ₀, hN, hx⟩ := (eventually_mem_nhdsWithin.and ((a.eventually_mul_depth_le_rpow hL (24 * (T + 1) / (c * a.A₁ ^ 2)) hr).and (a.eventually_forall_log_ref (eventually_ge_atTop 1)))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hSL hγ n hn j hj hjN A Gj η hG hle hη ↦ ?_⟩
  have hN := hN hS hγ hSL n hn
  have hx1 := hx hS hγ n hn
  have hjk := hj.le.trans hn
  have hgn := hS.ref_pos hn
  have hgj := hS.ref_pos hjk
  have hcn := hS.coupling_pos hn
  have hcj := hS.coupling_pos hjk
  have hxj := hS.log_ref_anti hj.le hn
  have hβ₀ := a.β₀_pos
  have hβ : (1 + a.β₀) ^ 2 ≤ 2 := (pow_le_pow_left₀ (by positivity) (by linarith only [a.β₀_le]) 2).trans_eq (Real.sq_sqrt zero_le_two)
  obtain ⟨x, hxdef⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hxdef] at hN hx1 hxj hη ⊢
  have hx0 : 0 < x := one_pos.trans_le hx1
  obtain ⟨p, hp⟩ : ∃ p, p = x ^ (2 * a.p₁ - 14 * a.r) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = S.depth a ĝ n := ⟨_, rfl⟩
  have hjd : (n : ℝ) - j ≤ d := by
    rw [hd, ← Nat.cast_sub hj.le]
    exact_mod_cast hjN
  have hj1 : (1 : ℝ) ≤ n - j := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast Nat.sub_pos_of_lt hj
  have hd0 : 0 < d := one_pos.trans_le (hj1.trans hjd)
  -- `ĝ_n² ≤ 2 d ĝ_j²`
  have h₁ : ĝ n ^ 2 ≤ 2 * d * ĝ j ^ 2 := by
    refine (pow_le_pow_left₀ hgn.le (hS.isCouplingSequence_ref.le_mul_sqrt_mul j n hj hn) 2).trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hj1)]
    gcongr
  -- `(δ'_j)² ≥ A₁² ĝ_j² x^{2p₁}`
  have h₂ : a.A₁ ^ 2 * ĝ j ^ 2 * x ^ (2 * a.p₁) ≤ a.opThreshold ĝ j ^ 2 := by
    rw [opThreshold, couplingThreshold, mul_pow, mul_pow, mul_comm 2 a.p₁, Real.rpow_mul hx0.le]
    have h := pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow hx0.le hxj hp₁) 2
    rw [← Real.rpow_natCast (x ^ a.p₁) 2] at h
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
  -- `24 (T + 1) d x^{p⋆} ≤ c A₁² x^{2p₁}`
  have h₃ : 24 * (T + 1) * d * p ≤ c * a.A₁ ^ 2 * x ^ (2 * a.p₁) := by
    rw [← hd, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hN
    refine (mul_le_mul_of_nonneg_right hN hp0.le).trans_eq ?_
    rw [hp, mul_right_comm, ← Real.rpow_add hx0, mul_comm]
    ring_nf
  -- hence `3 (T + 1) x^{p⋆} ĝ_n² ≤ (c/4) (δ'_j)²`
  have h₄ : 3 * (T + 1) * p * ĝ n ^ 2 ≤ c / 4 * a.opThreshold ĝ j ^ 2 := by
    have e₁ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 3 * (T + 1) * p)
    have e₂ := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ ĝ j ^ 2 / 4)
    have e₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ c / 4)
    linarith only [e₁, e₂, e₃]
  -- the couplings
  have hcn₂ : S.coupling n ^ 2 ≤ 3 / 2 * ĝ n ^ 2 := by
    refine (pow_le_pow_left₀ hcn.le (hS.coupling_le_ref n hn) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hcj₂ : S.coupling j ^ 2 ≤ 2 * S.coupling n ^ 2 := by
    refine (pow_le_pow_left₀ hcj.le (hS.isCouplingSequence.le_mul j n hj hn) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hβ (sq_nonneg _)
  have h₅ : 1 / (2 * S.coupling n ^ 2) * Gj ≤ 1 / S.coupling j ^ 2 * Gj := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hcj₂) hG
  rw [← hp] at hη ⊢
  have h₆ : T * p ≤ 1 / (2 * S.coupling n ^ 2) * (A + Gj) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    have e₁ := mul_le_mul_of_nonneg_left hcn₂ (by positivity : 0 ≤ 2 * (T * p))
    have e₂ : 0 ≤ p * ĝ n ^ 2 := by positivity
    linarith only [e₁, e₂, h₄, hle, hη]
  rw [mul_add] at h₆
  linarith only [h₅, h₆]

end CoreLean.WilsonLoop.AdmissibleConstants
