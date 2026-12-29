module

public import CoreLean.WilsonLoop.Core.WilsonTermsSmall

/-!
# The numbers of the test of the box at small couplings

The errors in the proof of `lem:box-test-action` (Core) are powers of `x = log ĝ_n⁻²` times a power of the coupling, but for one term, which has the factor `L^{-2N}` in its place. One number `X`, a power of
`x`, bounds all factors.

* `AdmissibleConstants.exists_boxTestNumbers`: the bounds.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop.AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- **The numbers of `lem:box-test-action` at small couplings** (Core, step (7) of its proof): for every power `m` and every `θ > 0` there is, for small couplings, a number `X ≥ 1` with `ĝ_nX^m ≤ θ` which
bounds the length `100LMR_{h+1}`, the volume `(LMR_{h+1})⁴N`, and `L^N`, with `M⁷ε_n`, `4L²δ̄_n`, `δ'_n ≤ Xĝ_n` and `ĝ_n ≤ Xδ'_n`; and the term with `L^{-2N}` is at most `θ(δ'_n)²`, as `L^N ≥ x^ν` for the
exponent `ν = p₀ + q₁ + 7r + 1` of the depth. -/
theorem exists_boxTestNumbers (hp₀ : 0 ≤ a.p₀) (hp₁ : 0 ≤ a.p₁) (hq₁ : 0 ≤ a.q₁) (hL : 1 < L) (M m : ℕ) {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M → ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, ∀ n ≤ S.k,
      P.oldOrder n < n → P.depth = S.depth a ĝ n → P.δ' n = a.opThreshold ĝ n →
      ∃ X : ℝ, 1 ≤ X ∧ ĝ n * X ^ m ≤ θ ∧ 100 * (S.L * S.M * S.R (P.oldOrder n + 1) : ℝ) ≤ X ∧ (S.L * S.M * S.R (P.oldOrder n + 1) : ℝ) ^ 4 * P.depth ≤ X ∧ (S.L : ℝ) ^ P.depth ≤ X ∧
        (S.M : ℝ) ^ 7 * S.ε n ≤ X * ĝ n ∧ 4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n ≤ X * ĝ n ∧ P.δ' n ≤ X * ĝ n ∧ ĝ n ≤ X * P.δ' n ∧ Real.exp (-(c * (S.M * S.R n))) ≤ ĝ n ^ 3 ∧
        (100 * (S.L * S.M * S.R (P.oldOrder n + 1) : ℝ)) ^ 4 * ((S.L * S.M * S.R (P.oldOrder n + 1) : ℝ) ^ 4 * P.depth) *
          ((S.M : ℝ) ^ 7 * S.ε n * P.δ' n + ((S.M : ℝ) ^ 7 * S.ε n) ^ 2) * (S.L : ℝ)⁻¹ ^ (2 * P.depth) ≤ θ * P.δ' n ^ 2 := by
  have hr := a.two_le_r
  have hr0 : 0 ≤ a.r := by linarith only [hr]
  have hA₀ := a.A₀_pos
  have hA₁ := a.A₁_pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (zero_lt_one.trans hL)
  have hrF := a.cascadeExponent_nonneg L
  have hp := a.p₁_lt_p₀
  set K₁ : ℝ := 2 ^ a.r * L with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  have hco : 0 < a.cascadeCoeff L := by rw [cascadeCoeff, WilsonLoop.cascadeCoeff]; positivity
  set B : ℝ := 1 + 100 * (L * M * K₁) + (L * M * K₁) ^ 4 + 2 ^ a.r * L ^ 3 + M ^ 7 * a.A₀ + 4 * L ^ 2 * (a.cascadeCoeff L * a.A₀) + a.A₁ + a.A₁⁻¹ with hB
  have b₁ : 0 ≤ 100 * (L * M * K₁) := by positivity
  have b₂ : 0 ≤ (L * M * K₁) ^ 4 := by positivity
  have b₃ : (0 : ℝ) ≤ 2 ^ a.r * L ^ 3 := by positivity
  have b₄ : 0 ≤ M ^ 7 * a.A₀ := by positivity
  have b₅ : 0 ≤ 4 * L ^ 2 * (a.cascadeCoeff L * a.A₀) := by positivity
  have b₆ : 0 < a.A₁⁻¹ := by positivity
  have hB1 : 1 ≤ B := by rw [hB]; linarith only [b₁, b₂, b₃, b₄, b₅, b₆, hA₁]
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  set q : ℝ := 4 * a.r + 1 + (a.r + |a.depthExponent|) + a.p₀ + a.p₁ + a.cascadeExponent L with hq
  have hν := abs_nonneg a.depthExponent
  set b : ℝ := M ^ 7 * (a.A₀ / a.A₁) with hb
  have hb0 : 0 ≤ b := by positivity
  set s : ℝ := 8 * a.r + 1 + 2 * (a.p₀ - a.p₁) - 2 * a.depthExponent with hs
  have hs0 : s < 0 := by rw [hs, depthExponent]; linarith only [hr, hp₁, hq₁]
  set W : ℝ := (100 * (L * M * K₁)) ^ 4 * (L * M * K₁) ^ 4 * (b + b ^ 2) with hW
  have hW0 : 0 ≤ W := by positivity
  have hpow : ∀ᶠ x : ℝ in atTop, W * x ^ s ≤ θ := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.2 hs0)).const_mul W
    rw [mul_zero, neg_neg] at h
    exact h.eventually (ge_mem_nhds hθ)
  obtain ⟨γ₀, hγ₀, hR, hN, hLN, hx, h⟩ := (eventually_mem_nhdsWithin.and ((a.eventually_R_oldOrder_succ_le hL).and ((a.eventually_mul_depth_le_rpow hL 1 one_pos).and ((a.eventually_pow_depth_le hL).and
    ((a.eventually_forall_log_ref ((eventually_ge_atTop 1).and hpow)).and
      (a.eventually_forall_ref (((tendsto_couplingThreshold (B ^ m) (q * m)).eventually (ge_mem_nhds hθ)).and
        (eventually_mul_exp_le_couplingThreshold 1 0 one_pos (by positivity : 0 < c / 3) (one_lt_two.trans_le hr))))))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hSL hSM hg P n hn hold hdep hδ ↦ ?_⟩
  obtain ⟨h₁, h₅⟩ := h hS hg n hn
  obtain ⟨hx₁, h₂⟩ := hx hS hg n hn
  have hN := hN hS hg hSL n hn
  rw [one_mul, Real.rpow_one] at hN
  have hLN := hLN hS hg hSL n hn
  rw [OperationParams.oldOrder, hdep] at hold
  have hR := hR hS hg hSL n hn hold
  have ht := hS.ref_pos hn
  have hR' : (S.R (P.oldOrder n + 1) : ℝ) ≤ K₁ * Real.log (ĝ n ^ (-2 : ℤ)) ^ a.r := by rwa [OperationParams.oldOrder, hdep]
  have hM₁ : (1 : ℝ) ≤ S.M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos S.L_pos _).ne'
  have hε := hS.ε_eq n hn
  have hR1 := (hS.log_rpow_le_R hn).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hM₁)
  have hexp : Real.exp (-(c * (S.M * S.R n))) ≤ ĝ n ^ 3 := by
    have h := h₅ _ hR1
    rw [couplingThreshold, Real.rpow_zero, one_mul, one_mul, mul_one] at h
    calc Real.exp (-(c * (S.M * S.R n))) = Real.exp (-(c / 3 * (S.M * S.R n))) ^ 3 := by
          rw [← Real.exp_nat_mul]
          ring_nf
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) h 3
  have hLν : Real.log (ĝ n ^ (-2 : ℤ)) ^ a.depthExponent ≤ (S.L : ℝ) ^ P.depth := by
    have h := CubeSystem.zpow_neg_depthPrime_le (C := S.toCubeSystem) (a := a) (ĝ := ĝ) (j := n) (CubeSystem.exists_zpow_neg_le _ _ (by linarith only [hx₁]))
    refine ((CubeSystem.zpow_neg_le_rpow_neg_iff (by linarith only [hx₁])).1 h).trans ?_
    rw [hdep]
    exact pow_le_pow_right₀ (by exact_mod_cast S.L_pos) CubeSystem.depthPrime_le_depth
  rw [opThreshold, couplingThreshold] at hδ
  rw [couplingThreshold] at hε h₁
  rw [cascadeThreshold, cascadeFactor, couplingThreshold, hSL]
  rw [hSL] at hLν
  rw [hSM] at hexp ⊢
  set t := ĝ n
  set x := Real.log (t ^ (-2 : ℤ))
  have hx0 : 0 < x := one_pos.trans_le hx₁
  have hxq : 1 ≤ x ^ q := Real.one_le_rpow hx₁ (by rw [hq]; positivity)
  -- every bound by a constant and a power of `x`
  have H : ∀ {c e : ℝ}, 0 ≤ c → c ≤ B → e ≤ q → c * x ^ e ≤ B * x ^ q := fun hc hcB he =>
    mul_le_mul hcB (Real.rpow_le_rpow_of_exponent_le hx₁ he) (Real.rpow_nonneg hx0.le _) hB0
  have hlen : (L * M * S.R (P.oldOrder n + 1) : ℝ) ≤ L * M * K₁ * x ^ a.r := by
    refine (mul_le_mul_of_nonneg_left hR' (by positivity)).trans_eq ?_
    ring
  have hlen0 : (0 : ℝ) ≤ L * M * S.R (P.oldOrder n + 1) := by positivity
  have hxr : 0 ≤ x ^ a.r := Real.rpow_nonneg hx0.le _
  have hxr4 : (x ^ a.r) ^ 4 = x ^ (4 * a.r) := by
    rw [← Real.rpow_natCast (x ^ a.r), ← Real.rpow_mul hx0.le, mul_comm]; norm_num
  have hlen4 : (L * M * S.R (P.oldOrder n + 1) : ℝ) ^ 4 ≤ (L * M * K₁) ^ 4 * x ^ (4 * a.r) := by
    refine (pow_le_pow_left₀ hlen0 hlen 4).trans_eq ?_
    rw [mul_pow, hxr4]
  have hdepx : (P.depth : ℝ) ≤ x := hdep ▸ hN
  have hvol : (L * M * S.R (P.oldOrder n + 1) : ℝ) ^ 4 * P.depth ≤ (L * M * K₁) ^ 4 * x ^ (4 * a.r + 1) := by
    refine (mul_le_mul hlen4 hdepx (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_add_one hx0.ne', mul_assoc]
  have hδ0 : 0 < P.δ' n := P.δ'_pos n
  have hxp₁ : 1 ≤ x ^ a.p₁ := Real.one_le_rpow hx₁ hp₁
  refine ⟨B * x ^ q, one_le_mul_of_one_le_of_one_le hB1 hxq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hexp, ?_⟩
  · refine (le_of_eq ?_).trans h₁
    rw [mul_pow, ← Real.rpow_natCast (x ^ q), ← Real.rpow_mul hx0.le]
    ring
  · refine (mul_le_mul_of_nonneg_left hlen (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact H b₁ (by rw [hB]; linarith only [b₂, b₃, b₄, b₅, b₆, hA₁]) (by rw [hq]; linarith only [hr, hν, hp₀, hp₁, hrF])
  · exact hvol.trans (H b₂ (by rw [hB]; linarith only [b₁, b₃, b₄, b₅, b₆, hA₁]) (by rw [hq]; linarith only [hr, hν, hp₀, hp₁, hrF]))
  · rw [hdep]
    exact hLN.trans (H b₃ (by rw [hB]; linarith only [b₁, b₂, b₄, b₅, b₆, hA₁]) (by rw [hq]; linarith only [hr, hν, hp₀, hp₁, hrF]))
  · have h := mul_le_mul_of_nonneg_right (H b₄ (e := a.p₀) (by rw [hB]; linarith only [b₁, b₂, b₃, b₅, b₆, hA₁]) (by rw [hq]; linarith only [hr, hν, hp₁, hrF])) ht.le
    refine (le_of_eq ?_).trans h
    rw [hε]; ring
  · have h := mul_le_mul_of_nonneg_right (H b₅ (e := a.cascadeExponent L + a.p₀) (by rw [hB]; linarith only [b₁, b₂, b₃, b₄, b₆, hA₁]) (by rw [hq]; linarith only [hr, hν, hp₁])) ht.le
    refine (le_of_eq ?_).trans h
    rw [Real.rpow_add hx0]; ring
  · have h := mul_le_mul_of_nonneg_right (H hA₁.le (e := a.p₁) (by rw [hB]; linarith only [b₁, b₂, b₃, b₄, b₅, b₆]) (by rw [hq]; linarith only [hr, hν, hp₀, hrF])) ht.le
    refine (le_of_eq ?_).trans h
    rw [hδ]; ring
  · have h : a.A₁⁻¹ ≤ B * x ^ q := by
      refine le_trans ?_ (le_mul_of_one_le_right hB0 hxq)
      rw [hB]; linarith only [b₁, b₂, b₃, b₄, b₅, hA₁]
    calc t = a.A₁⁻¹ * (a.A₁ * t * 1) := by field_simp
      _ ≤ (B * x ^ q) * P.δ' n := by
        rw [hδ]
        exact mul_le_mul h (mul_le_mul_of_nonneg_left hxp₁ (by positivity)) (by positivity) (by positivity)
  · -- the term with `L^{-2N}`
    have e₁ : (M : ℝ) ^ 7 * S.ε n = b * x ^ (a.p₀ - a.p₁) * P.δ' n := by
      rw [hε, hδ, Real.rpow_sub hx0, hb]
      have := (Real.rpow_pos_of_pos hx0 a.p₁).ne'
      field_simp
    set y := x ^ (a.p₀ - a.p₁) with hy
    have hy1 : 1 ≤ y := Real.one_le_rpow hx₁ (by linarith only [hp])
    have hy2 : y ^ 2 = x ^ (2 * (a.p₀ - a.p₁)) := by
      rw [hy, ← Real.rpow_natCast (x ^ (a.p₀ - a.p₁)), ← Real.rpow_mul hx0.le, mul_comm]; norm_num
    have e₂ : (M : ℝ) ^ 7 * S.ε n * P.δ' n + ((M : ℝ) ^ 7 * S.ε n) ^ 2 ≤ (b + b ^ 2) * y ^ 2 * P.δ' n ^ 2 := by
      rw [e₁]
      have f₁ : b * y ≤ b * y ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hy1 two_ne_zero) hb0
      have f₂ := mul_le_mul_of_nonneg_right f₁ (sq_nonneg (P.δ' n))
      linarith only [f₂]
    have e₃ : (L : ℝ)⁻¹ ^ (2 * P.depth) ≤ x ^ (-(2 * a.depthExponent)) := by
      have f₁ : x ^ (2 * a.depthExponent) ≤ (L : ℝ) ^ (2 * P.depth) := by
        have g₁ := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hLν 2
        rw [← Real.rpow_natCast (x ^ a.depthExponent), ← Real.rpow_mul hx0.le, ← pow_mul, mul_comm P.depth 2] at g₁
        rw [mul_comm]
        exact_mod_cast g₁
      rw [inv_pow, Real.rpow_neg hx0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) f₁
    have e₄ : (100 * (L * M * S.R (P.oldOrder n + 1) : ℝ)) ^ 4 ≤ (100 * (L * M * K₁)) ^ 4 * x ^ (4 * a.r) := by
      refine (mul_pow (100 : ℝ) _ 4).trans_le ((mul_le_mul_of_nonneg_left hlen4 (by norm_num : (0 : ℝ) ≤ 100 ^ 4)).trans_eq ?_)
      ring
    have hyy : 0 ≤ (b + b ^ 2) * y ^ 2 * P.δ' n ^ 2 := by positivity
    have hx' : ∀ e : ℝ, 0 ≤ x ^ e := fun e => Real.rpow_nonneg hx0.le e
    have hε0 : 0 ≤ (M : ℝ) ^ 7 * S.ε n := by rw [e₁]; positivity
    calc _ ≤ (100 * (L * M * K₁)) ^ 4 * x ^ (4 * a.r) * ((L * M * K₁) ^ 4 * x ^ (4 * a.r + 1)) * ((b + b ^ 2) * y ^ 2 * P.δ' n ^ 2) * x ^ (-(2 * a.depthExponent)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul e₄ hvol (by positivity) (mul_nonneg (by positivity) (hx' _))) e₂ (by positivity) ?_) e₃ (by positivity) ?_
          · exact mul_nonneg (mul_nonneg (by positivity) (hx' _)) (mul_nonneg (by positivity) (hx' _))
          · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hx' _)) (mul_nonneg (by positivity) (hx' _))) hyy
      _ = W * (x ^ (4 * a.r) * x ^ (4 * a.r + 1) * x ^ (2 * (a.p₀ - a.p₁)) * x ^ (-(2 * a.depthExponent))) * P.δ' n ^ 2 := by rw [hy2, hW]; ring
      _ = W * x ^ s * P.δ' n ^ 2 := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, hs]
          congr 3
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

end CoreLean.WilsonLoop.AdmissibleConstants
