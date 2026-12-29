module

public import CoreLean.WilsonLoop.Core.WilsonTermsSmall

/-!
# The exponents of a failed test of the box

* `AdmissibleConstants.exists_rpow_le_of_le_action`: a lower bound of the action by a multiple of `ℓ^sĝ_n²`, `s > p_⋆`, in the units of the coupling.
* `AdmissibleConstants.exists_rpow_le_of_boxTest`: the lower bound of `lem:box-test-action` (Core) in these units (Core, `prop:operation-failures`, steps (g) and (i) of the proof).
* `AdmissibleConstants.exists_mul_pow_le_cascadeThreshold`: `Dĝ_n³ ≤ δ̄_n` for small couplings.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop.AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- **The exponents of a lower bound of the action** (Core, `prop:operation-failures`, step (i) of the proof): let `cℓ^sĝ_n² ≤ A + η`, `ℓ = log ĝ_n⁻²`, with `s > p` and `η ≤ ℓ^pĝ_n²`. Then for small couplings `Tℓ^p ≤ A/(2g_n²)`, for every `T > 0`. -/
theorem exists_rpow_le_of_le_action {c T p s : ℝ} (hc : 0 < c) (hT : 0 < T) (hps : p < s) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ₀ → ∀ n ≤ S.k, ∀ A η : ℝ,
      c * Real.log (ĝ n ^ (-2 : ℤ)) ^ s * ĝ n ^ 2 ≤ A + η → η ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ p * ĝ n ^ 2 → T * Real.log (ĝ n ^ (-2 : ℤ)) ^ p ≤ 1 / (2 * S.coupling n ^ 2) * A := by
  obtain ⟨γ₀, hγ₀, hx⟩ := (eventually_mem_nhdsWithin.and (a.eventually_forall_log_ref ((eventually_ge_atTop 1).and ((tendsto_rpow_atTop (sub_pos.2 hps)).eventually_ge_atTop (3 * (T + 1) / c))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hγ n hn A η hle hη ↦ ?_⟩
  obtain ⟨hx1, hx2⟩ := hx hS hγ n hn
  have hgn := hS.ref_pos hn
  have hcn := hS.coupling_pos hn
  obtain ⟨x, hxdef⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hxdef] at hx1 hx2 hle hη ⊢
  have hx0 : 0 < x := one_pos.trans_le hx1
  have hp0 : 0 < x ^ p := by positivity
  have h₁ : 3 * (T + 1) * x ^ p ≤ c * x ^ s := by
    rw [div_le_iff₀ hc] at hx2
    refine (mul_le_mul_of_nonneg_right hx2 hp0.le).trans_eq ?_
    rw [mul_right_comm, ← Real.rpow_add hx0, sub_add_cancel, mul_comm]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (ĝ n))
  have hcn₂ : S.coupling n ^ 2 ≤ 3 / 2 * ĝ n ^ 2 := by
    refine (pow_le_pow_left₀ hcn.le (hS.coupling_le_ref n hn) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  have e₁ := mul_le_mul_of_nonneg_left hcn₂ (by positivity : 0 ≤ 2 * (T * x ^ p))
  have e₂ : 0 ≤ x ^ p * ĝ n ^ 2 := by positivity
  linarith only [e₁, e₂, h₂, hle, hη]

/-- **The exponents of a failed test of the box** (Core, `prop:operation-failures`, steps (g) and (i) of the proof): let `c(δ'_n)²/K⁴ ≤ A + η` with `K = 100LMR_{h+1}` and `η ≤ ℓ^{p_⋆}ĝ_n²`, `ℓ = log ĝ_n⁻²`. Then for small couplings `Tℓ^{p_⋆} ≤ A/(2g_n²)`, for every
`T > 0`: `K` is at most a multiple of `ℓ^r`. -/
theorem exists_rpow_le_of_boxTest (hL : 1 < L) (M : ℕ) {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M → ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, ∀ n ≤ S.k, P.oldOrder n < n → P.depth = S.depth a ĝ n → ∀ A η : ℝ,
      c * a.opThreshold ĝ n ^ 2 / ((100 * (S.L * S.M * S.R (P.oldOrder n + 1)) : ℕ) : ℝ) ^ 4 ≤ A + η → η ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) * ĝ n ^ 2 →
      T * Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) ≤ 1 / (2 * S.coupling n ^ 2) * A := by
  have hA₁ := a.A₁_pos
  have hr := a.two_le_r
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (zero_lt_one.trans hL)
  obtain ⟨Kc, hKc⟩ : ∃ x : ℝ, x = 100 * (L * (M + 1) * (2 ^ a.r * L)) := ⟨_, rfl⟩
  have hKc0 : 0 < Kc := by rw [hKc]; positivity
  obtain ⟨γ₁, hγ₁, H⟩ := a.exists_rpow_le_of_le_action (c := c * a.A₁ ^ 2 / Kc ^ 4) (p := 2 * a.p₁ - 14 * a.r) (s := 2 * a.p₁ - 4 * a.r) (by positivity) hT (by linarith only [hr])
  obtain ⟨γ₂, hγ₂, hR, hx⟩ := (eventually_mem_nhdsWithin.and ((a.eventually_R_oldOrder_succ_le hL).and (a.eventually_forall_log_ref (eventually_ge_atTop 1)))).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun S ĝ hS hSL hSM hγ P n hn hold hdep A η hle hη ↦ ?_⟩
  obtain ⟨hg₁, hg₂⟩ := le_min_iff.1 hγ
  refine H hS hg₁ n hn A η (le_trans ?_ hle) hη
  rw [OperationParams.oldOrder, hdep] at hold
  have hR := hR hS hg₂ hSL n hn hold
  have hx0 := one_pos.trans_le (hx hS hg₂ n hn)
  rw [opThreshold, couplingThreshold, OperationParams.oldOrder, hdep, hSL, hSM]
  have hR0 : (0 : ℝ) < S.R (n - S.depth a ĝ n + 1) := by exact_mod_cast pow_pos S.L_pos _
  have hM0 : (0 : ℝ) < M := by rw [← hSM]; exact_mod_cast pow_pos S.L_pos _
  obtain ⟨x, hxdef⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hxdef] at hR hx0 ⊢
  have hK : ((100 * (L * M * S.R (n - S.depth a ĝ n + 1)) : ℕ) : ℝ) ≤ Kc * x ^ a.r := by
    push_cast
    calc (100 * (L * M * S.R (n - S.depth a ĝ n + 1)) : ℝ) ≤ 100 * (L * (M + 1) * (2 ^ a.r * L * x ^ a.r)) := by gcongr; linarith only
      _ = _ := by rw [hKc]; ring
  have hK0 : (0 : ℝ) < ((100 * (L * M * S.R (n - S.depth a ĝ n + 1)) : ℕ) : ℝ) := by push_cast; positivity
  have hK4 := pow_le_pow_left₀ hK0.le hK 4
  have e₁ : x ^ (2 * a.p₁ - 4 * a.r) * (x ^ a.r) ^ 4 = (x ^ a.p₁) ^ 2 := by
    rw [← Real.rpow_natCast (x ^ a.r) 4, ← Real.rpow_natCast (x ^ a.p₁) 2, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1
    push_cast
    ring
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hK4 (by positivity)).trans_eq ?_
  rw [mul_pow Kc, mul_pow, mul_pow, ← e₁]
  field_simp

/-- **`Dĝ_n³ ≤ δ̄_n` for small couplings**, for every `D`. -/
theorem exists_mul_pow_le_cascadeThreshold (hp₀ : 0 ≤ a.p₀) {D : ℝ} (hD : 0 ≤ D) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ₀ → ∀ n ≤ S.k, D * ĝ n ^ 3 ≤ a.cascadeThreshold S.L ĝ n := by
  obtain ⟨γ₀, hγ₀, hx, H⟩ := (eventually_mem_nhdsWithin.and ((a.eventually_forall_log_ref (eventually_ge_atTop 1)).and
    (a.eventually_forall_ref (((tendsto_couplingThreshold D 0).eventually (ge_mem_nhds a.A₀_pos)).and (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT one_pos)))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hγ n hn ↦ ?_⟩
  obtain ⟨h₁, hg0, hg1⟩ := H hS hγ n hn
  have hx1 := hx hS hγ n hn
  have hA₀ := a.A₀_pos
  refine le_trans ?_ (a.couplingThreshold_le_cascadeThreshold S.L_pos hg0 hx1)
  rw [couplingThreshold, Real.rpow_zero, mul_one] at h₁
  have h₂ : D * ĝ n ^ 3 ≤ a.A₀ * ĝ n := by
    calc D * ĝ n ^ 3 = D * ĝ n * ĝ n * ĝ n := by ring
      _ ≤ a.A₀ * 1 * ĝ n := by gcongr
      _ = _ := by ring
  exact h₂.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 hp₀))

end CoreLean.WilsonLoop.AdmissibleConstants
