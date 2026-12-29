module

public import CoreLean.WilsonLoop.Core.WilsonTermsSmall

/-!
# The exponents of a failed test of the box

* `AdmissibleConstants.exists_rpow_le_of_le_action`: a lower bound of the action by a multiple of `ℓ^sĝ_n²`, `s > p_⋆`, in the units of the coupling.
* `AdmissibleConstants.exists_rpow_le_of_boxTest`: the lower bound of `lem:box-test-action` (Core) in these units (Core, `prop:operation-failures`, steps (g) and (i) of the proof).
* `AdmissibleConstants.exists_ballThreshold`: a threshold for a large plaquette of a stage, and the exponents of the action of the ball about it (Core, `prop:operation-failures`, steps (c), (d), and (i) of the proof).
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

/-- **The threshold and the exponents of a ball about a large plaquette** (Core, `prop:operation-failures`, steps (c), (d), and (i) of the proof): for small couplings there is a number `τ > 0`, at most `θε_l` for the layers `h ≤ l ≤ n`, with `4BE² ≤ τ ≤ 4BE` for `E = Dδ̄_n`, such that
an action of at least `τ¹⁰/(2²⁷B⁸E⁸) − η`, `η ≤ ℓ^{p_⋆}ĝ_n²`, gives `Tℓ^{p_⋆} ≤ A/(2g_n²)`. The number is `bε_nℓ^{-r/2}`, and `2p₀ − 8r_F − 5r > p_⋆`. -/
theorem exists_ballThreshold (hp₀ : 0 ≤ a.p₀) (hL : 4 ≤ L) {θ D B T : ℝ} (hθ : 0 < θ) (hD : 0 < D) (hB : 0 < B) (hT : 0 < T) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → ĝ S.k ≤ γ₀ → ∀ n ≤ S.k, ∃ τ > (0 : ℝ),
      (∀ l ≤ n, n - l ≤ S.depth a ĝ n → τ ≤ θ * S.ε l) ∧ B * (D * a.cascadeThreshold S.L ĝ n) ^ 2 ≤ τ / 4 ∧ τ ≤ 4 * B * (D * a.cascadeThreshold S.L ĝ n) ∧
      ∀ A η : ℝ, τ ^ 10 / (2 ^ 27 * B ^ 8 * (D * a.cascadeThreshold S.L ĝ n) ^ 8) ≤ A + η → η ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) * ĝ n ^ 2 →
        T * Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) ≤ 1 / (2 * S.coupling n ^ 2) * A := by
  have hA₀ := a.A₀_pos
  have hr := a.two_le_r
  have hK1 := a.one_le_cascadeCoeff (L := L) (by omega)
  have hF := a.cascadeExponent_le hL
  obtain ⟨K, hK⟩ : ∃ K, K = a.cascadeCoeff L := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F, F = a.cascadeExponent L := ⟨_, rfl⟩
  rw [← hK] at hK1
  rw [← hFdef] at hF
  have hK0 : 0 < K := one_pos.trans_le hK1
  obtain ⟨b, hb⟩ : ∃ b, b = min θ (4 * B * D) := ⟨_, rfl⟩
  have hb0 : 0 < b := hb ▸ lt_min hθ (by positivity)
  obtain ⟨γ₁, hγ₁, H⟩ := a.exists_rpow_le_of_le_action (c := b ^ 10 * a.A₀ ^ 2 / (2 ^ 27 * B ^ 8 * D ^ 8 * K ^ 8)) (T := T) (p := 2 * a.p₁ - 14 * a.r) (s := 2 * a.p₀ - 8 * F - 5 * a.r) (by positivity) hT (by linarith only [hF, hr, a.p₁_lt_p₀])
  obtain ⟨γ₂, hγ₂, hN, hx, Hg⟩ := (eventually_mem_nhdsWithin.and ((a.eventually_mul_depth_le_rpow (L := L) (by omega) 2 (zero_lt_two.trans_le hr)).and ((a.eventually_forall_log_ref (eventually_ge_atTop 1)).and
    (a.eventually_forall_ref (((tendsto_couplingThreshold (4 * B * D ^ 2 * K ^ 2 * a.A₀) (a.p₀ + 2 * F + a.r / 2)).eventually (ge_mem_nhds hb0)).and (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT one_pos))))))).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun S ĝ hS hSL hγ n hn ↦ ?_⟩
  obtain ⟨hg₁, hg₂⟩ := le_min_iff.1 hγ
  replace hN := hN hS hg₂ hSL n hn
  have hx1 := hx hS hg₂ n hn
  obtain ⟨hsm, hg0, hg1⟩ := Hg hS hg₂ n hn
  subst hSL
  have hδ := a.cascadeThreshold_eq_couplingThreshold (L := S.L) hg0 hg1
  have hδ' := a.couplingThreshold_le_cascadeThreshold S.L_pos hg0 hx1
  replace H := H hS hg₁ n hn
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = a.cascadeThreshold S.L ĝ n := ⟨_, rfl⟩
  rw [← hδdef] at hδ hδ' ⊢
  rw [← hK, ← hFdef] at hδ
  have hlog := fun l (hl : l ≤ n) ↦ hS.log_ref_anti hl hn
  rw [couplingThreshold] at hsm hδ hδ'
  obtain ⟨x, hxdef⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hxdef] at hN hx1 hsm hδ hδ' H ⊢
  simp only [← hxdef] at hlog
  have hx0 : 0 < x := one_pos.trans_le hx1
  -- the powers of `ℓ`
  obtain ⟨z, hz⟩ : ∃ z, z = x ^ (a.r / 2) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = x ^ a.p₀ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = x ^ F := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hp0 : 0 < p := by rw [hp]; positivity
  have hf0 : 0 < f := by rw [hf]; positivity
  have hz1 : 1 ≤ z := hz ▸ Real.one_le_rpow hx1 (by linarith only [hr])
  have hz2 : z ^ 2 = x ^ a.r := by rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have e₁ : x ^ (a.p₀ + F) = p * f := by rw [hp, hf, Real.rpow_add hx0]
  have e₂ : x ^ (a.p₀ + 2 * F + a.r / 2) = p * f ^ 2 * z := by
    rw [hp, hf, hz, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1
    push_cast
    ring
  have e₃ : x ^ (2 * a.p₀ - 8 * F - 5 * a.r) * (f ^ 8 * z ^ 10) = p ^ 2 := by
    rw [hp, hf, hz, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1
    push_cast
    ring
  rw [e₁] at hδ
  rw [e₂] at hsm
  rw [← hp] at hδ'
  obtain ⟨g, hg⟩ : ∃ g, g = ĝ n := ⟨_, rfl⟩
  rw [← hg] at hg0 hδ hδ' hsm H ⊢
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  refine ⟨b * a.A₀ * g * p / z, by positivity, fun l hl hld ↦ ?_, ?_, ?_, fun A η hle hη ↦ H A η (le_trans (le_of_eq ?_) hle) hη⟩
  · -- `ĝ_n ≤ zĝ_l`
    have hgl := hS.ref_pos (hl.trans hn)
    have hgz : g ≤ z * ĝ l := by
      rcases hl.eq_or_lt with rfl | hlt
      · rw [hg]
        exact le_mul_of_one_le_left hgl.le hz1
      · have hβ₀ := a.β₀_pos
        have hβ : (1 + a.β₀) ^ 2 ≤ 2 := (pow_le_pow_left₀ (by positivity) (by linarith only [a.β₀_le]) 2).trans_eq (Real.sq_sqrt zero_le_two)
        have hld' : (n : ℝ) - l ≤ S.depth a ĝ n := by
          rw [← Nat.cast_sub hl]
          exact_mod_cast hld
        have hln : (0 : ℝ) ≤ n - l := sub_nonneg.2 (by exact_mod_cast hl)
        refine (pow_le_pow_iff_left₀ hg0.le (by positivity) two_ne_zero).1 ?_
        rw [hg]
        refine (pow_le_pow_left₀ (hg ▸ hg0.le) (hS.isCouplingSequence_ref.le_mul_sqrt_mul l n hlt hn) 2).trans ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt hln, mul_pow, hz2]
        refine mul_le_mul_of_nonneg_right ((mul_le_mul hβ hld' hln zero_le_two).trans hN) (sq_nonneg _)
    rw [hS.ε_eq l (hl.trans hn), couplingThreshold, div_le_iff₀ hz0]
    have h₁ : p ≤ Real.log (ĝ l ^ (-2 : ℤ)) ^ a.p₀ := hp ▸ Real.rpow_le_rpow hx0.le (hlog l hl) hp₀
    calc b * a.A₀ * g * p ≤ θ * a.A₀ * (z * ĝ l) * Real.log (ĝ l ^ (-2 : ℤ)) ^ a.p₀ := by
          have : b ≤ θ := hb ▸ min_le_left _ _
          gcongr
      _ = _ := by ring
  · rw [div_div, le_div_iff₀ (by positivity), hδ]
    calc B * (D * (K * a.A₀ * g * (p * f))) ^ 2 * (z * 4) = 4 * B * D ^ 2 * K ^ 2 * a.A₀ * g * (p * f ^ 2 * z) * (a.A₀ * g * p) := by ring
      _ ≤ b * (a.A₀ * g * p) := mul_le_mul_of_nonneg_right hsm (by positivity)
      _ = _ := by ring
  · have h₁ : b ≤ 4 * B * D := hb ▸ min_le_right _ _
    refine (div_le_self (by positivity) hz1).trans ?_
    calc b * a.A₀ * g * p = b * (a.A₀ * g * p) := by ring
      _ ≤ 4 * B * D * δ := mul_le_mul h₁ hδ' (by positivity) (by positivity)
      _ = _ := by ring
  · rw [hδ, eq_div_iff (by positivity)]
    have h₂ : (b * a.A₀ * g * p / z) ^ 10 = (b * a.A₀ * g) ^ 10 * p ^ 8 * (x ^ (2 * a.p₀ - 8 * F - 5 * a.r) * f ^ 8) := by
      rw [div_pow, div_eq_iff (by positivity)]
      calc (b * a.A₀ * g * p) ^ 10 = (b * a.A₀ * g) ^ 10 * p ^ 8 * p ^ 2 := by ring
        _ = _ := by rw [← e₃]; ring
    rw [h₂]
    field_simp

end CoreLean.WilsonLoop.AdmissibleConstants
