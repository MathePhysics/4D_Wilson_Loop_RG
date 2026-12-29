module

public import CoreLean.WilsonLoop.Core.AdmissibleStepNumbers
public import CoreLean.WilsonLoop.Core.OldRegionCollar
public import CoreLean.WilsonLoop.Core.StepNumbersAdmissible
public import CoreLean.WilsonLoop.Core.StepRelativeRate

/-!
# The numbers of a component in which the operation fails

Core (`BALABAN_CORE.tex`), the proof of `lem:untreated-factor`, step (6): the orders `h ≤ m < n` of a small and old component cost at most `exp(C ℓ^{4r+1})` each, `ℓ = log ĝ_n⁻²`, there are at most `C log ℓ` of them, and
`2p₁ - 14r > 4r + 1`, so that a part of the bound of the action pays for them.

* `prod_cost_le`: the product of the costs of the orders, if each is at most `e^B`.
* `AdmissibleConstants.exists_untreatedCost_le`: the costs of an order are at most `C ℓ^{4r+1}`.
* `AdmissibleConstants.exists_depth_mul_le`: the costs of all the orders are at most `c ℓ^{2p₁-14r}`.
* `AdmissibleConstants.exists_le_threshold_sq`: `c ℓ^{2p₁-14r}` is at most a part of `(ϑ_m/g_m)²`.
-/

@[expose] public section

open Finset Filter Topology

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The product of the costs of `d` orders**, if each is at most `e^B`. -/
theorem prod_cost_le {h d : ℕ} {B T : ℝ} (hB : 0 ≤ B) {κ : ℕ → ℝ≥0∞} (hκ : ∀ m ∈ Ico h (h + d), κ m ≤ ENNReal.ofReal (Real.exp B)) {c : ℕ → ℝ} (hc : ∀ m ∈ Ico h (h + d), c m ≤ B) {z b : Fin d → ℝ} (hz0 : ∀ m, 0 ≤ z m)
    (hz : ∀ m, z m ≤ Real.exp B) (hb : ∀ m, b m ≤ Real.exp B) (u : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (∑ m ∈ Ico h (h + d), c m)) * ((∏ m ∈ Ico h (h + d), κ m) * (ENNReal.ofReal ((∏ m, z m) * (3 + ∑ m, (2 + b m))) * ENNReal.ofReal (Real.exp (-T)) * u)) ≤
      u * ENNReal.ofReal (Real.exp ((d + 1) * (4 * B + 3) - T)) := by
  have h1 : ∑ m ∈ Ico h (h + d), c m ≤ d * B := by
    simpa using sum_le_card_nsmul _ _ _ hc
  have h2 : ∏ m ∈ Ico h (h + d), κ m ≤ ENNReal.ofReal (Real.exp (d * B)) := by
    refine (Finset.prod_le_prod hκ).trans (le_of_eq ?_)
    rw [prod_const, Nat.card_Ico, Nat.add_sub_cancel_left, ← ENNReal.ofReal_pow (Real.exp_pos _).le, Real.exp_nat_mul]
  have h3 : ∏ m, z m ≤ Real.exp (d * B) := by
    refine (Finset.prod_le_prod₀ (fun m _ ↦ hz0 m) fun m _ ↦ hz m).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin, Real.exp_nat_mul]
  have he : 1 ≤ Real.exp B := Real.one_le_exp hB
  have h4 : 3 + ∑ m, (2 + b m) ≤ Real.exp (3 * (d + 1) + B) := by
    have h5 : ∑ m, (2 + b m) ≤ d * (3 * Real.exp B) := by
      have := sum_le_card_nsmul (univ : Finset (Fin d)) (fun m ↦ 2 + b m) (3 * Real.exp B) fun m _ ↦ by linarith only [hb m, he]
      simpa using this
    have h6 : 3 * ((d : ℝ) + 1) ≤ Real.exp (3 * (d + 1)) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h6 (Real.exp_pos B).le)
    linarith only [h5, he]
  have h7 : (∏ m, z m) * (3 + ∑ m, (2 + b m)) ≤ Real.exp (d * B) * Real.exp (3 * (d + 1) + B) := by
    rcases le_or_gt 0 (3 + ∑ m, (2 + b m)) with h8 | h8
    · exact mul_le_mul h3 h4 h8 (Real.exp_pos _).le
    · exact (mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun m _ ↦ hz0 m) h8.le).trans (by positivity)
  calc _ ≤ ENNReal.ofReal (Real.exp (d * B)) * (ENNReal.ofReal (Real.exp (d * B)) * (ENNReal.ofReal (Real.exp (d * B) * Real.exp (3 * (d + 1) + B)) * ENNReal.ofReal (Real.exp (-T)) * u)) := by gcongr
    _ = u * (ENNReal.ofReal (Real.exp (d * B)) * ENNReal.ofReal (Real.exp (d * B)) * ENNReal.ofReal (Real.exp (d * B) * Real.exp (3 * (d + 1) + B)) * ENNReal.ofReal (Real.exp (-T))) := by ring
    _ ≤ u * ENNReal.ofReal (Real.exp ((d + 1) * (4 * B + 3) - T)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) u
        simp only [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h9 : 0 ≤ (d : ℝ) * B := mul_nonneg d.cast_nonneg hB
        linarith only [h9, hB]

namespace AdmissibleConstants

variable (a : AdmissibleConstants)

/-- **The costs of all the orders** (Core, the proof of `lem:untreated-factor`, step (6)): `N + 1` orders with the costs `4Cℓ^{4r+1} + 3` cost at most `c ℓ^{2p₁-14r}` for small couplings, as `N ≤ C log ℓ` and
`18r + 1 < 2p₁`. -/
theorem exists_depth_mul_le {L : ℕ} (hL : 1 < L) (hp : 18 * a.r + 1 < 2 * a.p₁) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k,
      ((S.depth a ĝ n : ℝ) + 1) * (4 * (C * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1)) + 3) ≤ c * Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) := by
  filter_upwards [a.eventually_mul_depth_le_rpow hL (2 * (4 * C + 3) / c) (q := 2 * a.p₁ - 14 * a.r - (4 * a.r + 1)) (by linarith only [hp]), a.eventually_forall_log_ref (eventually_ge_atTop 1)] with γ h1 h2 S ĝ hS hg hSL n hn
  have h1 := h1 hS hg hSL n hn
  have hx := h2 hS hg n hn
  obtain ⟨x, hxd⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hxd] at h1 hx ⊢
  have hx0 : 0 < x := one_pos.trans_le hx
  have hr : 0 ≤ a.r := two_pos.le.trans a.two_le_r
  have h3 : 1 ≤ x ^ (4 * a.r + 1) := Real.one_le_rpow hx (by positivity)
  have h4 : (1 : ℝ) ≤ S.depth a ĝ n := by
    exact_mod_cast (Nat.le_add_left 1 _).trans (CubeSystem.depthStart_succ_le_depth (C := S.toCubeSystem) (a := a) (ĝ := ĝ) (j := n))
  rw [show 2 * a.p₁ - 14 * a.r = 2 * a.p₁ - 14 * a.r - (4 * a.r + 1) + (4 * a.r + 1) by ring, Real.rpow_add hx0 (2 * a.p₁ - 14 * a.r - (4 * a.r + 1))]
  have h5 : 2 * (S.depth a ĝ n : ℝ) * (4 * C + 3) ≤ c * x ^ (2 * a.p₁ - 14 * a.r - (4 * a.r + 1)) := by
    have := mul_le_mul_of_nonneg_left h1 hc.le
    refine le_trans (le_of_eq ?_) this
    field_simp
  calc ((S.depth a ĝ n : ℝ) + 1) * (4 * (C * x ^ (4 * a.r + 1)) + 3) ≤ (2 * S.depth a ĝ n) * ((4 * C + 3) * x ^ (4 * a.r + 1)) := by
        refine mul_le_mul (by linarith only [h4]) (by linarith only [h3]) (by positivity) (by positivity)
    _ = 2 * (S.depth a ĝ n : ℝ) * (4 * C + 3) * x ^ (4 * a.r + 1) := by ring
    _ ≤ c * x ^ (2 * a.p₁ - 14 * a.r - (4 * a.r + 1)) * x ^ (4 * a.r + 1) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = _ := by ring

/-- **`c ℓ^{2p₁-14r}` is at most a part of `(ϑ_m/g_m)²`** (Core, the proof of `lem:untreated-factor`, step (4)), for `m ≤ n` and small couplings. -/
theorem exists_le_threshold_sq (hp : 18 * a.r + 1 < 2 * a.p₁) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → ∀ n ≤ S.k, ∀ m ≤ n,
      c * Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) ≤ δ * (S.ϑ m / S.coupling m) ^ 2 := by
  have hr := a.two_le_r
  have hA := a.A₁_pos
  filter_upwards [a.eventually_forall_log_ref ((eventually_ge_atTop 1).and ((tendsto_rpow_atTop (y := 14 * a.r) (by linarith only [hr])).eventually (eventually_ge_atTop (4 * c / (δ * a.A₁ ^ 2)))))] with γ h1 S ĝ hS hg n hn m hm
  obtain ⟨hx, h2⟩ := h1 hS hg n hn
  have hxy := hS.log_ref_anti hm hn
  have hgm := hS.ref_pos (hm.trans hn)
  have hg0 := hS.coupling_pos (hm.trans hn)
  obtain ⟨x, hxd⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = Real.log (ĝ m ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hxd] at hx h2 hxy ⊢
  rw [← hyd] at hxy
  have hx0 : 0 < x := one_pos.trans_le hx
  have hp1 : 0 < a.p₁ := by linarith only [hp, hr]
  have h3 : S.coupling m ≤ 2 * ĝ m := by
    refine (hS.coupling_le_ref m (hm.trans hn)).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) hgm.le)
  have h4 : a.A₁ * x ^ a.p₁ / 2 ≤ S.ϑ m / S.coupling m := by
    rw [hS.ϑ_eq m (hm.trans hn), hS.ε_eq m (hm.trans hn), couplingThreshold, ← hyd, le_div_iff₀ hg0]
    have h5 := (Real.rpow_le_rpow hx0.le hxy hp1.le).trans (Real.rpow_le_rpow_of_exponent_le (hx.trans hxy) a.p₁_lt_p₀.le)
    have hA₀ := a.A₀_pos
    have hy0 := hx0.trans_le hxy
    calc a.A₁ * x ^ a.p₁ / 2 * S.coupling m ≤ a.A₁ * y ^ a.p₀ / 2 * (2 * ĝ m) := by gcongr
      _ = _ := by field_simp
  have h6 : c ≤ δ * (a.A₁ / 2) ^ 2 * x ^ (14 * a.r) := by
    rw [div_le_iff₀ (by positivity)] at h2
    linarith only [h2]
  calc c * x ^ (2 * a.p₁ - 14 * a.r) ≤ δ * (a.A₁ / 2) ^ 2 * x ^ (14 * a.r) * x ^ (2 * a.p₁ - 14 * a.r) := by gcongr
    _ = δ * (a.A₁ * x ^ a.p₁ / 2) ^ 2 := by
        rw [mul_assoc, ← Real.rpow_add hx0, show 14 * a.r + (2 * a.p₁ - 14 * a.r) = a.p₁ * (2 : ℕ) by push_cast; ring, Real.rpow_mul hx0.le, Real.rpow_natCast]
        ring
    _ ≤ _ := by gcongr

/-- **`g_j ≤ ε_j`** for small couplings (Core, `def:admissible`(iv)). -/
theorem eventually_coupling_le_ε (hp : 0 < a.p₀) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → ∀ j ≤ S.k, S.coupling j ≤ S.ε j := by
  have hA := a.A₀_pos
  filter_upwards [a.eventually_forall_log_ref ((tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (2 / a.A₀)))] with γ h1 S ĝ hS hg j hj
  have h2 := h1 hS hg j hj
  have hgm := hS.ref_pos hj
  rw [div_le_iff₀ hA] at h2
  rw [hS.ε_eq j hj, couplingThreshold]
  have h3 : Real.sqrt (3 / 2) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  calc S.coupling j ≤ Real.sqrt (3 / 2) * ĝ j := hS.coupling_le_ref j hj
    _ ≤ Real.log (ĝ j ^ (-2 : ℤ)) ^ a.p₀ * a.A₀ * ĝ j := mul_le_mul_of_nonneg_right (h3.trans h2) hgm.le
    _ = _ := by ring

open Classical in
/-- **The costs of an order** (Core, the proof of `lem:untreated-factor`, step (6)): for `h ≤ m < n` the numbers of the step, the boundary terms and the cells, the Gaussian factors, and the normalisations of the gauge fixing at an old
component of the order `m` are at most `exp(C ℓ^{4r+1})`, `ℓ = log ĝ_n⁻²`. -/
theorem exists_untreatedCost_le {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {rG : ℝ} (hrG : G.IsLogRadius rG) (hG : G.LieInput) {L : ℕ} (hL : 1 < L) (M : ℕ) (hp : 0 < a.p₀) (γr γW : ℝ) (hγW : 0 < γW) {B₀ E₁ CE : ℝ}
    (hB₀ : 0 ≤ B₀) (hE₁ : 0 ≤ E₁) (hCE : 0 ≤ CE) (d : ℕ) :
    ∃ Cn ≥ (0 : ℝ), ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ n ≤ S.k, ∀ m < n, n - S.depth a ĝ n ≤ m →
      (∀ (c : DensityConstants S.toCubeSystem G), c.ε m = ENNReal.ofReal (S.ε m) → ∃ bn : ℝ, 0 ≤ bn ∧ (∀ (hm : m < S.k) (q : (S.s (m + 1) hm).Idx) (Ω Λ : Finset (Site S.size)),
          |CoreTerm.stepNumber c S.coupling γr hm q Ω Λ - CoreTerm.stepNumber c S.coupling γr hm q univ univ| ≤ bn * #((S.cells (m + 1) hm).pointsIn ((S.s (m + 1) hm).sites q))) ∧
        (81 * bn + 2 * 104 ^ 4 * PolymerGrid.D7 * B₀ * 5 ^ 4 + E₁ * (2 * (CE + 1))) * ((S.L * (S.M * S.R (m + 1)) : ℕ) : ℝ) ^ 4 * 100 ^ 4 ≤ Cn * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1)) ∧
      (∀ q : ℕ, q ≤ 8 * (100 ^ 4 * (S.L * (S.M * S.R (m + 1))) ^ 4) → Real.sqrt (8 * Real.pi / γW) ^ (d * q) ≤ Real.exp (Cn * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1))) ∧
      ∀ p : ℕ, p ≤ (100 * (S.M * S.R m)) ^ 4 → (gaugeNormalisation G (S.coupling m) (S.ε m) ^ ((S.L ^ 4 - 1) * p))⁻¹ ≤ Real.exp (Cn * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1)) := by
  obtain ⟨rσ, hrσ⟩ := exists_isHaarDensityRadius hG
  obtain ⟨Cε, hCε, Hε⟩ := StepFrame.StepTermData.exists_abs_stepNumber_sub_le hrG hG hrσ L γr
  obtain ⟨Cz, hCz, Hz⟩ := exists_eventually_abs_log_gaugeNormalisation_le hG
  have he : 0 < min rG (2 * rσ / Real.pi) := lt_min hrG.pos (div_pos (mul_pos two_pos hrσ.pos) Real.pi_pos)
  have hr : 0 ≤ a.r := two_pos.le.trans a.two_le_r
  have hstep : 0 ≤ stepRateConst L M Cε B₀ E₁ CE γW d := by
    unfold stepRateConst stepCubeCost
    have h1 := PolymerGrid.D7_pos.le
    have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h3 := le_max_left 0 (Real.log (Real.sqrt (8 * Real.pi / γW)))
    positivity
  refine ⟨stepRateConst L M Cε B₀ E₁ CE γW d * 100 ^ 4 * 2 ^ (4 * a.r + 1) + Cz * 2 * ((L : ℝ) ^ 4 * (100 * (M * (L * 2 ^ a.r))) ^ 4), by positivity, ?_⟩
  filter_upwards [Hz a, a.eventually_log_inv_coupling_le he, a.eventually_coupling_le_ε hp, a.eventually_log_ref_le_two_mul hL] with γ Hz H1 H2 H3 S ĝ hS hg hSL hSM n hn m hm hmn
  subst hSL hSM
  have hmk := hm.le.trans hn
  have H1' := H1 hS hg
  have hx := (H1' n hn).1
  obtain ⟨hy, hg₁, hε₀, hε, -⟩ := H1' m hmk
  have hgε := H2 hS hg m hmk
  have hyx := H3 hS hg rfl n hn m hm.le hmn
  have hz := Hz hS hg m hmk
  have hs := hS.stepNumbers
  have hgpos := hS.coupling_pos hmk
  have hlogg : 1 + Real.log (S.coupling m)⁻¹ ≤ 1 + Real.log (ĝ m ^ (-2 : ℤ)) := by
    have h1 := Real.log_le_log (hS.ref_pos hmk) (hS.ref_le_coupling m hmk)
    rw [Real.log_zpow] at hy ⊢
    rw [Real.log_inv]
    push_cast at hy ⊢
    linarith only [h1, hy]
  have hlogg0 : 0 ≤ Real.log (S.coupling m)⁻¹ := Real.log_nonneg ((one_le_inv₀ hgpos).2 hg₁)
  have hR : (S.R m : ℝ) ≤ S.L * Real.log (ĝ m ^ (-2 : ℤ)) ^ a.r := by
    have := hs.R_le (j := m) hmk (by rw [logInv_eq_log_zpow]; exact hy)
    rwa [logInv_eq_log_zpow] at this
  have hR' : (S.R (m + 1) : ℝ) ≤ S.L * Real.log (ĝ m ^ (-2 : ℤ)) ^ a.r := by
    have h1 := (H1' (m + 1) (hm.trans_le hn)).1
    have h2 := hs.R_le (j := m + 1) (hm.trans_le hn) (by rw [logInv_eq_log_zpow]; exact h1)
    rw [logInv_eq_log_zpow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans h1) (hS.log_ref_anti (Nat.le_succ m) (hm.trans_le hn)) hr) (Nat.cast_nonneg _))
  obtain ⟨x, hxd⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = Real.log (ĝ m ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hyd] at hy hyx hz hlogg hR hR'
  rw [← hxd] at hx hyx ⊢
  have hx0 : 0 < x := one_pos.trans_le hx
  have hy0 : 0 < y := one_pos.trans_le hy
  obtain ⟨A, hA⟩ : ∃ A, A = stepRateConst S.L S.M Cε B₀ E₁ CE γW d * 100 ^ 4 * 2 ^ (4 * a.r + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Cz * 2 * ((S.L : ℝ) ^ 4 * (100 * (S.M * (S.L * 2 ^ a.r))) ^ 4) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  rw [← hA, ← hB]
  have hxe : 0 ≤ x ^ (4 * a.r + 1) := by positivity
  -- the cost of a cube
  have hcube := stepCubeCost_mul_le (L := S.L) (M := S.M) (R := S.R (m + 1)) (d := d) (γ := γW) hCε hB₀ hE₁ hCE hy (mul_nonneg hCε (add_nonneg zero_le_one hlogg0)) (mul_le_mul_of_nonneg_left hlogg hCε) hR'
  have hye : y ^ (4 * a.r + 1) ≤ 2 ^ (4 * a.r + 1) * x ^ (4 * a.r + 1) := by
    rw [← Real.mul_rpow zero_le_two hx0.le]
    exact Real.rpow_le_rpow hy0.le hyx (by positivity)
  have hcube' : stepCubeCost (Cε * (1 + Real.log (S.coupling m)⁻¹)) B₀ E₁ CE γW d * ((S.L * (S.M * S.R (m + 1)) : ℕ) : ℝ) ^ 4 * 100 ^ 4 ≤ (A + B) * x ^ (4 * a.r + 1) := by
    calc _ ≤ stepRateConst S.L S.M Cε B₀ E₁ CE γW d * (2 ^ (4 * a.r + 1) * x ^ (4 * a.r + 1)) * 100 ^ 4 := mul_le_mul_of_nonneg_right (hcube.trans (mul_le_mul_of_nonneg_left hye hstep)) (by positivity)
      _ = A * x ^ (4 * a.r + 1) := by rw [hA]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB0) hxe
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hmax := le_max_left 0 (Real.log (Real.sqrt (8 * Real.pi / γW)))
  have hD7 := PolymerGrid.D7_pos.le
  refine ⟨fun c hc ↦ ⟨Cε * (1 + Real.log (S.coupling m)⁻¹), mul_nonneg hCε (add_nonneg zero_le_one hlogg0), fun hmk q Ω Λ ↦ ?_, ?_⟩, fun q hq ↦ ?_, fun p hp ↦ ?_⟩
  · have hc' : (c.ε m).toReal = S.ε m := by rw [hc, ENNReal.toReal_ofReal hε₀.le]
    exact Hε S.toCubeSystem rfl c S.coupling m hmk hgpos (hc' ▸ hgε) (hc' ▸ hε) q Ω Λ
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) hcube'
    unfold stepCubeCost
    have : 0 ≤ 8 * (d : ℝ) * max 0 (Real.log (Real.sqrt (8 * Real.pi / γW))) := by positivity
    linarith only [hlog4, this]
  · have h1 : ((d * q : ℕ) : ℝ) ≤ 8 * d * (((S.L * (S.M * S.R (m + 1)) : ℕ) : ℝ) ^ 4 * 100 ^ 4) := by
      have := Nat.mul_le_mul_left d hq
      calc ((d * q : ℕ) : ℝ) ≤ ((d * (8 * (100 ^ 4 * (S.L * (S.M * S.R (m + 1))) ^ 4)) : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by push_cast; ring
    refine (pow_le_exp_mul_max_log (Real.sqrt_pos.2 (by positivity)) h1).trans (Real.exp_le_exp.2 (le_trans ?_ hcube'))
    have h2 : 8 * (d : ℝ) * max 0 (Real.log (Real.sqrt (8 * Real.pi / γW))) ≤ stepCubeCost (Cε * (1 + Real.log (S.coupling m)⁻¹)) B₀ E₁ CE γW d := by
      unfold stepCubeCost
      have h3 : 0 ≤ 81 * (Cε * (1 + Real.log (S.coupling m)⁻¹)) := by positivity
      have h4 : 0 ≤ 2 * 104 ^ 4 * PolymerGrid.D7 * B₀ * 5 ^ 4 := by positivity
      have h5 : 0 ≤ E₁ * (2 * (CE + 1)) := by positivity
      linarith only [h3, h4, h5, hlog4]
    calc _ = 8 * (d : ℝ) * max 0 (Real.log (Real.sqrt (8 * Real.pi / γW))) * ((S.L * (S.M * S.R (m + 1)) : ℕ) : ℝ) ^ 4 * 100 ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
  · have hz0 := gaugeNormalisation_pos (G := G) (S.coupling m) hε₀
    have h1 : (((S.L ^ 4 - 1) * p : ℕ) : ℝ) ≤ (S.L : ℝ) ^ 4 * (100 * (S.M * (S.L * 2 ^ a.r))) ^ 4 * x ^ (4 * a.r) := by
      have h2 : (((S.L ^ 4 - 1) * p : ℕ) : ℝ) ≤ (S.L : ℝ) ^ 4 * (100 * (S.M * S.R m)) ^ 4 := by
        exact_mod_cast Nat.mul_le_mul (Nat.sub_le _ _) hp
      have h3 : (S.R m : ℝ) ≤ S.L * (2 ^ a.r * x ^ a.r) := hR.trans (mul_le_mul_of_nonneg_left (by rw [← Real.mul_rpow zero_le_two hx0.le]; exact Real.rpow_le_rpow hy0.le hyx hr) (Nat.cast_nonneg _))
      refine h2.trans ?_
      calc (S.L : ℝ) ^ 4 * (100 * (S.M * S.R m)) ^ 4 ≤ (S.L : ℝ) ^ 4 * (100 * (S.M * (S.L * (2 ^ a.r * x ^ a.r)))) ^ 4 := by gcongr
        _ = (S.L : ℝ) ^ 4 * (100 * (S.M * (S.L * 2 ^ a.r))) ^ 4 * (x ^ a.r) ^ 4 := by ring
        _ = _ := by rw [← Real.rpow_mul_natCast hx0.le, show a.r * ((4 : ℕ) : ℝ) = 4 * a.r by push_cast; ring]
    rw [← inv_pow]
    refine (pow_le_exp_mul_max_log (inv_pos.2 hz0) h1).trans (Real.exp_le_exp.2 ?_)
    have h4 : max 0 (Real.log (gaugeNormalisation G (S.coupling m) (S.ε m))⁻¹) ≤ Cz * (2 * x) := by
      rw [Real.log_inv]
      exact max_le (by positivity) (((neg_le_abs _).trans hz).trans (mul_le_mul_of_nonneg_left hyx hCz))
    calc _ ≤ (S.L : ℝ) ^ 4 * (100 * (S.M * (S.L * 2 ^ a.r))) ^ 4 * x ^ (4 * a.r) * (Cz * (2 * x)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = B * x ^ (4 * a.r + 1) := by rw [hB, Real.rpow_add hx0, Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA0) hxe

end AdmissibleConstants

end CoreLean.WilsonLoop

end
