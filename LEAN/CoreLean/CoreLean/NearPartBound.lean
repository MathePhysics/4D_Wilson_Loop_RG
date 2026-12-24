module

public import CoreLean.RetainedNearSetting

@[expose] public section

/-! # `lem:near-part-space`: the arithmetic of the conclusion

BALABAN_CORE.tex (`959793639893`), proof of `lem:near-part-space`, "The jet and the remainder" and "Conclusion", with
the repair of FINDINGS F590 (`C_nc ⩽ A(DM)^{32}`, from `ncC_le` and `1/δ ⩽ DM`).

With `u = C_Φ/r ⩾ 1`, `Rh = M`, `Φ⁰ = C_nf M^p E₀`, `E = e^{−c/(64h)} ⩽ C_e h⁴`, `ϑ ⩽ 2C_nf M^p E` and
`e^{−δR/64} ⩽ E`:
* `exp_neg_le_pow4`: `e^{−c/h} ⩽ 24(h/c)⁴`; `exp_neg_half_le`: `e^{−1/(2h)} ⩽ 2h`;
* `jet_arith`: the bound `eq:jet-cancellation` is at most `C₁(1 + u)⁶M^{2p+39}E₀α'h^β`;
* `rem_arith`: the bound `eq:jet-remainder` is at most `2¹³C_nf(1 + u)⁶M^{2p+39}E₀α'h^β`;
* `far_arith`: the two far terms of the split are at most `4e^{4δ₆}K_s C_nf(1 + u)⁶M^{2p+39}E₀α'h^β`;
* `sum_Φx_le`: `Σ_XΦ⁰_X ⩽ e^{δR/4}Φ⁰` from the first sum of `eq:near-cancellation-sum` at the centre. -/

open scoped Nat

noncomputable section

namespace CoreLean
namespace NearPartBound

/-- `e^{−c/h} ⩽ 24(h/c)⁴`. -/
lemma exp_neg_le_pow4 {c h : ℝ} (hc : 0 < c) (hh : 0 < h) : Real.exp (-(c / h)) ≤ 24 * (h / c) ^ 4 := by
  have hx : 0 ≤ c / h := by positivity
  have h1 := Real.pow_div_factorial_le_exp (c / h) hx 4
  have hf : ((4 ! : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf, div_le_iff₀ (by norm_num)] at h1
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have e : (h / c) ^ 4 * (c / h) ^ 4 = 1 := by rw [← mul_pow]; field_simp
  have hp : 0 ≤ (h / c) ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hp]

/-- `e^{−1/(2h)} ⩽ 2h`. -/
lemma exp_neg_half_le {h : ℝ} (hh : 0 < h) : Real.exp (-(1 / (2 * h))) ≤ 2 * h := by
  have h1 := Real.add_one_le_exp (1 / (2 * h))
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have e : 2 * h * (1 / (2 * h)) = 1 := by field_simp
  have h2 : (0 : ℝ) ≤ 2 * h := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

variable {M h R α α' β r CΦ : ℝ}

/-- **The bound of `p₂ + p₃ + p₄`.** -/
theorem jet_arith (p : ℕ) {Cnc Φ0 ϑ e₁ A D Cnf E₀ E Ce : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hβ1 : β ≤ 1)
    (hM : 1 ≤ M) (hRh : R * h = M) (hR0 : 0 ≤ R) (hr0 : 0 < r) (hr1 : r ≤ 1) (hCΦ : 1 ≤ CΦ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hα' : 0 < α') (hCnc0 : 0 ≤ Cnc) (hCnc : Cnc ≤ A * (D * M) ^ 32) (hA : 0 ≤ A)
    (hΦ0 : Φ0 = Cnf * M ^ p * E₀) (hCnf : 0 < Cnf) (hE₀ : 0 < E₀) (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ 2 * Cnf * M ^ p * E)
    (he₁0 : 0 ≤ e₁) (he₁ : e₁ ≤ E) (hCe : 0 ≤ Ce) (hE : E ≤ Ce * h ^ 4) :
    41 * max 1 ((2 ^ 12 * R * h * α / r) ^ 2) *
        (Cnc * (1 + CΦ / r) ^ 4 * Φ0 * R ^ 4 * h ^ 2 * α * α' * (h ^ (2 + β) + R * (ϑ + e₁)) +
          CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α') ≤
      41 * 2 ^ 24 * (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * Ce) + Cnf) * (1 + CΦ / r) ^ 6 *
        M ^ (2 * p + 39) * E₀ * α' * h ^ β := by
  obtain ⟨u, hu⟩ : ∃ u, u = CΦ / r := ⟨_, rfl⟩
  rw [← hu]
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hr0]; linarith
  have hur : 1 / r ≤ u := by rw [hu]; exact div_le_div_of_nonneg_right hCΦ hr0.le
  have hX1 : 1 ≤ 1 + u := by linarith
  have hhβ : h ≤ h ^ β := by
    have := Real.rpow_le_rpow_of_exponent_ge hh0 hh1 hβ1
    rwa [Real.rpow_one] at this
  have hhβ0 : 0 ≤ h ^ β := Real.rpow_nonneg hh0.le β
  have hM0 : 0 ≤ M := by linarith
  have hMp : ∀ a b : ℕ, a ≤ b → M ^ a ≤ M ^ b := fun a b hab => pow_le_pow_right₀ hM hab
  have hE0 : 0 ≤ E := he₁0.trans he₁
  -- the factor `max{1, (2¹²Rhα/r)²} ⩽ 2²⁴M²u²`
  have hmax : max 1 ((2 ^ 12 * R * h * α / r) ^ 2) ≤ 2 ^ 24 * M ^ 2 * u ^ 2 := by
    have hq : 2 ^ 12 * R * h * α / r ≤ 2 ^ 12 * M * u := by
      have e : 2 ^ 12 * R * h * α / r = 2 ^ 12 * M * (α * (1 / r)) := by rw [← hRh]; ring
      rw [e]
      have : α * (1 / r) ≤ u := by
        calc α * (1 / r) ≤ 1 * (1 / r) := mul_le_mul_of_nonneg_right hα1 (by positivity)
          _ = 1 / r := one_mul _
          _ ≤ u := hur
      gcongr
    have hq0 : 0 ≤ 2 ^ 12 * R * h * α / r := by positivity
    refine max_le ?_ ?_
    · have : 1 ≤ M ^ 2 * u ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) (one_le_pow₀ hu1)
      nlinarith
    · calc (2 ^ 12 * R * h * α / r) ^ 2 ≤ (2 ^ 12 * M * u) ^ 2 := pow_le_pow_left₀ hq0 hq 2
        _ = 2 ^ 24 * M ^ 2 * u ^ 2 := by ring
  -- `R⁴h²(h^{2+β} + R(ϑ + e₁)) ⩽ M^{p+5}(1 + (2C_nf + 1)C_e)h^β`
  have hrp : h ^ (2 + β) = h ^ 2 * h ^ β := by
    rw [Real.rpow_add hh0, Real.rpow_two]
  have hϑe : ϑ + e₁ ≤ (2 * Cnf * M ^ p + 1) * (Ce * h ^ 4) := by
    have h1 : ϑ + e₁ ≤ (2 * Cnf * M ^ p + 1) * E := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  have hbr : R ^ 4 * h ^ 2 * (h ^ (2 + β) + R * (ϑ + e₁)) ≤
      M ^ (p + 5) * (1 + (2 * Cnf + 1) * Ce) * h ^ β := by
    rw [hrp]
    have e1 : R ^ 4 * h ^ 2 * (h ^ 2 * h ^ β) = M ^ 4 * h ^ β := by rw [← hRh]; ring
    have e2 : R ^ 4 * h ^ 2 * (R * ((2 * Cnf * M ^ p + 1) * (Ce * h ^ 4))) =
        M ^ 5 * (2 * Cnf * M ^ p + 1) * Ce * h := by rw [← hRh]; ring
    have i1 : R ^ 4 * h ^ 2 * (R * (ϑ + e₁)) ≤ R ^ 4 * h ^ 2 * (R * ((2 * Cnf * M ^ p + 1) * (Ce * h ^ 4))) := by
      gcongr
    have hm : M ^ 5 * (2 * Cnf * M ^ p + 1) ≤ M ^ (p + 5) * (2 * Cnf + 1) := by
      have h5 : M ^ 5 ≤ M ^ (p + 5) := hMp 5 (p + 5) (by omega)
      have e : M ^ (p + 5) = M ^ p * M ^ 5 := by rw [pow_add]
      have : M ^ 5 * (2 * Cnf * M ^ p + 1) = 2 * Cnf * M ^ (p + 5) + M ^ 5 := by rw [e]; ring
      rw [this]; linarith
    have i2 : M ^ 5 * (2 * Cnf * M ^ p + 1) * Ce * h ≤ M ^ (p + 5) * ((2 * Cnf + 1) * Ce) * h ^ β := by
      calc M ^ 5 * (2 * Cnf * M ^ p + 1) * Ce * h ≤ M ^ (p + 5) * (2 * Cnf + 1) * Ce * h := by gcongr
        _ ≤ M ^ (p + 5) * (2 * Cnf + 1) * Ce * h ^ β := by gcongr
        _ = M ^ (p + 5) * ((2 * Cnf + 1) * Ce) * h ^ β := by ring
    have i3 : M ^ 4 * h ^ β ≤ M ^ (p + 5) * h ^ β := mul_le_mul_of_nonneg_right (hMp 4 (p + 5) (by omega)) hhβ0
    calc R ^ 4 * h ^ 2 * (h ^ 2 * h ^ β + R * (ϑ + e₁))
        = R ^ 4 * h ^ 2 * (h ^ 2 * h ^ β) + R ^ 4 * h ^ 2 * (R * (ϑ + e₁)) := by ring
      _ ≤ M ^ 4 * h ^ β + M ^ 5 * (2 * Cnf * M ^ p + 1) * Ce * h := by rw [← e1, ← e2]; linarith
      _ ≤ M ^ (p + 5) * h ^ β + M ^ (p + 5) * ((2 * Cnf + 1) * Ce) * h ^ β := by linarith
      _ = M ^ (p + 5) * (1 + (2 * Cnf + 1) * Ce) * h ^ β := by ring
  -- the first part
  have hP1 : Cnc * (1 + u) ^ 4 * Φ0 * R ^ 4 * h ^ 2 * α * α' * (h ^ (2 + β) + R * (ϑ + e₁)) ≤
      A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * Ce) * (1 + u) ^ 4 * M ^ (2 * p + 37) * E₀ * α' * h ^ β := by
    have e : Cnc * (1 + u) ^ 4 * Φ0 * R ^ 4 * h ^ 2 * α * α' * (h ^ (2 + β) + R * (ϑ + e₁)) =
        Cnc * (1 + u) ^ 4 * (Cnf * M ^ p * E₀) * α * α' * (R ^ 4 * h ^ 2 * (h ^ (2 + β) + R * (ϑ + e₁))) := by
      rw [hΦ0]; ring
    rw [e]
    have hbr0 : 0 ≤ R ^ 4 * h ^ 2 * (h ^ (2 + β) + R * (ϑ + e₁)) := by
      have : 0 ≤ h ^ (2 + β) := Real.rpow_nonneg hh0.le _
      positivity
    calc Cnc * (1 + u) ^ 4 * (Cnf * M ^ p * E₀) * α * α' * (R ^ 4 * h ^ 2 * (h ^ (2 + β) + R * (ϑ + e₁)))
        ≤ (A * (D * M) ^ 32) * (1 + u) ^ 4 * (Cnf * M ^ p * E₀) * 1 * α' *
            (M ^ (p + 5) * (1 + (2 * Cnf + 1) * Ce) * h ^ β) := by gcongr
      _ = A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * Ce) * (1 + u) ^ 4 * (M ^ 32 * M ^ p * M ^ (p + 5)) * E₀ * α' *
            h ^ β := by ring
      _ = A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * Ce) * (1 + u) ^ 4 * M ^ (2 * p + 37) * E₀ * α' * h ^ β := by
          rw [← pow_add, ← pow_add]; ring_nf
  -- the second part
  have hP2 : CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' ≤ Cnf * u ^ 2 * M ^ (p + 1) * E₀ * α' * h ^ β := by
    have e : CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' = u * (1 / r) * (Cnf * M ^ p * E₀) * (R * h) * h * α * α' := by
      rw [hΦ0, hu]; field_simp
    rw [e, hRh]
    have hu0 : 0 ≤ u := by linarith
    calc u * (1 / r) * (Cnf * M ^ p * E₀) * M * h * α * α' ≤ u * u * (Cnf * M ^ p * E₀) * M * h ^ β * 1 * α' := by
          gcongr
      _ = Cnf * u ^ 2 * (M ^ p * M) * E₀ * α' * h ^ β := by ring
      _ = Cnf * u ^ 2 * M ^ (p + 1) * E₀ * α' * h ^ β := by rw [← pow_succ]
  -- the total
  have hu2 : u ^ 2 ≤ (1 + u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hk : 0 ≤ A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * Ce) := by positivity
  have hm2 : M ^ 2 * M ^ (2 * p + 37) = M ^ (2 * p + 39) := by rw [← pow_add]; ring_nf
  have hm3 : M ^ 2 * M ^ (p + 1) ≤ M ^ (2 * p + 39) := by rw [← pow_add]; exact hMp _ _ (by omega)
  have hw : 0 ≤ E₀ * α' * h ^ β := by positivity
  have hu4 : u ^ 2 * u ^ 2 ≤ (1 + u) ^ 6 := by
    have h4 : u ^ 2 ≤ (1 + u) ^ 4 := hu2.trans (pow_le_pow_right₀ hX1 (by norm_num))
    calc u ^ 2 * u ^ 2 ≤ (1 + u) ^ 2 * (1 + u) ^ 4 := mul_le_mul hu2 h4 (by positivity) (by positivity)
      _ = (1 + u) ^ 6 := by ring
  have hu6 : u ^ 2 * (1 + u) ^ 4 ≤ (1 + u) ^ 6 := by
    calc u ^ 2 * (1 + u) ^ 4 ≤ (1 + u) ^ 2 * (1 + u) ^ 4 := by gcongr
      _ = (1 + u) ^ 6 := by ring
  have t1 : 2 ^ 24 * M ^ 2 * u ^ 2 *
      (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * Ce) * (1 + u) ^ 4 * M ^ (2 * p + 37) * E₀ * α' * h ^ β) ≤
      2 ^ 24 * (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * Ce)) * (1 + u) ^ 6 * M ^ (2 * p + 39) * (E₀ * α' * h ^ β) := by
    have e : 2 ^ 24 * M ^ 2 * u ^ 2 *
        (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * Ce) * (1 + u) ^ 4 * M ^ (2 * p + 37) * E₀ * α' * h ^ β) =
        2 ^ 24 * (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * Ce)) * (u ^ 2 * (1 + u) ^ 4) *
          (M ^ 2 * M ^ (2 * p + 37)) * (E₀ * α' * h ^ β) := by ring
    rw [e, hm2]
    gcongr
  have t2 : 2 ^ 24 * M ^ 2 * u ^ 2 * (Cnf * u ^ 2 * M ^ (p + 1) * E₀ * α' * h ^ β) ≤
      2 ^ 24 * Cnf * (1 + u) ^ 6 * M ^ (2 * p + 39) * (E₀ * α' * h ^ β) := by
    have e : 2 ^ 24 * M ^ 2 * u ^ 2 * (Cnf * u ^ 2 * M ^ (p + 1) * E₀ * α' * h ^ β) =
        2 ^ 24 * Cnf * (u ^ 2 * u ^ 2) * (M ^ 2 * M ^ (p + 1)) * (E₀ * α' * h ^ β) := by ring
    rw [e]
    gcongr
  have hin0 : 0 ≤ Cnc * (1 + u) ^ 4 * Φ0 * R ^ 4 * h ^ 2 * α * α' * (h ^ (2 + β) + R * (ϑ + e₁)) +
      CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α' := by
    have : 0 ≤ Φ0 := by rw [hΦ0]; positivity
    have : 0 ≤ h ^ (2 + β) := Real.rpow_nonneg hh0.le _
    have : 0 ≤ CΦ / r ^ 2 := by have : 0 < CΦ := by linarith
                                positivity
    positivity
  calc 41 * max 1 ((2 ^ 12 * R * h * α / r) ^ 2) *
        (Cnc * (1 + u) ^ 4 * Φ0 * R ^ 4 * h ^ 2 * α * α' * (h ^ (2 + β) + R * (ϑ + e₁)) +
          CΦ / r ^ 2 * Φ0 * R * h ^ 2 * α * α')
      ≤ 41 * (2 ^ 24 * M ^ 2 * u ^ 2) *
          (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * Ce) * (1 + u) ^ 4 * M ^ (2 * p + 37) * E₀ * α' * h ^ β +
            Cnf * u ^ 2 * M ^ (p + 1) * E₀ * α' * h ^ β) := by
        gcongr
    _ = 41 * (2 ^ 24 * M ^ 2 * u ^ 2 *
          (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * Ce) * (1 + u) ^ 4 * M ^ (2 * p + 37) * E₀ * α' * h ^ β) +
        2 ^ 24 * M ^ 2 * u ^ 2 * (Cnf * u ^ 2 * M ^ (p + 1) * E₀ * α' * h ^ β)) := by ring
    _ ≤ 41 * (2 ^ 24 * (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * Ce)) * (1 + u) ^ 6 * M ^ (2 * p + 39) *
          (E₀ * α' * h ^ β) + 2 ^ 24 * Cnf * (1 + u) ^ 6 * M ^ (2 * p + 39) * (E₀ * α' * h ^ β)) := by
        gcongr
    _ = _ := by ring

/-- **The bound of the remainder.** -/
theorem rem_arith (p : ℕ) {Φ0 Cnf E₀ : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hβ1 : β ≤ 1) (hM : 1 ≤ M) (hRh : R * h = M)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hCΦ : 1 ≤ CΦ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hα' : 0 ≤ α')
    (hΦ0 : Φ0 = Cnf * M ^ p * E₀) (hCnf : 0 < Cnf) (hE₀ : 0 < E₀) :
    2 ^ 13 * (CΦ / r) * Φ0 * R ^ 4 * h * α' * (h * α / r) ^ 4 ≤
      2 ^ 13 * Cnf * (1 + CΦ / r) ^ 6 * M ^ (2 * p + 39) * E₀ * α' * h ^ β := by
  obtain ⟨u, hu⟩ : ∃ u, u = CΦ / r := ⟨_, rfl⟩
  rw [← hu]
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hr0]; linarith
  have hur : 1 / r ≤ u := by rw [hu]; exact div_le_div_of_nonneg_right hCΦ hr0.le
  have hhβ : h ≤ h ^ β := by
    have := Real.rpow_le_rpow_of_exponent_ge hh0 hh1 hβ1
    rwa [Real.rpow_one] at this
  have hαr : α / r ≤ 1 + u := by
    calc α / r = α * (1 / r) := by ring
      _ ≤ 1 * (1 / r) := mul_le_mul_of_nonneg_right hα1 (by positivity)
      _ ≤ 1 + u := by rw [one_mul]; linarith
  have e : 2 ^ 13 * u * Φ0 * R ^ 4 * h * α' * (h * α / r) ^ 4 =
      2 ^ 13 * Cnf * (u * (α / r) ^ 4) * (M ^ p * (R * h) ^ 4) * E₀ * α' * h := by
    rw [hΦ0]; ring
  rw [e, hRh]
  have hαr0 : 0 ≤ α / r := by positivity
  have hu5 : u * (α / r) ^ 4 ≤ (1 + u) ^ 6 := by
    have h1 : u ≤ 1 + u := by linarith
    have h4 : (α / r) ^ 4 ≤ (1 + u) ^ 4 := pow_le_pow_left₀ hαr0 hαr 4
    have h5 : (1 + u) ^ 4 ≤ (1 + u) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc u * (α / r) ^ 4 ≤ (1 + u) * (1 + u) ^ 5 :=
          mul_le_mul h1 (h4.trans h5) (by positivity) (by positivity)
      _ = (1 + u) ^ 6 := by ring
  have hMM : M ^ p * M ^ 4 ≤ M ^ (2 * p + 39) := by rw [← pow_add]; exact pow_le_pow_right₀ hM (by omega)
  calc 2 ^ 13 * Cnf * (u * (α / r) ^ 4) * (M ^ p * M ^ 4) * E₀ * α' * h
      ≤ 2 ^ 13 * Cnf * (1 + u) ^ 6 * M ^ (2 * p + 39) * E₀ * α' * h ^ β := by gcongr

/-- **The bound of the two far terms of the split.** -/
theorem far_arith (p : ℕ) {Φ0 Cnf E₀ δ δ₆ K Ks a b c SΦ : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hβ1 : β ≤ 1)
    (hM : 1 ≤ M) (hRh : R * h = M) (hr0 : 0 < r) (hr1 : r ≤ 1) (hCΦ : 1 ≤ CΦ)
    (hΦ0 : Φ0 = Cnf * M ^ p * E₀) (hCnf : 0 < Cnf) (hE₀ : 0 < E₀) (hδ0 : 0 ≤ δ) (hδ : δ ≤ δ₆ / 64)
    (hδ₆M : 1 ≤ δ₆ * M) (hK0 : 0 ≤ K) (hK : K ≤ CΦ / r) (hKs : 0 ≤ Ks) (hα' : 0 ≤ α') (ha0 : 0 ≤ a)
    (ha : a ≤ Ks * α') (hb0 : 0 ≤ b) (hb : b ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ Ks * α')
    (hSΦ : SΦ ≤ Real.exp (δ * R / 4) * Φ0) (hR0 : 0 ≤ R) :
    SΦ * (K * a + K ^ 2 * (b * c)) * Real.exp (-δ₆ * (R - 4)) ≤
      4 * Real.exp (4 * δ₆) * Ks * Cnf * (1 + CΦ / r) ^ 6 * M ^ (2 * p + 39) * E₀ * α' * h ^ β := by
  obtain ⟨u, hu⟩ : ∃ u, u = CΦ / r := ⟨_, rfl⟩
  rw [← hu] at hK ⊢
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hr0]; linarith
  have hhβ : h ≤ h ^ β := by
    have := Real.rpow_le_rpow_of_exponent_ge hh0 hh1 hβ1
    rwa [Real.rpow_one] at this
  have hM0 : 0 ≤ M := by linarith
  have hδ₆ : 0 ≤ δ₆ := by linarith
  -- the exponential factor
  have hexp : Real.exp (δ * R / 4) * Real.exp (-δ₆ * (R - 4)) ≤ Real.exp (4 * δ₆) * (2 * h) := by
    rw [← Real.exp_add]
    have hδR : 1 / h ≤ δ₆ * R := by
      rw [div_le_iff₀ hh0]
      calc 1 ≤ δ₆ * M := hδ₆M
        _ = δ₆ * R * h := by rw [← hRh]; ring
    have hle : δ * R / 4 + -δ₆ * (R - 4) ≤ 4 * δ₆ + -(1 / (2 * h)) := by
      have h1 : δ * R ≤ δ₆ / 64 * R := mul_le_mul_of_nonneg_right hδ hR0
      have e : 1 / (2 * h) = (1 / h) / 2 := by field_simp
      rw [e]; nlinarith
    calc Real.exp (δ * R / 4 + -δ₆ * (R - 4)) ≤ Real.exp (4 * δ₆ + -(1 / (2 * h))) := Real.exp_le_exp.2 hle
      _ = Real.exp (4 * δ₆) * Real.exp (-(1 / (2 * h))) := Real.exp_add _ _
      _ ≤ Real.exp (4 * δ₆) * (2 * h) := mul_le_mul_of_nonneg_left (exp_neg_half_le hh0) (Real.exp_pos _).le
  -- the directions
  have hKa : 0 ≤ Ks * α' := by positivity
  have hdir : K * a + K ^ 2 * (b * c) ≤ 2 * (1 + u) ^ 2 * (Ks * α') := by
    have h1 : K * a ≤ u * (Ks * α') := mul_le_mul hK ha ha0 (by linarith)
    have h2 : K ^ 2 * (b * c) ≤ u ^ 2 * (1 * (Ks * α')) :=
      mul_le_mul (pow_le_pow_left₀ hK0 hK 2) (mul_le_mul hb hc hc0 (by norm_num)) (by positivity) (by positivity)
    have h3 : u ≤ (1 + u) ^ 2 := by nlinarith
    have h4 : u ^ 2 ≤ (1 + u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h5 : u * (Ks * α') ≤ (1 + u) ^ 2 * (Ks * α') := mul_le_mul_of_nonneg_right h3 hKa
    have h6 : u ^ 2 * (1 * (Ks * α')) ≤ (1 + u) ^ 2 * (Ks * α') := by
      rw [one_mul]; exact mul_le_mul_of_nonneg_right h4 hKa
    linarith
  have hdir0 : 0 ≤ K * a + K ^ 2 * (b * c) := by positivity
  have hΦ0' : 0 ≤ Φ0 := by rw [hΦ0]; positivity
  calc SΦ * (K * a + K ^ 2 * (b * c)) * Real.exp (-δ₆ * (R - 4))
      ≤ (Real.exp (δ * R / 4) * Φ0) * (K * a + K ^ 2 * (b * c)) * Real.exp (-δ₆ * (R - 4)) := by gcongr
    _ = Φ0 * (K * a + K ^ 2 * (b * c)) * (Real.exp (δ * R / 4) * Real.exp (-δ₆ * (R - 4))) := by ring
    _ ≤ Φ0 * (2 * (1 + u) ^ 2 * (Ks * α')) * (Real.exp (4 * δ₆) * (2 * h)) := by gcongr
    _ = 4 * Real.exp (4 * δ₆) * Ks * Cnf * (1 + u) ^ 2 * M ^ p * E₀ * α' * h := by rw [hΦ0]; ring
    _ ≤ 4 * Real.exp (4 * δ₆) * Ks * Cnf * (1 + u) ^ 6 * M ^ (2 * p + 39) * E₀ * α' * h ^ β := by
        have hX : (1 + u) ^ 2 ≤ (1 + u) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hMp : M ^ p ≤ M ^ (2 * p + 39) := pow_le_pow_right₀ hM (by omega)
        gcongr

open RetainedNear in
/-- **`Σ_XΦ⁰_X ⩽ e^{δR/4}Φ⁰`**: the first sum of `eq:near-cancellation-sum` at the centre `q`, every set of the
graph being in the cube of the side `16R` about `q`, at the Euclidean distance at most `16R` from it. -/
theorem sum_Φx_le {ι : Type*} [Fintype ι] {q : P} {R δ Φ0 : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (Xs : ι → Set P)
    (Φx : ι → ℝ) (hΦx : ∀ X, 0 ≤ Φx X) (hne : ∀ X, (Xs X).Nonempty) (hin : ∀ X, Xs X ⊆ cube q (8 * R))
    (hsum : ∑ X, Φx X * (2 + Metric.diam (Xs X)) ^ 16 * Real.exp (-δ * Metric.infDist q (Xs X) / 64) ≤ Φ0) :
    ∑ X, Φx X ≤ Real.exp (δ * R / 4) * Φ0 := by
  have hterm : ∀ X, Φx X ≤ Real.exp (δ * R / 4) *
      (Φx X * (2 + Metric.diam (Xs X)) ^ 16 * Real.exp (-δ * Metric.infDist q (Xs X) / 64)) := fun X => by
    obtain ⟨p, hp⟩ := hne X
    have hd : Metric.infDist q (Xs X) ≤ 16 * R := by
      refine (Metric.infDist_le_dist_of_mem hp).trans ?_
      rw [EuclideanSpace.dist_eq]
      have hc := hin X hp
      have hsq : ∑ i, dist (q i) (p i) ^ 2 ≤ (16 * R) ^ 2 := by
        have h8 : ∀ i, dist (q i) (p i) ^ 2 ≤ (8 * R) ^ 2 := fun i => by
          rw [Real.dist_eq, sq_abs]
          have h := hc i
          rw [abs_le] at h
          nlinarith
        calc ∑ i, dist (q i) (p i) ^ 2 ≤ ∑ _i : Fin 4, (8 * R) ^ 2 := Finset.sum_le_sum fun i _ => h8 i
          _ = (16 * R) ^ 2 := by simp; ring
      calc Real.sqrt (∑ i, dist (q i) (p i) ^ 2) ≤ Real.sqrt ((16 * R) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 16 * R := Real.sqrt_sq (by linarith)
    have hdiam : 1 ≤ (2 + Metric.diam (Xs X)) ^ 16 :=
      one_le_pow₀ (by linarith [Metric.diam_nonneg (s := Xs X)])
    have he : 1 ≤ Real.exp (δ * R / 4) * Real.exp (-δ * Metric.infDist q (Xs X) / 64) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    have h0 := hΦx X
    have hm : Φx X * 1 ≤ Φx X * ((2 + Metric.diam (Xs X)) ^ 16 * (Real.exp (δ * R / 4) *
        Real.exp (-δ * Metric.infDist q (Xs X) / 64))) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hdiam he) h0
    calc Φx X = Φx X * 1 := (mul_one _).symm
      _ ≤ _ := hm
      _ = _ := by ring
  calc ∑ X, Φx X ≤ ∑ X, Real.exp (δ * R / 4) *
        (Φx X * (2 + Metric.diam (Xs X)) ^ 16 * Real.exp (-δ * Metric.infDist q (Xs X) / 64)) :=
        Finset.sum_le_sum fun X _ => hterm X
    _ = Real.exp (δ * R / 4) * ∑ X, Φx X * (2 + Metric.diam (Xs X)) ^ 16 *
          Real.exp (-δ * Metric.infDist q (Xs X) / 64) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (δ * R / 4) * Φ0 := mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

end NearPartBound
end CoreLean

end
