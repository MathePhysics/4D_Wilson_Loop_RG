module

public import CoreLean.LAIII36

@[expose] public section

/-! # The bound of `𝐕''` as a power of `M`

BALABAN_CORE.tex, `eq:localised-action-bounds`: the number in front of `ε^f` in the bound of `𝐕'' = 𝐕_J + 𝐕_c` is at most
`C₁₀E₀M^q`, with `C₁₀` a function of `κ` and `𝗆`, for `|β_j| ≤ C_bM^{10}E₀`.
* `scaleWc`, `scaleW_le` : `W ≤ W_cM⁴`.
* `cubeFcC`, `cubeFc_le` : `F_c ≤ C_FM^{p+14}E₀`.
* `rest_le` : the sum of the four terms. -/

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- The coefficient of `M⁴` in the bound of `scaleW`. -/
def scaleWc (κ C C₂₀ mm δ L : ℝ) : ℝ :=
  tailC * 10 ^ 4 * ((C * (1 + C₂₀ / mm) ^ 2 + 2 * (C / mm)) * Real.exp (9 * δ / 4) * (80 * L / δ) ^ 5 +
    C / mm * Real.exp (2 * (κ - 2 ^ 9 * (6 * Real.log 2 + 1))) * (10 * L / (κ - 2 ^ 9 * (6 * Real.log 2 + 1))) ^ 5)

theorem scaleW_le {κ C C₂₀ mm δ L M : ℝ} (hC : 0 ≤ C) (hC₂₀ : 0 ≤ C₂₀) (hmm : 0 < mm) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hM : 1 ≤ M) : scaleW κ C C₂₀ mm δ L M ≤ scaleWc κ C C₂₀ mm δ L * M ^ 4 := by
  have ht := one_le_tailC
  have hM0 : 0 < M := by linarith only [hM]
  have h1 : 80 * L / (δ * M) ≤ 80 * L / δ :=
    div_le_div_of_nonneg_left (by positivity) hδ (le_mul_of_one_le_right hδ.le hM)
  have h2 : (80 * L / (δ * M)) ^ 5 ≤ (80 * L / δ) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
  have h3 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ (C * (1 + C₂₀ / mm) ^ 2 + 2 * (C / mm)) * Real.exp (9 * δ / 4))
  unfold scaleW scaleWc
  calc _ ≤ tailC * (10 ^ 4 * M ^ 4) * ((C * (1 + C₂₀ / mm) ^ 2 + 2 * (C / mm)) * Real.exp (9 * δ / 4) *
        (80 * L / δ) ^ 5 + C / mm * Real.exp (2 * (κ - 2 ^ 9 * (6 * Real.log 2 + 1))) *
          (10 * L / (κ - 2 ^ 9 * (6 * Real.log 2 + 1))) ^ 5) :=
      mul_le_mul_of_nonneg_left (by linarith only [h3]) (by positivity)
    _ = _ := by ring

theorem scaleWc_nonneg {κ C C₂₀ mm δ L : ℝ} (hC : 0 ≤ C) (hC₂₀ : 0 ≤ C₂₀) (hmm : 0 < mm) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hκ : 0 ≤ κ - 2 ^ 9 * (6 * Real.log 2 + 1)) : 0 ≤ scaleWc κ C C₂₀ mm δ L := by
  have ht := one_le_tailC
  unfold scaleWc
  positivity

/-- The coefficient of `M^{p+14}E₀` in the bound of `cubeFc`. -/
def cubeFcC (C C₂₀ c₁₅ mα δ L β κ Cb : ℝ) : ℝ :=
  C * (1 + C₂₀ / mα) ^ 6 * (1 / (1 - (L ^ β)⁻¹)) +
    scaleWc κ C C₂₀ mα δ L * (1 + Cb * (1600 * (c₁₅ * mα) ^ 2)) * (1 / (1 - L⁻¹)) +
    C / mα * (1 + Cb * (1600 * (c₁₅ * mα) ^ 2)) * (tailC * (10 ^ 4 * (L / mα) ^ 4))

theorem cubeFcC_nonneg {C C₂₀ c₁₅ mα δ L β κ Cb : ℝ} (hC : 0 ≤ C) (hC₂₀ : 0 ≤ C₂₀) (hmα : 0 < mα) (hδ : 0 < δ)
    (hL : 1 < L) (hβ : 0 < β) (hκ : 0 ≤ κ - 2 ^ 9 * (6 * Real.log 2 + 1)) (hCb : 0 ≤ Cb) :
    0 ≤ cubeFcC C C₂₀ c₁₅ mα δ L β κ Cb := by
  have hL0 : 0 < L := by linarith only [hL]
  have ht := one_le_tailC
  have g1 : 0 < 1 - (L ^ β)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hL hβ))
  have g2 : 0 < 1 - L⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL)
  have hW := scaleWc_nonneg hC hC₂₀ hmα hδ hL0.le hκ
  unfold cubeFcC
  positivity

theorem cubeFc_le {C C₂₀ c₁₅ mα δ L M β κ E₀ Bβ Cb : ℝ} {pns : ℕ} (hC : 0 ≤ C) (hC₂₀ : 0 ≤ C₂₀) (hmα : 0 < mα)
    (hδ : 0 < δ) (hL : 1 < L) (hβ : 0 < β) (hM : 1 ≤ M) (hκ : 0 ≤ κ - 2 ^ 9 * (6 * Real.log 2 + 1)) (hE₀ : 0 ≤ E₀)
    (hCb : 0 ≤ Cb) (hB : Bβ ≤ Cb * M ^ 10 * E₀) :
    cubeFc C C₂₀ c₁₅ mα δ L M β κ E₀ Bβ pns ≤ cubeFcC C C₂₀ c₁₅ mα δ L β κ Cb * M ^ (pns + 14) * E₀ := by
  have hL0 : 0 < L := by linarith only [hL]
  have hM0 : 0 < M := by linarith only [hM]
  have ht := one_le_tailC
  have g1 : 0 < 1 - (L ^ β)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hL hβ))
  have g2 : 0 < 1 - L⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL)
  have hWc := scaleWc_nonneg (L := L) hC hC₂₀ hmα hδ hL0.le hκ
  have hW := scaleW_le (κ := κ) (L := L) hC hC₂₀ hmα hδ hL0.le hM
  have p1 : M ^ pns ≤ M ^ (pns + 14) := pow_le_pow_right₀ hM (Nat.le_add_right _ _)
  have p2 : M ^ 14 ≤ M ^ (pns + 14) := pow_le_pow_right₀ hM (Nat.le_add_left _ _)
  have p3 : (1 : ℝ) ≤ M ^ 10 := one_le_pow₀ hM
  -- `E₀ + B_β·1600(c₁₅𝗆)² ≤ (1 + C_b·1600(c₁₅𝗆)²)M^{10}E₀`
  have hs : E₀ + Bβ * (1600 * (c₁₅ * mα) ^ 2) ≤ (1 + Cb * (1600 * (c₁₅ * mα) ^ 2)) * (M ^ 10 * E₀) := by
    have h1 := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ 1600 * (c₁₅ * mα) ^ 2)
    have h2 := mul_le_mul_of_nonneg_right p3 hE₀
    linarith only [h1, h2]
  have t1 : C * (1 + C₂₀ / mα) ^ 6 * M ^ pns * E₀ * (1 / (1 - (L ^ β)⁻¹)) ≤
      C * (1 + C₂₀ / mα) ^ 6 * (1 / (1 - (L ^ β)⁻¹)) * (M ^ (pns + 14) * E₀) := by
    calc _ = C * (1 + C₂₀ / mα) ^ 6 * (1 / (1 - (L ^ β)⁻¹)) * (M ^ pns * E₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p1 hE₀) (by positivity)
  have hX : M ^ 4 * (M ^ 10 * E₀) ≤ M ^ (pns + 14) * E₀ := by
    rw [← mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_right p2 hE₀
  have t2 : scaleW κ C C₂₀ mα δ L M * (E₀ + Bβ * (1600 * (c₁₅ * mα) ^ 2)) * (1 / (1 - L⁻¹)) ≤
      scaleWc κ C C₂₀ mα δ L * (1 + Cb * (1600 * (c₁₅ * mα) ^ 2)) * (1 / (1 - L⁻¹)) * (M ^ (pns + 14) * E₀) := by
    have hWM : 0 ≤ scaleWc κ C C₂₀ mα δ L * M ^ 4 := by positivity
    have h1 : scaleW κ C C₂₀ mα δ L M * (E₀ + Bβ * (1600 * (c₁₅ * mα) ^ 2)) ≤
        scaleWc κ C C₂₀ mα δ L * M ^ 4 * ((1 + Cb * (1600 * (c₁₅ * mα) ^ 2)) * (M ^ 10 * E₀)) := by
      by_cases h0 : 0 ≤ E₀ + Bβ * (1600 * (c₁₅ * mα) ^ 2)
      · exact mul_le_mul hW hs h0 hWM
      · have hW0 : 0 ≤ scaleW κ C C₂₀ mα δ L M := by unfold scaleW; positivity
        exact (mul_nonpos_of_nonneg_of_nonpos hW0 (not_le.1 h0).le).trans (by positivity)
    calc _ ≤ scaleWc κ C C₂₀ mα δ L * M ^ 4 * ((1 + Cb * (1600 * (c₁₅ * mα) ^ 2)) * (M ^ 10 * E₀)) * (1 / (1 - L⁻¹)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = scaleWc κ C C₂₀ mα δ L * (1 + Cb * (1600 * (c₁₅ * mα) ^ 2)) * (1 / (1 - L⁻¹)) * (M ^ 4 * (M ^ 10 * E₀)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)
  have t3 : C / mα * (E₀ + Bβ * (1600 * (c₁₅ * mα) ^ 2)) * (tailC * (10 ^ 4 * M ^ 4 * (L / mα) ^ 4)) ≤
      C / mα * (1 + Cb * (1600 * (c₁₅ * mα) ^ 2)) * (tailC * (10 ^ 4 * (L / mα) ^ 4)) * (M ^ (pns + 14) * E₀) := by
    calc _ ≤ C / mα * ((1 + Cb * (1600 * (c₁₅ * mα) ^ 2)) * (M ^ 10 * E₀)) * (tailC * (10 ^ 4 * M ^ 4 * (L / mα) ^ 4)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
      _ = C / mα * (1 + Cb * (1600 * (c₁₅ * mα) ^ 2)) * (tailC * (10 ^ 4 * (L / mα) ^ 4)) * (M ^ 4 * (M ^ 10 * E₀)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)
  unfold cubeFc cubeFcC
  calc _ ≤ _ := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

/-- **The bound of `𝐕''`**: with `η₁ = K_ηε ≤ 1`, `α_b ≤ 1`, `|β_j| ≤ B_β ≤ C_bM^{10}E₀`, and a function
`F ≤ C_FM^{p+14}E₀`, the sum of the four terms is at most `C E₀εM^{p+14}`. The letters `d`, `a`, `b`, `c`, `e` are the
factors which do not depend on `M`, `E₀`, `ε`. -/
theorem rest_le {M E₀ ε Kη η₁ αb Bβ Cb F CF d a b b' L₂ e c : ℝ} {pns : ℕ} (hM : 1 ≤ M) (hE₀ : 1 ≤ E₀) (hε : 0 ≤ ε)
    (hKη : 0 ≤ Kη) (hη : η₁ = Kη * ε) (hη1 : η₁ ≤ 1) (hαb0 : 0 ≤ αb) (hαb1 : αb ≤ 1)
    (hB : Bβ ≤ Cb * M ^ 10 * E₀)
    (hCb : 0 ≤ Cb) (hF : F ≤ CF * M ^ (pns + 14) * E₀) (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb' : 0 ≤ b') (hL₂ : 0 ≤ L₂) (he : 0 ≤ e) (hc : 0 ≤ c) :
    d * M ^ 4 * ε + (a * (E₀ * η₁) * (M + 1) ^ 4 + Bβ * (b * (L₂ * αb + b' * (L₂ * η₁)) * L₂ * η₁) * (e * M ^ 4) +
        c * (F * η₁)) ≤
      (d + 16 * a * Kη + Cb * (b * (L₂ + b' * L₂) * L₂ * Kη) * e + c * CF * Kη) * E₀ * ε * M ^ (pns + 14) := by
  have hM0 : 0 < M := by linarith only [hM]
  have hE0 : 0 ≤ E₀ := by linarith only [hE₀]
  have hη0 : 0 ≤ η₁ := by rw [hη]; positivity
  have p4 : M ^ 4 ≤ M ^ (pns + 14) := pow_le_pow_right₀ hM (by omega)
  have p14 : M ^ 14 ≤ M ^ (pns + 14) := pow_le_pow_right₀ hM (Nat.le_add_left _ _)
  have hP : 0 ≤ M ^ (pns + 14) := by positivity
  have t1 : d * M ^ 4 * ε ≤ d * (E₀ * ε * M ^ (pns + 14)) := by
    have h1 : 1 * M ^ 4 ≤ E₀ * M ^ (pns + 14) := mul_le_mul hE₀ p4 (by positivity) hE0
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hε) hd
    linarith only [h2]
  have t2 : a * (E₀ * η₁) * (M + 1) ^ 4 ≤ 16 * a * Kη * (E₀ * ε * M ^ (pns + 14)) := by
    have h1 : (M + 1) ^ 4 ≤ (2 * M) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith only [hM]) 4
    have h2 : (M + 1) ^ 4 ≤ 16 * M ^ (pns + 14) := by linarith only [h1, p4]
    calc _ ≤ a * (E₀ * η₁) * (16 * M ^ (pns + 14)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [hη]; ring
  have t3 : Bβ * (b * (L₂ * αb + b' * (L₂ * η₁)) * L₂ * η₁) * (e * M ^ 4) ≤
      Cb * (b * (L₂ + b' * L₂) * L₂ * Kη) * e * (E₀ * ε * M ^ (pns + 14)) := by
    have hin : L₂ * αb + b' * (L₂ * η₁) ≤ L₂ + b' * L₂ := by
      have h1 := mul_le_mul_of_nonneg_left hαb1 hL₂
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη1 hL₂) hb'
      linarith only [h1, h2]
    have h3 : b * (L₂ * αb + b' * (L₂ * η₁)) * L₂ * η₁ ≤ b * (L₂ + b' * L₂) * L₂ * η₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hin hb) hL₂) hη0
    have hR : 0 ≤ Cb * M ^ 10 * E₀ := by positivity
    have h4 : Bβ * (b * (L₂ * αb + b' * (L₂ * η₁)) * L₂ * η₁) ≤ Cb * M ^ 10 * E₀ * (b * (L₂ + b' * L₂) * L₂ * η₁) :=
      mul_le_mul hB h3 (by positivity) hR
    calc _ ≤ Cb * M ^ 10 * E₀ * (b * (L₂ + b' * L₂) * L₂ * η₁) * (e * M ^ 4) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Cb * (b * (L₂ + b' * L₂) * L₂ * Kη) * e * (E₀ * ε) * M ^ 14 := by rw [hη]; ring
      _ ≤ Cb * (b * (L₂ + b' * L₂) * L₂ * Kη) * e * (E₀ * ε) * M ^ (pns + 14) :=
          mul_le_mul_of_nonneg_left p14 (by positivity)
      _ = _ := by ring
  have t4 : c * (F * η₁) ≤ c * CF * Kη * (E₀ * ε * M ^ (pns + 14)) := by
    calc _ ≤ c * (CF * M ^ (pns + 14) * E₀ * η₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF hη0) hc
      _ = _ := by rw [hη]; ring
  linarith only [t1, t2, t3, t4]

end RetainedSmallField
end CoreLean

end
