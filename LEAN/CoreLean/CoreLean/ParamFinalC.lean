module

public import CoreLean.TacticBase
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# `prop:parameter-field`: the choice of `c₁₂`

The arithmetic of the choice of `c₁₂` in the proof of `prop:parameter-field` (the core, "We choose `c₁₂` so small
that …"). With `b = B'` the constant of the triple, `a₅ ≥ c_Tr b^{-3}` and `C₇ ≤ C_Tr b⁷` (the last statement of
`prop:triple-fixed-points`), and `b ≤ ke^{16κ₁}`, the hypotheses `γe^{112κ₁} ≤ c₁₂` and `e^{112κ₁}‖𝔟‖ ≤ c₁₂` give
`γb⁷ ≤ D` and `‖𝔟‖b⁷ ≤ D` with `D = k⁷c₁₂`; and for `D` below a number `D₀` which depends on `Γ = 5L⁴L^{2β}`,
`c_Tr`, `C_Tr`, `r_J`, and `L` only, these give the conditions of the triple and of the parts (iii), (iv), (vi),
(vii) (`pf_consts`):
* `γ'' = Γγ ≤ min{1, 1/C₇}`;
* `16b‖𝔟‖ ≤ a₅`, `‖𝔄‖ ≤ a₅/64` for `‖𝔄‖ ≤ B_s‖𝔟‖`, `‖𝔣₀‖ ≤ a₅/64` for `‖𝔣₀‖ ≤ 3B_sγ''`, `B_s ≤ b`;
* `E = 2‖𝔣₀‖ + C₇(γ''‖𝔄‖ + ‖𝔄‖²) ≤ a₅/16` and `E + ‖𝔄‖ < ρ = min{a₅/4, r_J/(32L(1 + B_s))}`;
* `‖𝔣‖ ≤ a₅/64` for a force with `‖𝔣‖b⁷ ≤ D`.
`pf_D₀` gives `D₀ > 0`.
-/

noncomputable section

namespace CoreLean
namespace WalkFamilies

/-- **The conditions of `prop:parameter-field` from the smallness of `γ` and of `𝔟`.** -/
theorem pf_consts {b BT a₅ C₇ γ nb nA nf D Γ cTr CTr rJ L : ℝ} (hb1 : 1 ≤ BT) (hBT : BT ≤ b)
    (hcTr : 0 < cTr) (ha : cTr / b ^ 3 ≤ a₅) (hCTr : 0 < CTr) (hC : C₇ ≤ CTr * b ^ 7) (hC1 : 1 ≤ C₇)
    (hγ : 0 ≤ γ) (hγD : γ * b ^ 7 ≤ D) (hn : 0 ≤ nb) (hnD : nb * b ^ 7 ≤ D)
    (hA : 0 ≤ nA) (hAb : nA ≤ BT * nb) (hf : 0 ≤ nf) (hfb : nf ≤ 3 * BT * (Γ * γ))
    (hΓ : 0 ≤ Γ) (hL : 0 < L) (hD : 0 ≤ D)
    (g1 : Γ * CTr * D ≤ 1) (g1' : Γ * D ≤ 1) (g2 : 192 * (Γ + 1) * D ≤ cTr) (g3 : 64 * CTr * D ^ 2 ≤ cTr)
    (g5 : 64 * L * (6 * Γ * D + 2 * D + CTr * D ^ 2) < rJ) (g6 : 64 * L * (4 * D + CTr * D ^ 2) < rJ) :
    Γ * γ ≤ min 1 (1 / C₇) ∧ 16 * (b * nb) ≤ a₅ ∧ nA ≤ a₅ / 64 ∧ nf ≤ a₅ / 64 ∧
      2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) ≤ a₅ / 16 ∧
      2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) + nA < min (a₅ / 4) (rJ / (32 * L * (1 + BT))) ∧
      (∀ x : ℝ, 0 ≤ x → x * b ^ 7 ≤ D → x ≤ a₅ / 64) ∧ C₇ * (Γ * γ * nA + nA ^ 2) ≤ a₅ / 32 ∧
      ∀ x : ℝ, 0 ≤ x → x * b ^ 7 ≤ D →
        2 * x + C₇ * (Γ * γ * nA + nA ^ 2) + nA < min (a₅ / 4) (rJ / (32 * L * (1 + BT))) := by
  have hb : 1 ≤ b := hb1.trans hBT
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  -- the powers of `b`
  have hp : ∀ i j : ℕ, i ≤ j → b ^ i ≤ b ^ j := fun i j h => pow_le_pow_right₀ hb h
  have hb3 : 0 < b ^ 3 := pow_pos hb0 3
  have hb7 : 1 ≤ b ^ 7 := one_le_pow₀ hb
  -- `a₅ b³ ≥ c_Tr`
  have ha' : cTr ≤ a₅ * b ^ 3 := by rwa [div_le_iff₀ hb3] at ha
  have hfrac : ∀ y c : ℝ, 0 < c → c * y * b ^ 3 ≤ cTr → y ≤ a₅ / c := fun y c hc h => by
    rw [le_div_iff₀ hc]
    have h' : c * y * b ^ 3 ≤ a₅ * b ^ 3 := h.trans ha'
    have := le_of_mul_le_mul_right h' hb3
    linarith
  -- `x b^m ≤ D` for `m ≤ 7`
  have hlow : ∀ x : ℝ, 0 ≤ x → x * b ^ 7 ≤ D → ∀ m : ℕ, m ≤ 7 → x * b ^ m ≤ D := fun x hx h m hm =>
    (mul_le_mul_of_nonneg_left (hp m 7 hm) hx).trans h
  have hγle : γ ≤ D := by have := hlow γ hγ hγD 0 (by norm_num); simpa using this
  have h16 : 16 * D ≤ cTr := by nlinarith only [g2, hΓ, hD]
  have h64 : 64 * D ≤ cTr := by nlinarith only [g2, hΓ, hD]
  have h192 : 192 * Γ * D ≤ cTr := by nlinarith only [g2, hD]
  have hC0 : 0 < C₇ := zero_lt_one.trans_le hC1
  -- (1) `γ'' ≤ min{1, 1/C₇}`
  have hCγ : C₇ * (Γ * γ) ≤ 1 := by
    calc C₇ * (Γ * γ) ≤ CTr * b ^ 7 * (Γ * γ) := mul_le_mul_of_nonneg_right hC (mul_nonneg hΓ hγ)
      _ = Γ * CTr * (γ * b ^ 7) := by ring
      _ ≤ Γ * CTr * D := mul_le_mul_of_nonneg_left hγD (mul_nonneg hΓ hCTr.le)
      _ ≤ 1 := g1
  have h1 : Γ * γ ≤ min 1 (1 / C₇) := by
    refine le_min ?_ ?_
    · exact (mul_le_mul_of_nonneg_left hγle hΓ).trans g1'
    · rw [le_div_iff₀ hC0]; linarith only [hCγ]
  -- (2) `16 b‖𝔟‖ ≤ a₅`
  have hbn : 16 * (b * nb) ≤ a₅ := by
    have h := hfrac (b * nb) 16 (by norm_num) (by
      have e : 16 * (b * nb) * b ^ 3 = 16 * (nb * b ^ 4) := by ring
      rw [e]; linarith only [hlow nb hn hnD 4 (by norm_num), h16])
    linarith only [h]
  -- (3) `‖𝔄‖ ≤ a₅/64`
  have hAb' : nA ≤ b * nb := hAb.trans (mul_le_mul_of_nonneg_right hBT hn)
  have hbn64 : b * nb ≤ a₅ / 64 := hfrac (b * nb) 64 (by norm_num) (by
    have e : 64 * (b * nb) * b ^ 3 = 64 * (nb * b ^ 4) := by ring
    rw [e]; linarith only [hlow nb hn hnD 4 (by norm_num), h64])
  have h3 : nA ≤ a₅ / 64 := hAb'.trans hbn64
  -- (4) `‖𝔣₀‖ ≤ a₅/64`
  have hfb' : nf ≤ 3 * b * (Γ * γ) := hfb.trans (mul_le_mul_of_nonneg_right (by linarith only [hBT])
    (mul_nonneg hΓ hγ))
  have h4 : nf ≤ a₅ / 64 := hfb'.trans (hfrac _ 64 (by norm_num) (by
    have e : 64 * (3 * b * (Γ * γ)) * b ^ 3 = 192 * Γ * (γ * b ^ 4) := by ring
    rw [e]
    calc 192 * Γ * (γ * b ^ 4) ≤ 192 * Γ * D :=
          mul_le_mul_of_nonneg_left (hlow γ hγ hγD 4 (by norm_num)) (by positivity)
      _ ≤ cTr := h192))
  -- the quadratic term
  have hsq : C₇ * nA ^ 2 ≤ CTr * (b ^ 9 * nb ^ 2) := by
    have hA2 : nA ^ 2 ≤ (b * nb) ^ 2 := pow_le_pow_left₀ hA hAb' 2
    calc C₇ * nA ^ 2 ≤ CTr * b ^ 7 * (b * nb) ^ 2 :=
          mul_le_mul hC hA2 (sq_nonneg _) (by positivity)
      _ = CTr * (b ^ 9 * nb ^ 2) := by ring
  have hsq14 : b ^ 12 * nb ^ 2 ≤ D ^ 2 := by
    have h1' : b ^ 12 * nb ^ 2 ≤ b ^ 14 * nb ^ 2 := mul_le_mul_of_nonneg_right (hp 12 14 (by norm_num)) (sq_nonneg _)
    have h2' : b ^ 14 * nb ^ 2 = (nb * b ^ 7) ^ 2 := by ring
    have h3' : (nb * b ^ 7) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hnD 2
    linarith only [h1', h2', h3']
  have hq : C₇ * nA ^ 2 ≤ a₅ / 64 := hsq.trans (hfrac _ 64 (by norm_num) (by
    have e : 64 * (CTr * (b ^ 9 * nb ^ 2)) * b ^ 3 = 64 * CTr * (b ^ 12 * nb ^ 2) := by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left hsq14 (by positivity)).trans g3))
  have hlin : C₇ * (Γ * γ * nA) ≤ nA := by
    have e : C₇ * (Γ * γ * nA) = C₇ * (Γ * γ) * nA := by ring
    rw [e]; exact mul_le_of_le_one_left hA hCγ
  -- (5)
  have h5 : 2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) ≤ a₅ / 16 := by
    rw [mul_add]; linarith only [h4, hlin, h3, hq]
  -- (6)
  have ha0 : 0 < a₅ := lt_of_lt_of_le (div_pos hcTr hb3) ha
  have h6a : 2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) + nA < a₅ / 4 := by linarith only [h5, h3, ha0]
  have hbT : b * (2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) + nA) ≤ 6 * Γ * D + 2 * D + CTr * D ^ 2 := by
    have e1 : b * nf ≤ 3 * Γ * D := by
      calc b * nf ≤ b * (3 * b * (Γ * γ)) := mul_le_mul_of_nonneg_left hfb' hb0.le
        _ = 3 * Γ * (γ * b ^ 2) := by ring
        _ ≤ 3 * Γ * D := mul_le_mul_of_nonneg_left (hlow γ hγ hγD 2 (by norm_num)) (by positivity)
    have e2 : b * nA ≤ D := by
      calc b * nA ≤ b * (b * nb) := mul_le_mul_of_nonneg_left hAb' hb0.le
        _ = nb * b ^ 2 := by ring
        _ ≤ D := hlow nb hn hnD 2 (by norm_num)
    have e3 : b * (C₇ * nA ^ 2) ≤ CTr * D ^ 2 := by
      calc b * (C₇ * nA ^ 2) ≤ b * (CTr * (b ^ 9 * nb ^ 2)) := mul_le_mul_of_nonneg_left hsq hb0.le
        _ = CTr * (b ^ 10 * nb ^ 2) := by ring
        _ ≤ CTr * (b ^ 12 * nb ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hp 10 12 (by norm_num)) (sq_nonneg _)) hCTr.le
        _ ≤ CTr * D ^ 2 := mul_le_mul_of_nonneg_left hsq14 hCTr.le
    have e4 : b * (C₇ * (Γ * γ * nA)) ≤ b * nA := mul_le_mul_of_nonneg_left hlin hb0.le
    have e : b * (2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) + nA) =
        2 * (b * nf) + b * (C₇ * (Γ * γ * nA)) + b * (C₇ * nA ^ 2) + b * nA := by ring
    rw [e]; linarith only [e1, e2, e3, e4]
  have h6b : 2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) + nA < rJ / (32 * L * (1 + BT)) := by
    have hpos : 0 < 32 * L * (1 + BT) := by positivity
    rw [lt_div_iff₀ hpos]
    have hT0 : 0 ≤ 2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) + nA := by positivity
    have h2b : 1 + BT ≤ 2 * b := by linarith only [hb1, hBT]
    calc (2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) + nA) * (32 * L * (1 + BT))
        ≤ (2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) + nA) * (32 * L * (2 * b)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2b (by positivity)) hT0
      _ = 64 * L * (b * (2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) + nA)) := by ring
      _ ≤ 64 * L * (6 * Γ * D + 2 * D + CTr * D ^ 2) := mul_le_mul_of_nonneg_left hbT (by positivity)
      _ < rJ := g5
  -- (7) a force
  have h7 : ∀ x : ℝ, 0 ≤ x → x * b ^ 7 ≤ D → x ≤ a₅ / 64 := fun x hx hxD => hfrac x 64 (by norm_num) (by
    have e : 64 * x * b ^ 3 = 64 * (x * b ^ 3) := by ring
    rw [e]; linarith only [hlow x hx hxD 3 (by norm_num), h64])
  have h9 : C₇ * (Γ * γ * nA + nA ^ 2) ≤ a₅ / 32 := by rw [mul_add]; linarith only [hlin, h3, hq]
  have h10 : ∀ x : ℝ, 0 ≤ x → x * b ^ 7 ≤ D →
      2 * x + C₇ * (Γ * γ * nA + nA ^ 2) + nA < min (a₅ / 4) (rJ / (32 * L * (1 + BT))) := fun x hx hxD => by
    have hx64 := h7 x hx hxD
    refine lt_min (by linarith only [hx64, h9, h3, ha0]) ?_
    have hpos : 0 < 32 * L * (1 + BT) := by positivity
    rw [lt_div_iff₀ hpos]
    have hT0 : 0 ≤ 2 * x + C₇ * (Γ * γ * nA + nA ^ 2) + nA := by positivity
    have h2b : 1 + BT ≤ 2 * b := by linarith only [hb1, hBT]
    have ex : b * x ≤ D := by
      calc b * x = x * b ^ 1 := by ring
        _ ≤ D := hlow x hx hxD 1 (by norm_num)
    have e2 : b * nA ≤ D := by
      calc b * nA ≤ b * (b * nb) := mul_le_mul_of_nonneg_left hAb' hb0.le
        _ = nb * b ^ 2 := by ring
        _ ≤ D := hlow nb hn hnD 2 (by norm_num)
    have e3 : b * (C₇ * nA ^ 2) ≤ CTr * D ^ 2 := by
      calc b * (C₇ * nA ^ 2) ≤ b * (CTr * (b ^ 9 * nb ^ 2)) := mul_le_mul_of_nonneg_left hsq hb0.le
        _ = CTr * (b ^ 10 * nb ^ 2) := by ring
        _ ≤ CTr * (b ^ 12 * nb ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hp 10 12 (by norm_num)) (sq_nonneg _)) hCTr.le
        _ ≤ CTr * D ^ 2 := mul_le_mul_of_nonneg_left hsq14 hCTr.le
    have e4 : b * (C₇ * (Γ * γ * nA)) ≤ b * nA := mul_le_mul_of_nonneg_left hlin hb0.le
    have hbT : b * (2 * x + C₇ * (Γ * γ * nA + nA ^ 2) + nA) ≤ 4 * D + CTr * D ^ 2 := by
      have e : b * (2 * x + C₇ * (Γ * γ * nA + nA ^ 2) + nA) =
          2 * (b * x) + b * (C₇ * (Γ * γ * nA)) + b * (C₇ * nA ^ 2) + b * nA := by ring
      rw [e]; linarith only [ex, e2, e3, e4]
    calc (2 * x + C₇ * (Γ * γ * nA + nA ^ 2) + nA) * (32 * L * (1 + BT))
        ≤ (2 * x + C₇ * (Γ * γ * nA + nA ^ 2) + nA) * (32 * L * (2 * b)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2b (by positivity)) hT0
      _ = 64 * L * (b * (2 * x + C₇ * (Γ * γ * nA + nA ^ 2) + nA)) := by ring
      _ ≤ 64 * L * (4 * D + CTr * D ^ 2) := mul_le_mul_of_nonneg_left hbT (by positivity)
      _ < rJ := g6
  exact ⟨h1, hbn, h3, h4, h5, lt_min h6a h6b, h7, h9, h10⟩

/-- **The number `D₀`** below which `pf_consts` applies. -/
theorem pf_D₀ {Γ cTr CTr rJ L : ℝ} (hΓ : 0 ≤ Γ) (hcTr : 0 < cTr) (hCTr : 0 < CTr) (hrJ : 0 < rJ) (hL : 0 < L) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, 0 ≤ D → D ≤ D₀ →
      Γ * CTr * D ≤ 1 ∧ Γ * D ≤ 1 ∧ 192 * (Γ + 1) * D ≤ cTr ∧ 64 * CTr * D ^ 2 ≤ cTr ∧
        64 * L * (6 * Γ * D + 2 * D + CTr * D ^ 2) < rJ ∧ 64 * L * (4 * D + CTr * D ^ 2) < rJ := by
  set D₀ := min (min (1 / (Γ * CTr + Γ + 1)) (cTr / (192 * (Γ + 1))))
    (min (min 1 (cTr / (64 * CTr))) (rJ / (128 * L * (6 * Γ + 4 + CTr)))) with hD₀
  have hp1 : 0 < Γ * CTr + Γ + 1 := by positivity
  have hp2 : 0 < 192 * (Γ + 1) := by positivity
  have hp3 : 0 < 64 * CTr := by positivity
  have hp4 : 0 < 128 * L * (6 * Γ + 4 + CTr) := by positivity
  refine ⟨D₀, lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min one_pos (by positivity))
    (by positivity)), fun D hD hDD => ?_⟩
  have d1 : D ≤ 1 / (Γ * CTr + Γ + 1) := hDD.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : D ≤ cTr / (192 * (Γ + 1)) := hDD.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : D ≤ 1 := hDD.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have d4 : D ≤ cTr / (64 * CTr) := hDD.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have d5 : D ≤ rJ / (128 * L * (6 * Γ + 4 + CTr)) := hDD.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ hp1] at d1
  rw [le_div_iff₀ hp2] at d2
  rw [le_div_iff₀ hp3] at d4
  rw [le_div_iff₀ hp4] at d5
  have hD2 : D ^ 2 ≤ D := by nlinarith only [hD, d3]
  have hCD : 0 ≤ Γ * CTr * D := by positivity
  have hGD : 0 ≤ Γ * D := by positivity
  refine ⟨by nlinarith only [d1, hGD, hD], by nlinarith only [d1, hCD, hD], by linarith only [d2], ?_, ?_, ?_⟩
  · calc 64 * CTr * D ^ 2 ≤ 64 * CTr * D := mul_le_mul_of_nonneg_left hD2 hp3.le
      _ = D * (64 * CTr) := by ring
      _ ≤ cTr := d4
  · have h1 : 6 * Γ * D + 2 * D + CTr * D ^ 2 ≤ (6 * Γ + 4 + CTr) * D := by
      have := mul_le_mul_of_nonneg_left hD2 hCTr.le
      nlinarith only [this, hD]
    have h2 : 64 * L * (6 * Γ * D + 2 * D + CTr * D ^ 2) ≤ 64 * L * ((6 * Γ + 4 + CTr) * D) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 64 * L * ((6 * Γ + 4 + CTr) * D) = D * (128 * L * (6 * Γ + 4 + CTr)) / 2 := by ring
    rw [h3] at h2
    linarith only [h2, d5, hrJ]
  · have h1 : 4 * D + CTr * D ^ 2 ≤ (6 * Γ + 4 + CTr) * D := by
      have := mul_le_mul_of_nonneg_left hD2 hCTr.le
      nlinarith only [this, hGD]
    have h2 : 64 * L * (4 * D + CTr * D ^ 2) ≤ 64 * L * ((6 * Γ + 4 + CTr) * D) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 64 * L * ((6 * Γ + 4 + CTr) * D) = D * (128 * L * (6 * Γ + 4 + CTr)) / 2 := by ring
    rw [h3] at h2
    linarith only [h2, d5, hrJ]

end WalkFamilies
end CoreLean
