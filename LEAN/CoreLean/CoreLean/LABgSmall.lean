module

public import CoreLean.LAIII14
public import CoreLean.LABgArith

@[expose] public section

/-! # The numbers of the background clauses of `prop:localised-action`

Real inequalities only: the bound `c_α` of `Mα_b/𝗆`, the bound `ε^f` of the field, the integer `N_t`, and the form of the
bound of `𝐕''` with one constant.
* `exists_Nt`: the least `m` with `L^{−m} ≤ 𝗆` has `L^m ≤ L/𝗆`.
* `exists_alpha`, `exists_eps`: the choice of `c_α` and `ε^f`.
* `rest_const_le`: the four terms of the bound of `𝐕''` are at most `C E₀εM^{p+14}`. -/

open Set Filter Topology
open scoped Classical
open CoreLean.RetainedUnit CoreLean.RetainedUnit

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- The least integer `m` with `L^{−m} ≤ 𝗆`, and `L^m ≤ L/𝗆`. -/
theorem exists_Nt (L : ℕ) (hL : 2 ≤ L) {mm : ℝ} (hmm : 0 < mm) (hmm1 : mm ≤ 1) :
    ∃ Nt : ℕ, IsLeast {m : ℕ | ((L : ℝ) ^ m)⁻¹ ≤ mm} Nt ∧ (L : ℝ) ^ Nt ≤ L / mm := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith only [hL1]
  have hex : ∃ m : ℕ, ((L : ℝ) ^ m)⁻¹ ≤ mm := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt mm⁻¹ hL1
    exact ⟨m, inv_le_of_inv_le₀ hmm hm.le⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩, ?_⟩
  rw [le_div_iff₀ hmm]
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, pow_zero, one_mul]; exact hmm1.trans hL1.le
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have h1 : mm < ((L : ℝ) ^ m)⁻¹ := not_le.1 (Nat.find_min hex (by omega : m < Nat.find hex))
    rw [hm, Nat.succ_eq_add_one, pow_succ]
    have h2 : (L : ℝ) ^ m * mm ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1.le (pow_nonneg hL0.le m)
      rwa [mul_inv_cancel₀ (pow_ne_zero m hL0.ne')] at this
    have h3 := mul_le_mul_of_nonneg_right h2 hL0.le
    linarith only [h3]

private lemma evSmall (X t : ℝ) (ht : 0 < t) : ∀ᶠ c in 𝓝[>] (0 : ℝ), X * c ≤ t :=
  ((show Continuous fun c : ℝ => X * c by fun_prop).continuousAt.eventually_lt (x₀ := 0) continuousAt_const
    (by simpa using ht)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le

/-- **The number `c_α`**: the conditions on `α_b`, if `Mα_b ≤ c_α𝗆`. -/
theorem exists_alpha {c₀ s L₂ Cct C C₁₇ : ℝ} (hc₀ : 0 < c₀) (hs : 0 ≤ s) (hL₂ : 0 ≤ L₂) (hCct : 0 ≤ Cct) (hC : 0 ≤ C)
    (hC₁₇ : 0 ≤ C₁₇) :
    ∃ cα : ℝ, 0 < cα ∧ ∀ M mm αb : ℝ, 1 ≤ M → 0 < mm → mm ≤ 1 → 0 < αb → M * αb ≤ cα * mm →
      M * (αb + αb) ≤ c₀ ∧ s * (L₂ * αb) ≤ 1 / 512 ∧ Cct * (C₁₇ * M * αb) ≤ mm / 4 ∧ C * (C₁₇ * M * αb) ≤ mm / 4 ∧
        αb ≤ 1 := by
  obtain ⟨c, a1, a2, a3, a4, a5, hc⟩ := ((evSmall 2 c₀ hc₀).and ((evSmall (s * L₂) (1 / 512) (by norm_num)).and
    ((evSmall (Cct * C₁₇) (1 / 4) (by norm_num)).and ((evSmall (C * C₁₇) (1 / 4) (by norm_num)).and ((evSmall 1 1 one_pos).and
      self_mem_nhdsWithin))))).exists
  have hc0 : 0 < c := hc
  refine ⟨c, hc0, fun M mm αb hM hmm hmm1 hαb h => ?_⟩
  have h1 : M * αb ≤ c := h.trans (mul_le_of_le_one_right hc0.le hmm1)
  have h2 : αb ≤ M * αb := le_mul_of_one_le_left hαb.le hM
  have h3 : αb ≤ c := h2.trans h1
  have key : ∀ X : ℝ, 0 ≤ X → X * c ≤ 1 / 4 → X * (M * αb) ≤ mm / 4 := fun X hX hc => by
    have e1 := mul_le_mul_of_nonneg_left h hX
    have e2 := mul_le_mul_of_nonneg_right hc hmm.le
    linarith only [e1, e2]
  have t2 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hs hL₂)
  have t3 := key _ (mul_nonneg hCct hC₁₇) a3
  have t4 := key _ (mul_nonneg hC hC₁₇) a4
  exact ⟨by linarith only [h1, a1], by linarith only [t2, a2], by linarith only [t3], by linarith only [t4],
    by linarith only [h3, a5]⟩

/-- **The number `ε^f`**: the conditions on the bound `ε` of the field and on `η₁ = K_ηε`. -/
theorem exists_eps {r K a₇ P c₁₂ Kη c₁₅ Cct C b' L₂ mm : ℝ} (hr : 0 < r) (ha₇ : 0 < a₇) (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hc₁₂ : 0 < c₁₂) (hKη : 0 < Kη) (hc₁₅ : 0 < c₁₅) (hCct : 0 ≤ Cct) (hC : 0 ≤ C) (hb' : 0 ≤ b') (hL₂ : 0 ≤ L₂)
    (hmm : 0 < mm) :
    ∃ εf₀ : ℝ, 0 < εf₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εf₀ →
      ε ≤ r / 2 ∧ K * ε ≤ a₇ ∧ P * ε ≤ c₁₂ ∧ Kη * ε < c₁₅ * mm / 3 ∧ Kη * ε ≤ 1 ∧ Cct * (Kη * ε) ≤ mm / 4 ∧
        C * (Kη * ε) ≤ mm / 4 ∧ b' * (L₂ * (Kη * ε)) ≤ 1 / 512 := by
  obtain ⟨c, a1, a2, a3, a4, a5, a6, a7, a8, hc⟩ := ((evSmall 1 (r / 2) (by positivity)).and ((evSmall K a₇ ha₇).and
    ((evSmall P c₁₂ hc₁₂).and ((evSmall Kη (c₁₅ * mm / 6) (by positivity)).and ((evSmall Kη 1 one_pos).and
    ((evSmall (Cct * Kη) (mm / 4) (by positivity)).and ((evSmall (C * Kη) (mm / 4) (by positivity)).and
    ((evSmall (b' * L₂ * Kη) (1 / 512) (by norm_num)).and self_mem_nhdsWithin)))))))).exists
  refine ⟨c, hc, fun ε hε hle => ?_⟩
  have key : ∀ X t : ℝ, 0 ≤ X → X * c ≤ t → X * ε ≤ t := fun X t hX h => (mul_le_mul_of_nonneg_left hle hX).trans h
  have h4 := key _ _ hKη.le a4
  have h6 := key _ _ (by positivity) a6
  have h7 := key _ _ (by positivity) a7
  have h8 := key _ _ (by positivity) a8
  have h0 : 0 < c₁₅ * mm := by positivity
  exact ⟨by linarith only [hle, a1], key _ _ hK a2, key _ _ hP a3, by linarith only [h4, h0], key _ _ hKη.le a5,
    by linarith only [h6], by linarith only [h7], by linarith only [h8]⟩

/-- **The constant of the bound of `𝐕''`**: the four terms of `localised_action_iii_bg`, with `η₁ = K_ηε`, are at most
`C E₀εM^{p+14}`, with `C` independent of `M`, `E₀`, `ε`, `α_b`, and of the bound `B_β ≤ C_bM^{10}E₀`. -/
theorem rest_const_le {D X₁ X₂ L cζ s b' c₁₅ mm κ κ₁ C C₂₀ c₁₅' δ β Kη Cb : ℝ} (Nt pns : ℕ) (hD : 0 ≤ D) (hX₁ : 0 ≤ X₁)
    (hX₂ : 0 ≤ X₂) (hL : 1 < L) (hcζ : 0 ≤ cζ) (hs : 0 ≤ s) (hb' : 0 ≤ b') (hc₁₅ : 0 < c₁₅) (hmm : 0 < mm) (hC : 0 ≤ C)
    (hC₂₀ : 0 ≤ C₂₀) (hδ : 0 < δ) (hβ : 0 < β) (hκ : 0 ≤ κ - 2 ^ 9 * (6 * Real.log 2 + 1)) (hκ0 : 0 < κ) (hKη : 0 ≤ Kη)
    (hCb : 0 ≤ Cb) :
    ∃ CV : ℝ, 0 ≤ CV ∧ ∀ (mM : ℕ) (E₀ ε η₁ αb Bβ : ℝ), 1 ≤ E₀ → 0 ≤ ε → η₁ = Kη * ε → η₁ ≤ 1 → 0 ≤ αb → αb ≤ 1 →
      Bβ ≤ Cb * (L ^ mM) ^ 10 * E₀ →
      128 * (L ^ mM) ^ 4 * D * ε * Real.exp (16 * κ) +
          (X₁ * (3 * (1 + 3 * cζ) * E₀ / (c₁₅ * mm) * η₁) * (L ^ mM + 1) ^ 4 * (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom *
              (16 * (3 * L ^ 4) * ThetaC Nt κ L) +
            X₂ * (Bβ * (28800 * s * b' * (L ^ 2 * αb + b' * (L ^ 2 * η₁)) * L ^ 2) * η₁) * Real.exp (256 * κ₁) *
              (16 * L ^ (4 * mM) * (((Nt + 3 + 2 : ℕ) : ℝ) * L ^ (4 * (Nt + 3)))) +
            Real.exp (14 ^ 4 * κ₁) * (4 ^ 4 * 5 * L ^ 12 *
              (cubeFc C C₂₀ c₁₅' mm δ L (L ^ mM) β κ E₀ Bβ pns * η₁))) ≤
        CV * E₀ * ε * (L ^ mM) ^ (pns + 14) := by
  have hL0 : 0 < L := by linarith only [hL]
  have hΘ : 0 ≤ ThetaC Nt κ L := by unfold ThetaC; positivity
  have hCd : 0 ≤ Cdom := by unfold Cdom; positivity
  have hCF := cubeFcC_nonneg (c₁₅ := c₁₅') hC hC₂₀ hmm hδ hL hβ hκ hCb
  obtain ⟨d, hd⟩ : ∃ d, d = 128 * D * Real.exp (16 * κ) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = X₁ * (3 * (1 + 3 * cζ) / (c₁₅ * mm)) * (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom *
    (16 * (3 * L ^ 4) * ThetaC Nt κ L) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 28800 * s * b' := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = X₂ * Real.exp (256 * κ₁) * (16 * (((Nt + 3 + 2 : ℕ) : ℝ) * L ^ (4 * (Nt + 3)))) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (14 ^ 4 * κ₁) * (4 ^ 4 * 5 * L ^ 12) := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  refine ⟨d + 16 * a * Kη + Cb * (b * (L ^ 2 + b' * L ^ 2) * L ^ 2 * Kη) * e +
    c * cubeFcC C C₂₀ c₁₅' mm δ L β κ Cb * Kη, by positivity, fun mM E₀ ε η₁ αb Bβ hE₀ hε hη hη1 hαb0 hαb1 hB => ?_⟩
  have hM : 1 ≤ L ^ mM := one_le_pow₀ hL.le
  have h := rest_le (pns := pns) hM hE₀ hε hKη hη hη1 hαb0 hαb1 hB hCb
    (cubeFc_le (pns := pns) (c₁₅ := c₁₅') hC hC₂₀ hmm hδ hL hβ hM hκ (zero_le_one.trans hE₀) hCb hB)
    hd0 ha0 hb0 hb' (sq_nonneg L) he0 hc0
  refine le_trans (le_of_eq ?_) h
  have hp : L ^ (4 * mM) = (L ^ mM) ^ 4 := by rw [← pow_mul, mul_comm]
  rw [hp, hd, ha, hb, he, hc]
  ring

end RetainedSmallField
end CoreLean

end
