module

public import CoreLean.NC6d

@[expose] public section

/-! # `lem:near-cancellation`, Step 6 (part 5): the terms bounded by `eq:near-cancellation-weighted`

Proof of `lem:near-cancellation`, Step 6: "[...] and `N` on the other edges, bounded by `C(C_Φ/r)²Φ⁰‖ξ‖ε_RRhα`. [...]
In `III_b` and `IV_b` the arguments `B̂` are at most `C(1 + |n|₁)²h²α` at the bonds of `Q` and `2^{10}Rhα` elsewhere,
and `‖sB̂‖_∞ ≤ r`; so `|III_b| ≤ C(C_Φ/r)³Φ⁰‖ξ‖(h⁴α² + ε_R(Rhα)²)` and `|IV_b| ≤ C(C_Φ/r)⁴Φ⁰‖ξ‖(h⁶α³ + ε_R(Rhα)³)`."

At a bond `c` of `Q`, `dλ(c) = Y_ν` (`dl_bond`), so `B̂(c) = N(c) + Δ(c)` and
`‖B̂(c)‖ ≤ 3073(1 + |n|₁)²h²α` (`hatB_bond`, from `N_norm` and `delta_bound`); at every edge `‖B̂(c)‖ ≤ 256Rhα`
(`hatB_norm`), so `‖sB̂‖_∞ ≤ r/16` for `s ∈ [0, 1]`. Then `weighted` with `k = 1, 2, 3` bounds the three terms by
`C(1 + C_Φ/r)⁴Φ⁰‖ζ‖·hα(h^{2+β} + Rε_R)` (`weighted_terms`), using `h³α ≤ h^{2+β}`, `Rhα ≤ 1`, and `R ≥ 1`.
* `tgtNC`, `pow_le_one_add_four`, `dl_bond`, `hatB_bond`, `hatB_sup`, `final_shape`, `weighted_terms`. -/

open Metric Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

universe u v

/-- The per-bond target `hα(h^{2+β} + R(ϑ + e^{−δR/64}))`. -/
def tgtNC (h α β R ϑ δ : ℝ) : ℝ := h * α * (h ^ (2 + β) + R * (ϑ + Real.exp (-δ * R / 64)))

/-- `x^j ≤ (1 + x)⁴` for `0 ≤ x`, `j ≤ 4`. -/
lemma pow_le_one_add_four {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : j ≤ 4) : x ^ j ≤ (1 + x) ^ 4 :=
  (pow_le_pow_left₀ hx (by linarith only) j).trans (pow_le_pow_right₀ (by linarith only [hx]) hj)

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

/-- **`dλ(c) = Y_ν` at a bond `c` of `Q`.** -/
lemma dl_bond (B : V hG Ed) (x : Z4) (c : BondQ q R) :
    ((dl Γ (lamB Γ B x) (Γ.bond c) : gc hG) : Mat) = Bz Γ B x c.1.2 := by
  simp only [dl, Submodule.coe_sub, lamB_coe, Γ.tgt_bond, Γ.src_bond, ← Finset.sum_sub_distrib]
  have e : ∀ κ, (((lpt (c.1.1 + ev c.1.2) κ - x κ : ℝ)) : ℂ) • Bz Γ B x κ -
      (((lpt c.1.1 κ - x κ : ℝ)) : ℂ) • Bz Γ B x κ = if κ = c.1.2 then Bz Γ B x κ else 0 := fun κ => by
    rw [← sub_smul]
    simp only [lpt_apply, Pi.add_apply, Int.cast_add, ev_apply]
    split_ifs with hk
    · push_cast; rw [show ((c.1.1 κ : ℂ) + 1 - x κ - (c.1.1 κ - x κ)) = 1 by ring, one_smul]
    · push_cast; rw [show ((c.1.1 κ : ℂ) + 0 - x κ - (c.1.1 κ - x κ)) = 0 by ring, zero_smul]
  rw [Finset.sum_congr rfl fun κ _ => e κ, Finset.sum_ite_eq']
  simp

/-- **`B̂` at the bonds of `Q`**: `‖B̂(c)‖ ≤ 3073(1 + |n|₁)²h²α`, `n = c₋ − x`. -/
theorem hatB_bond (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (h0 : 0 < h) (h1 : h ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hsmall : 2 ^ 12 * R * (h * α) ≤ 1) {x : Z4} (hx : lpt x ∈ cube q R)
    (c : BondQ q R) :
    ‖gaugeMap Γ (lamB Γ B x) B (Γ.bond c)‖ ≤ 3073 * (h ^ 2 * α) * (1 + n1 (c.1.1 - x)) ^ 2 := by
  have hha : 0 ≤ h * α := mul_nonneg h0.le hα0
  have hn : InCube q (4 * R) (x + (c.1.1 - x), c.1.2) := by rw [add_sub_cancel]; exact c.2
  have hN := N_norm Γ hR hB h0 h1 hα0 hsmall hx hn
  have hΔ := delta_bound Γ hR hB hx hn
  rw [add_sub_cancel] at hN hΔ
  have e : ((gaugeMap Γ (lamB Γ B x) B (Γ.bond c) : gc hG) : Mat) =
      Phi (Bz Γ B x c.1.2) (Lsum (fun κ => Bz Γ B x κ) (c.1.1 - x)) (Bz Γ B c.1.1 c.1.2 - Bz Γ B x c.1.2) +
        (Bz Γ B c.1.1 c.1.2 - Bz Γ B x c.1.2) := by
    rw [← Nfun_bond Γ hR hB hha hsmall hx c, ← B_bond_coe Γ B c, ← dl_bond Γ B x c]
    simp only [Nfun, Pi.add_apply, Pi.sub_apply, Submodule.coe_add, Submodule.coe_sub]
    abel
  rw [← Submodule.norm_coe, e]
  refine (norm_add_le _ _).trans ?_
  have hm := n1_nonneg (c.1.1 - x)
  have a1 : 3072 * (1 + n1 (c.1.1 - x)) ^ 2 * (h ^ 2 * α ^ 2) ≤ 3072 * (h ^ 2 * α) * (1 + n1 (c.1.1 - x)) ^ 2 := by
    have : h ^ 2 * α ^ 2 ≤ h ^ 2 * α := by
      have := mul_le_mul_of_nonneg_left hα1 (mul_nonneg (sq_nonneg h) hα0)
      nlinarith only [this]
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3072 * (1 + n1 (c.1.1 - x)) ^ 2)
    linarith only [this]
  have a2 : n1 (c.1.1 - x) * (h ^ 2 * α) ≤ (h ^ 2 * α) * (1 + n1 (c.1.1 - x)) ^ 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hm]) (mul_nonneg (sq_nonneg h) hα0)
  linarith only [hN, hΔ, a1, a2]

/-- **`‖B̂‖_∞ ≤ 256Rhα`.** -/
theorem hatB_sup [Fintype Ed] (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B)
    (hha : 0 ≤ h * α) (hsmall : 2 ^ 12 * R * (h * α) ≤ 1) {x : Z4} (hx : lpt x ∈ cube q R) :
    ‖gaugeMap Γ (lamB Γ B x) B‖ ≤ 256 * R * (h * α) := by
  refine (pi_norm_le_iff_of_nonneg (by nlinarith only [hR, hha])).2 fun c => ?_
  rw [← Submodule.norm_coe]
  exact (hatB_norm Γ hR hB hha hsmall hx c).2


/-- The final shape of a term: `C₁c^jΦ⁰zQ ≤ 3329³C₁(1 + c)⁴Φ⁰zT` for `Q ≤ KT`, `K ≤ 3329³`, `j ≤ 4`. -/
lemma final_shape {C1 cr Φ0 z Q K T : ℝ} (hC1 : 0 ≤ C1) (hcr : 0 ≤ cr) (hΦ0 : 0 ≤ Φ0) (hz : 0 ≤ z) (hQ : Q ≤ K * T)
    (hK : K ≤ 3329 ^ 3) (hT : 0 ≤ T) {j : ℕ} (hj : j ≤ 4) :
    C1 * cr ^ j * Φ0 * z * Q ≤ C1 * 3329 ^ 3 * (1 + cr) ^ 4 * Φ0 * z * T := by
  have h1 := pow_le_one_add_four hcr hj
  have h2 : Q ≤ 3329 ^ 3 * T := hQ.trans (mul_le_mul_of_nonneg_right hK hT)
  have hQ0 : 0 ≤ 3329 ^ 3 * T := by positivity
  calc C1 * cr ^ j * Φ0 * z * Q ≤ C1 * (1 + cr) ^ 4 * Φ0 * z * (3329 ^ 3 * T) := by
        have a := mul_le_mul_of_nonneg_left h1 hC1
        have b := mul_le_mul_of_nonneg_right a hΦ0
        have c := mul_le_mul_of_nonneg_right b hz
        by_cases hQs : 0 ≤ Q
        · exact mul_le_mul c h2 hQs (by positivity)
        · push Not at hQs
          have d : C1 * cr ^ j * Φ0 * z * Q ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hQs.le
          exact d.trans (by positivity)
    _ = C1 * 3329 ^ 3 * (1 + cr) ^ 4 * Φ0 * z * T := by ring

/-- **The terms bounded by `eq:near-cancellation-weighted`.** -/
theorem weighted_terms {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C > 0, C = weightedC δ * 3329 ^ 3 ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type u} [Fintype Ed]
      [DecidableEq Ed] {Γ : NCGraph q R Ed} {ι : Type v} [Fintype ι] {r CΦ Φ0 ϑ : ℝ} {Xs : ι → Set P}
      {Wf : ι → V hG Ed → ℂ} {Φx : ι → ℝ}, NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx → 2 ≤ R → 0 ≤ CΦ → 0 < r → r ≤ 1 →
      0 ≤ Φ0 → 0 ≤ ϑ → ∀ {h α β : ℝ} {B : V hG Ed}, DataBounds Γ h α β B → 0 < h → h ≤ 1 → 0 ≤ α → α ≤ 1 →
      β ≤ 1 → 2 ^ 12 * R * (h * α) ≤ r → ∀ (b0 : BondQ q R), lpt b0.1.1 ∈ cube q R → ∀ ζ : gc hG,
      ‖iteratedFDeriv ℂ 2 (Wsum Wf) 0 ![Pi.single (Γ.bond b0) ζ, outPart Γ (Nfun Γ B b0.1.1)]‖ ≤
          C * (1 + CΦ / r) ^ 4 * Φ0 * ‖ζ‖ * tgtNC h α β R ϑ δ ∧
        ‖iteratedFDeriv ℂ 3 (Wsum Wf) 0 ![Pi.single (Γ.bond b0) ζ, gaugeMap Γ (lamB Γ B b0.1.1) B,
          gaugeMap Γ (lamB Γ B b0.1.1) B]‖ ≤ C * (1 + CΦ / r) ^ 4 * Φ0 * ‖ζ‖ * tgtNC h α β R ϑ δ ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℂ 4 (Wsum Wf) ((s : ℂ) • gaugeMap Γ (lamB Γ B b0.1.1) B)
          ![Pi.single (Γ.bond b0) ζ, gaugeMap Γ (lamB Γ B b0.1.1) B, gaugeMap Γ (lamB Γ B b0.1.1) B,
            gaugeMap Γ (lamB Γ B b0.1.1) B]‖ ≤ C * (1 + CΦ / r) ^ 4 * Φ0 * ‖ζ‖ * tgtNC h α β R ϑ δ := by
  obtain ⟨C1, hC1, hC1e, hW⟩ := weighted.{u, v} hδ hδ1
  refine ⟨C1 * 3329 ^ 3, by positivity, by rw [hC1e], ?_⟩
  intro N G hG q R Ed _ _ Γ ι _ r CΦ Φ0 ϑ Xs Wf Φx H hR hCΦ hr hr1 hΦ0 hϑ h α β B hB h0 h1 hα0 hα1 hβ1 hsm b0 hb0 ζ
  have hha : 0 ≤ h * α := mul_nonneg h0.le hα0
  have hR1 : 1 ≤ R := by linarith only [hR]
  have hRha : R * (h * α) ≤ 1 / 4096 := by nlinarith only [hsm, hr1]
  have hsm1 : 2 ^ 12 * R * (h * α) ≤ 1 := hsm.trans hr1
  have hcr : 0 ≤ CΦ / r := div_nonneg hCΦ hr.le
  have hε : 0 ≤ ϑ + Real.exp (-δ * R / 64) := add_nonneg hϑ (Real.exp_pos _).le
  have hz := norm_nonneg ζ
  have hβα : 0 ≤ h ^ (2 + β) := Real.rpow_nonneg h0.le _
  have hT : tgtNC h α β R ϑ δ = h * α * h ^ (2 + β) + (ϑ + Real.exp (-δ * R / 64)) * (R * (h * α)) := by
    unfold tgtNC; ring
  have hT0 : 0 ≤ tgtNC h α β R ϑ δ := by
    rw [hT]; exact add_nonneg (mul_nonneg hha hβα) (mul_nonneg hε (by positivity))
  -- the bounds of `B̂`
  set Bh := gaugeMap Γ (lamB Γ B b0.1.1) B with hBh
  have hBin : ∀ c : BondQ q R, ‖Bh (Γ.bond c)‖ ≤ 3073 * (h ^ 2 * α) * (1 + n1 (c.1.1 - b0.1.1)) ^ 2 :=
    fun c => hatB_bond Γ hR hB h0 h1 hα0 hα1 hsm1 hb0 c
  have hBall : ∀ c, ‖Bh c‖ ≤ 256 * R * (h * α) := fun c => by
    rw [← Submodule.norm_coe]; exact (hatB_norm Γ hR hB hha hsm1 hb0 c).2
  have hBsup : ‖Bh‖ ≤ 256 * R * (h * α) := hatB_sup Γ hR hB hha hsm1 hb0
  -- the numbers `f_B = 3073h²α`, `f_o = 256Rhα`
  have hh2 : h ^ 2 * α ≤ R * (h * α) := by
    have a := mul_le_mul_of_nonneg_right h1 hha
    have b := mul_le_mul_of_nonneg_right hR1 hha
    nlinarith only [a, b]
  have hfo : 3073 * (h ^ 2 * α) + 256 * R * (h * α) ≤ 3329 * (R * (h * α)) := by linarith only [hh2]
  have hfo0 : 0 ≤ 3073 * (h ^ 2 * α) + 256 * R * (h * α) := by positivity
  have hRha0 : 0 ≤ R * (h * α) := by positivity
  have hh3 : h ^ 3 ≤ h ^ (2 + β) := h_cube_le h0 h1 hβ1
  have hfB2 : (3073 * (h ^ 2 * α)) * (3073 * (h ^ 2 * α)) ≤ 3329 ^ 2 * (h * α * h ^ (2 + β)) := by
    have e : (3073 * (h ^ 2 * α)) * (3073 * (h ^ 2 * α)) = 3073 ^ 2 * (h * α * (h ^ 3 * α)) := by ring
    have a : h ^ 3 * α ≤ h ^ (2 + β) := (mul_le_of_le_one_right (by positivity) hα1).trans hh3
    have b := mul_le_mul_of_nonneg_left a hha
    rw [e]; nlinarith only [b, mul_nonneg hha hβα]
  have hfB3 : (3073 * (h ^ 2 * α)) * ((3073 * (h ^ 2 * α)) * (3073 * (h ^ 2 * α))) ≤
      3329 ^ 3 * (h * α * h ^ (2 + β)) := by
    have e : (3073 * (h ^ 2 * α)) * ((3073 * (h ^ 2 * α)) * (3073 * (h ^ 2 * α))) =
        3073 ^ 3 * (h * α * (h ^ 3 * (h ^ 2 * α ^ 2))) := by ring
    have a0 : h ^ 2 * α ^ 2 ≤ 1 := by
      have := mul_le_mul (pow_le_one₀ (n := 2) h0.le h1) (pow_le_one₀ (n := 2) hα0 hα1) (by positivity) zero_le_one
      linarith only [this]
    have a : h ^ 3 * (h ^ 2 * α ^ 2) ≤ h ^ (2 + β) :=
      (mul_le_of_le_one_right (by positivity) a0).trans hh3
    have b := mul_le_mul_of_nonneg_left a hha
    rw [e]; nlinarith only [b, mul_nonneg hha hβα]
  have hfs2 : (3073 * (h ^ 2 * α) + 256 * R * (h * α)) * (3073 * (h ^ 2 * α) + 256 * R * (h * α)) ≤
      3329 ^ 2 * (R * (h * α)) := by
    have a := mul_le_mul hfo hfo hfo0 (by positivity)
    have b : 3329 * (R * (h * α)) * (3329 * (R * (h * α))) ≤ 3329 ^ 2 * (R * (h * α)) := by
      have := mul_le_mul_of_nonneg_left (hRha.trans (by norm_num : (1 / 4096 : ℝ) ≤ 1)) hRha0
      nlinarith only [this]
    exact a.trans b
  have hfs3 : (3073 * (h ^ 2 * α) + 256 * R * (h * α)) * ((3073 * (h ^ 2 * α) + 256 * R * (h * α)) *
      (3073 * (h ^ 2 * α) + 256 * R * (h * α))) ≤ 3329 ^ 3 * (R * (h * α)) := by
    have a := mul_le_mul hfo hfs2 (by positivity) (by positivity)
    have b : 3329 * (R * (h * α)) * (3329 ^ 2 * (R * (h * α))) ≤ 3329 ^ 3 * (R * (h * α)) := by
      have := mul_le_mul_of_nonneg_left (hRha.trans (by norm_num : (1 / 4096 : ℝ) ≤ 1)) hRha0
      nlinarith only [this]
    exact a.trans b
  refine ⟨?_, ?_, ?_⟩
  · -- `N^out`, `k = 1`
    have hw := hW H hR hCΦ hr hb0 b0 rfl ζ (k := 1) (by norm_num) (B'' := 0) (by rw [norm_zero]; exact hr.le)
      ![outPart Γ (Nfun Γ B b0.1.1)] ![0] ![328 * R * (h * α)] ![0] (fun i => by fin_cases i; simp)
      (fun i => by fin_cases i; simp; positivity) (fun i => by fin_cases i; simp)
      (fun i c => by fin_cases i; simp [outPart_bond])
      (fun i c hc => by
        fin_cases i
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one, outPart]
        rw [ite_eq_right fun ⟨b, hb⟩ => hc b hb, ← Submodule.norm_coe]
        exact Nfun_out Γ hR hB hha hsm1 hb0 c hc)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_fin_one,
      Finset.prod_singleton, zero_add] at hw
    refine hw.trans (final_shape hC1.le hcr hΦ0 hz (K := 328) ?_ (by norm_num) hT0 (by norm_num))
    rw [hT]
    nlinarith only [mul_nonneg hha hβα, hε, hRha0]
  · -- `III`, `k = 2`
    have hw := hW H hR hCΦ hr hb0 b0 rfl ζ (k := 2) (by norm_num) (B'' := 0) (by rw [norm_zero]; exact hr.le)
      ![Bh, Bh] ![3073 * (h ^ 2 * α), 3073 * (h ^ 2 * α)] ![256 * R * (h * α), 256 * R * (h * α)] ![2, 2]
      (fun i => by fin_cases i <;> simp <;> positivity) (fun i => by fin_cases i <;> simp <;> positivity)
      (fun i => by fin_cases i <;> simp)
      (fun i c => by fin_cases i <;> simpa using hBin c)
      (fun i c _ => by fin_cases i <;> simpa using hBall c)
    simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hw
    refine hw.trans (final_shape hC1.le hcr hΦ0 hz (K := 3329 ^ 2) ?_ (by norm_num) hT0 (by norm_num))
    rw [hT, mul_add]
    have := mul_le_mul_of_nonneg_left hfs2 hε
    linarith only [hfB2, this]
  · -- `IV`, `k = 3`
    intro s hs
    have hsB : ‖(s : ℂ) • Bh‖ ≤ r := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have := mul_le_mul hs.2 hBsup (norm_nonneg _) zero_le_one
      nlinarith only [this, hsm, hRha0]
    have hw := hW H hR hCΦ hr hb0 b0 rfl ζ (k := 3) le_rfl (B'' := (s : ℂ) • Bh) hsB
      ![Bh, Bh, Bh] ![3073 * (h ^ 2 * α), 3073 * (h ^ 2 * α), 3073 * (h ^ 2 * α)]
      ![256 * R * (h * α), 256 * R * (h * α), 256 * R * (h * α)] ![2, 2, 2]
      (fun i => by fin_cases i <;> simp <;> positivity) (fun i => by fin_cases i <;> simp <;> positivity)
      (fun i => by fin_cases i <;> simp)
      (fun i c => by fin_cases i <;> simpa using hBin c)
      (fun i c _ => by fin_cases i <;> simpa using hBall c)
    simp only [Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hw
    refine hw.trans (final_shape hC1.le hcr hΦ0 hz (K := 3329 ^ 3) ?_ le_rfl hT0 le_rfl)
    rw [hT, mul_add]
    have := mul_le_mul_of_nonneg_left hfs3 hε
    linarith only [hfB3, this]

end RetainedNear
end CoreLean

end
