/-
`thm:landau-operators`(iii) of BALABAN_CORE.tex, the numbers `C_v(β₀)` (Step 2, `eq:vertex-correction`) and `C₄(β₀)` (Step 4,
`eq:landau-corrections`) written out, in abstract form (the norms are real numbers with the inequalities of the cited
statements as hypotheses). The norm `𝒯(F) ≔ ‖F‖_ϖ + ‖F‖_{β,(-1),ϖ} + ‖∇F‖_{β,(-2),ϖ}` is bounded for the three kinds of
sources:
* `G∇^*φ` by `c₁‖φ‖_{β₀+ε₀,(-2),ϖ}`, `c₁ = B_g + B'_h + B''_h(β₀)` (`eq:global-bounds`, `eq:holder-single`, `eq:holder-second`);
* `Gf` by `c₂‖ϖf‖_{∞,(-3)}`, `c₂ = B_g + 4E_LB_g + B'_h` (`eq:global-bounds`, the second bound of `eq:global-holder-first`,
  `eq:holder-single`).

* `Cv_def`, `vertex_correction` (Step 2): `GV_♯A = GDψ_s + ½Gm̃ + G𝒫^TΔ^{(2)}𝒫A`, with `Dψ_s = ∇^*φ`, `‖φ‖ ≤ 20L²E_L‖ψ_s‖`,
  `‖ψ_s‖ ≤ C_ψΘγ'𝒩`, `‖ϖm̃‖ ≤ 3C_VΘγ'𝒩`, `‖ϖΔ^{(2)}𝒫A‖ ≤ 2B_bE_Q²γ'𝒩`, `G𝒫^Tg = Gg - GDψ_g`,
  `‖ψ_g‖ ≤ (4B'_h + 16E_LB_g²)‖ϖg‖`, `γ' = L³γ`: `𝒯(GV_♯A) ≤ C_vγ𝒩_ϖ(A)` with
  `C_v = L³(20L²E_Lc₁C_ψΘ + (3/2)c₂C_VΘ + 2B_bE_Q²(c₂ + 20L²E_Lc₁(4B'_h + 16E_LB_g²)))`;
* `C4_def`, `landau_corrections` (Step 4): `F₁ = GV_♯(G_♯J)`, `F₂ = GV_♯(G_♯∇^*J)`, with
  `𝒩(G_♯J) ≤ 2(1 + B_gΛ_R)B_g‖ϖJ‖` and `𝒩(G_♯∇^*J) ≤ (C₃ + 2(1 + B_gΛ_R)C_vC₃)‖ϖJ‖`:
  `𝒯(F_i) ≤ C₄γ‖ϖJ‖`, `C₄ = C_v(2(1 + B_gΛ_R)B_g + C₃ + 2(1 + B_gΛ_R)C_vC₃)`.
-/
module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Real.Basic

@[expose] public section

noncomputable section

namespace CoreLean
namespace LandauCorrections

/-- `C_v(β₀)`. -/
def Cv_def (L EL c1 c2 Cψ Θ CV Bb EQ Bph Bg : ℝ) : ℝ :=
  L ^ 3 * (20 * L ^ 2 * EL * c1 * Cψ * Θ + 3 / 2 * c2 * CV * Θ +
    2 * Bb * EQ ^ 2 * (c2 + 20 * L ^ 2 * EL * c1 * (4 * Bph + 16 * EL * Bg ^ 2)))

/-- **Step 2, `eq:vertex-correction`.** -/
theorem vertex_correction {L EL c1 c2 Cψ Θ CV Bb EQ Bph Bg γ nA : ℝ} (hL : 0 ≤ L) (hEL : 0 ≤ EL) (hc1 : 0 ≤ c1)
    (hc2 : 0 ≤ c2) (hγ : 0 ≤ γ) (hnA : 0 ≤ nA)
    {Tψ Tm TP nφ nψ nm nΔ ng nψg TG TGD : ℝ}
    (h1 : Tψ ≤ c1 * nφ) (hφ : nφ ≤ 20 * L ^ 2 * EL * nψ) (hψ : nψ ≤ Cψ * Θ * (L ^ 3 * γ) * nA)
    (h2 : Tm ≤ c2 * nm) (hm : nm ≤ 3 * CV * Θ * (L ^ 3 * γ) * nA)
    (hP : TP ≤ TG + TGD) (hG : TG ≤ c2 * ng) (hGD : TGD ≤ c1 * (20 * L ^ 2 * EL * nψg))
    (hψg : nψg ≤ (4 * Bph + 16 * EL * Bg ^ 2) * ng) (hng : ng ≤ nΔ) (hΔ : nΔ ≤ 2 * Bb * EQ ^ 2 * (L ^ 3 * γ) * nA)
    (hnψg : 0 ≤ nψg) (hng0 : 0 ≤ ng) (hnφ : 0 ≤ nφ) (hnm : 0 ≤ nm) (hnψ : 0 ≤ nψ) (hX : 0 ≤ 4 * Bph + 16 * EL * Bg ^ 2) :
    Tψ + Tm / 2 + TP ≤ Cv_def L EL c1 c2 Cψ Θ CV Bb EQ Bph Bg * γ * nA := by
  unfold Cv_def
  have hk : 0 ≤ 20 * L ^ 2 * EL := by positivity
  have e1 : Tψ ≤ c1 * (20 * L ^ 2 * EL * (Cψ * Θ * (L ^ 3 * γ) * nA)) := by
    have := mul_le_mul_of_nonneg_left hψ hk
    nlinarith [mul_le_mul_of_nonneg_left hφ hc1, mul_le_mul_of_nonneg_left this hc1]
  have e2 : Tm ≤ c2 * (3 * CV * Θ * (L ^ 3 * γ) * nA) := h2.trans (mul_le_mul_of_nonneg_left hm hc2)
  have hng' : ng ≤ 2 * Bb * EQ ^ 2 * (L ^ 3 * γ) * nA := hng.trans hΔ
  have e3 : TP ≤ (c2 + c1 * 20 * L ^ 2 * EL * (4 * Bph + 16 * EL * Bg ^ 2)) * (2 * Bb * EQ ^ 2 * (L ^ 3 * γ) * nA) := by
    have a1 : TG ≤ c2 * (2 * Bb * EQ ^ 2 * (L ^ 3 * γ) * nA) := hG.trans (mul_le_mul_of_nonneg_left hng' hc2)
    have a2 : TGD ≤ c1 * 20 * L ^ 2 * EL * (4 * Bph + 16 * EL * Bg ^ 2) * (2 * Bb * EQ ^ 2 * (L ^ 3 * γ) * nA) := by
      have b1 : nψg ≤ (4 * Bph + 16 * EL * Bg ^ 2) * (2 * Bb * EQ ^ 2 * (L ^ 3 * γ) * nA) :=
        hψg.trans (mul_le_mul_of_nonneg_left hng' hX)
      have b2 := mul_le_mul_of_nonneg_left b1 (mul_nonneg hc1 hk)
      have : TGD ≤ c1 * 20 * L ^ 2 * EL * nψg := by linarith [hGD]
      linarith
    linarith
  have e : L ^ 3 * (20 * L ^ 2 * EL * c1 * Cψ * Θ + 3 / 2 * c2 * CV * Θ +
      2 * Bb * EQ ^ 2 * (c2 + 20 * L ^ 2 * EL * c1 * (4 * Bph + 16 * EL * Bg ^ 2))) * γ * nA =
      c1 * (20 * L ^ 2 * EL * (Cψ * Θ * (L ^ 3 * γ) * nA)) + c2 * (3 * CV * Θ * (L ^ 3 * γ) * nA) / 2 +
      (c2 + c1 * 20 * L ^ 2 * EL * (4 * Bph + 16 * EL * Bg ^ 2)) * (2 * Bb * EQ ^ 2 * (L ^ 3 * γ) * nA) := by ring
  rw [e]
  linarith

/-- `C₄(β₀)`. -/
def C4_def (Cv Bg LR C3 : ℝ) : ℝ := Cv * (2 * (1 + Bg * LR) * Bg + C3 + 2 * (1 + Bg * LR) * Cv * C3)

/-- **Step 4, `eq:landau-corrections`.** -/
theorem landau_corrections {Cv Bg LR C3 γ nJ T1 T2 N1 N2 : ℝ} (hCv : 0 ≤ Cv) (hBg : 0 ≤ Bg) (hLR : 0 ≤ LR)
    (hC3 : 0 ≤ C3) (hγ : 0 ≤ γ) (hnJ : 0 ≤ nJ)
    (h1 : T1 ≤ Cv * γ * N1) (hN1 : N1 ≤ 2 * (1 + Bg * LR) * Bg * nJ)
    (h2 : T2 ≤ Cv * γ * N2) (hN2 : N2 ≤ (C3 + 2 * (1 + Bg * LR) * Cv * C3) * nJ) :
    T1 ≤ C4_def Cv Bg LR C3 * γ * nJ ∧ T2 ≤ C4_def Cv Bg LR C3 * γ * nJ := by
  unfold C4_def
  have hcg : 0 ≤ Cv * γ := mul_nonneg hCv hγ
  have a : 0 ≤ (C3 + 2 * (1 + Bg * LR) * Cv * C3) * nJ := by positivity
  have b : 0 ≤ 2 * (1 + Bg * LR) * Bg * nJ := by positivity
  constructor
  · have := mul_le_mul_of_nonneg_left hN1 hcg
    have e : Cv * (2 * (1 + Bg * LR) * Bg + C3 + 2 * (1 + Bg * LR) * Cv * C3) * γ * nJ =
        Cv * γ * (2 * (1 + Bg * LR) * Bg * nJ) + Cv * γ * ((C3 + 2 * (1 + Bg * LR) * Cv * C3) * nJ) := by ring
    rw [e]; nlinarith [mul_nonneg hcg a]
  · have := mul_le_mul_of_nonneg_left hN2 hcg
    have e : Cv * (2 * (1 + Bg * LR) * Bg + C3 + 2 * (1 + Bg * LR) * Cv * C3) * γ * nJ =
        Cv * γ * (2 * (1 + Bg * LR) * Bg * nJ) + Cv * γ * ((C3 + 2 * (1 + Bg * LR) * Cv * C3) * nJ) := by ring
    rw [e]; nlinarith [mul_nonneg hcg b]

/-- **Step 4, the inputs**: `𝒩(G_♯∇^*J) ≤ (C₃ + 2(1 + B_gΛ_R)C_vC₃)‖ϖJ‖` from `𝒩(A₀) ≤ C₃‖ϖJ‖`,
`‖G_♯∇^*J - A₀‖ ≤ 2C_vγC₃‖ϖJ‖`, `𝒩 ≤ (1 + B_gΛ_R)‖·‖_ϖ`, `γ ≤ 1`. -/
theorem N_GsDJ {Cv Bg LR C3 γ nJ NA0 Nd ndiff N : ℝ} (hγ1 : γ ≤ 1) (hγ : 0 ≤ γ) (hCv : 0 ≤ Cv) (hC3 : 0 ≤ C3)
    (hnJ : 0 ≤ nJ) (hBL : 0 ≤ 1 + Bg * LR)
    (hN : N ≤ NA0 + Nd) (hA0 : NA0 ≤ C3 * nJ) (hNd : Nd ≤ (1 + Bg * LR) * ndiff)
    (hdiff : ndiff ≤ 2 * Cv * γ * C3 * nJ) :
    N ≤ (C3 + 2 * (1 + Bg * LR) * Cv * C3) * nJ := by
  have h1 : 2 * Cv * γ * C3 * nJ ≤ 2 * Cv * C3 * nJ := by
    have : 0 ≤ 2 * Cv * C3 * nJ := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_left (hdiff.trans h1) hBL
  nlinarith

end LandauCorrections
end CoreLean

end
