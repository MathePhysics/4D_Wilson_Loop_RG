/-
`prop:landau-divergence` of BALABAN_CORE.tex, (i) and (iii), the combination of the bounds in its proof, in abstract form
(the norms of the forms are real numbers satisfying the inequalities of `lem:vertex`, `lem:global-bounds`,
`lem:global-holder`, and `lem:divergence-sources`, which enter as hypotheses):

* `vertex_sizes_one`, `vertex_sizes_zero` (`eq:vertex-sizes`): with `p^♯ ≤ E_Lγa^{-3}`, `K^♯, ψ^♯ ≤ E_Lγa^{-2}`,
  `A^♯ ≤ E_Ln a^{-1}`, `(∇A)^♯ ≤ E_Lna^{-2}`, `(RD^*A)^♯ ≤ E_LΛ_Rna^{-2}`, `λ^♯ ≤ E_LB_gΛ_Rn`,
  `(∇λ)^♯ ≤ E_LB_gΛ_Rna^{-1}`, `a₀^{-2}(𝐔(∂p) - id)^♯ ≤ E_La^{-2}`, `a₀ ≤ a` (`n = ϖ^{-1}‖A‖_ϖ`), the weights of
  `eq:vertex-weights` satisfy `a³w₁ ≤ 3Θγn` and `a⁴w₀ ≤ 3Θγn`, `Θ = E_L³(1 + B_g)(1 + Λ_R)`;
* `psi_s_bound`: `‖ψ_s‖ ≤ C_ψΘγ‖A‖`, `C_ψ = (1 + 4E_LB_g)(5 + 6E_LB_gC_V + 6B'_h(β)C_V)`, from `‖[ψ, λ]‖ ≤ 10Θγ‖A‖`,
  `‖Pf‖ ≤ 4E_LB_g‖ϖf‖`, `‖G'k₀‖ ≤ 4E_LB_g‖ϖk₀‖`, `‖G'D^*_μk_μ‖ ≤ B'_h(β)‖ϖk_μ‖`, `R = I - P`, and `eq:vertex-sizes`;
* `Ks_bound` ((iii), `‖K_s‖_{β,(-2),ϖ} ≤ 10Θγ‖A‖`);
* `landau_CK` ((i)): `‖GΔ'_πA‖ ≤ C_𝒦γ‖A‖`, `C_𝒦 = Θ(B_g + B_h(β))(30 + 80L²E_LC_ψ + 2C_V)`.
-/
module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

noncomputable section

namespace CoreLean
namespace LandauConstants

/-- **`eq:vertex-sizes` for `w₁`** (`m̃`, `k_μ`): `a³w₁ ≤ 3Θγn`. -/
theorem vertex_sizes_one {EL Bg LR γ n a a₀ pS KS ψS AS lS dlS : ℝ} (hEL : 1 ≤ EL) (hBg : 0 ≤ Bg) (hLam : 0 ≤ LR)
    (hγ : 0 ≤ γ) (hn : 0 ≤ n) (ha : 0 < a) (ha₀ : 0 ≤ a₀) (ha₀a : a₀ ≤ a)
    (hp : pS ≤ EL * γ * a⁻¹ ^ 3) (hK : KS ≤ EL * γ * a⁻¹ ^ 2) (hψ : ψS ≤ EL * γ * a⁻¹ ^ 2)
    (hA : AS ≤ EL * n * a⁻¹) (hl : lS ≤ EL * Bg * LR * n) (hdl : dlS ≤ EL * Bg * LR * n * a⁻¹)
    (hpS : 0 ≤ pS) (hKS : 0 ≤ KS) (hψS : 0 ≤ ψS) (hAS : 0 ≤ AS) (hlS : 0 ≤ lS) (hdlS : 0 ≤ dlS) :
    a ^ 3 * (pS * (a₀ * AS + lS) + (KS + ψS) * (AS + dlS)) ≤
      3 * (EL ^ 3 * (1 + Bg) * (1 + LR)) * γ * n := by
  have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have h1 : a₀ * AS + lS ≤ EL * (1 + Bg * LR) * n := by
    have : a₀ * AS ≤ EL * n := by
      calc a₀ * AS ≤ a * (EL * n * a⁻¹) := mul_le_mul ha₀a hA hAS ha.le
        _ = EL * n * (a * a⁻¹) := by ring
        _ = EL * n := by rw [hai, mul_one]
    nlinarith
  have h2 : AS + dlS ≤ EL * (1 + Bg * LR) * n * a⁻¹ := by nlinarith
  have hΘ : EL ^ 2 * (1 + Bg * LR) ≤ EL ^ 3 * (1 + Bg) * (1 + LR) := by
    have e1 : 1 + Bg * LR ≤ (1 + Bg) * (1 + LR) := by nlinarith
    have e2 : EL ^ 2 ≤ EL ^ 3 := by nlinarith [pow_le_pow_right₀ hEL (show 2 ≤ 3 by norm_num)]
    calc EL ^ 2 * (1 + Bg * LR) ≤ EL ^ 3 * ((1 + Bg) * (1 + LR)) := mul_le_mul e2 e1 (by positivity) (by positivity)
      _ = _ := by ring
  have hX : 0 ≤ EL * (1 + Bg * LR) * n := by positivity
  calc a ^ 3 * (pS * (a₀ * AS + lS) + (KS + ψS) * (AS + dlS))
      ≤ a ^ 3 * (EL * γ * a⁻¹ ^ 3 * (EL * (1 + Bg * LR) * n) +
          (2 * (EL * γ * a⁻¹ ^ 2)) * (EL * (1 + Bg * LR) * n * a⁻¹)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hp h1 (by positivity) (by positivity))
          (mul_le_mul (by linarith) h2 (by positivity) (by positivity))) (by positivity)
    _ = 3 * (EL ^ 2 * (1 + Bg * LR)) * γ * n * (a * a⁻¹) ^ 3 := by ring
    _ ≤ 3 * (EL ^ 3 * (1 + Bg) * (1 + LR)) * γ * n := by
        rw [hai, one_pow, mul_one]; gcongr

/-- **`eq:vertex-sizes` for `w₀`** (`k₀`): `a⁴w₀ ≤ 3Θγn`. -/
theorem vertex_sizes_zero {EL Bg LR γ n a pS KS ψS AS dAS RS lS dlS FS : ℝ} (hEL : 1 ≤ EL) (hBg : 0 ≤ Bg)
    (hLam : 0 ≤ LR) (hγ : 0 ≤ γ) (hn : 0 ≤ n) (ha : 0 < a)
    (hp : pS ≤ EL * γ * a⁻¹ ^ 3) (hK : KS ≤ EL * γ * a⁻¹ ^ 2) (hψ : ψS ≤ EL * γ * a⁻¹ ^ 2)
    (hA : AS ≤ EL * n * a⁻¹) (hdA : dAS ≤ EL * n * a⁻¹ ^ 2) (hR : RS ≤ EL * LR * n * a⁻¹ ^ 2)
    (hl : lS ≤ EL * Bg * LR * n) (hdl : dlS ≤ EL * Bg * LR * n * a⁻¹) (hF : FS ≤ EL * a⁻¹ ^ 2)
    (hpS : 0 ≤ pS) (hKS : 0 ≤ KS) (hψS : 0 ≤ ψS) (hAS : 0 ≤ AS) (hdAS : 0 ≤ dAS) (hRS : 0 ≤ RS) (hlS : 0 ≤ lS)
    (hdlS : 0 ≤ dlS) (hFS : 0 ≤ FS) :
    a ^ 4 * (pS * (AS + dlS) + (KS + ψS) * (dAS + RS + FS * lS)) ≤
      3 * (EL ^ 3 * (1 + Bg) * (1 + LR)) * γ * n := by
  have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have h1 : AS + dlS ≤ EL * (1 + Bg * LR) * n * a⁻¹ := by nlinarith
  have h2 : dAS + RS + FS * lS ≤ (EL * (1 + LR) + EL ^ 2 * Bg * LR) * n * a⁻¹ ^ 2 := by
    have : FS * lS ≤ EL * a⁻¹ ^ 2 * (EL * Bg * LR * n) := mul_le_mul hF hl hlS (by positivity)
    nlinarith
  have hΘ : EL ^ 2 * (1 + Bg * LR) + 2 * (EL ^ 2 * (1 + LR) + EL ^ 3 * Bg * LR) ≤
      3 * (EL ^ 3 * (1 + Bg) * (1 + LR)) := by
    have e2 : EL ^ 2 ≤ EL ^ 3 := by nlinarith [pow_le_pow_right₀ hEL (show 2 ≤ 3 by norm_num)]
    have e3 : 0 ≤ EL ^ 3 := by positivity
    nlinarith [mul_nonneg hBg hLam, mul_le_mul_of_nonneg_right e2 (by positivity : (0 : ℝ) ≤ 1 + Bg * LR),
      mul_le_mul_of_nonneg_right e2 (by positivity : (0 : ℝ) ≤ 1 + LR), mul_nonneg e3 hBg, mul_nonneg e3 hLam,
      mul_nonneg e3 (mul_nonneg hBg hLam)]
  calc a ^ 4 * (pS * (AS + dlS) + (KS + ψS) * (dAS + RS + FS * lS))
      ≤ a ^ 4 * (EL * γ * a⁻¹ ^ 3 * (EL * (1 + Bg * LR) * n * a⁻¹) +
          (2 * (EL * γ * a⁻¹ ^ 2)) * ((EL * (1 + LR) + EL ^ 2 * Bg * LR) * n * a⁻¹ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hp h1 (by positivity) (by positivity))
          (mul_le_mul (by linarith) h2 (by positivity) (by positivity))) (by positivity)
    _ = (EL ^ 2 * (1 + Bg * LR) + 2 * (EL ^ 2 * (1 + LR) + EL ^ 3 * Bg * LR)) * γ * n * (a * a⁻¹) ^ 4 := by ring
    _ ≤ 3 * (EL ^ 3 * (1 + Bg) * (1 + LR)) * γ * n := by
        rw [hai, one_pow, mul_one]; gcongr

/-- **The bound of `ψ_s`.** -/
theorem psi_s_bound {EL Bg Bph CV Θγ nA w Pw Gk0 GDk Rk psi : ℝ} (hEL : 0 ≤ EL) (hBg : 0 ≤ Bg) (hBph : 0 ≤ Bph)
    (hCV : 0 ≤ CV) (hΘ : 0 ≤ Θγ) (hn : 0 ≤ nA)
    (hw : w ≤ 10 * Θγ * nA) (hPw : Pw ≤ 4 * EL * Bg * w)
    (hGk0 : Gk0 ≤ 4 * EL * Bg * (3 * CV * Θγ * nA)) (hGDk : GDk ≤ 4 * (Bph * (3 * CV * Θγ * nA)))
    (hRk : Rk ≤ (1 + 4 * EL * Bg) * (Gk0 + GDk))
    (hpsi : psi ≤ w / 2 + Pw / 2 + Rk / 2) (hw0 : 0 ≤ w) :
    psi ≤ (1 + 4 * EL * Bg) * (5 + 6 * EL * Bg * CV + 6 * Bph * CV) * Θγ * nA := by
  have hX : 0 ≤ 4 * EL * Bg := by positivity
  have h1 : Pw ≤ 4 * EL * Bg * (10 * Θγ * nA) := hPw.trans (mul_le_mul_of_nonneg_left hw hX)
  have h2 : Rk ≤ (1 + 4 * EL * Bg) * (12 * EL * Bg * CV * Θγ * nA + 12 * Bph * CV * Θγ * nA) := by
    refine hRk.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg hX hΘ) hn]

/-- **(i)**: `‖GΔ'_πA‖ ≤ C_𝒦γ‖A‖`. -/
theorem landau_CK {Bg Bh L EL Cψ CV Θ γ nA KsN psN mtN t1 t2 t3 : ℝ} (hBg : 0 ≤ Bg) (hBh : 0 ≤ Bh) (hCV : 0 ≤ CV)
    (hΘγn : 0 ≤ Θ * γ * nA) (hL : 0 ≤ L) (hEL : 0 ≤ EL) (hCψ : 0 ≤ Cψ)
    (hKs : KsN ≤ 10 * Θ * γ * nA) (hps : psN ≤ Cψ * Θ * γ * nA) (hmt : mtN ≤ 3 * CV * Θ * γ * nA)
    (h1 : t1 ≤ 3 * (Bg + Bh) * KsN) (h2 : t2 ≤ 80 * L ^ 2 * EL * (Bg + Bh) * psN) (h3 : t3 ≤ Bg * mtN)
    (hKs0 : 0 ≤ KsN) (hps0 : 0 ≤ psN) (hmt0 : 0 ≤ mtN) :
    t1 + t2 + t3 / 2 ≤ Θ * (Bg + Bh) * (30 + 80 * L ^ 2 * EL * Cψ + 2 * CV) * γ * nA := by
  have hB : 0 ≤ Bg + Bh := by linarith
  have e1 : t1 ≤ 30 * (Bg + Bh) * (Θ * γ * nA) := by nlinarith
  have e2 : t2 ≤ 80 * L ^ 2 * EL * (Bg + Bh) * Cψ * (Θ * γ * nA) := by
    have : 0 ≤ 80 * L ^ 2 * EL * (Bg + Bh) := by positivity
    nlinarith
  have e3 : t3 / 2 ≤ 2 * CV * (Bg + Bh) * (Θ * γ * nA) := by
    have : Bg * mtN ≤ Bg * (3 * CV * Θ * γ * nA) := mul_le_mul_of_nonneg_left hmt hBg
    nlinarith [mul_nonneg (mul_nonneg hCV hBh) hΘγn, mul_nonneg (mul_nonneg hCV hBg) hΘγn]
  nlinarith

/-- **The bound of `K_s = i[K, λ]`** ((iii)): its supremum `2kl` and the transported differences `4hl + 4k(a‖∇λ‖)`, in the
units `a^{-2}`, are at most `10Θγn`. -/
theorem Ks_bound {EL Bg LR γ n a k h l adl : ℝ} (hEL : 1 ≤ EL) (hBg : 0 ≤ Bg) (hLR : 0 ≤ LR) (hγ : 0 ≤ γ) (hn : 0 ≤ n)
    (ha : 0 < a) (hk : k ≤ EL * γ * a⁻¹ ^ 2) (hh : h ≤ EL * γ * a⁻¹ ^ 2) (hl : l ≤ EL * Bg * LR * n)
    (hadl : adl ≤ EL * Bg * LR * n) (hk0 : 0 ≤ k) (hh0 : 0 ≤ h) (hl0 : 0 ≤ l) (hadl0 : 0 ≤ adl) :
    2 * k * l + (4 * h * l + 4 * k * adl) ≤ 10 * (EL ^ 3 * (1 + Bg) * (1 + LR)) * γ * n * a⁻¹ ^ 2 := by
  have hX : 0 ≤ EL * γ * a⁻¹ ^ 2 := by positivity
  have h1 : 2 * k * l + (4 * h * l + 4 * k * adl) ≤ 10 * (EL * γ * a⁻¹ ^ 2) * (EL * Bg * LR * n) := by
    have e1 : k * l ≤ (EL * γ * a⁻¹ ^ 2) * (EL * Bg * LR * n) := mul_le_mul hk hl hl0 hX
    have e2 : h * l ≤ (EL * γ * a⁻¹ ^ 2) * (EL * Bg * LR * n) := mul_le_mul hh hl hl0 hX
    have e3 : k * adl ≤ (EL * γ * a⁻¹ ^ 2) * (EL * Bg * LR * n) := mul_le_mul hk hadl hadl0 hX
    nlinarith
  have hΘ : EL ^ 2 * (Bg * LR) ≤ EL ^ 3 * (1 + Bg) * (1 + LR) := by
    have e1 : Bg * LR ≤ (1 + Bg) * (1 + LR) := by nlinarith
    have e2 : EL ^ 2 ≤ EL ^ 3 := by nlinarith [pow_le_pow_right₀ hEL (show 2 ≤ 3 by norm_num)]
    calc EL ^ 2 * (Bg * LR) ≤ EL ^ 3 * ((1 + Bg) * (1 + LR)) := mul_le_mul e2 e1 (by positivity) (by positivity)
      _ = _ := by ring
  have e : 10 * (EL * γ * a⁻¹ ^ 2) * (EL * Bg * LR * n) = 10 * (EL ^ 2 * (Bg * LR)) * γ * n * a⁻¹ ^ 2 := by ring
  rw [e] at h1
  refine h1.trans ?_
  gcongr

end LandauConstants
end CoreLean

end
