/-
`prop:pair-operators` of BALABAN_CORE.tex, the combinations of the bounds in its proof, in abstract form (the inequalities of
`lem:global-bounds`, `lem:global-holder`, `lem:divergence-sources`, `prop:landau-divergence`, `lem:average-weighted`, and
`lem:average-kernels` enter as hypotheses):

* `CP_bound` ("`‖G𝒫^Tg‖_ϖ ≤ C_𝒫‖ϖg‖_{∞,(-3)}`"): `G𝒫^Tg = Gg - GDψ`, `ψ = RG'D^*g`, with
  `C_𝒫 = B_g + 80L²E_L(B_g + B_h(½))(4B'_h(½) + 16E_LB_g²)`;
* `pair_series_small` ("For `(C_𝒦 + C₂)γ ≤ ½` the operators … have norms of at most `½`"): with
  `‖GΔ'_πA‖ ≤ C_𝒦γ‖A‖`, `‖GΔ^{(2)}_πA‖ ≤ C_𝒫C_Δ^{(2)}E_Q²(1 + B_gΛ_R)γ‖A‖`, and
  `C₂ = (B_g + C_𝒫(1 + B_gΛ_R))C_Δ^{(2)}E_Q²`, the sum is at most `½‖A‖`;
* `pair_correction` (the second bound of `eq:pair-propagators`): `‖(G_♯ - G)f‖ ≤ 2(C_𝒦 + C₂)γB_g‖ϖf‖` from the
  correction by the series (`series_correction`) and `‖Gf‖ ≤ B_g‖ϖf‖`;
* `delta2_count` ((iv)): the at most sixteen bonds `c` with `b ∈ 𝖡_c`, each contributing `2C_QC_mγa₀⁴a_c^{-2}`, with
  `a_c ≥ a_{j(b)}`, give `32C_QC_mγa₀⁴a_{j(b)}^{-2}`.
-/
module

public import CoreLean.LandauBounds

@[expose] public section

noncomputable section

namespace CoreLean
namespace PairOperators2

/-- **The constant `C_𝒫`.** -/
theorem CP_bound {Bg Bh Bph L EL ng nG nGD nψ : ℝ} (hBg : 0 ≤ Bg) (hBh : 0 ≤ Bh) (hEL : 0 ≤ EL) (hg : 0 ≤ ng)
    (h1 : nG ≤ Bg * ng) (h2 : nGD ≤ 80 * L ^ 2 * EL * (Bg + Bh) * nψ)
    (hψ : nψ ≤ (4 * Bph + 16 * EL * Bg ^ 2) * ng) (hψ0 : 0 ≤ nψ) :
    nG + nGD ≤ (Bg + 80 * L ^ 2 * EL * (Bg + Bh) * (4 * Bph + 16 * EL * Bg ^ 2)) * ng := by
  have hX : 0 ≤ 80 * L ^ 2 * EL * (Bg + Bh) := by positivity
  have := mul_le_mul_of_nonneg_left hψ hX
  nlinarith

/-- **The smallness of `G(Δ'_π + Δ^{(2)}_π)`.** -/
theorem pair_series_small {CK CP CD EQ Bg LR γ nA t1 t2 : ℝ} (hγ : 0 ≤ γ) (hnA : 0 ≤ nA) (hBg : 0 ≤ Bg)
    (hCD : 0 ≤ CD) (hEQ : 0 ≤ EQ) (hLR : 0 ≤ LR)
    (h1 : t1 ≤ CK * γ * nA) (h2 : t2 ≤ CP * CD * EQ ^ 2 * (1 + Bg * LR) * γ * nA)
    (hsmall : (CK + (Bg + CP * (1 + Bg * LR)) * CD * EQ ^ 2) * γ ≤ 1 / 2) :
    t1 + t2 ≤ 1 / 2 * nA := by
  have hX : 0 ≤ Bg * CD * EQ ^ 2 * γ * nA := by positivity
  have e : (CK + (Bg + CP * (1 + Bg * LR)) * CD * EQ ^ 2) * γ * nA =
      CK * γ * nA + CP * CD * EQ ^ 2 * (1 + Bg * LR) * γ * nA + Bg * CD * EQ ^ 2 * γ * nA := by ring
  have := mul_le_mul_of_nonneg_right hsmall hnA
  nlinarith

/-- **The correction `G_♯ - G`.** -/
theorem pair_correction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (K : V →L[ℂ] V)
    {c : ℝ} (hK : ‖K‖ ≤ c) (hc : c ≤ 1 / 2) (y : V) {Bg m : ℝ} (hy : ‖y‖ ≤ Bg * m) :
    ‖∑' n : ℕ, (K ^ (n + 1)) y‖ ≤ 2 * c * (Bg * m) := by
  refine (LandauBounds.series_correction K (hK.trans hc) y).trans ?_
  have : ‖K y‖ ≤ c * ‖y‖ := (K.le_opNorm y).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hK
  nlinarith [norm_nonneg y, norm_nonneg (K y)]

/-- **The count of `(iv)`.** -/
theorem delta2_count {ι : Type*} (s : Finset ι) (ac : ι → ℝ) {aj CQ Cm γ a0 : ℝ} (haj : 0 < aj)
    (hac : ∀ c ∈ s, aj ≤ ac c) (hs : s.card ≤ 16) (hCQ : 0 ≤ CQ) (hCm : 0 ≤ Cm) (hγ : 0 ≤ γ) :
    ∑ c ∈ s, 2 * CQ * Cm * γ * a0 ^ 4 * (ac c)⁻¹ ^ 2 ≤ 32 * CQ * Cm * γ * a0 ^ 4 * aj⁻¹ ^ 2 := by
  have hX : 0 ≤ 2 * CQ * Cm * γ * a0 ^ 4 := by positivity
  have h1 : ∀ c ∈ s, 2 * CQ * Cm * γ * a0 ^ 4 * (ac c)⁻¹ ^ 2 ≤ 2 * CQ * Cm * γ * a0 ^ 4 * aj⁻¹ ^ 2 := fun c hc => by
    refine mul_le_mul_of_nonneg_left ?_ hX
    have : (ac c)⁻¹ ≤ aj⁻¹ := inv_anti₀ haj (hac c hc)
    exact pow_le_pow_left₀ (inv_nonneg.2 (haj.le.trans (hac c hc))) this 2
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (s.card : ℝ) ≤ 16 := by exact_mod_cast hs
  have h0 : 0 ≤ 2 * CQ * Cm * γ * a0 ^ 4 * aj⁻¹ ^ 2 := by positivity
  nlinarith

end PairOperators2
end CoreLean

end
