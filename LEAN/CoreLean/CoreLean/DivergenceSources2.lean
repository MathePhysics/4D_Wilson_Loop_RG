/-
`lem:divergence-sources` of BALABAN_CORE.tex, the bounds (i)–(iv), in abstract form: the norms of
`eq:divergence-source-norm` are real numbers, and the inequalities of `lem:global-bounds`, `lem:global-holder`
(`eq:global-holder-first`), and the comparison of the weights `eq:neighbour-weights` enter as hypotheses.

* `phi_norm` ((i)): the sup of `φ_μ` costs `2E_L` (the transport doubles it), the transported differences at two
  scales `2E_L` and `16L²E_L` (the holonomies of the plaquettes between the two paths): `‖φ_μ‖ ≤ 20L²E_L‖ψ‖`;
* `GDsK_norm`, `GDpsi_norm` ((ii)): `‖GD^*K‖_ϖ ≤ 3(B_g + B_h(β))‖K‖` (three backward differences in a component) and
  `‖GDψ‖_ϖ ≤ 80L²E_L(B_g + B_h(β))‖ψ‖` (by (i), four components);
* `P_holder`, `Gp_holder` ((iii)): from the second bound of `eq:global-holder-first`, `4E_LB_g`;
* `RD_bounds` ((iv)): `‖ϖD^*A‖ ≤ 8E_L‖A‖`, `‖ϖRD^*A‖ ≤ Λ_R‖A‖` with `Λ_R = 8E_L(1 + B_g)`, and
  `‖ϖλ‖, ‖ϖ∇λ‖ ≤ B_gΛ_R‖A‖`.
-/
module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Basic

@[expose] public section

noncomputable section

namespace CoreLean
namespace DivergenceSources

/-- **(i)**, the constant `20L²E_L`. -/
theorem phi_norm {L EL nψ s h₁ h₂ : ℝ} (hL : 1 ≤ L) (hEL : 0 ≤ EL) (hψ : 0 ≤ nψ) (hs : s ≤ 2 * EL * nψ)
    (h1 : h₁ ≤ 2 * EL * nψ) (h2 : h₂ ≤ 16 * L ^ 2 * EL * nψ) : s + h₁ + h₂ ≤ 20 * L ^ 2 * EL * nψ := by
  have : 4 * EL * nψ ≤ 4 * L ^ 2 * EL * nψ := by
    have h : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    nlinarith [mul_nonneg hEL hψ]
  linarith

/-- **(ii)**, the first bound: `max(3B_g‖K‖, 3B_h‖K‖) ≤ 3(B_g + B_h)‖K‖` for the supremum and the differences. -/
theorem GDsK_norm {Bg Bh nK s d : ℝ} (hBg : 0 ≤ Bg) (hBh : 0 ≤ Bh) (hK : 0 ≤ nK) (hs : s ≤ 3 * Bg * nK)
    (hd : d ≤ 3 * Bh * nK) : max s d ≤ 3 * (Bg + Bh) * nK := by
  refine max_le ?_ ?_ <;> nlinarith [mul_nonneg hBg hK, mul_nonneg hBh hK]

/-- **(ii)**, the second bound: with the four components of `∇^*φ` and `‖φ_μ‖ ≤ 20L²E_L‖ψ‖`. -/
theorem GDpsi_norm {Bg Bh L EL nψ nφ s d : ℝ} (hBg : 0 ≤ Bg) (hBh : 0 ≤ Bh) (hφ : nφ ≤ 20 * L ^ 2 * EL * nψ)
    (hs : s ≤ 4 * Bg * nφ) (hd : d ≤ 4 * Bh * nφ) (hφ0 : 0 ≤ nφ) :
    max s d ≤ 80 * L ^ 2 * EL * (Bg + Bh) * nψ := by
  have e1 : 4 * Bg * nφ ≤ 4 * Bg * (20 * L ^ 2 * EL * nψ) := mul_le_mul_of_nonneg_left hφ (by positivity)
  have e2 : 4 * Bh * nφ ≤ 4 * Bh * (20 * L ^ 2 * EL * nψ) := mul_le_mul_of_nonneg_left hφ (by positivity)
  have hX : 0 ≤ 20 * L ^ 2 * EL * nψ := hφ0.trans hφ
  refine max_le ?_ ?_
  · nlinarith [mul_nonneg hBh hX]
  · nlinarith [mul_nonneg hBg hX]

/-- **(iii)**: `‖f‖_{β,(σ),ϖ} ≤ 2E_L(‖ϖf‖ + ‖ϖ∇f‖)` with both at most `B_g‖ϖf₀‖` gives `4E_LB_g‖ϖf₀‖`; for `Pf` and `G'f`. -/
theorem P_holder {EL Bg n0 nf s d : ℝ} (hEL : 0 ≤ EL) (h : nf ≤ 2 * EL * (s + d)) (hs : s ≤ Bg * n0)
    (hd : d ≤ Bg * n0) : nf ≤ 4 * EL * Bg * n0 := by
  have : 2 * EL * (s + d) ≤ 2 * EL * (Bg * n0 + Bg * n0) := mul_le_mul_of_nonneg_left (add_le_add hs hd) (by positivity)
  linarith

/-- **(iv)**: the bounds of `D^*A`, `RD^*A`, `λ = G'RD^*A`, and `∇λ`. -/
theorem RD_bounds {EL Bg nA nD nPD nRD nl ndl : ℝ} (hEL : 0 ≤ EL) (hBg : 0 ≤ Bg) (hA : 0 ≤ nA)
    (hD : nD ≤ 4 * (2 * EL * nA)) (hPD : nPD ≤ Bg * nD) (hRD : nRD ≤ nD + nPD) (hl : nl ≤ Bg * nRD)
    (hdl : ndl ≤ Bg * nRD) :
    nD ≤ 8 * EL * nA ∧ nRD ≤ 8 * EL * (1 + Bg) * nA ∧ nl ≤ Bg * (8 * EL * (1 + Bg)) * nA ∧
      ndl ≤ Bg * (8 * EL * (1 + Bg)) * nA := by
  have h1 : nD ≤ 8 * EL * nA := by linarith
  have h2 : nRD ≤ 8 * EL * (1 + Bg) * nA := by
    have : Bg * nD ≤ Bg * (8 * EL * nA) := mul_le_mul_of_nonneg_left h1 hBg
    nlinarith
  refine ⟨h1, h2, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h2 hBg; nlinarith
  · have := mul_le_mul_of_nonneg_left h2 hBg; nlinarith

end DivergenceSources
end CoreLean

end
