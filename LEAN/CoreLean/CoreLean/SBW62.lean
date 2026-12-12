import CoreLean.SBW61
import CoreLean.WalkAS2

/-! # `lem:scalar-block-inverse-walks`: the constants depend on `L` only, and `θ_C → 0` as `M_w → ∞`

BALABAN_CORE.tex, `lem:scalar-block-inverse-walks` (l. 9925): "`c₁N''θ_C ≤ ½`, which holds for `M_w` larger than a number
which depends on `L` and `G` only". The constants of the terms of one cube depend on the sequence through `L` and through
`a₀` and `M_w = L^{m_M}`: the rate `θ_C` and the rate `η` of the block remainder through `L` only (`thetaC_congrL`,
`dBR_congrL`); `a₀` cancels, `K_C a₀⁴ = 2/ξ` (`KcC_a0`); the constant of `ℰ_□` is a number depending on `L` divided by `M_w`
(`ecommConst_mul_congr`, the factor `M_w^{-1}` of the core's `2^{10}c_Σ²L⁷C_hB_sf³δ^{-1}M_w^{-1}`); and those of `𝒵_□`,
`𝒵'_□` carry `e^{-θ(M_w/L³ - 2)/4}` (the core's `e^{-δM_w/(8L³)}`), at most a number depending on `L` divided by `M_w`
(`zConst_le`, `z2Const_le`, from `e^{-y} ≤ 1/y`).
* `thetaC_congrL`, `dBR_congrL`, `KcC_a0`, `exp_neg_le_inv`, `exp_shift_le`, `zConst_le`, `z2Const_le`,
  `ecommConst_mul_congr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

/-- **`θ_C` depends on the sequence through `L` only.** -/
lemma thetaC_congrL {S T : SeqDom} (h : S.L = T.L) (N : ℕ) : thetaC S N = thetaC T N := by
  have hc (V : SeqDom) : V.toContSeq.L = V.L := rfl
  simp only [thetaC, dsf0, kappaB, CG2, Cv, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1, hc]
  rw [h]

/-- **The rate `η` of the block remainder depends on the sequence through `L` only.** -/
lemma dBR_congrL {S T : SeqDom} (h : S.L = T.L) (N : ℕ) : dirichletBlockRate S N = dirichletBlockRate T N := by
  unfold dirichletBlockRate
  rw [thetaC_congrL h]

/-- **`K_C a₀⁴ = 2/ξ`.** -/
lemma KcC_a0 (S : SeqDom) (N : ℕ) : KcC S N * SequenceAverages.a0 S ^ 4 = 2 / xiC N := by
  have ha := (SequenceAverages.a0_pos S).ne'
  unfold KcC
  field_simp

/-- `e^{-y} ≤ 1/y` for `y > 0`. -/
lemma exp_neg_le_inv {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])

/-- `e^{-θ(X/L³ - 2)/4} ≤ e^{θ/2}·4L³/(θX)` for `θ, X, L > 0`. -/
lemma exp_shift_le {θ X L : ℝ} (hθ : 0 < θ) (hX : 0 < X) (hL : 0 < L) :
    Real.exp (-(θ / 2 / 2 * (X / L ^ 3 - 2))) ≤ Real.exp (θ / 2) * (4 * L ^ 3 / θ) / X := by
  have hL3 : 0 < L ^ 3 := by positivity
  have hy : 0 < θ / 2 / 2 * (X / L ^ 3) := by positivity
  have e1 : -(θ / 2 / 2 * (X / L ^ 3 - 2)) = θ / 2 + -(θ / 2 / 2 * (X / L ^ 3)) := by ring
  have e2 : 1 / (θ / 2 / 2 * (X / L ^ 3)) = (4 * L ^ 3 / θ) / X := by
    field_simp
    ring
  rw [e1, Real.exp_add, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← e2]
  exact exp_neg_le_inv hy

/-- **The constant of `𝒵_□` is at most a number depending on `L` divided by `M_w`.** -/
lemma zConst_le (S : SeqDom) {Cl bE c θ : ℝ} (hCl : 0 ≤ Cl) (hbE : 0 ≤ bE) (hc : 0 ≤ c) (hθ : 0 < θ) :
    zConst S Cl bE c θ ≤ 32 * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c * Real.exp (6 * (θ / 2))) *
      (S.L : ℝ) ^ 8 * (Real.exp (θ / 2) * (4 * (S.L : ℝ) ^ 3 / θ)) / (S.L : ℝ) ^ S.mM := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hX : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hA : 0 ≤ 32 * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c * Real.exp (6 * (θ / 2))) := by positivity
  have h := exp_shift_le hθ hX hL
  unfold zConst
  calc 32 * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c * Real.exp (6 * (θ / 2))) *
        Real.exp (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) * (S.L : ℝ) ^ 8
      ≤ 32 * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c * Real.exp (6 * (θ / 2))) *
        (Real.exp (θ / 2) * (4 * (S.L : ℝ) ^ 3 / θ) / (S.L : ℝ) ^ S.mM) * (S.L : ℝ) ^ 8 := by
        gcongr
    _ = _ := by ring

/-- **The constant of `𝒵'_□` is at most a number depending on `L` divided by `M_w`.** -/
lemma z2Const_le (S : SeqDom) {Cl bE c cT Bl θ : ℝ} (hCl : 0 ≤ Cl) (hbE : 0 ≤ bE) (hc : 0 ≤ c) (hcT : 0 ≤ cT)
    (hBl : 0 ≤ Bl) (hθ : 0 < θ) :
    z2Const S Cl bE c cT Bl θ ≤ 32 * (Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) * cT *
      Real.exp (6 * (θ / 2))) * (S.L : ℝ) ^ 8 * (Real.exp (θ / 2) * (4 * (S.L : ℝ) ^ 3 / θ)) / (S.L : ℝ) ^ S.mM := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hX : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have h := exp_shift_le hθ hX hL
  unfold z2Const
  calc 32 * (Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) * cT * Real.exp (6 * (θ / 2))) *
        Real.exp (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) * (S.L : ℝ) ^ 8
      ≤ 32 * (Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) * cT * Real.exp (6 * (θ / 2))) *
        (Real.exp (θ / 2) * (4 * (S.L : ℝ) ^ 3 / θ) / (S.L : ℝ) ^ S.mM) * (S.L : ℝ) ^ 8 := by
        gcongr
    _ = _ := by ring

/-- **`M_w` times the constant of `ℰ_□` depends on the sequence through `L` only**: `a₀` cancels, and the factor
`1/M_w` of the Lipschitz bound of `h_□` cancels `M_w`. -/
lemma ecommConst_mul_congr {S T : SeqDom} (h : S.L = T.L) (N : ℕ) (C₁ : ℝ) :
    ecommConst S N C₁ * (S.L : ℝ) ^ S.mM = ecommConst T N C₁ * (T.L : ℝ) ^ T.mM := by
  have haS := (SequenceAverages.a0_pos S).ne'
  have haT := (SequenceAverages.a0_pos T).ne'
  have hLS : (S.L : ℝ) ^ S.mM ≠ 0 := pow_ne_zero _ (by exact_mod_cast S.Lpos.ne')
  have hLT : (T.L : ℝ) ^ T.mM ≠ 0 := pow_ne_zero _ (by exact_mod_cast T.Lpos.ne')
  simp only [ecommConst, KcC]
  rw [dBR_congrL h, c1_congrL h, dsf0_congr h, scalarValueCoeff_congr h]
  have hd : dsf0 T ≠ 0 := (dsf0_pos T).ne'
  field_simp
  rw [h]
  ring

end WalkFamilies
end CoreLean

end
