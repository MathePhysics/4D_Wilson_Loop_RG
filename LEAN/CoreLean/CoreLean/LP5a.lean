module

public import CoreLean.Logarithm
public import CoreLean.RetainedHaarDensity
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(v), LP5a: the real change of the data (`lem:derived-real-part`, first step)

At a bond `c` of the layers, `e^{iB(c)}V₀(c) = e^{iB'(c)}V₀'(c)`, both being the average of `𝐔`. With
`R(c) = Ψ(−B'(c), B(c))`: `e^{iR} = V₀'V₀⁻¹`, `‖R‖ ≤ 3ρ`, and `R ∈ 𝔤` (`lem:logarithm`(i), (ii)). For `‖B''‖ ≤ 2ρ`,
`β(B'') = Ψ(B'', R)` has `e^{iβ}V₀ = e^{iB''}V₀'`, `‖β‖ ≤ 8ρ`, `β ∈ 𝔤` for `B'' ∈ 𝔤`, and `β(B') = B`.
* `derived_R`, `derived_beta`, `derived_beta_at`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

lemma norm_exp_sub_one_le_two {x : Mat} (hx : ‖x‖ ≤ 1) : ‖exp x - 1‖ ≤ 2 * ‖x‖ := by
  have h := norm_exp_sub_one_sub_le x hx
  have h2 : ‖x‖ ^ 2 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
  calc ‖exp x - 1‖ = ‖(exp x - 1 - x) + x‖ := by congr 1; abel
    _ ≤ ‖exp x - 1 - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ 2 * ‖x‖ := by linarith

/-- **`R = Ψ(−B', B)`** (see the module documentation). -/
theorem derived_R (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ cR : ℝ, 0 < cR ∧ cR ≤ 1 / 64 ∧ ∀ (V₀ V₀' : GLN) (W B B' : Mat) (ρ : ℝ),
      V₀ ∈ G.carrier → V₀' ∈ G.carrier → exp (Complex.I • B) * (V₀ : Mat) = W →
      exp (Complex.I • B') * (V₀' : Mat) = W → ‖B‖ ≤ ρ → ‖B'‖ ≤ ρ → ρ ≤ cR →
      exp (Complex.I • psi (-B') B) = ((V₀' * V₀⁻¹ : GLN) : Mat) ∧ ‖psi (-B') B‖ ≤ 3 * ρ ∧
        psi (-B') B ∈ G.lie := by
  obtain ⟨-, ⟨rG, hrG0, -, hlog⟩, -, -⟩ := Logarithm.logarithm G hGc
  refine ⟨min (1 / 64) (rG / 8), by positivity, min_le_left _ _, ?_⟩
  intro V₀ V₀' W B B' ρ hV₀ hV₀' hB hB' hBn hB'n hρ
  have hρ64 : ρ ≤ 1 / 64 := hρ.trans (min_le_left _ _)
  have hρr : ρ ≤ rG / 8 := hρ.trans (min_le_right _ _)
  have hl2 := log_two_gt_eighth
  have hsum : ‖-B'‖ + ‖B‖ ≤ 2 * ρ := by rw [norm_neg]; linarith only [hBn, hB'n]
  have hlog2 : ‖-B'‖ + ‖B‖ < Real.log 2 := by linarith only [hsum, hρ64, hl2]
  have hE : exp (Complex.I • psi (-B') B) = ((V₀' * V₀⁻¹ : GLN) : Mat) := by
    rw [exp_I_psi hlog2]
    have h1 : exp (Complex.I • B) = W * ((V₀⁻¹ : GLN) : Mat) := by
      rw [← hB, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    have h2 : exp (Complex.I • -B') * W = (V₀' : Mat) := by
      rw [← hB', ← mul_assoc, smul_neg, BakerCampbellHausdorff.exp_neg_mul_exp ℂ, one_mul]
    rw [h1, ← mul_assoc, h2, Units.val_mul]
  have hR : ‖psi (-B') B‖ ≤ 3 * ρ := by
    have := norm_psi_le_mul (X := -B') (Y := B) (by linarith only [hsum, hρ64])
    linarith only [this, hsum]
  refine ⟨hE, hR, ?_⟩
  have hmem : V₀' * V₀⁻¹ ∈ G.carrier := G.carrier.mul_mem hV₀' (G.carrier.inv_mem hV₀)
  have hx : ‖Complex.I • psi (-B') B‖ ≤ 1 := by rw [CoreLean.norm_I_smul]; linarith only [hR, hρ64]
  have hnear : ‖((V₀' * V₀⁻¹ : GLN) : Mat) - 1‖ ≤ rG := by
    rw [← hE]
    have := norm_exp_sub_one_le_two hx
    rw [CoreLean.norm_I_smul] at this
    linarith only [this, hR, hρr, hrG0]
  obtain ⟨A, hA, -, -, hLog⟩ := hlog _ hmem hnear
  have h3 : LogM (exp (Complex.I • psi (-B') B)) = Complex.I • psi (-B') B :=
    LogM_exp (by rw [CoreLean.norm_I_smul]; linarith only [hR, hρ64, hl2])
  rw [hE, hLog] at h3
  have : psi (-B') B = A := smul_right_injective Mat Complex.I_ne_zero h3.symm
  rw [this]
  exact hA

/-- **`β(B'') = Ψ(B'', R)`** (see the module documentation). -/
theorem derived_beta {R B'' : Mat} {ρ : ℝ} (hR : ‖R‖ ≤ 3 * ρ) (hB'' : ‖B''‖ ≤ 2 * ρ) (hρ : ρ ≤ 1 / 64) :
    exp (Complex.I • psi B'' R) = exp (Complex.I • B'') * exp (Complex.I • R) ∧ ‖psi B'' R‖ ≤ 8 * ρ := by
  have hl2 := log_two_gt_eighth
  have hsum : ‖B''‖ + ‖R‖ ≤ 5 * ρ := by linarith only [hR, hB'']
  refine ⟨exp_I_psi (by linarith only [hsum, hρ, hl2]), ?_⟩
  have := norm_psi_le_mul (X := B'') (Y := R) (by linarith only [hsum, hρ])
  linarith only [this, hsum, hR, norm_nonneg R]

/-- `β(B') = B`. -/
theorem derived_beta_at {B B' R : Mat} {ρ : ℝ} (hBn : ‖B‖ ≤ ρ) (hB'n : ‖B'‖ ≤ ρ) (hR : ‖R‖ ≤ 3 * ρ)
    (hρ : ρ ≤ 1 / 64) (hE : exp (Complex.I • B') * exp (Complex.I • R) = exp (Complex.I • B)) :
    psi B' R = B := by
  have hl2 := log_two_gt_eighth
  obtain ⟨hb, hbn⟩ := derived_beta hR (by linarith only [hB'n, norm_nonneg B'] : ‖B'‖ ≤ 2 * ρ) hρ
  have h1 : LogM (exp (Complex.I • psi B' R)) = Complex.I • psi B' R :=
    LogM_exp (by rw [CoreLean.norm_I_smul]; linarith only [hbn, hρ, hl2])
  have h2 : LogM (exp (Complex.I • B)) = Complex.I • B :=
    LogM_exp (by rw [CoreLean.norm_I_smul]; linarith only [hBn, hρ, hl2])
  rw [hb, hE, h2] at h1
  exact smul_right_injective Mat Complex.I_ne_zero h1.symm

end RetainedSmallField
end CoreLean

end
