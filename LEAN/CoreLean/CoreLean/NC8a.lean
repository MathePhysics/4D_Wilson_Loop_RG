module

public import CoreLean.NC7d

@[expose] public section

/-! # `lem:near-cancellation`, the assembly (part 1): the sum over the bonds and the arithmetic

Proof of `lem:near-cancellation`: "With `eq:near-cancellation-bonds`, `D𝔚(B)[δB] = Σ_bD𝔚(B)[δB(b)1_b]`, and
`h^{2+2β} ≤ h^{2+β}`, this proves `eq:near-cancellation`."

`D𝔚(B)[δB] − D²𝔚(0)[δB, B] = Σ_{μ,y}(D𝔚(B)[δB(b)1_b] − D²𝔚(0)[δB(b)1_b, B])` over the bonds `b = ⟨y, y + e_μ⟩` of `Q`
(`first_order_split`), and the arithmetic which collects the three bounds, Step 6 summed over the bonds, `T`, and the
errors of the kernel, into `eq:near-cancellation` (`final_arith`), with `(2R + 5)⁴ ≤ 625R⁴` (`R ≥ 2`),
`h^{2+β} ≤ h²`, `e^{−δR/2} ≤ e^{−δR/64}`, and `ϑ, e^{−δR/64} ≤ R(ϑ + e^{−δR/64})`.
* `first_order_split`, `final_arith`. -/

open Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

/-- **The arithmetic of the assembly.** -/
lemma final_arith {S6 Tt Et Cb P0 A R h α α' g E ϑ e64 ee ed m1 m2 qq : ℝ} (hR : 2 ≤ R) (h0 : 0 < h) (h1 : h ≤ 1)
    (hα0 : 0 ≤ α) (hα'0 : 0 ≤ α') (hg0 : 0 ≤ g) (hgh : g ≤ h ^ 2) (hϑ : 0 ≤ ϑ) (hE : E = ϑ + e64) (hee0 : 0 ≤ ee)
    (hee : ee ≤ e64) (hed : 0 ≤ ed) (hA : 0 ≤ A) (hAP : A ≤ P0) (hCb : 0 ≤ Cb) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (hqq : 0 ≤ qq)
    (hS6 : S6 ≤ 4 * (2 * R + 5) ^ 4 * (Cb * P0 * (h * α') * (h * α * (g + R * E))))
    (hT : Tt ≤ 16 * (256 * (qq * A) * (2 * R + 5) ^ 4 * (g * α') * (g * α * m2 + 4 * (h * α) * (ed * ee) * m1)))
    (hEt : Et ≤ 16 * ((2 * R + 5) ^ 4 * (ϑ * A) * (h * α') * (h * α) * m2)) :
    S6 + Tt + Et ≤ (2500 * Cb + 16 * 256 * qq * 625 * (m2 + 4 * ed * m1) + 10000 * m2) *
      (P0 * R ^ 4 * h ^ 2 * α * α' * (g + R * E)) := by
  have hR1 : 1 ≤ R := by linarith only [hR]
  have hR0 : 0 ≤ R := by linarith only [hR]
  have he64 : 0 ≤ e64 := hee0.trans hee
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hP0 : 0 ≤ P0 := hA.trans hAP
  have hc : (2 * R + 5) ^ 4 ≤ 625 * R ^ 4 := by
    have : 2 * R + 5 ≤ 5 * R := by linarith only [hR]
    have := pow_le_pow_left₀ (by positivity) this 4
    linarith only [this, show (5 * R) ^ 4 = 625 * R ^ 4 by ring]
  have hc0 : 0 ≤ (2 * R + 5) ^ 4 := by positivity
  obtain ⟨X, hX⟩ : ∃ X, X = h ^ 2 * α * α' := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨Gt, hGt⟩ : ∃ Gt, Gt = g + R * E := ⟨_, rfl⟩
  have hGt0 : 0 ≤ Gt := by rw [hGt]; positivity
  have hRE : R * E ≤ Gt := by rw [hGt]; linarith only [hg0]
  have hg1 : g ≤ Gt := by rw [hGt]; nlinarith only [hR0, hE0]
  have hϑE : ϑ ≤ R * E := by
    have := mul_le_mul hR1 (show ϑ ≤ E by rw [hE]; linarith only [he64]) hϑ hR0
    linarith only [this]
  have heeE : ee ≤ R * E := by
    have := mul_le_mul hR1 (show ee ≤ E by rw [hE]; linarith only [hee, hϑ]) hee0 hR0
    linarith only [this]
  rw [show P0 * R ^ 4 * h ^ 2 * α * α' * (g + R * E) = P0 * R ^ 4 * X * Gt by rw [hX, hGt]; ring]
  have hPR : 0 ≤ P0 * R ^ 4 := by positivity
  -- Step 6, summed over the bonds
  have k1 : S6 ≤ 2500 * Cb * (P0 * R ^ 4 * X * Gt) := by
    have e : 4 * (2 * R + 5) ^ 4 * (Cb * P0 * (h * α') * (h * α * (g + R * E))) =
        4 * Cb * P0 * (2 * R + 5) ^ 4 * (X * Gt) := by rw [hX, hGt]; ring
    have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 4 * Cb * P0)
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hX0 hGt0)
    rw [e] at hS6
    nlinarith only [hS6, this]
  -- `T`
  have k2 : Tt ≤ 16 * 256 * qq * 625 * (m2 + 4 * ed * m1) * (P0 * R ^ 4 * X * Gt) := by
    have a1 : g * α' * (g * α * m2) ≤ X * (m2 * g) := by
      have := mul_le_mul_of_nonneg_right hgh hg0
      have := mul_le_mul_of_nonneg_right this (mul_nonneg (mul_nonneg hα0 hα'0) hm2)
      rw [hX]; nlinarith only [this]
    have a2 : g * α' * (4 * (h * α) * (ed * ee) * m1) ≤ X * (4 * ed * m1 * (R * E)) := by
      have gh : g * h ≤ h ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1 hg0
        linarith only [this, hgh]
      have := mul_le_mul gh heeE hee0 (by positivity)
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 4 * ed * m1 * α * α')
      rw [hX]; nlinarith only [this]
    have a3 : g * α' * (g * α * m2 + 4 * (h * α) * (ed * ee) * m1) ≤ (m2 + 4 * ed * m1) * (X * Gt) := by
      have b1 := mul_le_mul_of_nonneg_left hg1 (mul_nonneg hX0 hm2)
      have b2 := mul_le_mul_of_nonneg_left hRE (mul_nonneg hX0 (by positivity : (0 : ℝ) ≤ 4 * ed * m1))
      nlinarith only [a1, a2, b1, b2]
    have a4 : 0 ≤ g * α' * (g * α * m2 + 4 * (h * α) * (ed * ee) * m1) := by positivity
    have a5 := mul_le_mul hc a3 a4 (by positivity)
    have a6 := mul_le_mul_of_nonneg_left a5 (by positivity : (0 : ℝ) ≤ 16 * 256 * qq * A)
    have a7 := mul_le_mul_of_nonneg_right hAP
      (by positivity : (0 : ℝ) ≤ 16 * 256 * qq * (625 * R ^ 4 * ((m2 + 4 * ed * m1) * (X * Gt))))
    nlinarith only [hT, a6, a7]
  -- the errors of the kernel
  have k3 : Et ≤ 10000 * m2 * (P0 * R ^ 4 * X * Gt) := by
    have a1 : ϑ * A * (h * α') * (h * α) * m2 ≤ m2 * P0 * (X * Gt) := by
      have b1 : ϑ ≤ Gt := hϑE.trans hRE
      have b2 := mul_le_mul b1 hAP hA hGt0
      have := mul_le_mul_of_nonneg_left b2 (mul_nonneg hX0 hm2)
      have e : ϑ * A * (h * α') * (h * α) * m2 = X * m2 * (ϑ * A) := by rw [hX]; ring
      rw [e]; linarith only [this]
    have a2 := mul_le_mul hc a1 (by positivity) (by positivity)
    nlinarith only [hEt, a2]
  nlinarith only [k1, k2, k3]

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] [DecidableEq Ed]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

open Classical in
/-- **`D𝔚(B)[δB] − D²𝔚(0)[δB, B]` as a sum over the bonds of `Q`.** -/
theorem first_order_split {ι : Type*} [Fintype ι] (Wf : ι → V hG Ed → ℂ) {B δB : V hG Ed}
    (hδB0 : ∀ c, (∀ b, Γ.bond b ≠ c) → δB c = 0) :
    fderiv ℂ (Wsum Wf) B δB - fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 δB B = ∑ μ, ∑ y ∈ boxQ2 q (4 * R),
      (if h : InCube q (4 * R) (y, μ) then
        fderiv ℂ (Wsum Wf) B (Pi.single (Γ.bond ⟨(y, μ), h⟩) (δB (Γ.bond ⟨(y, μ), h⟩))) -
          fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond ⟨(y, μ), h⟩) (δB (Γ.bond ⟨(y, μ), h⟩))) B
        else 0) := by
  have e : fderiv ℂ (Wsum Wf) B δB - fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 δB B =
      ∑ c, (fderiv ℂ (Wsum Wf) B (Pi.single c (δB c)) -
        fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single c (δB c)) B) := by
    conv_lhs => rw [← Finset.univ_sum_single δB]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_sub_distrib]
  rw [e]
  exact sum_edges Γ _ fun c hc => by simp [hδB0 c hc]

end RetainedNear
end CoreLean

end
