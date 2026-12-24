/-
`lem:average-weighted` (i), (ii) and `lem:pair-disc` (i), (iii) of BALABAN_CORE.tex, the combinations of their proofs in
abstract form:

* `weight_factor` (`lem:average-weighted`(i)): along a path of weighted length at most `8L` a weight of the rate `δ₀/8` changes
  by at most `e^{δ₀L}`, and the spacings of two adjacent scales to the power `-σ`, `|σ| ≤ 3`, by at most `L³`: the factor
  `E_Q = L³e^{δ₀L}`;
* `Q_weighted`, `Qs_weighted` (`eq:average-weighted`): `ϖ(c)a_c^{-σ}‖(QA)(c)‖ ≤ 2E_Q‖ϖA‖` from `‖(QA)(c)‖ ≤ 2‖A‖_{∞,𝖡_c}`;
  `ϖ(b)a_{j(b)}^{-σ}‖(Q^*ν)(b)‖ ≤ 16NC_QE_Q‖ϖν‖` from at most sixteen terms `a₀^{-4}a_c⁴‖q_c(b)^Tν(c)‖ ≤ NC_Q‖ν(c)‖`;
* `disc_regular` (`lem:pair-disc`(i)): `Mα₀ + c_z ≤ ā₀` for `Mα₀ ≤ ½ā₀`, `c_z ≤ ½ā₀`;
* `disc_scale` (`lem:pair-disc`(iii)): at the index `j - 1`, `a_{j-1}‖zA'‖ ≤ |z|α₁ ≤ c_z` gives `a_j‖zA'‖ ≤ Lc_z ≤ c''₄`, and
  the differences `a_j²‖∇(zA')‖ ≤ L²c_z`.
-/
module

public import CoreLean.GlobalHolder2

@[expose] public section

open Real

noncomputable section

namespace CoreLean
namespace AverageWeighted2

/-- **The factor `E_Q`.** -/
theorem weight_factor {ϖb ϖc sb sc δ₀ L d : ℝ} (hδ : 0 ≤ δ₀) (hL : 1 ≤ L) (hd : d ≤ 8 * L) (hϖc : 0 ≤ ϖc)
    (hw : ϖb ≤ exp (δ₀ / 8 * d) * ϖc) (hs : sb ≤ L ^ 3 * sc) (hsb : 0 ≤ sb) (hsc : 0 ≤ sc) (hϖb : 0 ≤ ϖb) :
    ϖb * sb ≤ L ^ 3 * exp (δ₀ * L) * (ϖc * sc) := by
  have h1 : exp (δ₀ / 8 * d) ≤ exp (δ₀ * L) := exp_le_exp.2 (by nlinarith)
  have h2 : ϖb ≤ exp (δ₀ * L) * ϖc := hw.trans (mul_le_mul_of_nonneg_right h1 hϖc)
  calc ϖb * sb ≤ (exp (δ₀ * L) * ϖc) * (L ^ 3 * sc) := mul_le_mul h2 hs hsb (by positivity)
    _ = L ^ 3 * exp (δ₀ * L) * (ϖc * sc) := by ring

/-- **The bound of `QA` in the weighted norm.** -/
theorem Q_weighted {w q EQ M sup : ℝ} (hq : q ≤ 2 * sup) (hw : 0 ≤ w) (hsup : w * sup ≤ EQ * M) :
    w * q ≤ 2 * EQ * M := by
  have := mul_le_mul_of_nonneg_left hq hw
  linarith

/-- **The bound of `Q^*ν` in the weighted norm.** -/
theorem Qs_weighted {ι : Type*} (s : Finset ι) (t : ι → ℝ) (hs : s.card ≤ 16) {w N CQ EQ M : ℝ} (hw : 0 ≤ w)
    (hN : 0 ≤ N) (hCQ : 0 ≤ CQ) (ht : ∀ c ∈ s, w * t c ≤ N * CQ * (EQ * M)) (hEM : 0 ≤ EQ * M) :
    w * ∑ c ∈ s, t c ≤ 16 * N * CQ * EQ * M := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum ht).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (s.card : ℝ) ≤ 16 := by exact_mod_cast hs
  have h0 : 0 ≤ N * CQ * (EQ * M) := by positivity
  nlinarith

/-- **`lem:pair-disc`(i).** -/
theorem disc_regular {M α₀ cz a₀ : ℝ} (h1 : M * α₀ ≤ a₀ / 2) (h2 : cz ≤ a₀ / 2) : M * α₀ + cz ≤ a₀ := by linarith

/-- **`lem:pair-disc`(iii)**: the form `zA'` at the scale `j`. -/
theorem disc_scale {L aj nzA ndzA zα cz c4 : ℝ} (hL : 0 < L) (haj : 0 < aj) (hzα : zα ≤ cz) (hcz : cz ≤ c4 / L)
    (h1 : (aj / L) * nzA ≤ zα) (h2 : (aj / L) ^ 2 * ndzA ≤ zα) (hn : 0 ≤ nzA) (hnd : 0 ≤ ndzA) :
    aj * nzA ≤ L * cz ∧ L * cz ≤ c4 ∧ aj ^ 2 * ndzA ≤ L ^ 2 * cz := by
  have hLc : L * cz ≤ c4 := by rw [le_div_iff₀ hL] at hcz; linarith
  refine ⟨?_, hLc, ?_⟩
  · have e : aj * nzA = L * ((aj / L) * nzA) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left (h1.trans hzα) hL.le
  · have e : aj ^ 2 * ndzA = L ^ 2 * ((aj / L) ^ 2 * ndzA) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left (h2.trans hzα) (by positivity)

end AverageWeighted2
end CoreLean

end
