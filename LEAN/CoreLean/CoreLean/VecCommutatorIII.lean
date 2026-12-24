/-
`lem:vector-commutator` of BALABAN_CORE.tex, the remaining steps of the proof in abstract form:

* `cube_plaquettes` (`eq:cube-plaquettes`): with `‖ΣY_k‖ ≤ 36c(a₀/a_j)²`, `Σ‖Y_k‖ ≤ 36c(a₀/a_j)`, `324c ≤ 1`:
  `‖𝐔(∂p) - id‖ ≤ (36c + 1296c²)(a₀/a_j)² ≤ 40c(a₀/a_j)²` (`four_exp_first`, `e^s - 1 - s ≤ s²`);
* `Ad_near_one`: `‖Ad_WZ - Z‖ ≤ 4‖W - id‖‖Z‖` for `‖W - id‖ ≤ ½` (`‖W^{-1}‖ ≤ 2`, `‖W^{-1} - id‖ ≤ 2‖W - id‖`);
* `kappa12_bound`: `a₀^{-1}·16·40c(a₀/a_j)² ≤ a₀a_j^{-2} ≤ La_n^{-1}` for `640c ≤ 1`, `a₀ ≤ a_j`, `a_n ≤ La_j`;
* `Ccm_bound`: `80 + 40 + 10L + C_ΔL + 2⁷NC_Q ≤ C_cm = 2⁹L² + L²C_Δ + 2⁷NLC_Q`;
* `F_symm` ((iii)): `h_□G_□h_□` is symmetric when `h_□` and `G_□` are (`IsAdj.mul`).
-/
module

public import CoreLean.SchauderVector
public import CoreLean.WalkVFacT

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace VecCommutatorIII

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`eq:cube-plaquettes`.** -/
theorem cube_plaquettes (Y₁ Y₂ Y₃ Y₄ : Mat) {c r : ℝ} (hc0 : 0 ≤ c) (hc : 324 * c ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (hS : ‖Y₁ + Y₂ + Y₃ + Y₄‖ ≤ 36 * c * r ^ 2) (hs : ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖ ≤ 36 * c * r) :
    ‖exp (Complex.I • Y₁) * exp (Complex.I • Y₂) * exp (Complex.I • Y₃) * exp (Complex.I • Y₄) - 1‖ ≤
      40 * c * r ^ 2 := by
  set s := ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖
  have hs0 : 0 ≤ s := by positivity
  have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; nlinarith
  have h1 := InteriorSchauder.four_exp_first Y₁ Y₂ Y₃ Y₄
  have h2 : Real.exp s - 1 - s ≤ s ^ 2 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hs1)
  have h3 : ‖Complex.I • (Y₁ + Y₂ + Y₃ + Y₄)‖ ≤ 36 * c * r ^ 2 := by rw [norm_I_smul]; exact hS
  have e : exp (Complex.I • Y₁) * exp (Complex.I • Y₂) * exp (Complex.I • Y₃) * exp (Complex.I • Y₄) - 1 =
      (exp (Complex.I • Y₁) * exp (Complex.I • Y₂) * exp (Complex.I • Y₃) * exp (Complex.I • Y₄) -
        (1 + Complex.I • (Y₁ + Y₂ + Y₃ + Y₄))) + Complex.I • (Y₁ + Y₂ + Y₃ + Y₄) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h4 : s ^ 2 ≤ 1296 * c ^ 2 * r ^ 2 := by nlinarith
  have h5 : 1296 * c ^ 2 * r ^ 2 ≤ 4 * c * r ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hc0 (sq_nonneg r)) (by linarith : (0 : ℝ) ≤ 1 - 324 * c)]
  linarith

/-- **`‖Ad_WZ - Z‖ ≤ 4‖W - id‖‖Z‖`** for `‖W - id‖ ≤ ½`. -/
theorem Ad_near_one (W : GLN) (hW : ‖(W : Mat) - 1‖ ≤ 1 / 2) (Z : Mat) :
    ‖Ad W Z - Z‖ ≤ 4 * ‖(W : Mat) - 1‖ * ‖Z‖ := by
  set Wi : Mat := ((W⁻¹ : GLN) : Mat)
  have hWWi : (W : Mat) * Wi = 1 := by simp [Wi]
  have hWiW : Wi * (W : Mat) = 1 := by simp [Wi]
  have h1 : Wi - 1 = Wi * (1 - (W : Mat)) := by rw [Matrix.mul_sub, Matrix.mul_one, hWiW]
  have hn1 : ‖Wi - 1‖ ≤ ‖Wi‖ * ‖(W : Mat) - 1‖ := by
    rw [h1, ← norm_neg ((W : Mat) - 1), neg_sub]; exact norm_mul_le _ _
  have hone := norm_one_mat_le (N := N)
  have hWi : ‖Wi‖ ≤ 2 := by
    have : ‖Wi‖ ≤ ‖Wi - 1‖ + ‖(1 : Mat)‖ := by
      calc ‖Wi‖ = ‖(Wi - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith [norm_nonneg Wi, norm_nonneg ((W : Mat) - 1)]
  have hn2 : ‖Wi - 1‖ ≤ 2 * ‖(W : Mat) - 1‖ :=
    hn1.trans (mul_le_mul_of_nonneg_right hWi (norm_nonneg _))
  have e : Ad W Z - Z = ((W : Mat) - 1) * Z * Wi + Z * (Wi - 1) := by
    simp only [Ad, Wi]; noncomm_ring
  rw [e]
  calc ‖((W : Mat) - 1) * Z * Wi + Z * (Wi - 1)‖ ≤ ‖(W : Mat) - 1‖ * ‖Z‖ * ‖Wi‖ + ‖Z‖ * ‖Wi - 1‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_mul_le _ _))
    _ ≤ ‖(W : Mat) - 1‖ * ‖Z‖ * 2 + ‖Z‖ * (2 * ‖(W : Mat) - 1‖) := by gcongr
    _ = 4 * ‖(W : Mat) - 1‖ * ‖Z‖ := by ring

/-- **The bound of `κ₁₂`.** -/
theorem kappa12_bound {a0 aj an L c : ℝ} (ha0 : 0 < a0) (haj : a0 ≤ aj) (han : an ≤ L * aj) (han0 : 0 < an)
    (hL : 0 < L) (hc0 : 0 ≤ c) (hc : 640 * c ≤ 1) :
    a0⁻¹ * (16 * (40 * c * (a0 / aj) ^ 2)) ≤ a0 * aj⁻¹ ^ 2 ∧ a0 * aj⁻¹ ^ 2 ≤ L * an⁻¹ := by
  have haj0 : 0 < aj := lt_of_lt_of_le ha0 haj
  constructor
  · have e : a0⁻¹ * (16 * (40 * c * (a0 / aj) ^ 2)) = (640 * c) * (a0 * aj⁻¹ ^ 2) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ a0 * aj⁻¹ ^ 2 := by positivity
    nlinarith
  · have h1 : a0 * aj⁻¹ ^ 2 ≤ aj⁻¹ := by
      rw [sq, ← mul_assoc]
      have : a0 * aj⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one haj0).2 haj
      calc a0 * aj⁻¹ * aj⁻¹ ≤ 1 * aj⁻¹ := mul_le_mul_of_nonneg_right this (inv_nonneg.2 haj0.le)
        _ = aj⁻¹ := one_mul _
    have h2 : aj⁻¹ ≤ L * an⁻¹ := by
      rw [inv_le_comm₀ haj0 (by positivity), mul_inv, inv_inv]
      calc L⁻¹ * an = an * L⁻¹ := by ring
        _ ≤ aj := by
          rw [mul_inv_le_iff₀ hL]; linarith [mul_comm aj L]
    exact h1.trans h2

/-- **The constant `C_cm`.** -/
theorem Ccm_bound {L CΔ Nn CQ : ℝ} (hL : 1 ≤ L) (hCΔ : 0 ≤ CΔ) (hN : 0 ≤ Nn) (hCQ : 0 ≤ CQ) :
    80 + 40 + 10 * L + CΔ * L + 2 ^ 7 * Nn * CQ ≤ 2 ^ 9 * L ^ 2 + L ^ 2 * CΔ + 2 ^ 7 * Nn * L * CQ := by
  have h1 : L ≤ L ^ 2 := by nlinarith
  have h2 : 1 ≤ L ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hCΔ, mul_nonneg hN hCQ, mul_le_mul_of_nonneg_left hL (mul_nonneg hN hCQ)]

/-- **`h_□G_□h_□` is symmetric** ((iii)). -/
theorem F_symm {V : Type*} [AddCommGroup V] [Module ℂ V] (B : LinearMap.BilinForm ℂ V) {h G : Module.End ℂ V}
    (hh : WalkIdentities.IsAdj B h h) (hG : WalkIdentities.IsAdj B G G) :
    WalkIdentities.IsAdj B (h * G * h) (h * G * h) := by
  have := (hh.mul hG).mul hh
  simpa [mul_assoc] using this

end VecCommutatorIII
end CoreLean

end
