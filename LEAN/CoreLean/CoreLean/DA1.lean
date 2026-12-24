module

public import CoreLean.SS1
public import CoreLean.NearActionAnalytic
public import CoreLean.NearActionTerm
public import CoreLean.HessianExpansion
public import CoreLean.WalkBondAd

@[expose] public section

/-! # `lem:direct-action`, DA1: the summand of a plaquette near the identity

For the summand `a(W) = 1 − tr Re W` of a plaquette (`actionTerm`, `Re W = ½(W + W⁻¹)`) and two matrices `W`, `W₀` within
`δ ≤ 1/32` of `id` in the operator norm, `|a(W) − a(W₀)| ≤ (21/20)δ‖W − W₀‖`: with `X = W − W₀`, `E = W⁻¹ − id`,
`E₀ = W₀⁻¹ − id`, the identity `X + (W⁻¹ − W₀⁻¹) = −(EX + XE₀ + EXE₀)` and `‖E‖, ‖E₀‖ ≤ δ/(1 − δ)`. This is the form of
`eq:action-difference` used in the proof of `lem:direct-action`.
* `norm_inv_sub_one_le`, `norm_aW_sub_le`. -/


open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace DirectAction

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `‖W⁻¹ − id‖ ≤ δ/(1 − δ)` for `‖W − id‖ ≤ δ < 1`. -/
lemma norm_inv_sub_one_le (W : GLN) {δ : ℝ} (hδ : δ < 1) (h : ‖(W : Mat) - 1‖ ≤ δ) :
    ‖((W⁻¹ : GLN) : Mat) - 1‖ ≤ δ / (1 - δ) := by
  have e : ((W⁻¹ : GLN) : Mat) - 1 = -(((W⁻¹ : GLN) : Mat) * ((W : Mat) - 1)) := by
    rw [mul_sub, mul_one, Units.inv_mul]; abel
  have h1 : ‖((W⁻¹ : GLN) : Mat)‖ ≤ 1 + ‖((W⁻¹ : GLN) : Mat) - 1‖ := by
    calc ‖((W⁻¹ : GLN) : Mat)‖ = ‖(1 : Mat) + (((W⁻¹ : GLN) : Mat) - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : Mat)‖ + ‖((W⁻¹ : GLN) : Mat) - 1‖ := norm_add_le _ _
      _ ≤ 1 + ‖((W⁻¹ : GLN) : Mat) - 1‖ := by
          have h1 : ‖(1 : Mat)‖ ≤ 1 := by
            rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
            exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
          linarith only [h1]
  have h2 : ‖((W⁻¹ : GLN) : Mat) - 1‖ ≤ (1 + ‖((W⁻¹ : GLN) : Mat) - 1‖) * δ := by
    have h0' : (0 : ℝ) ≤ 1 + ‖((W⁻¹ : GLN) : Mat) - 1‖ := by
      have := norm_nonneg (((W⁻¹ : GLN) : Mat) - 1); linarith
    have hm := norm_mul_le (((W⁻¹ : GLN) : Mat)) ((W : Mat) - 1)
    have hn := norm_nonneg ((W : Mat) - 1)
    calc ‖((W⁻¹ : GLN) : Mat) - 1‖ = ‖((W⁻¹ : GLN) : Mat) * ((W : Mat) - 1)‖ := by
          conv_lhs => rw [e]
          rw [norm_neg]
      _ ≤ ‖((W⁻¹ : GLN) : Mat)‖ * ‖(W : Mat) - 1‖ := hm
      _ ≤ (1 + ‖((W⁻¹ : GLN) : Mat) - 1‖) * δ := mul_le_mul h1 h hn h0'
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h
  rw [le_div_iff₀ (by linarith)]
  nlinarith only [h2]

variable [NeZero N]

/-- **`|a(W) − a(W₀)| ≤ (21/20)δ‖W − W₀‖`** for `W`, `W₀` within `δ ≤ 1/32` of `id`. -/
lemma norm_aW_sub_le (W W₀ : GLN) {δ : ℝ} (hδ : δ ≤ 1 / 32) (h1 : ‖(W : Mat) - 1‖ ≤ δ)
    (h0 : ‖(W₀ : Mat) - 1‖ ≤ δ) :
    ‖(1 - ntr (reW W)) - (1 - ntr (reW W₀))‖ ≤ 21 / 20 * δ * ‖(W : Mat) - W₀‖ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h1
  set X : Mat := (W : Mat) - W₀ with hX
  set E : Mat := ((W⁻¹ : GLN) : Mat) - 1 with hE
  set E₀ : Mat := ((W₀⁻¹ : GLN) : Mat) - 1 with hE₀
  have hEb : ‖E‖ ≤ δ / (1 - δ) := norm_inv_sub_one_le W (by linarith) h1
  have hE₀b : ‖E₀‖ ≤ δ / (1 - δ) := norm_inv_sub_one_le W₀ (by linarith) h0
  have he : δ / (1 - δ) ≤ 32 / 31 * δ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith only [hδ, hδ0]
  -- `X + (W⁻¹ − W₀⁻¹) = −(EX + XE₀ + EXE₀)`
  have hinv : ((W⁻¹ : GLN) : Mat) - ((W₀⁻¹ : GLN) : Mat) = -(((W⁻¹ : GLN) : Mat) * X * ((W₀⁻¹ : GLN) : Mat)) := by
    have h3 : ((W⁻¹ : GLN) : Mat) * X * ((W₀⁻¹ : GLN) : Mat) = ((W₀⁻¹ : GLN) : Mat) - ((W⁻¹ : GLN) : Mat) := by
      rw [hX, mul_sub, sub_mul, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
    rw [h3]; abel
  have hkey : X + (((W⁻¹ : GLN) : Mat) - ((W₀⁻¹ : GLN) : Mat)) = -(E * X + X * E₀ + E * X * E₀) := by
    rw [hinv]
    have e1 : ((W⁻¹ : GLN) : Mat) = 1 + E := by rw [hE]; abel
    have e2 : ((W₀⁻¹ : GLN) : Mat) = 1 + E₀ := by rw [hE₀]; abel
    rw [e1, e2]; noncomm_ring
  have hdiff : (1 - ntr (reW W)) - (1 - ntr (reW W₀)) =
      -((1 / 2 : ℂ) * ntr (X + (((W⁻¹ : GLN) : Mat) - ((W₀⁻¹ : GLN) : Mat)))) := by
    simp only [reW, hX, ← ntrL_apply, map_smul, map_add, map_sub, smul_eq_mul]
    ring
  have hneg : ntr (-(E * X + X * E₀ + E * X * E₀)) = -ntr (E * X + X * E₀ + E * X * E₀) := by
    rw [← ntrL_apply, map_neg, ntrL_apply]
  rw [hdiff, hkey, hneg, mul_neg, norm_neg, norm_neg, norm_mul]
  have hb : ‖E * X + X * E₀ + E * X * E₀‖ ≤ ‖X‖ * (2 * (δ / (1 - δ)) + (δ / (1 - δ)) ^ 2) := by
    calc ‖E * X + X * E₀ + E * X * E₀‖ ≤ ‖E * X‖ + ‖X * E₀‖ + ‖E * X * E₀‖ := norm_add₃_le
      _ ≤ ‖E‖ * ‖X‖ + ‖X‖ * ‖E₀‖ + ‖E‖ * ‖X‖ * ‖E₀‖ := by
          gcongr
          · exact norm_mul_le _ _
          · exact norm_mul_le _ _
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (δ / (1 - δ)) * ‖X‖ + ‖X‖ * (δ / (1 - δ)) + (δ / (1 - δ)) * ‖X‖ * (δ / (1 - δ)) := by
          have hX0 := norm_nonneg X
          have he0 : 0 ≤ δ / (1 - δ) := div_nonneg hδ0 (by linarith)
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hEb hX0) (mul_le_mul_of_nonneg_left hE₀b hX0))
            (mul_le_mul (mul_le_mul_of_nonneg_right hEb hX0) hE₀b (norm_nonneg _) (by positivity))
      _ = ‖X‖ * (2 * (δ / (1 - δ)) + (δ / (1 - δ)) ^ 2) := by ring
  have hntr := norm_ntr_le_opNorm (E * X + X * E₀ + E * X * E₀)
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have he0 : 0 ≤ δ / (1 - δ) := div_nonneg hδ0 (by linarith)
  have hq : 2 * (δ / (1 - δ)) + (δ / (1 - δ)) ^ 2 ≤ 21 / 10 * δ := by
    have h3 : (δ / (1 - δ)) ^ 2 ≤ (32 / 31 * δ) * (32 / 31 * δ) := by
      rw [sq]; exact mul_le_mul he he he0 (by positivity)
    nlinarith only [he, h3, hδ, hδ0]
  have hX0 := norm_nonneg X
  calc 1 / 2 * ‖ntr (E * X + X * E₀ + E * X * E₀)‖ ≤ 1 / 2 * (‖X‖ * (21 / 10 * δ)) := by
        gcongr
        exact hntr.trans (hb.trans (mul_le_mul_of_nonneg_left hq hX0))
    _ = 21 / 20 * δ * ‖X‖ := by ring

end DirectAction
end CoreLean
