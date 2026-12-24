module

public import CoreLean.RetainedProjectionDifferenceBlocks

@[expose] public section

/-! The physical coefficient in the three-term block inverse estimate. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge BlockCalc SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ Form

/-- The two faster exponential gains and the three window coefficients
are bounded by the manuscript's common coefficient. -/
theorem retained_projection_inverse_coefficient
    {a L cSum B K δ D : ℝ}
    (ha : 0 < a) (hL : 1 ≤ L) (hc : 1 ≤ cSum)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hD : 0 ≤ D) :
    let bX := a^4 * (2^8 * cSum * L^2 * (96 * B)^2)
    let bXl := a^4 * (2^8 * cSum * L^2 * B^2)
    let bC := a^(-4 : ℤ) * (96 * B)
    let k := a^(-4 : ℤ) * B
    let bM := a^4 * (2^8 * K * Real.exp (-(δ / 4 * D)))
    let r₁ := cSum * L^4 * (bXl * (k * Real.exp (-(δ / 2 * D))))
    let r₂ := cSum * L^4 * (bM * k)
    let r₃ := cSum * L^4 * (bX * k)
    cSum * (bC * r₁) + cSum * (bC * r₂) + cSum * (bC * r₃) * Real.exp (-(δ / 128 * D)) ≤
      a^(-4 : ℤ) * (2^10 * cSum^4 * L^6 * (96 * B) * B * (B^2 + K + (96 * B)^2)) *
      Real.exp (-(δ / 128 * D)) := by
  have hL0 := zero_le_one.trans hL
  have hc0 := zero_le_one.trans hc
  let E := Real.exp (-(δ / 128 * D))
  let C := 96 * B
  have hE1 : Real.exp (-(δ / 2 * D)) ≤ E := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hδ]) hD)
  have hE2 : Real.exp (-(δ / 4 * D)) ≤ E := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hδ]) hD)
  have hCancel : a^4 * a^(-4 : ℤ) = 1 := by
    rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact mul_inv_cancel₀ (pow_ne_zero _ ha.ne')
  have hL46 : L^4 ≤ L^6 := pow_le_pow_right₀ hL (by decide)
  have hc34 : cSum^3 ≤ cSum^4 := pow_le_pow_right₀ hc (by decide)
  have hc24 : cSum^2 ≤ cSum^4 := pow_le_pow_right₀ hc (by decide)
  dsimp only
  calc
    _ = a^(-4 : ℤ) * (2^8 * C * B) *
        (cSum^3 * L^6 * B^2 * Real.exp (-(δ / 2 * D)) +
          cSum^2 * L^4 * K * Real.exp (-(δ / 4 * D)) +
          cSum^3 * L^6 * C^2 * E) := by
      dsimp only [C, E]
      linear_combination (a^(-4 : ℤ) * (2^8 * (96 * B) * B) *
        (cSum^3 * L^6 * B^2 * Real.exp (-(δ / 2 * D)) +
          cSum^2 * L^4 * K * Real.exp (-(δ / 4 * D)) +
          cSum^3 * L^6 * (96 * B)^2 * Real.exp (-(δ / 128 * D)))) * hCancel
    _ ≤ a^(-4 : ℤ) * (2^8 * C * B) *
        (cSum^4 * L^6 * B^2 * E + cSum^4 * L^6 * K * E + cSum^4 * L^6 * C^2 * E) := by
      have hC : 0 ≤ C := by dsimp only [C]; positivity
      have hE : 0 ≤ E := (Real.exp_pos _).le
      gcongr
    _ = a^(-4 : ℤ) * (2^8 * cSum^4 * L^6 * C * B * (B^2 + K + C^2)) * E := by ring
    _ ≤ _ := by
      have hC : 0 ≤ C := by dsimp only [C]; positivity
      have hE : 0 ≤ E := (Real.exp_pos _).le
      change _ ≤ a^(-4 : ℤ) * (2^10 * cSum^4 * L^6 * C * B * (B^2 + K + C^2)) * E
      gcongr <;> norm_num

/-- The localized data estimate gives pointwise bounds on functions
supported inside the cube, with the physical lattice spacing. -/
theorem retained_projection_inverse_pointwise
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    (q : (toScales S hM hR).Idx) (E : Op)
    {K ρ : ℝ} (hK : 0 ≤ K)
    (hE : let J : Op := hmulL (inC hM hR (q := q))
      BB (aB S) (dB S) (J * E * J : Op) (nrmD S) (nrmD S)
        (inF hM hR (q := q)) (inF hM hR (q := q))
        (SequenceAverages.a0 S ^ (-4 : ℤ) * K) (-4) ρ)
    (f : Form) (hf : ∀ x ∉ tcube S q.1 (cubeC hM hR (q := q)) 0, f x = 0)
    (y : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0) :
    ‖E f y.1‖ ≤ K * (SequenceAverages.a0 S * aB S y)^(-4 : ℤ) *
      ∑ z : Bp S, Real.exp (-(ρ * dB S y z)) * nrmD S f z := by
  classical
  let J : Op := hmulL (inC hM hR (q := q))
  have hone (x : Fine) (hx : x ∈ tcube S q.1 (cubeC hM hR (q := q)) 0) :
      inC hM hR (q := q) x = 1 := by
    unfold inC
    apply ite_eq_left
    simpa only [tcube, Set.mem_ofPred_eq, Nat.cast_zero, zero_add, one_mul] using hx
  have hJ : J f = f := by
    funext x
    change ((inC hM hR (q := q) x : ℝ) : ℂ) • f x = f x
    by_cases hx : x ∈ tcube S q.1 (cubeC hM hR (q := q)) 0
    · rw [hone x hx, Complex.ofReal_one, one_smul]
    · rw [hf x hx, smul_zero]
  have hy' : y ∈ inF hM hR (q := q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hone y.1 hy]; exact one_ne_zero⟩
  have h := (hE f y).2 hy'
  change ‖((inC hM hR (q := q) y.1 : ℝ) : ℂ) • E (J f) y.1‖ ≤ _ at h
  rw [hJ, hone y.1 hy, Complex.ofReal_one, one_smul] at h
  calc
    _ ≤ _ := h
    _ = (K * (SequenceAverages.a0 S * aB S y)^(-4 : ℤ)) *
        ∑ z ∈ inF hM hR (q := q), Real.exp (-(ρ * dB S y z)) * nrmD S f z := by
      rw [mul_zpow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
        mul_nonneg (Real.exp_pos _).le (nrmD_nonneg S f z))
      (mul_nonneg hK (zpow_pos (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)) _).le)

end

end CoreLean.WalkLocal
