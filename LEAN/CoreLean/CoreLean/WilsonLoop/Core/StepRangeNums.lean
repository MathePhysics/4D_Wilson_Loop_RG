module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# The ranges of the terms of a step

Core (`BALABAN_CORE.tex`), `def:component-weight` and the proof of `thm:step-density`: the walks of the terms `P(X)` are cut at distances which are multiples of `R_{n+1}ML` units of `a_n`,
so that the parts beyond these distances have factors `e^{-cR_{n+1}}`.

* `exists_step_ranges`: **the range `t` of the walks which a term reads, the number `m` of the layers of a component, the distance `q` of the cut walks, and the distance `D` of the outer
  bonds which are not near the inner region**, with their integer conditions and the factors.
-/

namespace CoreLean.WilsonLoop

/-- **The ranges of a step.** With `P = ML` and the support of `k = R/8 + 1` layers of cubes: the range `t` with `t + 1 ≤ kP`, the radius `r = t - d` of the tail for the diameter `d` of
the walks, `m + 2 ≤ R` layers of a component, the distance `q` of the cut, and the distance `D` of `𝖻^∂(Λ)`. The three exponential factors are at most `Ke^{-c_RR}` with
`c_R = δP/128` and `K = e^{δ(1+d)/16}`. -/
theorem exists_step_ranges {M L R : ℕ} (hML : 2 ≤ M * L) (hR : 24 ≤ R) {δ d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d) : ∃ (t m q D : ℕ) (r : ℝ),
    (r + d ≤ t ∧ 1 ≤ t ∧ t + 1 ≤ (R / 8 + 1) * (M * L)) ∧ (m + 2 ≤ R ∧ q + 2 ≤ M * R * L ∧ q + 1 ≤ m * (M * L)) ∧ D + 1 ≤ M * R * L ∧
      Real.exp (-(δ / 16 * r)) ≤ Real.exp (δ / 16 * (1 + d)) * Real.exp (-(δ * (M * L : ℕ) / 128 * R)) ∧
      Real.exp (-(δ / 16 * q)) ≤ Real.exp (δ / 16 * (1 + d)) * Real.exp (-(δ * (M * L : ℕ) / 128 * R)) ∧
      Real.exp (-(δ / 16 * (-1))) ≤ Real.exp (δ / 16 * (1 + d)) ∧ δ * (M * L : ℕ) / 128 * R ≤ δ / 8 * D := by
  rw [show M * R * L = R * (M * L) by ring]
  obtain ⟨P, hP⟩ : ∃ P, P = M * L := ⟨_, rfl⟩
  rw [← hP] at hML ⊢
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 2 := ⟨R - 2, by omega⟩
  -- the products with `P`
  have h1 : 2 ≤ ((R' + 2) / 8 + 1) * P := hML.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h2 : 2 ≤ R' * P := hML.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h3 : (R' + 2) * P = R' * P + 2 * P := by ring
  obtain ⟨t, ht⟩ : ∃ t, t + 1 = ((R' + 2) / 8 + 1) * P := ⟨_, Nat.sub_add_cancel (by omega)⟩
  obtain ⟨q, hq⟩ : ∃ q, q + 1 = R' * P := ⟨_, Nat.sub_add_cancel (by omega)⟩
  obtain ⟨D, hD⟩ : ∃ D, D + 1 = (R' + 2) * P := ⟨_, Nat.sub_add_cancel (by omega)⟩
  -- the real inequalities
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hML
  have hR2 : (22 : ℝ) ≤ R' := by exact_mod_cast (by omega : 22 ≤ R')
  have e1 : ((R' + 2 : ℕ) : ℝ) = R' + 2 := by push_cast; rfl
  have hRP : (0 : ℝ) ≤ (R' - 22) * P := mul_nonneg (by linarith only [hR2]) (by linarith only [hP2])
  have k1 : ((R' + 2 : ℕ) : ℝ) / 8 * P ≤ t + 1 := by
    have h4 : ((R' + 2 : ℕ) : ℝ) / 8 ≤ (((R' + 2) / 8 + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      exact_mod_cast (by omega : R' + 2 ≤ ((R' + 2) / 8 + 1) * 8)
    calc _ ≤ (((R' + 2) / 8 + 1 : ℕ) : ℝ) * P := mul_le_mul_of_nonneg_right h4 (by linarith only [hP2])
      _ = t + 1 := by exact_mod_cast ht.symm
  have k2 : ((R' + 2 : ℕ) : ℝ) / 8 * P ≤ q + 1 := by
    have h4 : (q : ℝ) + 1 = R' * P := by exact_mod_cast hq
    rw [h4, e1]; linarith only [hRP, hP2]
  have k3 : ((R' + 2 : ℕ) : ℝ) / 16 * P ≤ D := by
    have h4 : (D : ℝ) + 1 = (R' + 2) * P := by exact_mod_cast hD
    rw [e1]; linarith only [h4, hRP, hP2]
  have k0 : ∀ {x : ℝ}, ((R' + 2 : ℕ) : ℝ) / 8 * P ≤ x + 1 + d → Real.exp (-(δ / 16 * x)) ≤ Real.exp (δ / 16 * (1 + d)) * Real.exp (-(δ * (P : ℕ) / 128 * (R' + 2 : ℕ))) := fun {x} hx => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 := mul_le_mul_of_nonneg_left hx (by linarith only [hδ] : 0 ≤ δ / 16)
    linarith only [h5]
  refine ⟨t, R', q, D, t - d, ⟨by linarith only [], by omega, ht.le⟩, ⟨le_rfl, by omega, hq.le⟩, hD.le, k0 (by linarith only [k1]), k0 (by linarith only [k2, hd]), Real.exp_le_exp.2 ?_, ?_⟩
  · have h5 := mul_nonneg hδ.le hd
    linarith only [h5]
  · have h5 := mul_le_mul_of_nonneg_left k3 (by linarith only [hδ] : 0 ≤ δ / 8)
    linarith only [h5]

end CoreLean.WilsonLoop
