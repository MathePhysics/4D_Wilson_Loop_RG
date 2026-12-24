module

public import CoreLean.RetainedUnitLatticeEntry

@[expose] public section

/-! # `thm:unit-lattice`(ii): the decay of the covariance from the entries of the matrix

The points of the coordinates are the first ends `levelPoint(b_i)` of their bonds, at the distance
`a_n|b_i − b_j|_∞` (`norm_emb_sub`). With the coercivity `x·Γ_Rx ≥ γ|x|²`, the entry bound
`|Γ_R(i, j)| ≤ κe^{−θ|b_i − b_j|_∞}`, and the count `Σ_je^{−(θ/4)|b_i − b_j|_∞} ≤ 4r(2/(1 − e^{−θ/16}))⁴`
(`sum_exp_dinf_le`, `r = dim 𝔤`), `matrix_inverse_decay` gives `|Γ_R⁻¹(i, j)| ≤ (2/γ)e^{−θ'|b_i − b_j|_∞}`,
`θ' = min(θ/2, γθ/(6κK))`. -/

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- `dist(levelPoint z, levelPoint z') = a_n|z − z'|_∞`. -/
lemma dist_levelPoint (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (z z' : Site (nn (hS S) S.mT S.k n)) :
    dist (levelPoint S n z) (levelPoint S n z') = Blocks.dinf z z' * sp S.L S.k n := by
  have hL : 0 < S.L := S.Lpos
  have hN : nn (hS S) S.mT S.k n = 2 * S.L ^ (S.mT + (S.k - n)) := by
    rw [MultiscaleAverages.nn, ← SequenceAverages.L_eq]
  rw [dist_eq_norm]
  unfold levelPoint
  rw [norm_emb_sub hL hN z z']
  congr 1
  unfold sp eta
  have hk : (S.L : ℝ) ^ S.k = (S.L : ℝ) ^ n * (S.L : ℝ) ^ (S.k - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hn]
  rw [hk]
  have : (S.L : ℝ) ^ n ≠ 0 := by positivity
  have : (S.L : ℝ) ^ (S.k - n) ≠ 0 := by positivity
  field_simp

/-- The count of the coordinates: `Σ_je^{−t|b_i − b_j|_∞} ≤ 4r(2/(1 − e^{−t/4}))⁴`. -/
lemma sum_exp_Idx_le (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (Λ : Set (Tor (ellT S.L S.mT))) (z₀ : Site (nn (hS S) S.mT S.k n)) {t : ℝ} (ht : 0 < t) :
    ∑ j : Idx hG S n σ Λ, Real.exp (-(t * Blocks.dinf z₀ j.1.1.2)) ≤
      4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(t / 4)))) ^ 4 := by
  classical
  set g : Fin 4 × Site (nn (hS S) S.mT S.k n) → ℝ := fun b => Real.exp (-(t * Blocks.dinf z₀ b.2)) with hg
  have hg0 : ∀ b, 0 ≤ g b := fun b => (Real.exp_pos _).le
  have h1 : ∑ j : Idx hG S n σ Λ, Real.exp (-(t * Blocks.dinf z₀ j.1.1.2)) =
      Module.finrank ℝ (HS hG) * ∑ b : {b // b ∈ bStarL S n σ Λ}, g b.1 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hg]
    rw [Finset.mul_sum]
  have h2 : ∑ b : {b // b ∈ bStarL S n σ Λ}, g b.1 ≤ ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), g b := by
    rw [Finset.sum_coe_sort (bStarL S n σ Λ) g]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hg0 b
  have h3 : ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), g b = 4 * ∑ z, Real.exp (-(t * Blocks.dinf z₀ z)) := by
    rw [Fintype.sum_prod_type]
    simp only [hg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h4 := Blocks.sum_exp_dinf_le z₀ ht
  rw [h1]
  calc (Module.finrank ℝ (HS hG) : ℝ) * ∑ b : {b // b ∈ bStarL S n σ Λ}, g b.1
      ≤ Module.finrank ℝ (HS hG) * (4 * (2 / (1 - Real.exp (-(t / 4)))) ^ 4) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (Nat.cast_nonneg _)
        rw [h3]; linarith
    _ = _ := by ring

/-- **The decay of the inverse of the matrix of the form**, from the coercivity and the entry bound. -/
theorem GamR_inv_decay (S : SeqDom) (n : ℕ) (hn : n ≤ S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT)))
    {γ κ θ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hθ : 0 < θ)
    (hcoer : ∀ x : Idx hG S n σ Λ → ℝ, γ * ∑ i, x i ^ 2 ≤ x ⬝ᵥ ((GamR hG S n ΩD U J σ Λ).mulVec x))
    (hent : ∀ i j, |GamR hG S n ΩD U J σ Λ i j| ≤ κ * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2))) :
    IsUnit (GamR hG S n ΩD U J σ Λ) ∧ ∀ i j, |(GamR hG S n ΩD U J σ Λ)⁻¹ i j| ≤
      2 / γ * Real.exp (-(min (θ / 2) (γ * θ / (6 * κ *
        (4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(θ / 16)))) ^ 4 + 1))) *
          Blocks.dinf i.1.1.2 j.1.1.2)) := by
  classical
  set a : ℝ := sp S.L S.k n with ha
  have ha0 : 0 < a := Lattices.sp_pos S.Lpos n
  set K : ℝ := 4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(θ / 16)))) ^ 4 + 1 with hK
  have hθ16 : Real.exp (-(θ / 16)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(θ / 16) < 0 by linarith); rwa [Real.exp_zero] at this
  have hK0 : 0 < K := by
    rw [hK]
    have : 0 < 1 - Real.exp (-(θ / 16)) := by linarith
    positivity
  set fe : Idx hG S n σ Λ → Tor (ellT S.L S.mT) := fun i => levelPoint S n i.1.1.2 with hfe
  have hdist : ∀ i j : Idx hG S n σ Λ, dist (fe i) (fe j) = Blocks.dinf i.1.1.2 j.1.1.2 * a := fun i j =>
    dist_levelPoint S hn _ _
  have hδ : 0 < θ / a := div_pos hθ ha0
  have hKsum : ∀ i, ∑ j, Real.exp (-(θ / a / 4) * dist (fe i) (fe j)) ≤ K := by
    intro i
    have e : ∀ j, Real.exp (-(θ / a / 4) * dist (fe i) (fe j)) =
        Real.exp (-((θ / 4) * Blocks.dinf i.1.1.2 j.1.1.2)) := fun j => by
      rw [hdist]; congr 1; field_simp
    simp only [e]
    have h := sum_exp_Idx_le hG S n σ Λ i.1.1.2 (t := θ / 4) (by positivity)
    have e2 : θ / 4 / 4 = θ / 16 := by ring
    rw [e2] at h
    rw [hK]; linarith
  have hent' : ∀ i j, |GamR hG S n ΩD U J σ Λ i j| ≤ κ * Real.exp (-(θ / a) * dist (fe i) (fe j)) := by
    intro i j
    have e : -(θ / a) * dist (fe i) (fe j) = -(θ * Blocks.dinf i.1.1.2 j.1.1.2) := by
      rw [hdist]; field_simp
    rw [e]; exact hent i j
  obtain ⟨hU, hinv⟩ := matrix_inverse_decay fe hδ hκ hγ hK0 hKsum (GamR hG S n ΩD U J σ Λ) hent' hcoer
  refine ⟨hU, fun i j => (hinv i j).trans (le_of_eq ?_)⟩
  congr 2
  rw [hdist]
  have e1 : θ / a / 2 = θ / 2 / a := by ring
  have e2 : γ * (θ / a) / (6 * κ * K) = γ * θ / (6 * κ * K) / a := by ring
  rw [e1, e2, ← min_assoc, min_self, min_div_div_right ha0.le]
  field_simp

end RetainedUnit
end CoreLean

end
