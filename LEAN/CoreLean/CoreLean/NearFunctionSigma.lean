module

public import CoreLean.NearFunctionFields
public import CoreLean.NearFunctionArith5

@[expose] public section

/-! # The sum of the numbers of the terms of the near function

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison", the second difference: the
bound `3K₀²E₀e^{−κd_j(X)}r_𝓑^{−2}e^{−2δ₆R}` of a term is summed over the terms with `X ⊂ □^{∼2}` and the action terms.

The sets of the terms lie in the cube of side `16R` about `q` (`npt_mem_cube8`), at the distance at most `16R` from `q`
(`dist_le_of_mem_cube`), so that `Σ_iΦ⁰_i ⩽ e^{δR/4}Σ_iΦ⁰_i(2 + diam X_i)^{16}e^{−δ dist(q, X_i)/64}` (`nfPhi_sum_le`),
and the right side is the first sum of `eq:near-cancellation-sum` at `x = q`.
* `dist_le_of_mem_cube`, `nfPhi_sum_le`. -/

open Set Metric

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational PairConcrete StepCubes RetainedNear

/-- **`|p − q| ⩽ 2s`** for `p` in the cube `cube q s` of `ℝ⁴`. -/
lemma dist_le_of_mem_cube {q p : P} {s : ℝ} (hp : p ∈ RetainedNear.cube q s) : dist q p ≤ 2 * s := by
  have hs : 0 ≤ s := (abs_nonneg _).trans (hp 0)
  rw [EuclideanSpace.dist_eq]
  have hi : ∀ i, dist (q i) (p i) ^ 2 ≤ s ^ 2 := fun i => by
    rw [Real.dist_eq, abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp i) 2
  have hsum : ∑ i, dist (q i) (p i) ^ 2 ≤ (2 * s) ^ 2 := by
    calc ∑ i, dist (q i) (p i) ^ 2 ≤ ∑ _i : Fin 4, s ^ 2 := Finset.sum_le_sum fun i _ => hi i
      _ = (2 * s) ^ 2 := by simp; ring
  calc Real.sqrt (∑ i, dist (q i) (p i) ^ 2) ≤ Real.sqrt ((2 * s) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * s := Real.sqrt_sq (by positivity)

variable {S : SeqDom} {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} {hj : j ≤ S.k}

/-- **`Σ_iΦ⁰_i ⩽ e^{δR/4}Σ_iΦ⁰_i(2 + diam X_i)^{16}e^{−δ dist(q, X_i)/64}`.** -/
lemma nfPhi_sum_le (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) {E₀ κ Φz δ : ℝ} (hE₀ : 0 ≤ E₀)
    (hΦz : 0 ≤ Φz) (hδ : 0 ≤ δ) :
    ∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ Φz i ≤ Real.exp (δ * ngR S n j / 4) *
      ∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ Φz i * (2 + diam (nfX k i)) ^ 16 *
        Real.exp (-δ * infDist nq (nfX k i) / 64) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hΦ : 0 ≤ nfPhi (S := S) E₀ κ Φz i := by rcases i with i | i <;> simp only [nfPhi] <;> positivity
  obtain ⟨p, hp⟩ := nfX_nonempty k i
  have hpc : p ∈ RetainedNear.cube nq (8 * ngR S n j) := by
    rw [nfX_eq] at hp
    obtain ⟨w, -, rfl⟩ := hp
    exact npt_mem_cube8 k hℓ w
  have hd : infDist nq (nfX k i) ≤ 16 * ngR S n j :=
    (infDist_le_dist_of_mem hp).trans ((dist_le_of_mem_cube hpc).trans (by linarith))
  have hdiam : 1 ≤ (2 + diam (nfX k i)) ^ 16 := one_le_pow₀ (by linarith [diam_nonneg (s := nfX k i)])
  have hexp : 1 ≤ Real.exp (δ * ngR S n j / 4) * Real.exp (-δ * infDist nq (nfX k i) / 64) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  calc nfPhi (S := S) E₀ κ Φz i = nfPhi (S := S) E₀ κ Φz i * 1 * 1 := by ring
    _ ≤ nfPhi (S := S) E₀ κ Φz i * (2 + diam (nfX k i)) ^ 16 *
          (Real.exp (δ * ngR S n j / 4) * Real.exp (-δ * infDist nq (nfX k i) / 64)) := by gcongr
    _ = Real.exp (δ * ngR S n j / 4) * (nfPhi (S := S) E₀ κ Φz i * (2 + diam (nfX k i)) ^ 16 *
          Real.exp (-δ * infDist nq (nfX k i) / 64)) := by ring

end RetainedSmallField
end CoreLean

end
