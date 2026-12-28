module

public import CoreLean.WilsonLoop.Core.StepPolymerBounds

@[expose] public section

/-!
# The sum of the bounds of a new boundary term

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`: the bounds of the terms of `P(X)`, of the subtracted regular and `𝐑`-terms, and of the collected terms add up to
`B₀e^{-κd_{n+1}(X)}`, if `B₀` is at least the sum of their constants.

* `HistoryTests.BoundaryChangeStep.newBoundary_sum_le`: **the bound of the new boundary term.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete GridMaps

namespace HistoryTests.BoundaryChangeStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The bound of the new boundary term** (Core, the proof of `thm:step-density`). The terms are, in this order: the inner integral, the determinants, the constants `𝖹`, the potentials with the
outer field, the two terms of the weights, the Jacobians; then the regular terms, the new `𝐑`-term, and the collected terms. -/
theorem newBoundary_sum_le {X : Finset (C.pi (n + 1) hk).Idx} (hX : IsConn X) {A : Finset (Site C.size)} {κ κ' κ₁ κE κR e₁ Cd b₃ b₄ b₅ b₆ b₇ β₃ β₄ β₅ β₆ βC a E₀ ϱ B₀ : ℝ} {bC : Fin n → ℝ}
    (hκ : 0 ≤ κ') (hκ' : κ' ≤ 23 / 20 * κ) (hκ₁ : κ' ≤ κ₁ - 2) (hκE : κ' + 1 ≤ κE) (hκR : κ' ≤ κR) (he₁ : 0 ≤ e₁) (hCd : 0 ≤ Cd) (hβ₄ : 0 ≤ β₄) (hβ₅ : 0 ≤ β₅) (hβ₆ : 0 ≤ β₆) (hβC : 0 ≤ βC) (ha : 0 ≤ a) (hE₀ : 0 ≤ E₀) (hϱ : 0 ≤ ϱ)
    (h₃ : b₃ ≤ β₃ * Real.exp (-(κ' * linearSize S.seqDom (n + 1) (gset S.seqDom (n + 1) X)))) (h₄ : b₄ ≤ β₄ * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X)))
    (h₅ : b₅ ≤ β₅ * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X))) (h₆ : b₆ ≤ β₆ * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X)))
    (h₇ : b₇ ≤ (S.jacobianBonds X).card * a) (hC : ∑ i, bC i ≤ βC * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X)))
    (hB : e₁ + Cd + β₃ + β₄ + β₅ + β₆ + 8 * ((C.L : ℝ) ^ (C.eM + 1)) ^ 4 * a + 2 ^ 9 * ((C.L : ℝ) ^ C.eM) ^ 4 * E₀ + ϱ + βC ≤ B₀) :
    e₁ * Real.exp (-(23 / 20 * κ * (scaleGrid S.seqDom (n + 1)).d X ∅)) + Cd * Real.exp (-(κ₁ - 2) * linearSize S.seqDom (n + 1) (gset S.seqDom (n + 1) X)) + b₃ + b₄ + b₅ + b₆ + b₇ +
        ((C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X ∩ A)).card * (E₀ * Real.exp (-κE * (C.pi (n + 1) hk).linSize X)) +
        ϱ * Real.exp (-κR * (C.pi (n + 1) hk).linSize X) + ∑ i, bC i ≤
      B₀ * Real.exp (-κ' * (C.pi (n + 1) hk).linSize X) := by
  have hd := S.linSize_eq_d hX
  have hl : linearSize S.seqDom (n + 1) (gset S.seqDom (n + 1) X) = (C.pi (n + 1) hk).linSize X := (WalkFamilies.linearSize_gset (S := S.seqDom) hk X).trans hd.symm
  have hd0 : 0 ≤ (C.pi (n + 1) hk).linSize X := (C.pi (n + 1) hk).linSize_nonneg X
  have hq : (C.pi (n + 1) hk).side / (C.cells (n + 1) hk).side = C.L ^ C.eM := by
    change C.L ^ (C.eM + (n + 1)) / C.L ^ (n + 1) = _
    rw [pow_add, Nat.mul_div_cancel _ (pow_pos C.L_pos _)]
  have k₇ : b₇ ≤ 8 * ((C.L : ℝ) ^ (C.eM + 1)) ^ 4 * a * Real.exp (-κ' * (C.pi (n + 1) hk).linSize X) := by
    rcases (S.jacobianBonds X).eq_empty_or_nonempty with h0 | ⟨u, hu⟩
    · refine h₇.trans ?_
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
    · rw [S.linSize_eq_zero_of_mem_jacobianBonds hu, mul_zero, Real.exp_zero, mul_one]
      exact h₇.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast S.card_jacobianBonds_le X) ha)
  have kE := card_pointsIn_mul_exp_le (c := C.cells (n + 1) hk) (H := C.pi (n + 1) hk) (pow_dvd_pow _ (Nat.le_add_left _ _)) hX (S' := A) (κE := κE) hE₀
  rw [hq] at kE
  push_cast at kE
  rw [hl] at h₃ ⊢
  rw [← hd]
  obtain ⟨d, hde⟩ : ∃ d, d = (C.pi (n + 1) hk).linSize X := ⟨_, rfl⟩
  rw [← hde] at h₃ h₄ h₅ h₆ hC k₇ kE hd0 ⊢
  have hκd := mul_le_mul_of_nonneg_right hκ' hd0
  obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (-κ' * d) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ (Real.exp_pos _).le
  have hr : Real.exp (-(23 / 20 * κ * d)) ≤ x := hx ▸ Real.exp_le_exp.2 (by linarith only [hκd])
  have h1 : Real.exp (-(κ' * d)) = x := by rw [hx, neg_mul]
  have h2 : Real.exp (-(κ₁ - 2) * d) ≤ x := hx ▸ Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_right hκ₁ hd0])
  have hE : Real.exp (-((κE - 1) * d)) ≤ x := hx ▸ Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_right hκE hd0])
  have hR : Real.exp (-κR * d) ≤ x := hx ▸ Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_right hκR hd0])
  rw [← hx] at k₇ ⊢
  rw [h1] at h₃
  have m := mul_le_mul_of_nonneg_right hB hx0
  linarith only [m, h₃, k₇, h₄.trans (mul_le_mul_of_nonneg_left hr hβ₄), h₅.trans (mul_le_mul_of_nonneg_left hr hβ₅), h₆.trans (mul_le_mul_of_nonneg_left hr hβ₆),
    hC.trans (mul_le_mul_of_nonneg_left hr hβC), mul_le_mul_of_nonneg_left hr he₁, mul_le_mul_of_nonneg_left h2 hCd, mul_le_mul_of_nonneg_left hR hϱ,
    kE.trans (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 ^ 9 * ((C.L : ℝ) ^ C.eM) ^ 4 * E₀))]

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
