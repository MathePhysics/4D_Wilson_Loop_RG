module

public import CoreLean.RetainedFluctuationPropagatorWeightedPair

@[expose] public section

/-! Uniform domination of the coefficients of the fluctuation bounds. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom

/-- The fine cutoff coefficient can use uniform upper bounds on the
spacing loss, the displacement, and the current size. -/
theorem retainedFluctuation_C5_coefficient_mono (L N : ℕ)
    {ρ t t' α α' C B₀ Bβ B'β c γ γ' Bfine CQ : ℝ}
    (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (htt' : t ≤ t')
    (hα : 0 ≤ α) (hαα' : α ≤ α') (hC : 0 ≤ C)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β) (hc : 0 ≤ c)
    (hγ : 0 ≤ γ) (hγγ' : γ ≤ γ') (hBfine : 0 ≤ Bfine) (hCQ : 0 ≤ CQ) :
    retainedFluctuationC5Coefficient L N ρ t α C B₀ Bβ B'β c γ Bfine CQ ≤
      retainedFluctuationC5Coefficient L N ρ t' α' C B₀ Bβ B'β c γ' Bfine CQ := by
  have ht' := ht.trans htt'
  have hα' := hα.trans hαα'
  have hγ' := hγ.trans hγγ'
  dsimp only [retainedFluctuationC5Coefficient]
  gcongr

/-- The fluctuation block coefficient is monotone in the displacement
size and the fine cutoff coefficient. -/
theorem retainedFluctuation_block_coefficient_mono (L N : ℕ)
    {ρ α α' C B₀ Bβ B'₀ c Bfine Bback Bback' Bh Krow : ℝ}
    (hρ : 0 ≤ ρ) (hα : 0 ≤ α) (hαα' : α ≤ α') (hC : 0 ≤ C)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hc : 0 ≤ c)
    (hBfine : 0 ≤ Bfine) (hBback : 0 ≤ Bback) (hBback' : Bback ≤ Bback')
    (hBh : 0 ≤ Bh) (hKrow : 0 ≤ Krow) :
    retainedFluctuationBlockCoefficient L N ρ α C B₀ Bβ B'₀ c Bfine Bback Bh Krow ≤
      retainedFluctuationBlockCoefficient L N ρ α' C B₀ Bβ B'₀ c Bfine Bback' Bh Krow := by
  have hα' := hα.trans hαα'
  have hBback₀' := hBback.trans hBback'
  dsimp only [retainedFluctuationBlockCoefficient]
  gcongr

/-- One block constant works for every sequence with the same ratio.
The separation bound supplies the uniform spacing-loss parameter. -/
theorem retainedFluctuation_uniform_block_coefficient (S : SeqDom) (L N : ℕ) (hSL : S.L = L)
    {r ρ α α' C B₀ Bβ B'₀ B'β c γ γ' Bfine CQ Bh Krow : ℝ}
    (hρ : 0 ≤ ρ)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hα : 0 ≤ α) (hαα' : α ≤ α') (hC : 0 ≤ C)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hB'β : 0 ≤ B'β) (hc : 0 ≤ c)
    (hγ : 0 ≤ γ) (hγγ' : γ ≤ γ') (hBfine : 0 ≤ Bfine) (hCQ : 0 ≤ CQ)
    (hBh : 0 ≤ Bh) (hKrow : 0 ≤ Krow) :
    let t := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let Bback := retainedFluctuationC5Coefficient S.L N ρ t α C B₀ Bβ B'β c γ Bfine CQ
    let B'back := retainedFluctuationC5Coefficient L N ρ (r / 64) α' C B₀ Bβ B'β c γ' Bfine CQ
    retainedFluctuationBlockCoefficient S.L N ρ α C B₀ Bβ B'₀ c Bfine Bback Bh Krow ≤
      retainedFluctuationBlockCoefficient L N ρ α' C B₀ Bβ B'₀ c Bfine B'back Bh Krow := by
  intro t Bback B'back
  have hLog : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.Lpos)
  have ht : 0 ≤ t := div_nonneg hLog S.RMS_pos.le
  have htr : t ≤ r / 64 := by
    apply (div_le_iff₀ S.RMS_pos).2
    linarith only [hScale]
  have hBack : Bback ≤ B'back := by
    dsimp only [Bback, B'back]
    rw [hSL]
    exact retainedFluctuation_C5_coefficient_mono L N hρ ht htr hα hαα' hC
      hB₀ hBβ hB'β hc hγ hγγ' hBfine hCQ
  have hBback : 0 ≤ Bback := by dsimp only [Bback, retainedFluctuationC5Coefficient]; positivity
  rw [hSL]
  exact retainedFluctuation_block_coefficient_mono L N hρ hα hαα' hC hB₀ hBβ hB'₀ hc
    hBfine hBback hBack hBh hKrow

end CoreLean.WalkLocal
