module

public import CoreLean.WilsonLoop.Proof.InsertionDeviation
public import CoreLean.WilsonLoop.Proof.InsertionTotalRun

/-!
# Regular insertions on an arbitrary term

## Main statement

`ParameterConstants.TubeSetting.regularInsertionTotal_le_insertionTotal` bounds the sum over
ordinary groups and the cross species by the insertion total of [WL] `eq:insertion-total`.

## Implementation notes

The estimate takes a label and background with bounds on the plaquettes of their layers.
It therefore applies term by term to any density with these bounds. The cross species retain
the growth factors of [WL] `eq:cross-bound` even when the label has large-field regions.

## References

* [WL] `lem:term-bound`, `prop:old-regions`(ii), `eq:insertion-total`, `lem:cross-total`.
* Core `prop:history-regular`(ii), `eq:layer-plaquettes-all`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N L : ℕ} {G : GaugeGroup N} {PC : ParameterConstants L} {S : PC.TubeSetting}
  {Λ : ℝ} {c : DressedRunConstants Λ PC.A₁ PC.p₀} {x : ℕ → ℝ} {j₀ n : ℕ}
  {E : Ensemble (S.cubeSystem.cellNum j₀) G}

/-- **The regular sum on every term** ([WL] `lem:term-bound`, “The other terms”).
For any label and background with layer bounds at most `b > 0`, sum the ordinary bound of
`prop:old-regions`(ii) over traversals and add the cross bounds with growth `2^{n-j+1}`.
The result is at most `I_*(𝒞)` with plaquette bound `L² b` in step units. The two scale
conditions imply the distance conditions of `lem:cross-total` for every ensemble.
This is the case of `sum_traversals_add_sum_crossBound_le_insertionTotal` with the growth
factors of the run as weights. -/
theorem regularInsertionTotal_le_insertionTotal (hj : j₀ ≤ S.mT + S.k)
    (hn : n ≤ S.k) (hn₁ : 1 ≤ n) (hnj : n ≤ j₀) (hΛ : 0 < Λ)
    {ℓ : Label S.cubeSystem n} {U : GField G S.cubeSystem.size} {β : ℕ → ℝ}
    (hU : ℓ.LayerPlaquettesLE U β) {b : ℝ} (hb : 0 < b) (hβ : ∀ j ≤ n, β j ≤ b)
    {rhobar abar SR : ℝ}
    (hρ : ∀ j ≤ n, c.params.rho ((S.parameterSystem x).coupling j) ≤ rhobar)
    (habar : 0 ≤ abar) (hSR : 0 ≤ SR)
    (hα : ∀ j ∈ Icc 1 n, c.params.amplitude (S.parameterSystem x).coupling j ≤ abar)
    (hα' : ∀ j ∈ Icc 1 n, rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
      ((S.parameterSystem x).coupling j) ≤ SR)
    (h₁ : 1 ≤ c.remainder.νx / S.cubeSystem.M * (L : ℝ) ^ (j₀ - n))
    (h₂ : 1 ≤ c.ν / (2 * unitConstant Λ) / S.cubeSystem.M * (L : ℝ) ^ (j₀ - n)) :
    ∑ 𝔫 ∈ loopTraversals (S.loopPath hj E) (S.cubeSystem.L ^ n),
          ordinaryInsertionBound c.toDressedLoopConstants (S.runBounds c x E n)
            ℓ (S.loopPath hj E) U 𝔫 +
        ∑ j ∈ Icc 1 n, (S.runBounds c x E n).crossGrowth j * (S.runBounds c x E n).crossBound j ≤
      S.insertionTotal c x E n ((L : ℝ) ^ 2 * b) rhobar abar SR := by
  simp only [ordinaryInsertionBound_eq]
  rw [div_div] at h₂
  exact sum_traversals_add_sum_crossBound_le_insertionTotal hj hn hnj PC.three_le_L
    (by positivity) hρ habar hSR hα hα'
    (fun _ _ ↦ hU.deviationQuantity_le hn₁ hb hβ (c.tailRate_pos hΛ) _ _)
    (fun j _ ↦ (S.runBounds_nonneg c x E hn).crossGrowth j) (fun _ _ ↦ le_rfl)
    (fun _ hm ↦ one_le_mul_pow_mul_loopDist h₁ hm) (fun _ hm ↦ one_le_mul_pow_mul_loopDist h₂ hm)

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
