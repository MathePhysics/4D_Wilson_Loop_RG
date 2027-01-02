module

public import CoreLean.WilsonLoop.Proof.SummedHistoryNumerator
public import CoreLean.WilsonLoop.Proof.SummedEndpointHistory
public import CoreLean.WilsonLoop.Proof.StoppingTermsScale

/-!
# The summed word in the integral of a rescaled history term

The two runs in [WL] `sec:cauchy-proof` rescale their measures separately. To compare their
numerators after a change of variables we need the complex integrand on each history fibre.
The keys record the label, births and volumes by descent ([WL] `eq:history-quantities`,
Supplement `def:matched-terms`(iii)).

## Main statement

`termNumerator_historyStoppingTerms_eq_integral_of_summed` identifies the numerator at each key
with the integral of the normalised summed word and proves its integrability. The pointwise
estimate of [WL] `lem:term-bound` is a separate question.

## Implementation notes

After factoring out the rescaling, `StoppingTerms.termNumerator_eq_integral` gives the integral
of the normalised carried loop. `TermExpansion.IsSummedLoop.integral_regroupInsertion_eq`
identifies this integral with that of the normalised summed loop, even at keys of mass zero.
A summed endpoint family supplies the relation on history fibres by
`ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_history_const`.

## References

* [WL] `eq:term-integral`, `eq:term-expectation`, `thm:stopping-identity`, `sec:cauchy-proof`.
* Supplement `prop:ensemble-operation`(ii), `def:matched-terms`(iii).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W) (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)
  (hf : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
  (hb : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
  (D : S.StoppingTermsData 𝔇 β x W hW n hn κ)

local notation "ρₙ" => S.historyDensity 𝔇 β x n hn
local notation "𝔈ₙ" => DensityExpansion.toTermExpansion (Density.toDensityExpansion ρₙ)
local notation "Fₙ" => Density.historyKeyOf ρₙ hn (S.descentRegions 𝔇 β x n hn)
local notation "Tₕ" => S.historyStoppingTerms 𝔇 β x W hW n hn κ hf hb D

local instance : Countable ((ρₙ).historyKeys hn (S.descentRegions 𝔇 β x n hn)) :=
  (ρₙ).countableHistoryKeys hn (S.descentRegions 𝔇 β x n hn)

/-- At every history key, the numerator of [WL] `thm:stopping-identity` after rescaling the
measure by `c` is the integral of the regrouped word `V / κ` against that measure. The word
is integrable even at keys of mass zero and for `κ = 0` (with Lean's division by zero).

For the ensemble along a run, `totalMass_historyDensity_ne_top` and
`ChainRunSetting.norm_ensembleLoop_le_one` supply `hf` and `hb`. The relation `hs` between the
two words is assumed here (expected from Supplement `prop:ensemble-operation`(ii) for the
dressed ensemble). It identifies the integrals on each fibre without identifying the words
pointwise. -/
theorem termNumerator_historyStoppingTerms_eq_integral_of_summed
    {V : ∀ i, ((𝔈ₙ).term i).Field → ℂ}
    (hs : (𝔈ₙ).IsSummedLoop Fₙ (fun _ _ ↦ ()) (S.carriedLoop 𝔇 β x W hW n hn) V)
    (c : ℝ≥0) (hc : c ≠ 0) (k : (Tₕ).expansion.Index) :
    Integrable ((𝔈ₙ).regroupInsertion Fₙ (fun i y ↦ V i y / κ) k)
        (((Tₕ).smulMeasure c hc).expansion.term k).weighted ∧
      ((Tₕ).smulMeasure c hc).termNumerator k =
        ∫ y, (𝔈ₙ).regroupInsertion Fₙ (fun i z ↦ V i z / κ) k y
          ∂(((Tₕ).smulMeasure c hc).expansion.term k).weighted := by
  have hV := hs.div_const κ
  have hm : (((𝔈ₙ).regroup Fₙ).term k).mass ≠ ∞ :=
    ((𝔈ₙ).regroup Fₙ).mass_ne_top (((𝔈ₙ).totalMass_regroup Fₙ).trans_ne hf) k
  have hμ : (((Tₕ).smulMeasure c hc).expansion.term k).weighted =
      (c : ℝ≥0∞) • (((𝔈ₙ).regroup Fₙ).term k).weighted :=
    ExpansionTerm.weighted_smulMeasure c _
  rw [hμ, StoppingTerms.termNumerator_smulMeasure, ← Complex.real_smul]
  constructor
  · obtain ⟨B, hB⟩ := hV.exists_norm_le
    apply Integrable.smul_measure _ ENNReal.coe_ne_top
    exact ExpansionTerm.integrable_weighted_of_norm_le hm
      ((𝔈ₙ).measurable_regroupInsertion Fₙ hV.measurable k).aestronglyMeasurable
      (fun p ↦ hB p.1.1 p.2)
  · refine Eq.trans ?_ (integral_smul_measure _ (c : ℝ≥0∞)).symm
    rw [ENNReal.coe_toReal]
    apply congrArg ((c : ℝ) • ·)
    have hraw : (𝔈ₙ).IsSummedLoop Fₙ (fun _ _ ↦ ()) (S.carriedLoop 𝔇 β x W hW n hn)
        (S.carriedLoop 𝔇 β x W hW n hn) :=
      .refl (S.measurable_carriedLoop 𝔇 β x W hW n hn) hb
    have hdiv := hraw.div_const κ
    rw [(Tₕ).termNumerator_eq_integral k]
    exact (hV.integral_regroupInsertion_eq hf hdiv.measurable hdiv.exists_norm_le k).symm

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
