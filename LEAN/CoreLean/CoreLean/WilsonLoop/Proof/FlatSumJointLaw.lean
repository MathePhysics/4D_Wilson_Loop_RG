module

public import CoreLean.WilsonLoop.Proof.ContinuousFlatSum
public import CoreLean.WilsonLoop.Proof.CoreFlatTerm
public import CoreLean.WilsonLoop.Proof.HistoryCoreRun
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.AEInvariantOfIntegral
import CoreLean.WilsonLoop.Proof.FlatSumLoop

/-!
# Equal joint laws give equal flat sums — [WL] `eq:flat-value-ratio`

The concrete history and a run of the Core divide the density of the part with the label of `ℓ₀`
into different terms: the run sums terms which the history keeps apart (Core `eq:r-exponentiation`).
Their joint laws test the label and the block field, so if these agree, the sums of the flat terms
agree at almost every block field. The flat sum of the run has a representative continuous at the
trivial field (`HistoryRun.exists_continuousAt_ae_eq_flatSum`), hence so has that of the history.

## Main statements

* `MarkedDensity.SameJointLaw.flatNumerator_ae_eq`: two loops with the same joint law have almost
  everywhere the same flat numerator.
* `MarkedDensity.SameJointLaw.flatSum_ae_eq`: the same for the loop `1` and the flat sums.
* `TubeSetting.HasJointLaws.hasContinuousFlatSum`: the flat sum of `ϱ^h_n` has a representative
  continuous at the trivial field, from a run of the Core with the same joint laws whose spaces of
  pairs agree with those of each step (`StepFrame.SeqAgree`).
* `TubeSetting.IsHistoryCoreRun.hasContinuousFlatSum`: the same for the run of a history.

## References

* [WL] `eq:flat-value-ratio`, `eq:term-integral`; Supplement `prop:flat-values`.
* Core `eq:density`, `eq:r-exponentiation`, `thm:step-density`.
-/

public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace MarkedDensity.SameJointLaw

variable {n : ℕ} {C : CubeSystem} {hn : n ≤ C.k} {s s' : MarkedDensity C G n hn}
  [Finite s.density.Index] [Finite s'.density.Index]

/-- **Two loops with the same joint law have the same flat numerator** at almost every block field
([WL] `eq:flat-value-ratio`): the joint law tests the label and the block field. The two densities
are positive, with integrable flat terms, and the loops are bounded and measurable. -/
theorem flatNumerator_ae_eq {W : ∀ i, (s.density.term i).Field → ℂ}
    {W' : ∀ i, (s'.density.term i).Field → ℂ} (e : s.SameJointLaw W s' W')
    (hp : s.density.toDensityExpansion.IsPositive) (hp' : s'.density.toDensityExpansion.IsPositive)
    (f : ∀ i, (s.density.term i).ComponentForm) (f' : ∀ i, (s'.density.term i).ComponentForm)
    (hF : ∀ i : s.density.FlatIndex hn,
      Integrable (s.density.term i).integrand (s.density.term i).measure)
    (hF' : ∀ i : s'.density.FlatIndex hn,
      Integrable (s'.density.term i).integrand (s'.density.term i).measure)
    (hW : ∀ i, Measurable (W i)) (hb : ∃ B, ∀ i y, ‖W i y‖ ≤ B)
    (hW' : ∀ i, Measurable (W' i)) (hb' : ∃ B, ∀ i y, ‖W' i y‖ ≤ B) :
    s.density.flatNumerator hn f W =ᵐ[haarField G _] s'.density.flatNumerator hn f' W' := by
  refine (s.density.integrable_flatNumerator hn f hF hW hb).ae_eq_of_forall_integral_mul_eq
    (s'.density.integrable_flatNumerator hn f' hF' hW' hb') fun g hg hg₁ ↦ ?_
  rw [s.density.integral_flatNumerator_mul hn f hp hF hW hb hg.measurable ⟨1, hg₁⟩,
    s'.density.integral_flatNumerator_mul hn f' hp' hF' hW' hb' hg.measurable ⟨1, hg₁⟩]
  exact e (·.1 = Label.top C n hn) (fun _ ω ↦ g ω.1) fun _ ↦
    ⟨hg.measurable.comp measurable_fst, 1, fun ω ↦ hg₁ ω.1⟩

/-- **Equal joint laws of the loop `1` give equal flat sums** at almost every block field ([WL]
`eq:flat-value-ratio`, `eq:term-integral`), for positive densities with integrable flat terms. -/
theorem flatSum_ae_eq (e : s.SameJointLaw (fun _ _ ↦ 1) s' fun _ _ ↦ 1)
    (hp : s.density.toDensityExpansion.IsPositive) (hp' : s'.density.toDensityExpansion.IsPositive)
    (f : ∀ i, (s.density.term i).ComponentForm) (f' : ∀ i, (s'.density.term i).ComponentForm)
    (hF : ∀ i : s.density.FlatIndex hn,
      Integrable (s.density.term i).integrand (s.density.term i).measure)
    (hF' : ∀ i : s'.density.FlatIndex hn,
      Integrable (s'.density.term i).integrand (s'.density.term i).measure) :
    s.density.flatSum hn f =ᵐ[haarField G _] s'.density.flatSum hn f' := by
  rw [← s.density.flatNumerator_one hn f, ← s'.density.flatNumerator_one hn f']
  exact e.flatNumerator_ae_eq hp hp' f f' hF hF' (fun _ ↦ measurable_const) ⟨1, by simp⟩
    (fun _ ↦ measurable_const) ⟨1, by simp⟩

end MarkedDensity.SameJointLaw

namespace ParameterConstants.TubeSetting

variable [NeZero N] {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}
  {𝔇 : RunData S.cubeSystem G} {x : ℕ → ℝ} {R : S.HistoryRun G}

/-- **The flat sum of `ϱ^h_n` has a representative continuous at the trivial field**, if the history
has the joint laws of a run of the Core ([WL] `eq:flat-value-ratio`; Supplement `prop:flat-values`).
The flat sums agree almost everywhere, and that of the run has such a representative. The
hypothesis `hD` is the clause `seqAgree` of `IsHistoryCoreRun`. -/
theorem HasJointLaws.hasContinuousFlatSum {β : ℕ → (ℕ → ℝ) → ℝ} (hJ : S.HasJointLaws 𝔇 β x R)
    (hD : ∀ j (hj : j < S.k), R.Φ.SeqAgree (R.Φ.atStep hj).D₀)
    (hε : ∀ j, 1 ≤ j → j ≤ S.k → 0 < R.Φ.c.ε j) (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    S.HasContinuousFlatSum 𝔇 β x n hn := by
  obtain ⟨g, hg, hc⟩ := R.exists_continuousAt_ae_eq_flatSum hD hε hn (R.density n hn).form
  have hs := (R.isConstructed n hn).isStepDensity
  exact ⟨g, ((hJ n hn).flatSum_ae_eq (S.isPositive_historyDensity 𝔇 β x n hn)
    (R.isPositive n hn) (S.historyForm 𝔇 β x n hn) (R.density n hn).form
    (fun i ↦ S.integrable_historyDensity 𝔇 β x hR hop hx hn hnum i.1)
    fun i ↦ hs.integrable i.1).trans hg, hc⟩

namespace IsHistoryCoreRun

variable {K : DensityConstructionConstants} {F : CoreRunNumbers G L} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ}

/-- The thresholds `ε_j` of the frame are those of the run data, hence positive (Core
`def:history`; [WL] `app:constants`). -/
theorem ε_pos (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) (hR : S.IsRunData 𝔇) (j : ℕ) :
    0 < R.Φ.c.ε j := by
  have he : R.Φ.c.ε = 𝔇.c.ε := congrArg (·.ε) h.hasNumbersOf.historyNumbers_eq
  rw [he, hR.ε_eq j]
  exact ENNReal.ofReal_pos.2 (S.couplingThreshold_ref_pos PC.A₀_pos PC.p₀ j)

/-- **The flat sum of a history with a run of the Core has a representative continuous at the
trivial field** ([WL] `eq:flat-value-ratio`, `thm:densities`; Supplement `prop:flat-values`). -/
theorem hasContinuousFlatSum (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    S.HasContinuousFlatSum 𝔇 (β₁ + βc) x n hn :=
  h.hasJointLaws.hasContinuousFlatSum h.seqAgree (fun j _ _ ↦ h.ε_pos hR j) hR hop hx hn hnum

end IsHistoryCoreRun

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
