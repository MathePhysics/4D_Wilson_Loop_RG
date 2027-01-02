module

public import CoreLean.WilsonLoop.Proof.FlatSumValue

/-!
# Histories whose flat sum is continuous at the trivial field — [WL] `eq:flat-value-ratio`

The denominator `N_n[1](1; ℓ₀)` of [WL] `eq:flat-value-ratio` is the value at `V_n = 1` of the part
of `ϱ^h_n` with the label of `ℓ₀`. The density of this part is the flat sum (`Density.flatSum`),
which is determined up to null sets. `TubeSetting.HasContinuousFlatSum` says that it has a
representative continuous at `V_n = 1`; then the value exists and is positive.

## Main definitions

* `TubeSetting.HasContinuousFlatSum`: the flat sum of `ϱ^h_n` has a representative continuous at the
  trivial field.

## Main statements

* `TubeSetting.HasContinuousFlatSum.exists_hasLabelValue_pos`: the value `N_n[1](1; ℓ₀)` exists and
  is positive.

## Implementation notes

* The condition is on the sum, as in Supplement `prop:flat-values`, and not on the single terms.
* `TubeSetting.HasJointLaws.hasContinuousFlatSum` (`Proof/FlatSumJointLaw.lean`) derives it from a
  run of the Core with the same joint laws.

## References

* [WL] `eq:flat-value-ratio`, `lem:flat-values`; Supplement `prop:flat-values`.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The flat sum of `ϱ^h_n` has a representative continuous at the trivial field** ([WL]
`eq:flat-value-ratio`; Supplement `prop:flat-values`, which evaluates the density of the part with
the label of `ℓ₀` at `V_n = 1`). -/
def HasContinuousFlatSum (n : ℕ) (hn : n ≤ S.k) : Prop :=
  ∃ g : GField G (S.cubeSystem.cellNum n) → ℂ,
    (S.historyDensity 𝔇 β x n hn).flatSum hn (S.historyForm 𝔇 β x n hn) =ᵐ[haarField G _] g ∧
      ContinuousAt g 1

variable {S 𝔇 β x}

/-- **The denominator of [WL] `eq:flat-value-ratio` exists and is positive**, `N_n[1](1; ℓ₀) > 0`:
the value at `V_n = 1` of the part of `ϱ^h_n` with the label of `ℓ₀`. -/
theorem HasContinuousFlatSum.exists_hasLabelValue_pos [ConnectedSpace G.carrier] {n : ℕ}
    {hn : n ≤ S.k} (h : S.HasContinuousFlatSum 𝔇 β x n hn) (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∃ r : ℝ, 0 < r ∧
      (S.historyDensity 𝔇 β x n hn).HasLabelValue (Label.top S.cubeSystem n hn) 1 r := by
  obtain ⟨g, hg, hc⟩ := h
  obtain ⟨hpos, hv⟩ := S.hasLabelValue_historyDensity_top_of_flatSum 𝔇 β x hR hop hx hn hnum hg hc
  exact ⟨(g 1).re, (Complex.pos_iff.1 hpos).1, by rwa [← Complex.eq_re_of_ofReal_le hpos.le]⟩

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
