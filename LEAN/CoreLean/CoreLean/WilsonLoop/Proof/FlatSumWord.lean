module

public import CoreLean.WilsonLoop.Proof.ConditionalWord

/-!
# The conditional word is a quotient of two flat sums — [WL] `eq:flat-value-ratio`

The conditional word `N_n[W](1; ℓ₀) / N_n[1](1; ℓ₀)` of a run (`TubeSetting.conditionalWord`) is the
quotient of the values at `V_n = 1` of the parts of the numerator and of the density with the label
of `ℓ₀`.  Several terms may carry this label.  The densities of the two parts are the flat numerator
(`Density.flatNumerator`, with the carried loop on each term) and the flat sum (`Density.flatSum`),
so the word is the quotient of the values at the trivial field of one representative of each,
continuous there.  If the flat numerator is the flat sum times a function `v` continuous at the
trivial field, the word is `v 1`.

## Main statements

* `TubeSetting.hasLabelValue_numeratorDensity_top_of_flatNumerator`: the value of the part of `N_n`
  with the label of `ℓ₀`, from one representative of the flat numerator.
* `TubeSetting.conditionalWord_eq_div_of_flatNumerator`: the word is the quotient of the two values.
* `TubeSetting.conditionalWord_eq_of_ae_eq_flatSum_mul`: the word is the value of the factor `v`.

## Implementation notes

* The sums run over every index with the label of `ℓ₀`, whatever fresh term, choice of components or
  orientation it records, each with its own weight.  No uniqueness of the index is assumed, in
  contrast to `TubeSetting.conditionalWord_eq_carriedLoop`.
* The representatives are hypotheses.  For the flat sum
  `TubeSetting.exists_continuousAt_ae_eq_flatSum_historyDensity` gives one.  The factor `v` need not
  be the carried loop of any single term.

## References

* [WL] `eq:flat-value-ratio`, `lem:flat-values`; Supplement `prop:ensemble-operation`,
  `prop:flat-values`.
-/

public section

open MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W)

/-- **The value of the part of `N_n` with the label of `ℓ₀` from one representative of the flat
numerator** ([WL] `eq:flat-value-ratio`, `N_n[W](1; ℓ₀)`), for a bounded observable `W`: if `g'` is
almost everywhere equal to the sum of the flat terms of `ϱ^h_n`, each times its carried loop, and
continuous at the trivial field, that part has the value `g' 1` at `V_n = 1`. -/
theorem hasLabelValue_numeratorDensity_top_of_flatNumerator (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hb : ∃ B, ∀ V, ‖W V‖ ≤ B) {g' : GField G (S.cubeSystem.cellNum n) → ℂ}
    (hg' : (S.historyDensity 𝔇 β x n hn).flatNumerator hn (S.historyForm 𝔇 β x n hn)
      (S.carriedLoop 𝔇 β x W hW n hn) =ᵐ[haarField G _] g') (hc' : ContinuousAt g' 1) :
    (S.numeratorDensity 𝔇 β x W hW n hn).HasLabelValue (Label.top S.cubeSystem n hn) 1 (g' 1) := by
  obtain ⟨B, hB⟩ := hb
  have hm := S.measurable_carriedLoop 𝔇 β x W hW n hn
  have : Finite (S.numeratorDensity 𝔇 β x W hW n hn).Index :=
    inferInstanceAs (Finite (S.historyDensity 𝔇 β x n hn).Index)
  rw [← Density.flatSum_mulIntegrand _ hn _ _ hm] at hg'
  exact Density.hasLabelValue_flatSum (S.numeratorDensity 𝔇 β x W hW n hn) hn _
    (fun i ↦ (S.integrable_historyDensity 𝔇 β x hR hop hx hn hnum i.1).mul_bdd (c := B)
      (hm i.1).aestronglyMeasurable
      (.of_forall (S.norm_carriedLoop_le 𝔇 β x W hW hR hop hx hn hnum hB i.1))) hg' hc'

/-- **The conditional word is the quotient of two flat sums** ([WL] `eq:flat-value-ratio`), for a
bounded observable `W`: if `g` and `g'` are almost everywhere equal to the flat sum of `ϱ^h_n` and
to its flat numerator with the carried loop, and continuous at the trivial field, the word is
`g' 1 / g 1`.  The denominator is positive (`hasLabelValue_historyDensity_top_of_flatSum`).  The two
representatives are assumed here (expected from Supplement `prop:flat-values`, which evaluates both
densities at `V_n = 1`). -/
theorem conditionalWord_eq_div_of_flatNumerator [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    {n : ℕ} (hn : n ≤ S.k) (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hb : ∃ B, ∀ V, ‖W V‖ ≤ B) {g g' : GField G (S.cubeSystem.cellNum n) → ℂ}
    (hg : (S.historyDensity 𝔇 β x n hn).flatSum hn (S.historyForm 𝔇 β x n hn)
      =ᵐ[haarField G _] g) (hc : ContinuousAt g 1)
    (hg' : (S.historyDensity 𝔇 β x n hn).flatNumerator hn (S.historyForm 𝔇 β x n hn)
      (S.carriedLoop 𝔇 β x W hW n hn) =ᵐ[haarField G _] g') (hc' : ContinuousAt g' 1) :
    S.conditionalWord 𝔇 β x W hW n hn = g' 1 / g 1 := by
  rw [conditionalWord,
    (S.hasLabelValue_numeratorDensity_top_of_flatNumerator 𝔇 β x W hW hR hop hx hn hnum hb hg'
      hc').labelValue_eq,
    (S.hasLabelValue_historyDensity_top_of_flatSum 𝔇 β x hR hop hx hn hnum hg hc).2.labelValue_eq]

/-- **The conditional word is the value of a summed loop** ([WL] `eq:flat-value-ratio`; Supplement
`prop:ensemble-operation`), for a bounded observable `W`: if the flat numerator of `ϱ^h_n` with the
carried loop is, at almost every block field, the flat sum times `v`, and `v` and a representative
`g` of the flat sum are continuous at the trivial field, the word is `v 1`.  The identity is assumed
here (expected from `prop:ensemble-operation`, where `v` is the quotient `Ξ^𝒞 / Ξ`);
`Density.ae_flatNumerator_eq_flatSum_mul` gives it from a loop with the sums of the carried loops
over the fibres of a key. -/
theorem conditionalWord_eq_of_ae_eq_flatSum_mul [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    {n : ℕ} (hn : n ≤ S.k) (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hb : ∃ B, ∀ V, ‖W V‖ ≤ B) {g v : GField G (S.cubeSystem.cellNum n) → ℂ}
    (hg : (S.historyDensity 𝔇 β x n hn).flatSum hn (S.historyForm 𝔇 β x n hn)
      =ᵐ[haarField G _] g) (hc : ContinuousAt g 1) (hv : ContinuousAt v 1)
    (h : ∀ᵐ V ∂haarField G (S.cubeSystem.cellNum n),
      (S.historyDensity 𝔇 β x n hn).flatNumerator hn (S.historyForm 𝔇 β x n hn)
        (S.carriedLoop 𝔇 β x W hW n hn) V =
      (S.historyDensity 𝔇 β x n hn).flatSum hn (S.historyForm 𝔇 β x n hn) V * v V) :
    S.conditionalWord 𝔇 β x W hW n hn = v 1 := by
  have h1 := (S.hasLabelValue_historyDensity_top_of_flatSum 𝔇 β x hR hop hx hn hnum hg hc).1
  rw [S.conditionalWord_eq_div_of_flatNumerator 𝔇 β x W hW hR hop hx hn hnum hb hg hc
    (g' := fun V ↦ g V * v V) ?_ (hc.mul hv), mul_div_cancel_left₀ _ h1.ne']
  filter_upwards [h, hg] with V hV hgV
  rw [hV, hgV]

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
