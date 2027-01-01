module

public import CoreLean.WilsonLoop.Proof.FlatSum
public import CoreLean.WilsonLoop.Proof.TrivialTermRepresentatives

/-!
# The value of the label of `ℓ₀` from the flat sum of the run — [WL] `eq:flat-value-ratio`

The denominator `N_n[1](1; ℓ₀)` of [WL] `eq:flat-value-ratio` is the value at `V_n = 1` of the part
of `ϱ^h_n` with the label of `ℓ₀`.  The density of this part is the sum of all flat terms on the
block fields (`Density.flatSum`), so its value is read off one function almost everywhere equal to
that sum and continuous at the trivial field.  No single term needs such a function.

## Main statements

* `Density.exists_continuousAt_ae_eq_flatSum`: the flat sum has a representative continuous at `V`
  if each flat term has one.
* `TubeSetting.exists_continuousAt_ae_eq_flatSum_historyDensity`: the flat sum of `ϱ^h_n` has a
  representative continuous at the trivial field.
* `TubeSetting.hasLabelValue_historyDensity_top_of_flatSum`: every such representative is positive
  at the trivial field, and its value there is the value of the part with the label of `ℓ₀`.

## Implementation notes

* The flat sum runs over every index with the label of `ℓ₀`: all fresh terms, all choices of
  components treated in the first class and all orientations, each with its own weight.
* The representative of the sum is obtained here from those of the single terms
  (`exists_continuousAt_ae_eq_integrand_historyDensity_top`), which rest on the open
  `hasContinuousRepresentativeOn_term_historyDensity_succ_of_ne_top`.  The statement on the sum is
  weaker, and it is the only one which the value needs.

## References

* [WL] `eq:flat-value-ratio`, `lem:flat-values`, `lem:background-averages`; Supplement
  `prop:flat-values`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ComplexOrder

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The flat sum has a representative continuous at `V` if each flat term has one** ([WL]
`eq:flat-value-ratio`): the finite sum of these representatives.  The converse is not claimed: the
jumps of two terms may cancel. -/
theorem Density.exists_continuousAt_ae_eq_flatSum {C : CubeSystem} {n : ℕ} (ϱ : Density C G n)
    [Finite ϱ.Index] (hn : n ≤ C.k) (f : ∀ i, (ϱ.term i).ComponentForm)
    {V : GField G (C.cellNum n)}
    (h : ∀ i : ϱ.FlatIndex hn, ∃ g : GField G (C.cellNum n) → ℂ,
      (fun V ↦ (ϱ.term i).integrand (ϱ.flatField hn f i V)) =ᵐ[haarField G _] g ∧
        ContinuousAt g V) :
    ∃ g : GField G (C.cellNum n) → ℂ,
      ϱ.flatSum hn f =ᵐ[haarField G _] g ∧ ContinuousAt g V := by
  have := Fintype.ofFinite (ϱ.FlatIndex hn)
  choose g hg hc using h
  refine ⟨fun V ↦ ∑ i, g i V, ?_, tendsto_finsetSum _ fun i _ ↦ hc i⟩
  filter_upwards [ae_all_iff.2 hg] with v hv
  rw [flatSum, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ hv i

namespace ParameterConstants.TubeSetting

variable [NeZero N] {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)
  (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The flat sum of `ϱ^h_n` has a representative continuous at the trivial field** ([WL]
`eq:flat-value-ratio`; Supplement `prop:flat-values`, which evaluates the density of the part with
the label of `ℓ₀` at `V_n = 1`).

It is proved here from the representatives of the single flat terms
(`exists_continuousAt_ae_eq_integrand_historyDensity_top`).  For the terms which the operation forms
by treating all the components of a term with large fields these rest on the open
`hasContinuousRepresentativeOn_term_historyDensity_succ_of_ne_top`. -/
theorem exists_continuousAt_ae_eq_flatSum_historyDensity [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) (htest : S.IsTestedOperationNumbers 𝔇) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∃ g : GField G (S.cubeSystem.cellNum n) → ℂ,
      (S.historyDensity 𝔇 β x n hn).flatSum hn (S.historyForm 𝔇 β x n hn) =ᵐ[haarField G _] g ∧
        ContinuousAt g 1 :=
  (S.historyDensity 𝔇 β x n hn).exists_continuousAt_ae_eq_flatSum hn _ fun i ↦
    S.exists_continuousAt_ae_eq_integrand_historyDensity_top 𝔇 β x hR hop hx hreg htest hn hnum
      i i.2

/-- **The value of the part of `ϱ^h_n` with the label of `ℓ₀` from one representative of the flat
sum** ([WL] `eq:flat-value-ratio`, `N_n[1](1; ℓ₀) > 0`): if `g` is almost everywhere equal to the
flat sum and continuous at the trivial field, `g 1` is positive and is the value of that part at
`V_n = 1`.

The flat terms are integrable (`integrable_historyDensity`) and nonnegative
(`isPositive_historyDensity`), and one of them is continuous and positive at the trivial field
(`hasContinuousPositiveTopTerm_historyDensity`, `one_mem_topReach`).  The representative is a
hypothesis; `exists_continuousAt_ae_eq_flatSum_historyDensity` gives one. -/
theorem hasLabelValue_historyDensity_top_of_flatSum [ConnectedSpace G.carrier]
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    {n : ℕ} (hn : n ≤ S.k) (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {g : GField G (S.cubeSystem.cellNum n) → ℂ}
    (hg : (S.historyDensity 𝔇 β x n hn).flatSum hn (S.historyForm 𝔇 β x n hn)
      =ᵐ[haarField G _] g) (hc : ContinuousAt g 1) :
    0 < g 1 ∧
      (S.historyDensity 𝔇 β x n hn).HasLabelValue (Label.top S.cubeSystem n hn) 1 (g 1) := by
  have h₀ := (S.hasContinuousPositiveTopTerm_historyDensity 𝔇 β x hR hop hx hn hnum).mono _
    (Set.singleton_subset_iff.2 (S.one_mem_topReach 𝔇 β x hn))
  exact ⟨Density.flatSum_representative_pos _ hn _ (S.isPositive_historyDensity 𝔇 β x n hn) h₀
      hg hc,
    Density.hasLabelValue_flatSum _ hn _
      (fun i ↦ S.integrable_historyDensity 𝔇 β x hR hop hx hn hnum i) hg hc⟩

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
