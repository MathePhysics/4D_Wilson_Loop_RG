module

public import CoreLean.WilsonLoop.Proof.HistoryMatching
public import CoreLean.WilsonLoop.Proof.TwoRunHistoryEstimates

/-!
# Uniqueness of the matching of descent histories

The indices of `historyTerms` record the label and each final component's birth order and
history volume. For `descentHistory` the counts continue through relics of treatments of
the second class. `PreservesHistory` requires a birth one order later in run B, at the same
shared scale, and equality of the two volumes.

## Main definitions

* `HasMatchedHistoryPairEstimates` asks for the trivial and young pair estimates for one
  history-preserving matching with the same two normalisations.

## Main statements

* `historyMatching_eq` identifies two matchings that preserve the actual component histories
  at the stopping orders of the two runs.
* `HasMatchedTerms.existsUnique_historyMatching` gives eventual unique existence assuming
  a matching of labels and a lift to histories.
* `hasHistoryPairEstimates_of_exists_matching` extends estimates for one history-preserving
  matching to every such matching by uniqueness.
* `hasHistoryPairEstimates_iff_exists_matching` reduces the universal estimate on young pairs
  to the estimate for one such matching, with the same two normalisations as the trivial pair.

## Implementation notes

The proof does not require injectivity of the label map. On the keys of the two runs,
preservation recovers both counts on each lifted component. The label, the empty large-field
region at the extra step and these counts determine the image key by
`Density.HistoryKey.AgreeShifted.right_unique`.

The comparison scales and rate constants are fixed before taking the cutoff large. At each
such cutoff, the all-small-field estimate concerns the labelled terms, while the young
estimate concerns the terms grouped by history. Uniqueness applies before rescaling either
run, so both estimates keep their original rate and normalisations.

## References

[WL] `lem:matched-decomposition`, `eq:history-quantities`, `eq:young-old`, `sec:cauchy-proof`.
Supplement `def:matched-terms`(i),(iii), `lem:matched-terms`.
-/

public section

open Filter
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

namespace ParameterConstants.TubeSetting

variable {N L n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {PC : ParameterConstants L} {S S' : PC.TubeSetting}
  {𝔇 : RunData S.cubeSystem G} {𝔇' : RunData S'.cubeSystem G}
  {β β' : ℕ → (ℕ → ℝ) → ℝ} {x x' : ℕ → ℝ}
  {hn : n ≤ S.k} {r : ℕ} {hr : r ≤ S'.k}
  {W : GField G (S.cubeSystem.cellNum 0) → ℂ} {hW : Measurable W}
  {W' : GField G (S'.cubeSystem.cellNum 0) → ℂ} {hW' : Measurable W'}
  {κ κ' : ℂ}
  {hf : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞}
  {hf' : (S'.historyDensity 𝔇' β' x' r hr).totalMass ≠ ∞}
  {hb : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B}
  {hb' : ∃ B, ∀ i y, ‖S'.carriedLoop 𝔇' β' x' W' hW' r hr i y‖ ≤ B}
  {D : S.StoppingTermsData 𝔇 β x W hW n hn κ}
  {D' : S'.StoppingTermsData 𝔇' β' x' W' hW' r hr κ'}

local notation "AH" => historyStoppingTerms S 𝔇 β x W hW n hn κ hf hb D
local notation "BH" => historyStoppingTerms S' 𝔇' β' x' W' hW' r hr κ' hf' hb' D'
local notation "HA" => descentHistory S 𝔇 β x W hW n hn κ hf hb D
local notation "HB" => descentHistory S' 𝔇' β' x' W' hW' r hr κ' hf' hb' D'

/-- Uniqueness at any two consecutive orders of shifted runs in [WL]
`lem:matched-decomposition`. The component counts in `eq:history-quantities` and
Supplement `def:matched-terms`(iii) are read from the keys. -/
private theorem IsShift.historyMatching_eq (hs : S.IsShift S') (e : r = n + 1)
    {M M' : (AH).Matching ((BH).castStep e)}
    (h : M.PreservesHistory HA ((HB).castStep e))
    (h' : M'.PreservesHistory HA ((HB).castStep e)) : M = M' := by
  subst r
  have agree
      (F : (AH).Matching (S'.historyStoppingTerms 𝔇' β' x' W' hW' (n + 1) hr κ' hf' hb' D'))
      (hF : F.PreservesHistory HA (S'.descentHistory 𝔇' β' x' W' hW' (n + 1) hr κ' hf' hb' D'))
      (a : (AH).expansion.Index) : a.1.AgreeShifted (F a).1 := by
    refine ⟨F.label_agree a, F.Z_one_eq_empty a, ?_⟩
    intro X hX Y hY he
    exact HistoryCounts.ext (hF.birth_eq a ⟨X, hX⟩ ⟨Y, hY⟩ he)
      (hF.volume_eq a ⟨X, hX⟩ ⟨Y, hY⟩ he)
  exact DFunLike.coe_injective (funext fun a ↦
    (agree M h a).right_unique hs.cubeSystem (agree M' h' a))

end ParameterConstants.TubeSetting

namespace ZeroCouplingSetting.WLConstruction

variable {N L : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}

/-- At the stopping steps of [WL] `lem:matched-decomposition`, two matchings that
preserve births and volumes by descent agree. This applies even at the stopping index
itself and does not require existence of a matching. -/
theorem historyMatching_eq {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex g q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G)
    (DA : w.StoppingTermsData hg hle hK E)
    (DB : w.StoppingTermsData hg hle (hK.trans K.le_succ) E)
    {M M' : (w.historyTerms hg hle hmq hK E DA).Matching (w.historyTermsSucc hg hle hmq hK E DB)}
    (h : M.PreservesHistory (w.descentHistory hg hle hmq hK E DA)
      (w.descentHistorySucc hg hle hmq hK E DB))
    (h' : M'.PreservesHistory (w.descentHistory hg hle hmq hK E DA)
      (w.descentHistorySucc hg hle hmq hK E DB)) : M = M' := by
  have hs := stoppingTubeSetting_isShift (w := w) (hg := hg) (hle := hle) (mT := mT) hK
  exact hs.historyMatching_eq (Nat.sub_add_comm (m := 1) hK) h h'

/-- For all sufficiently large cutoffs there is a unique matching preserving the
descent histories of [WL] `eq:history-quantities` and Supplement `def:matched-terms`(iii).
The label matching and its lift are assumed here (expected from [WL]
`lem:matched-decomposition` and Supplement `lem:matched-terms`). -/
theorem HasMatchedTerms.existsUnique_historyMatching {Λ : ℝ} (h : w.HasMatchedTerms Λ)
    (hh : w.HasHistoryMatching Λ) {mT q : ℕ} (hmq : 1 ≤ mT + q) {g : ℝ}
    (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G)
    (hE : E.Admissible Λ) (hq : w.rg.constants.qsharp E.repConst g ≤ q) :
    ∀ᶠ K : ℕ in atTop, ∀ (hK : w.rg.stoppingIndex g q < K)
      (DA : w.StoppingTermsData hg hle hK.le E)
      (DB : w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E),
      ∃! M : (w.historyTerms hg hle hmq hK.le E DA).Matching
          (w.historyTermsSucc hg hle hmq hK.le E DB),
        M.PreservesHistory (w.descentHistory hg hle hmq hK.le E DA)
          (w.descentHistorySucc hg hle hmq hK.le E DB) := by
  obtain ⟨k₀, hlabels⟩ := h mT q hmq g hg hle E hE hq
  obtain ⟨k₁, hlift⟩ := hh mT q hmq g hg hle E hE hq
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop k₁] with K hk₀ hk₁
  intro hK DA DB
  obtain ⟨M, -⟩ := hlabels K hK hk₀ DA DB
  obtain ⟨F, hF, -⟩ := hlift K hK hk₁ DA DB M
  exact ⟨F, hF, fun F' hF' ↦ historyMatching_eq hg hle hmq hK.le E DA DB hF' hF⟩

/-- Simultaneous estimates in [WL] `sec:cauchy-proof` for the trivial pair and the young
pairs of one history-preserving matching as in `lem:matched-decomposition`. The rate
constants are fixed before the cutoff. The two normalisations and the matching may depend
on the stopping data for that cutoff. -/
@[expose] def HasMatchedHistoryPairEstimates (w : P.WLConstruction T) (Λ b : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    (E : Ensemble (2 * L ^ (mT + q)) G), E.Admissible Λ →
    w.rg.constants.qsharp E.repConst g ≤ q →
    ∃ (S : ComparisonScales) (C c ρ : ℝ), 0 < c ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ᶠ K : ℕ in atTop, ∀ (hK : w.rg.stoppingIndex g q < K)
      (DA : w.StoppingTermsData hg hle hK.le E)
      (DB : w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E),
      ∃ (a d : ℝ≥0) (ha : a ≠ 0) (hd : d ≠ 0)
        (M : (w.historyTerms hg hle hmq hK.le E DA).Matching
          (w.historyTermsSucc hg hle hmq hK.le E DB)),
        M.PreservesHistory (w.descentHistory hg hle hmq hK.le E DA)
          (w.descentHistorySucc hg hle hmq hK.le E DB) ∧
        ((w.stoppingTerms hg hle hmq hK.le E DA).smulMeasure a ha).TrivialPairEstimate
          ((w.stoppingTermsSucc hg hle hmq hK.le E DB).smulMeasure d hd)
          (C * S.cauchyRate c ρ K) ∧
        (M.smulMeasure ha hd).YoungPairEstimateWith
          ((w.descentHistory hg hle hmq hK.le E DA).smulMeasure a ha) b
          (S.youngDepth K) (C * S.cauchyRate c ρ K)

/-- The trivial and young pair estimates of [WL] `sec:cauchy-proof` are assumed here
for one matching preserving the histories of `eq:history-quantities` (expected from
`lem:matched-decomposition`, `thm:lf-comparison`, `prop:stopping-shells` and Supplement
`prop:dressed-loops-two-runs`). Uniqueness gives the estimate for every such matching
with the same normalisations. -/
theorem hasHistoryPairEstimates_of_exists_matching {Λ b : ℝ}
    (h : w.HasMatchedHistoryPairEstimates Λ b) : w.HasHistoryPairEstimates Λ b := by
  intro mT q hmq g hg hle E hE hq
  obtain ⟨S, C, c, ρ, hc, hρ₀, hρ₁, hpair⟩ := h mT q hmq g hg hle E hE hq
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hpair
  refine ⟨S, C, c, ρ, k₀, hc, hρ₀, hρ₁, ?_⟩
  intro K hK hk DA DB
  obtain ⟨a, d, ha, hd, M, hM, htriv, hyoung⟩ := hk₀ K hk hK DA DB
  refine ⟨a, d, ha, hd, htriv, ?_⟩
  intro M' hM'
  -- Identify the matchings on the original history keys before rescaling the measures.
  rw [historyMatching_eq hg hle hmq hK.le E DA DB hM' hM]
  exact hyoung

/-- In the pair estimates of [WL] `sec:cauchy-proof`, it suffices to compare the young
pairs of one matching preserving descent histories (`eq:young-old`). Both estimates
use the same normalisations, chosen after the stopping data. The forward implication
uses the label matching and its lift, assumed here (expected from [WL]
`lem:matched-decomposition` and Supplement `lem:matched-terms`). The reverse implication
uses only uniqueness. -/
theorem hasHistoryPairEstimates_iff_exists_matching {Λ b : ℝ}
    (ht : w.HasMatchedTerms Λ) (hh : w.HasHistoryMatching Λ) :
    w.HasHistoryPairEstimates Λ b ↔ w.HasMatchedHistoryPairEstimates Λ b := by
  constructor
  · intro h mT q hmq g hg hle E hE hq
    obtain ⟨S, C, c, ρ, k₀, hc, hρ₀, hρ₁, hpair⟩ := h mT q hmq g hg hle E hE hq
    refine ⟨S, C, c, ρ, hc, hρ₀, hρ₁, ?_⟩
    filter_upwards [eventually_ge_atTop k₀,
      ht.existsUnique_historyMatching hh hmq hg hle E hE hq] with K hk₀ hmatch
    intro hK DA DB
    obtain ⟨a, d, ha, hd, htriv, hyoung⟩ := hpair K hK hk₀ DA DB
    obtain ⟨M, hM⟩ := (hmatch hK DA DB).exists
    exact ⟨a, d, ha, hd, M, hM, htriv, hyoung M hM⟩
  · exact hasHistoryPairEstimates_of_exists_matching

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
