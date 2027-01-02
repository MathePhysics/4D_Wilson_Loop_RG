module

public import CoreLean.WilsonLoop.Proof.DressedLoop
public import CoreLean.WilsonLoop.Proof.HistoryCoreRun
public import CoreLean.WilsonLoop.Proof.HistoryKeyLaw
public import CoreLean.WilsonLoop.Proof.PairSigmaPresentation

/-!
# Presenting a history key by terms of a Core run

## Main definitions and results

* `historyMembers` selects the Core terms with the label, births and volumes of a raw key.
* `mass_smulMeasure_historyStoppingTerms_eq_sum` and
  `termNumerator_smulMeasure_historyStoppingTerms_eq_sum` give the two numbers of the scaled
  key over any finite enumeration of these terms.
* `termPresentation_historyStoppingTerms_of_hasJointLaws` retains the test, rest and word
  of each member on its own summand. The dressed-loop specialization uses the values of
  the forms on the terms of the Core run.

## Implementation notes

The mass uses the joint laws for the constant loop. The numerator requires a separate
law for the carried loop. Both identities use regrouping on the raw side. An enumeration
for the second run must cover the whole key, including any terms from the extra step.
The construction does not identify the two runs' members.

## References

[WL] `thm:densities`, `eq:term-integral`, `eq:term-expectation`, `eq:history-quantities`,
`eq:dressed-loop`, `sec:cauchy-proof`. Supplement `def:matched-terms`, `lem:matched-terms`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W) (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)

/-- The terms of `R` with the given label and history data by descent
([WL] `eq:history-quantities`). The key belongs to the raw history density. -/
abbrev historyMembers (R : S.HistoryRun G)
    (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn)) : Type :=
  {j : (R.density n hn).density.Index // S.HistoryKeyIs 𝔇 β x n hn k
    ((R.density n hn).density.term j).label (R.descentRegions n hn j)}

variable (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
  (hB : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
  (D : S.StoppingTermsData 𝔇 β x W hW n hn κ) {R : S.HistoryRun G}
  {W' : ∀ j, ((R.density n hn).density.term j).Field → ℂ}

/-- Scaled mass of a history key ([WL] `eq:term-integral`, `sec:cauchy-proof`).
The joint laws for the constant loop are assumed here (expected from `thm:densities`). -/
theorem mass_smulMeasure_historyStoppingTerms_eq_sum (h : S.HasJointLaws 𝔇 β x R)
    (c : ℝ≥0) (hc : c ≠ 0)
    (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn))
    {ι : Type*} [Fintype ι] (e : ι ≃ S.historyMembers 𝔇 β x n hn R k) :
    ((S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).smulMeasure c hc).mass k =
      ∑ j, c * ((R.density n hn).density.term (e j).1).mass.toReal := by
  rw [(S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).mass_smulMeasure c hc k,
    S.mass_historyStoppingTerms_eq_of_hasJointLaws 𝔇 β x W hW n hn κ hfin hB D h k,
    ← e.tsum_eq, tsum_fintype, ENNReal.toReal_sum, Finset.mul_sum]
  exact fun j _ ↦ (R.density n hn).density.toDensityExpansion.toTermExpansion.mass_ne_top
    (R.totalMass_ne_top n hn) (e j).1

/-- Scaled numerator of a history key ([WL] `eq:term-expectation`, `sec:cauchy-proof`).
The law of the carried loop is assumed here (expected from Supplement
`prop:ensemble-operation`(ii) along the Core run). -/
theorem termNumerator_smulMeasure_historyStoppingTerms_eq_sum
    (eW : (S.markedHistory 𝔇 β x n hn).SameJointLaw (S.carriedLoop 𝔇 β x W hW n hn)
      (R.density n hn).toMarkedDensity W')
    (c : ℝ≥0) (hc : c ≠ 0)
    (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn))
    {ι : Type*} [Fintype ι] (e : ι ≃ S.historyMembers 𝔇 β x n hn R k) :
    ((S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).smulMeasure c hc).termNumerator k =
      ∑ j, c * ∫ y, W' (e j).1 y / κ ∂((R.density n hn).density.term (e j).1).weighted := by
  rw [(S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).termNumerator_smulMeasure c hc k,
    S.termNumerator_historyStoppingTerms_eq_of_sameJointLaw 𝔇 β x W hW n hn κ hfin hB D
      (R := R) eW k, ← e.tsum_eq, tsum_fintype, Finset.mul_sum]

/-- Present the scaled key of [WL] `sec:cauchy-proof` on the disjoint union of its Core
members' spaces. The two laws are assumed here (expected from [WL] `thm:densities` and
Supplement `prop:ensemble-operation`(ii)), as are the member integrals (expected from
[WL] `eq:term-integral`, `eq:term-expectation` in Supplement `def:matched-terms`(ii)
variables). No exponential form of the rests is required for this identity. -/
@[simps! test rest word]
noncomputable def termPresentation_historyStoppingTerms_of_hasJointLaws
    (h : S.HasJointLaws 𝔇 β x R)
    (eW : (S.markedHistory 𝔇 β x n hn).SameJointLaw (S.carriedLoop 𝔇 β x W hW n hn)
      (R.density n hn).toMarkedDensity W')
    (c : ℝ≥0) (hc : c ≠ 0)
    (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn))
    {X : S.historyMembers 𝔇 β x n hn R k → Type*} [∀ j, MeasurableSpace (X j)]
    {μ : ∀ j, Measure (X j)}
    (p : ∀ j, IntegralPresentation (μ j) (c * ((R.density n hn).density.term j.1).mass.toReal)
      (c * ∫ y, W' j.1 y / κ ∂((R.density n hn).density.term j.1).weighted)) :
    ((S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).smulMeasure c hc).TermPresentation k
      (Measure.sigma μ) := by
  letI : Finite (R.density n hn).density.Index :=
    IndexedDensity.finite_index (C := S.cubeSystem) (R.density n hn)
  letI := Fintype.ofFinite (S.historyMembers 𝔇 β x n hn R k)
  exact (IntegralPresentation.sigma p).congr
    (S.mass_smulMeasure_historyStoppingTerms_eq_sum 𝔇 β x W hW n hn κ hfin hB D h c hc k
      (Equiv.refl _))
    (S.termNumerator_smulMeasure_historyStoppingTerms_eq_sum 𝔇 β x W hW n hn κ hfin hB D
      (R := R) eW c hc k (Equiv.refl _))

/-- Use [WL] `eq:dressed-loop` on each Core term, with its normalisation `κ`. The forms,
the law of their values against the raw carried loop and the member presentations are
assumed here (expected from [WL] `thm:inductive-step`, Supplement `prop:ensemble-operation`(ii)
and `lem:matched-terms`). This construction does not prove the bounds on the forms. -/
noncomputable def termPresentation_historyStoppingTerms_of_dressedLoop
    (h : S.HasJointLaws 𝔇 β x R) {I : Type*} [DecidableEq I] [Fintype I] {d : I → ℕ}
    (π : ∀ i, UnitaryRep G (d i)) {γ : I → List (Bond S.cubeSystem.size)}
    (a : ℂ) (hG : G.LieInput)
    (F : ∀ j, DressedLoopForm ((R.density n hn).density.term j) γ (d := d))
    (eW : (S.markedHistory 𝔇 β x n hn).SameJointLaw (S.carriedLoop 𝔇 β x W hW n hn)
      (R.density n hn).toMarkedDensity (fun j ↦ (F j).value π a hG κ))
    (c : ℝ≥0) (hc : c ≠ 0)
    (k : (S.historyDensity 𝔇 β x n hn).historyKeys hn (S.descentRegions 𝔇 β x n hn))
    {X : S.historyMembers 𝔇 β x n hn R k → Type*} [∀ j, MeasurableSpace (X j)]
    {μ : ∀ j, Measure (X j)}
    (p : ∀ j, IntegralPresentation (μ j) (c * ((R.density n hn).density.term j.1).mass.toReal)
      (c * ∫ y, (F j.1).value π a hG κ y / κ ∂((R.density n hn).density.term j.1).weighted)) :
    ((S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).smulMeasure c hc).TermPresentation k
      (Measure.sigma μ) :=
  S.termPresentation_historyStoppingTerms_of_hasJointLaws 𝔇 β x W hW n hn κ hfin hB D
    h eW c hc k p

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
