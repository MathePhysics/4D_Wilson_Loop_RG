module

public import CoreLean.WilsonLoop.Proof.StoppingTermEstimates
public import CoreLean.WilsonLoop.Proof.StoppingTermsLoop
public import CoreLean.WilsonLoop.Proof.SummedLoop

/-!
# The labelled terms at the stopping step with a summed loop

[WL] `thm:stopping-identity` writes the renormalised expectation as `∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ`, over the
labelled terms `ℓ` of the density of the stopping step.  In `TubeSetting.stoppingTerms` the loops
`Ŵ_ℓ` are the normalised carried loops of the run of a history, where the terms which an
`𝐑`-operation sums are still separate.  The estimates of [WL] are for the loop of
the sum, the quotient `Ξ^𝒞 / Ξ` of Supplement `S-prop:ensemble-operation`(ii).

This file puts in the place of the carried loops any loop with the same sum of integrals over the
terms of each label (`TermExpansion.IsSummedLoop` with the label as key and no observable).  The
terms, their masses and labels stay those of the run.  The weighted expectations of the terms do not
change, so that the identity at the stopping step holds with the new loop, and the two families of
stopping terms have the same numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ`.  What changes is the loop as a function of
the fields, which the bounds of [WL] `lem:term-bound` read.

## Main definitions

* `ParameterConstants.TubeSetting.SummedStoppingTermsData`: a loop with the sums of the carried loop
  over each label, and the form of this loop on `ℓ₀`.
* `ParameterConstants.TubeSetting.summedStoppingTerms`: the labelled terms at the stopping step with
  this loop.
* `ParameterConstants.TubeSetting.rawStoppingTermsData`: data of the carried loop on `ℓ₀` which
  exist for every run, with the whole loop as family sum.
* `ZeroCouplingSetting.WLConstruction.SummedStoppingTermsData`,
  `ZeroCouplingSetting.WLConstruction.summedStoppingTerms`: the same for the run of the target of a
  construction of [WL].

## Main statements

* `ParameterConstants.TubeSetting.summedStoppingTerms_eq_tsum`: **[WL] `eq:stopping-identity`** with
  the summed loop, for the number `∫ N_n / (∑_ℓ Z_ℓ · κ)`.
* `ParameterConstants.TubeSetting.summedStoppingTerms_eq_replaceLoop`: the terms with the summed
  loop are those with the carried loop, with another loop (`StoppingTerms.replaceLoop`).
* `ParameterConstants.TubeSetting.termNumerator_summedStoppingTerms`: the numerators of the terms
  are those of the terms with the carried loop.
* `ParameterConstants.TubeSetting.largeFieldWeight_summedStoppingTerms_iff`: [WL]
  `prop:large-field-weight`, which reads the masses only, is the same statement for both families.

## Implementation notes

* That a summed loop with the bounds of [WL] exists is not proved here: the loop is part of the
  data.  The carried loop itself is one (`SummedStoppingTermsData.ofStoppingTermsData`).
* The data on `ℓ₀` and the finiteness of the mass and the bound of the carried loop are arguments,
  as in `TubeSetting.stoppingTerms`; `WLConstruction.summedStoppingTerms` derives the last two from
  the run.

## References

* [WL] `sec:identity`: `eq:term-integral`, `eq:term-expectation`, `thm:stopping-identity`,
  `eq:stopping-identity`; `sec:two-integrals`, `eq:two-integrals`; `prop:large-field-weight`.
* Supplement `S-prop:ensemble-operation`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The run of a history -/

namespace ParameterConstants.TubeSetting

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} {PC : ParameterConstants L}
  (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
  (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W)

/-- **A summed loop on the labelled terms at the stopping step, with its form on `ℓ₀`** ([WL]
`thm:stopping-identity`; Supplement `S-prop:ensemble-operation`(ii)): a loop on the terms of `ϱ^h_n`
which has, over the terms of each label, the same sum of integrals as the carried loop
(`TermExpansion.IsSummedLoop` with the label as key; the observable is constant, so that the sums
are compared only after the integration over all fields), and the form
`e^{E_const} [∏ᵢ f^{(i)} + ∑_{𝔅 ≠ ∅} Q(𝔅) w(𝔅)]` of this loop divided by `κ` on the support of `ℓ₀`.

As in `StoppingTermsData`, the objects of the form are supplied and not tied to those of [WL]. The
loop is not divided by `κ`. -/
structure SummedStoppingTermsData (n : ℕ) (hn : n ≤ S.k) (κ : ℂ) where
  /-- The loop on the separate terms of the density. -/
  loop : ∀ i, ((S.historyDensity 𝔇 β x n hn).term i).Field → ℂ
  /-- The loop has the sums of the carried loop over the terms of each label. -/
  isSummedLoop : (S.historyDensity 𝔇 β x n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
    (DensityExpansion.labelOf _) (fun _ _ ↦ ()) (S.carriedLoop 𝔇 β x W hW n hn) loop
  /-- The constant `E_const` of the exponent on `ℓ₀` ([WL] `def:dressed-loop`(iv)). -/
  loopConstant : ℂ
  /-- The product `∏ᵢ f^{(i)}` of the leading words on `ℓ₀` ([WL] `sec:coarse-loop`). -/
  leadingWord : ((S.historyDensity 𝔇 β x n hn).labelledTerms.term
    ((S.historyDensity 𝔇 β x n hn).trivialTerm hn)).Field → ℂ
  /-- The sum `∑_{𝔅 ≠ ∅} Q(𝔅) w(𝔅)` over the nonempty families on `ℓ₀`. -/
  familySum : ((S.historyDensity 𝔇 β x n hn).labelledTerms.term
    ((S.historyDensity 𝔇 β x n hn).trivialTerm hn)).Field → ℂ
  /-- The loop divided by `κ` has the form of [WL] `eq:stopping-identity` on the support of `ℓ₀`. -/
  loop_trivialTerm : ∀ y, ((S.historyDensity 𝔇 β x n hn).labelledTerms.term
      ((S.historyDensity 𝔇 β x n hn).trivialTerm hn)).integrand y ≠ 0 →
    loop y.1.1 y.2 / κ = Complex.exp loopConstant * (leadingWord y + familySum y)

/-- **Data of the carried loop on `ℓ₀` which exist for every run**: the constant and the leading
word are `0` and the whole normalised loop is the family sum. The masses and the numerators of
`stoppingTerms` do not depend on its data, and these serve where no bound of the form is used. -/
def rawStoppingTermsData (n : ℕ) (hn : n ≤ S.k) (κ : ℂ) :
    S.StoppingTermsData 𝔇 β x W hW n hn κ where
  loopConstant := 0
  leadingWord := 0
  familySum := S.stoppingLoop 𝔇 β x W hW n hn κ _
  stoppingLoop_trivialTerm _ _ := by simp

/-- Data of the carried loop on `ℓ₀` exist for every run (`rawStoppingTermsData`). -/
instance nonempty_stoppingTermsData (n : ℕ) (hn : n ≤ S.k) (κ : ℂ) :
    Nonempty (S.StoppingTermsData 𝔇 β x W hW n hn κ) :=
  ⟨S.rawStoppingTermsData 𝔇 β x W hW n hn κ⟩

variable {S 𝔇 β x W hW} in
/-- The carried loop is a summed loop, if it is bounded: data of its form on `ℓ₀` give data of a
summed loop. -/
def SummedStoppingTermsData.ofStoppingTermsData {n : ℕ} {hn : n ≤ S.k} {κ : ℂ}
    (hB : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
    (D : S.StoppingTermsData 𝔇 β x W hW n hn κ) : S.SummedStoppingTermsData 𝔇 β x W hW n hn κ where
  loop := S.carriedLoop 𝔇 β x W hW n hn
  isSummedLoop := .refl (S.measurable_carriedLoop 𝔇 β x W hW n hn) hB
  loopConstant := D.loopConstant
  leadingWord := D.leadingWord
  familySum := D.familySum
  loop_trivialTerm := D.stoppingLoop_trivialTerm

section Terms

variable (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)
  (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
  (hB : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
  (D : S.SummedStoppingTermsData 𝔇 β x W hW n hn κ)

include hfin hB in
/-- **The summand of a label in the identity at the stopping step does not see the replacement of
the loop** ([WL] `eq:term-expectation`): `w_ℓ ⟨Ŵ_ℓ⟩_ℓ` is the same for the summed loop and for the
carried loop, both divided by `κ`. -/
theorem weight_smul_expect_summedLoop
    (ℓ : (S.historyDensity 𝔇 β x n hn).labelledTerms.Index) :
    (S.historyDensity 𝔇 β x n hn).labelledTerms.weight ℓ •
        ((S.historyDensity 𝔇 β x n hn).labelledTerms.term ℓ).expect
          (fun y ↦ D.loop y.1.1 y.2 / κ) =
      (S.historyDensity 𝔇 β x n hn).labelledTerms.weight ℓ •
        ((S.historyDensity 𝔇 β x n hn).labelledTerms.term ℓ).expect
          (S.stoppingLoop 𝔇 β x W hW n hn κ ℓ) := by
  obtain ⟨B, hB⟩ := hB
  exact (D.isSummedLoop.div_const κ).weight_smul_expect_eq hfin
    (fun i ↦ (S.measurable_carriedLoop 𝔇 β x W hW n hn i).div_const κ)
    ⟨B / ‖κ‖, fun i y ↦ by rw [norm_div]; gcongr; exact hB i y⟩ ℓ

include hfin hB in
/-- **[WL] `eq:stopping-identity` with the summed loop**: if the total mass of `ϱ^h_n` is finite and
the carried loop bounded, `∫ N_n / (∑_ℓ Z_ℓ · κ) = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ` for the summed loop divided by
`κ`. -/
theorem summedStoppingTerms_eq_tsum :
    S.stoppingValue 𝔇 β x W hW n hn κ =
      ∑' ℓ, (S.historyDensity 𝔇 β x n hn).labelledTerms.weight ℓ •
        ((S.historyDensity 𝔇 β x n hn).labelledTerms.term ℓ).expect
          (fun y ↦ D.loop y.1.1 y.2 / κ) := by
  rw [tsum_congr (S.weight_smul_expect_summedLoop 𝔇 β x W hW n hn κ hfin hB D)]
  obtain ⟨B, hB⟩ := hB
  exact (S.hasSum_weight_smul_expect_stoppingLoop 𝔇 β x W hW n hn κ hfin hB).tsum_eq.symm

/-- **The labelled terms at the stopping step with the summed loop** ([WL] `sec:identity`,
`thm:stopping-identity`): the labelled terms of `ϱ^h_n` with their masses and labels, as in
`stoppingTerms`, and on each the summed loop divided by `κ`, with its form on `ℓ₀`. -/
def summedStoppingTerms : StoppingTerms (S.stoppingValue 𝔇 β x W hW n hn κ) L n :=
  { S.stoppingTerms 𝔇 β x W hW n hn κ hfin hB (S.rawStoppingTermsData 𝔇 β x W hW n hn κ) with
    dressedLoop := fun _ y ↦ D.loop y.1.1 y.2 / κ
    measurable_dressedLoop := fun ℓ ↦
      (TermExpansion.measurable_regroupInsertion _ _ D.isSummedLoop.measurable ℓ).div_const κ
    loopConstant := D.loopConstant
    leadingWord := D.leadingWord
    familySum := D.familySum
    eq_tsum := summedStoppingTerms_eq_tsum S 𝔇 β x W hW n hn κ hfin hB D
    dressedLoop_trivialTerm := D.loop_trivialTerm }

/-- With the carried loop as summed loop, the terms are those of `stoppingTerms`. -/
theorem summedStoppingTerms_ofStoppingTermsData (D' : S.StoppingTermsData 𝔇 β x W hW n hn κ) :
    S.summedStoppingTerms 𝔇 β x W hW n hn κ hfin hB (.ofStoppingTermsData hB D') =
      S.stoppingTerms 𝔇 β x W hW n hn κ hfin hB D' :=
  rfl

variable (D' : S.StoppingTermsData 𝔇 β x W hW n hn κ)

/-- The summed loop as another loop on the terms with the carried loop
(`StoppingTerms.LoopReplacement`), for any data `D'` of the latter on `ℓ₀`. The weighted
expectations agree by `weight_smul_expect_summedLoop`. -/
def summedLoopReplacement : (S.stoppingTerms 𝔇 β x W hW n hn κ hfin hB D').LoopReplacement where
  loop := (S.summedStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).dressedLoop
  measurable_loop := (S.summedStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).measurable_dressedLoop
  loopConstant := D.loopConstant
  leadingWord := D.leadingWord
  familySum := D.familySum
  weight_smul_expect_eq := S.weight_smul_expect_summedLoop 𝔇 β x W hW n hn κ hfin hB D
  loop_trivialTerm := D.loop_trivialTerm

/-- **The terms with the summed loop are the terms with the carried loop, with another loop**
(`StoppingTerms.replaceLoop`; [WL] `eq:term-expectation`, Supplement `S-prop:ensemble-operation`),
for any data `D'` of the carried loop on `ℓ₀`. In particular the terms, the labels, the masses and
the numerators of the two families are the same (`StoppingTerms.expansion_replaceLoop`,
`label_replaceLoop`, `mass_replaceLoop`, `totalMass_replaceLoop`, `termNumerator_replaceLoop`). -/
theorem summedStoppingTerms_eq_replaceLoop :
    S.summedStoppingTerms 𝔇 β x W hW n hn κ hfin hB D =
      (S.stoppingTerms 𝔇 β x W hW n hn κ hfin hB D').replaceLoop
        (S.summedLoopReplacement 𝔇 β x W hW n hn κ hfin hB D D') :=
  rfl

/-- The terms with the summed loop are the terms with the carried loop, with some other loop
(`summedStoppingTerms_eq_replaceLoop`). -/
theorem exists_summedStoppingTerms_eq_replaceLoop :
    ∃ R : (S.stoppingTerms 𝔇 β x W hW n hn κ hfin hB D').LoopReplacement,
      S.summedStoppingTerms 𝔇 β x W hW n hn κ hfin hB D =
        (S.stoppingTerms 𝔇 β x W hW n hn κ hfin hB D').replaceLoop R :=
  ⟨_, S.summedStoppingTerms_eq_replaceLoop 𝔇 β x W hW n hn κ hfin hB D D'⟩

/-- **The numerators of the terms do not see the replacement of the loop** ([WL]
`eq:term-integral`, `eq:term-expectation`): `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` is the same for the terms with the summed
loop and for those with the carried loop, for any data `D'` of the latter on `ℓ₀`
(`StoppingTerms.termNumerator_replaceLoop`). -/
theorem termNumerator_summedStoppingTerms
    (ℓ : (S.summedStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).expansion.Index) :
    (S.summedStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).termNumerator ℓ =
      (S.stoppingTerms 𝔇 β x W hW n hn κ hfin hB D').termNumerator ℓ :=
  StoppingTerms.termNumerator_replaceLoop _
    (S.summedLoopReplacement 𝔇 β x W hW n hn κ hfin hB D D') ℓ

/-- **[WL] `prop:large-field-weight` is the same statement for the terms with the summed loop and
those with the carried loop**: it reads only the masses and the labels
(`StoppingTerms.largeFieldWeight_replaceLoop_iff`). -/
theorem largeFieldWeight_summedStoppingTerms_iff {Bh δ : ℝ} :
    (S.summedStoppingTerms 𝔇 β x W hW n hn κ hfin hB D).LargeFieldWeight Bh δ ↔
      (S.stoppingTerms 𝔇 β x W hW n hn κ hfin hB D').LargeFieldWeight Bh δ := by
  rw [S.summedStoppingTerms_eq_replaceLoop 𝔇 β x W hW n hn κ hfin hB D D',
    StoppingTerms.largeFieldWeight_replaceLoop_iff]

end Terms

end ParameterConstants.TubeSetting

/-! ### The run of a construction of [WL] -/

namespace ZeroCouplingSetting.WLConstruction

variable [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)
  {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)

/-- **A summed loop on the labelled terms of the run of the target at the stopping step**, with its
form on `ℓ₀` (`TubeSetting.SummedStoppingTermsData`; [WL] `thm:stopping-identity`), for the
observable `W_𝒞` and the normalisation `∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`. -/
abbrev SummedStoppingTermsData {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) : Type :=
  (w.stoppingTubeSetting hg hle mT q K hK).SummedStoppingTermsData
    (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK)) (w.flowCoeff hg hle K)
    (w.rg.invSq K gbar) (w.stoppingObservable hg hle hK E) (measurable_stoppingObservable hK E)
    (K - w.rg.stoppingIndex gbar q) le_rfl
    (E.loops.map fun p ↦ w.rg.normalisation K q gbar p.1 p.2).prod

/-- **The labelled terms of the run of the target at the stopping step with a summed loop** ([WL]
`sec:identity`, `thm:stopping-identity`), for `m_T + q ≥ 1`: the terms of `stoppingTerms`, with the
loop and the form on `ℓ₀` of the data `D`. The finiteness of the mass and the bound of the carried
loop are those of the run. -/
def summedStoppingTerms {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) (D : w.SummedStoppingTermsData hg hle hK E) :
    StoppingTerms (w.stoppingValue hg hle hK E) L (K - w.rg.stoppingIndex gbar q) :=
  (w.stoppingTubeSetting hg hle mT q K hK).summedStoppingTerms
    (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK)) (w.flowCoeff hg hle K)
    (w.rg.invSq K gbar) (w.stoppingObservable hg hle hK E) (measurable_stoppingObservable hK E)
    _ le_rfl _
    ((w.stoppingTubeSetting hg hle mT q K hK).totalMass_historyDensity_ne_top _ _ _
      (w.runFamily.isRunData _) (isOperationNumbers_levelTubeSetting _ hmq)
      (isHistory_levelTubeSetting _) le_rfl (isStepNumbers_levelTubeSetting _))
    ⟨1, (w.stoppingTubeSetting hg hle mT q K hK).norm_carriedLoop_le _ _ _ _ _
      (w.runFamily.isRunData _) (isOperationNumbers_levelTubeSetting _ hmq)
      (isHistory_levelTubeSetting _) le_rfl (isStepNumbers_levelTubeSetting _)
      (E.norm_castObservable_le_one _ _)⟩ D

variable {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
  (E : Ensemble (2 * L ^ (mT + q)) G) (D : w.SummedStoppingTermsData hg hle hK E)
  (D' : w.StoppingTermsData hg hle hK E)

/-- The numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the terms with the summed loop are those of `stoppingTerms`
(`TubeSetting.termNumerator_summedStoppingTerms`; [WL] `eq:term-integral`,
`eq:term-expectation`). -/
theorem termNumerator_summedStoppingTerms
    (ℓ : (w.summedStoppingTerms hg hle hmq hK E D).expansion.Index) :
    (w.summedStoppingTerms hg hle hmq hK E D).termNumerator ℓ =
      (w.stoppingTerms hg hle hmq hK E D').termNumerator ℓ :=
  ParameterConstants.TubeSetting.termNumerator_summedStoppingTerms _ _ _ _ _ _ _ _ _ _ _ D D' ℓ

/-- [WL] `prop:large-field-weight` for the terms with the summed loop is that of `stoppingTerms`
(`TubeSetting.largeFieldWeight_summedStoppingTerms_iff`). -/
theorem largeFieldWeight_summedStoppingTerms_iff {Bh δ : ℝ} :
    (w.summedStoppingTerms hg hle hmq hK E D).LargeFieldWeight Bh δ ↔
      (w.stoppingTerms hg hle hmq hK E D').LargeFieldWeight Bh δ :=
  ParameterConstants.TubeSetting.largeFieldWeight_summedStoppingTerms_iff
    _ _ _ _ _ _ _ _ _ _ _ D D'

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
