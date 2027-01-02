module

public import CoreLean.WilsonLoop.Core.LabelledTerms
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral
public import CoreLean.WilsonLoop.Proof.RunLabels
public import CoreLean.WilsonLoop.Proof.StoppingTerms

/-!
# The labelled terms of the run of a history at the stopping step — [WL] `thm:stopping-identity`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:identity`) reads the
renormalised expectation off the density `ϱ_{K'}` of the step `K' = K - j_q` and the numerator
`N_{K'}`: the labelled terms `ℓ` of `ϱ_{K'}` with their integrals `Z_ℓ` (`eq:term-integral`) and
expectations (`eq:term-expectation`), and the normalised dressed loops `Ŵ_ℓ`, the factor of the
terms of `N_{K'}` divided by `∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`; then (`eq:numerator-terms`,
`eq:stopping-identity`)

`Z_K(𝒞) / (Z_K ∏ᵢ κ) = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ`,  `Z_K(𝒞) = ∫ N_{K'}`,  `Z_K = ∑_ℓ Z_ℓ`.

This file defines these objects for the run of a history of a tube (`historyDensity`,
`numeratorDensity`, `carriedLoop`, `Proof/HistoryDensity.lean`) at any order `n`, and assembles
them into the labelled terms at the stopping step (`StoppingTerms`) of the number
`∫ N_n / (∑_ℓ Z_ℓ · κ)`, whose identity `eq_tsum` is proved here.

## Main definitions

* `ParameterConstants.TubeSetting.stoppingLoop`: the normalised carried loop `𝒲_n / κ` on the
  labelled terms ([WL] `thm:stopping-identity`: "the dressed loop of the step `K'` on `ℓ` divided by
  `∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`").
* `ParameterConstants.TubeSetting.stoppingValue`: the number `∫ N_n / (∑_ℓ Z_ℓ · κ)`.
* `ParameterConstants.TubeSetting.StoppingTermsData`: the supplied data of the labelled terms: the
  form of the loop on `ℓ₀`.
* `ParameterConstants.TubeSetting.stoppingTerms`: the labelled terms at the stopping step of the run
  of a history, with these data supplied; `stoppingTermsOfRun`: the same, with
  the finiteness of the total mass and the bound of the carried loop derived from the run.

## Main statements

* `ParameterConstants.TubeSetting.totalMass_historyDensity_ne_top`: the total mass of `ϱ^h_n` is
  finite, from the integrability of the terms of the run (`integrable_historyDensity`).
* `ParameterConstants.TubeSetting.hasSum_weight_smul_expect_stoppingLoop`: **[WL]
  `eq:numerator-terms` → `eq:stopping-identity`**, `∫ N_n / (∑_ℓ Z_ℓ · κ) = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ`.
* `ParameterConstants.TubeSetting.stoppingValue_eq_of_isFlow`: along a flow, the numerator is
  `∫ W_𝒞 ϱ₀` ([WL] `eq:numerator-integral`, `complexIntegral_numeratorDensity`).

## Implementation notes

* **What is defined and what is supplied.**  The terms, their labels (confined by
  `isSpaced_label_historyDensity`) and the dressed loops of `stoppingTerms` are those of the run;
  its identity is proved.  The objects of the form `eq:dressed-loop` of the loop on `ℓ₀` are fixed
  by [WL]: the leading words `f^{(i)}_{K'} = χ_i(U_{K'}(V)(C_i))` (`sec:coarse-loop`), the constant
  `E_const` of the exponent (`def:dressed-loop`(iv)) and the interactions `Q(𝔅)` with their weights
  `w(𝔅)`, the objects which the construction carries.  They are not yet defined in Lean, and that
  the carried loop on `ℓ₀` has this form is `thm:inductive-step`; so they and the identity are
  arguments of `stoppingTerms`.  So are the normalisation `κ`, which [WL] takes to be
  `∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`, and the finiteness of the masses and the bound of the carried loop, which
  `totalMass_historyDensity_ne_top` and `norm_carriedLoop_le` supply under the hypotheses of the run
  (`stoppingTermsOfRun`).  The supplied objects of the form of the loop are bundled as
  `StoppingTermsData`.
* **The number.**  The identity is proved for the number `∫ N_n / (∑_ℓ Z_ℓ · κ)`.  That it is the
  renormalised expectation `W_K(𝒞)` at `n = K'` is [WL] `eq:two-integrals` with
  `eq:numerator-integral` and the conservation of the total mass along the run (the proof of
  `thm:stopping-identity`, first paragraph); `stoppingValue_eq_of_isFlow` does the numerator, and
  `stoppingValue_eq_expect_div_of_isFlow` (`Proof/RunTotalMass.lean`) the quotient, along a flow.

## References

* [WL] `sec:identity`, `eq:term-integral`, `eq:term-expectation`, `thm:stopping-identity`,
  `eq:numerator-terms`, `eq:stopping-identity`, `def:dressed-loop`, `eq:numerator-integral`,
  `sec:two-integrals`.
* Core `def:label`, `lem:relic-reach`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W)

/-- **The total mass of `ϱ^h_n` is finite** ([WL], the proof of `thm:stopping-identity`:
`∑_ℓ Z_ℓ = Z_K`): the run has finitely many terms, each positive with an integrable integrand
(`integrable_historyDensity`, Core `lem:step-term`, `thm:inductive`). -/
theorem totalMass_historyDensity_ne_top (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞ :=
  TermExpansion.IsPositive.totalMass_ne_top_of_finite (S.isPositive_historyDensity 𝔇 β x n hn)
    (S.integrable_historyDensity 𝔇 β x hR hop hx hn hnum)

/-- **The normalised carried loop on the labelled terms** ([WL] `thm:stopping-identity`: "with
`Ŵ_ℓ` the dressed loop of the step `K'` on `ℓ` divided by `∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`"): on the
fields of a term of `ϱ^h_n` with the label `ℓ`, its carried loop (`carriedLoop`) divided by `κ`. -/
def stoppingLoop (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)
    (ℓ : (S.historyDensity 𝔇 β x n hn).labelledTerms.Index) :
    ((S.historyDensity 𝔇 β x n hn).labelledTerms.term ℓ).Field → ℂ :=
  (S.historyDensity 𝔇 β x n hn).toDensityExpansion.toTermExpansion.regroupInsertion
    (DensityExpansion.labelOf _) (fun i y ↦ S.carriedLoop 𝔇 β x W hW n hn i y / κ) ℓ

/-- **The number of the identity at the stopping step**: `∫ N_n / (∑_ℓ Z_ℓ · κ)`, the numerator
`Z_K(𝒞) = ∫ N_{K'}` ([WL] `eq:numerator-integral`) over the total mass `Z_K = ∑_ℓ Z_ℓ` times the
normalisation `κ = ∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`. -/
def stoppingValue (n : ℕ) (hn : n ≤ S.k) (κ : ℂ) : ℂ :=
  (S.numeratorDensity 𝔇 β x W hW n hn).complexIntegral (fun _ ↦ (1 : ℂ)) /
    ((S.historyDensity 𝔇 β x n hn).totalMass.toReal * κ)

/-- The integral of the normalised carried loop against a term of `ϱ^h_n` is the integral of the
term of `N_n` divided by `κ`: the terms of `ϱ^h_n` are positive. -/
theorem integral_carriedLoop_div (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ∫ y, S.carriedLoop 𝔇 β x W hW n hn i y / κ ∂((S.historyDensity 𝔇 β x n hn).term i).weighted =
      ((S.numeratorDensity 𝔇 β x W hW n hn).term i).complexIntegral (fun _ ↦ (1 : ℂ)) / κ := by
  have hp : ∀ y, ((((S.historyDensity 𝔇 β x n hn).term i).posPart y : ℝ) : ℂ) =
      ((S.historyDensity 𝔇 β x n hn).term i).integrand y :=
    (S.isPositive_historyDensity 𝔇 β x n hn i).coe_posPart
  rw [ExpansionTerm.integral_weighted, ExpansionTerm.complexIntegral, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Complex.real_smul, smul_eq_mul, mul_one, integrand_numeratorDensity]
  rw [hp, mul_div_assoc]

section Regroup

variable (n : ℕ) (hn : n ≤ S.k) (κ : ℂ) {ι : Type*} [Countable ι]
  (f : (S.historyDensity 𝔇 β x n hn).Index → ι)

local notation "𝔈" =>
  DensityExpansion.toTermExpansion (Density.toDensityExpansion (S.historyDensity 𝔇 β x n hn))

/-- The normalised loop of [WL] `thm:stopping-identity` on any regrouping of the run.
The label case is `stoppingLoop`. -/
abbrev regroupedStoppingLoop (k : ι) : (((𝔈).regroup f).term k).Field → ℂ :=
  (𝔈).regroupInsertion f (fun i y ↦ S.carriedLoop 𝔇 β x W hW n hn i y / κ) k

/-- Measurability on each fibre of the regrouping in [WL] `eq:numerator-terms`. -/
theorem measurable_regroupedStoppingLoop (k : ι) :
    Measurable (S.regroupedStoppingLoop 𝔇 β x W hW n hn κ f k) :=
  TermExpansion.measurable_regroupInsertion _ _
    (fun i ↦ (S.measurable_carriedLoop 𝔇 β x W hW n hn i).div_const κ) k

variable (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
  {B : ℝ} (hB : ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)

include hfin hB

/-- With finite mass and bounded carried loop, every group has an integrable loop
([WL] `eq:numerator-terms`). -/
theorem integrable_regroupedStoppingLoop (k : ι) :
    Integrable (S.regroupedStoppingLoop 𝔇 β x W hW n hn κ f k)
      (((𝔈).regroup f).term k).weighted :=
  ExpansionTerm.integrable_weighted_of_norm_le
    (((𝔈).regroup f).mass_ne_top (((𝔈).totalMass_regroup f).trans_ne hfin) k)
    (S.measurable_regroupedStoppingLoop 𝔇 β x W hW n hn κ f k).aestronglyMeasurable
    (B := B / ‖κ‖) fun p ↦ by
      change ‖S.carriedLoop 𝔇 β x W hW n hn p.1.1 p.2 / κ‖ ≤ _
      rw [norm_div]
      exact div_le_div_of_nonneg_right (hB _ _) (norm_nonneg κ)

/-- The identity of [WL] `thm:stopping-identity` for any countable regrouping of the run. -/
theorem hasSum_weight_smul_expect_regroupedStoppingLoop :
    HasSum (fun k ↦ ((𝔈).regroup f).weight k • (((𝔈).regroup f).term k).expect
        (S.regroupedStoppingLoop 𝔇 β x W hW n hn κ f k))
      (S.stoppingValue 𝔇 β x W hW n hn κ) := by
  let ϱ := S.historyDensity 𝔇 β x n hn
  have hsum : ∑' i : ϱ.Index, ∫ y, S.carriedLoop 𝔇 β x W hW n hn i y / κ ∂(ϱ.term i).weighted =
      (S.numeratorDensity 𝔇 β x W hW n hn).complexIntegral (fun _ ↦ (1 : ℂ)) / κ :=
    (tsum_congr fun i ↦ S.integral_carriedLoop_div 𝔇 β x W hW n hn κ i).trans tsum_div_const
  have hval : S.stoppingValue 𝔇 β x W hW n hn κ = ϱ.totalMass.toReal⁻¹ •
      ∑' i : ϱ.Index, ∫ y, S.carriedLoop 𝔇 β x W hW n hn i y / κ ∂(ϱ.term i).weighted := by
    rw [hsum, stoppingValue, Complex.real_smul, Complex.ofReal_inv]
    ring
  rw [hval]
  have hi : Summable (fun i : ϱ.Index ↦
      ∫ y, S.carriedLoop 𝔇 β x W hW n hn i y / κ ∂(ϱ.term i).weighted) := Summable.of_finite
  exact TermExpansion.hasSum_weight_smul_expect_regroup ϱ.toDensityExpansion.toTermExpansion
    f hfin (G := fun i y ↦ S.carriedLoop 𝔇 β x W hW n hn i y / κ)
    hi.hasSum (S.integrable_regroupedStoppingLoop 𝔇 β x W hW n hn κ f hfin hB)

end Regroup

/-- The normalised carried loop is measurable (`measurable_carriedLoop`). -/
theorem measurable_stoppingLoop (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)
    (ℓ : (S.historyDensity 𝔇 β x n hn).labelledTerms.Index) :
    Measurable (S.stoppingLoop 𝔇 β x W hW n hn κ ℓ) :=
  S.measurable_regroupedStoppingLoop 𝔇 β x W hW n hn κ (S.historyDensity 𝔇 β x n hn).labelOf ℓ

/-- **[WL] `eq:numerator-terms` → `eq:stopping-identity`** for the run of a history: if the total
mass of `ϱ^h_n` is finite and the carried loop bounded, the convex combination of the expectations
of the normalised carried loops on the labelled terms is `∫ N_n / (∑_ℓ Z_ℓ · κ)`, the labelled terms
of mass `0` having weight `0` (the regrouping of the terms by their labels,
`TermExpansion.hasSum_weight_smul_expect_regroup`). -/
theorem hasSum_weight_smul_expect_stoppingLoop (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)
    (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
    {B : ℝ} (hB : ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B) :
    HasSum (fun ℓ ↦ (S.historyDensity 𝔇 β x n hn).labelledTerms.weight ℓ •
        ((S.historyDensity 𝔇 β x n hn).labelledTerms.term ℓ).expect
          (S.stoppingLoop 𝔇 β x W hW n hn κ ℓ))
      (S.stoppingValue 𝔇 β x W hW n hn κ) :=
  S.hasSum_weight_smul_expect_regroupedStoppingLoop 𝔇 β x W hW n hn κ
    (S.historyDensity 𝔇 β x n hn).labelOf hfin hB

/-- **The supplied data of the labelled terms at the stopping step** ([WL] `def:dressed-loop`,
`thm:inductive-step`): the form `Ŵ_{ℓ₀} = e^{E_const} [∏ᵢ f^{(i)} + ∑_{𝔅 ≠ ∅} Q(𝔅) w(𝔅)]` of the
normalised carried loop on the support of the term `ℓ₀` of the label `Label.top`, with
`E = E_const`, `f` the product of the leading words and `Q` the sum over the nonempty families.
These objects are fixed by [WL] (the leading words `f^{(i)}_{K'} = χ_i(U_{K'}(V)(C_i))` of
`sec:coarse-loop`, `E_const` of `def:dressed-loop`(iv)) but not yet defined in Lean; that the
carried loop has this form is `thm:inductive-step`. -/
structure StoppingTermsData (n : ℕ) (hn : n ≤ S.k) (κ : ℂ) where
  /-- The constant `E_const` of the exponent on `ℓ₀` ([WL] `def:dressed-loop`(iv)). -/
  loopConstant : ℂ
  /-- The product `∏ᵢ f^{(i)}` of the leading words on `ℓ₀` ([WL] `sec:coarse-loop`). -/
  leadingWord : ((S.historyDensity 𝔇 β x n hn).labelledTerms.term
    ((S.historyDensity 𝔇 β x n hn).trivialTerm hn)).Field → ℂ
  /-- The sum `∑_{𝔅 ≠ ∅} Q(𝔅) w(𝔅)` over the nonempty families on `ℓ₀`. -/
  familySum : ((S.historyDensity 𝔇 β x n hn).labelledTerms.term
    ((S.historyDensity 𝔇 β x n hn).trivialTerm hn)).Field → ℂ
  /-- The normalised carried loop on `ℓ₀` has the form of [WL] `eq:stopping-identity` on the
  support of the term. -/
  stoppingLoop_trivialTerm : ∀ y, ((S.historyDensity 𝔇 β x n hn).labelledTerms.term
      ((S.historyDensity 𝔇 β x n hn).trivialTerm hn)).integrand y ≠ 0 →
    S.stoppingLoop 𝔇 β x W hW n hn κ ((S.historyDensity 𝔇 β x n hn).trivialTerm hn) y =
      Complex.exp loopConstant * (leadingWord y + familySum y)

/-- **The labelled terms at the stopping step of the run of a history** ([WL] `sec:identity`,
`thm:stopping-identity`): at the order `n` (the step `K'`), the labelled terms of `ϱ^h_n`
(`Density.labelledTerms`), with their labels (Core `def:label`, confined by
`isSpaced_label_historyDensity`), the term `ℓ₀` of the label `Label.top`, the normalised carried
loops (`stoppingLoop`), and the identity `∫ N_n / (∑_ℓ Z_ℓ · κ) = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ`
(`hasSum_weight_smul_expect_stoppingLoop`).  [WL] takes the normalisation
`κ = ∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)` (`eq:dressed-loop`, `def:step-factor`); here it is any number.

Supplied as arguments: the finiteness of the total mass and a bound of the carried loop (which
`stoppingTermsOfRun` derives from the hypotheses of the run); and the form of the loop on `ℓ₀`
(`StoppingTermsData`), whose objects are not yet defined. -/
def stoppingTerms (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)
    (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
    (hB : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
    (D : S.StoppingTermsData 𝔇 β x W hW n hn κ) :
    StoppingTerms (S.stoppingValue 𝔇 β x W hW n hn κ) L n where
  Space := GField G (S.cubeSystem.cellNum n)
  expansion := (S.historyDensity 𝔇 β x n hn).labelledTerms
  trivialTerm := (S.historyDensity 𝔇 β x n hn).trivialTerm hn
  cubeSystem := S.cubeSystem
  cubeSystem_L := S.cubeSystem_L
  label ℓ := ℓ.1
  Z_eq_empty_iff := DensityExpansion.Z_eq_empty_iff_eq_trivialTerm hn
  confined := DensityExpansion.confinedRelics_labelledTerms fun i ↦
    (S.isSpaced_label_historyDensity 𝔇 β x n hn i).confinedRelics
  dressedLoop := S.stoppingLoop 𝔇 β x W hW n hn κ
  measurable_dressedLoop := S.measurable_stoppingLoop 𝔇 β x W hW n hn κ
  loopConstant := D.loopConstant
  leadingWord := D.leadingWord
  familySum := D.familySum
  isPositive := (S.isPositive_historyDensity 𝔇 β x n hn).labelledTerms
  totalMass_ne_top := by rwa [DensityExpansion.totalMass_labelledTerms]
  eq_tsum := by
    obtain ⟨B, hB⟩ := hB
    exact (S.hasSum_weight_smul_expect_stoppingLoop 𝔇 β x W hW n hn κ hfin hB).tsum_eq.symm
  dressedLoop_trivialTerm := D.stoppingLoop_trivialTerm

/-- **The labelled terms at the stopping step of the run of a history**, from the hypotheses of
the run (`stoppingTerms`): the total mass is finite (`totalMass_historyDensity_ne_top`) and the
carried loop is bounded by a bound of the loop `W` (`norm_carriedLoop_le`). -/
def stoppingTermsOfRun (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (n : ℕ) (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B) (κ : ℂ) (D : S.StoppingTermsData 𝔇 β x W hW n hn κ) :
    StoppingTerms (S.stoppingValue 𝔇 β x W hW n hn κ) L n :=
  S.stoppingTerms 𝔇 β x W hW n hn κ (S.totalMass_historyDensity_ne_top 𝔇 β x hR hop hx hn hnum)
    (hWb.imp fun _ hB ↦ S.norm_carriedLoop_le 𝔇 β x W hW hR hop hx hn hnum hB) D

/-- **The numerator along a flow** ([WL] `eq:numerator-integral`,
`complexIntegral_numeratorDensity`): for a history which is a flow up to the order `n`, under the
hypotheses of that theorem, the number of the identity is `∫ W_𝒞 ϱ₀ / (∑_ℓ Z_ℓ · κ)`. -/
theorem stoppingValue_eq_of_isFlow [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) (hrun : S.HasRIntegralsSteps 𝔇 β x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hflow : ∀ j < n, historyCoeff β x j = 0) (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V)
    (κ : ℂ) :
    S.stoppingValue 𝔇 β x W hW n hn κ =
      ((Density.initial (S.parameterSystem x).coupling).term PUnit.unit).complexIntegral W /
        ((S.historyDensity 𝔇 β x n hn).totalMass.toReal * κ) := by
  rw [stoppingValue, S.complexIntegral_numeratorDensity 𝔇 β x W hW hR hop hroom hx hreg hrun hn
    hnum hflow hWb hWu]

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
