module

public import CoreLean.WilsonLoop.Proof.StoppingRun

/-!
# The estimates at the stopping step with the labelled terms of the run — [WL] §8

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) proves the uniform bound and
the nonvanishing from the identity at the stopping scale (`thm:stopping-identity`): the renormalised
expectation `W_K(𝒞)` is the convex combination `∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ` over the labelled terms `ℓ` of the
density `ϱ_{K'}` of the run of the target, with the bounds of `lem:term-bound`,
`prop:large-field-weight` and, on `ℓ₀`, of the leading words (the proof of `prop:nonvanishing`).

This file states these estimates for a construction of [WL] (`ZeroCouplingSetting.WLConstruction`)
with the labelled terms *of its run*: the labelled terms of `ϱ^h_{K'}` of the run of the target on
the torus of the theorem (`WLConstruction.stoppingTerms`, `TubeSetting.stoppingTermsOfRun`), whose
indices, masses, labels and normalised carried loops are those of the densities of the run, and
whose number is `W_K(𝒞)` (`WLConstruction.stoppingValue`, [WL] `eq:two-integrals`).

## Main definitions

* `ZeroCouplingSetting.WLConstruction.stoppingTerms`: the labelled terms of the run of the target
  at the stopping step, with the supplied data of the form of the loop on `ℓ₀`.
* `ZeroCouplingSetting.WLConstruction.StoppingTermEstimates`,
  `ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates`: the estimates at the stopping step
  with these terms.
* `ZeroCouplingSetting.WLConstruction.HasStoppingValue`,
  `ZeroCouplingSetting.WLConstruction.HasStoppingTermBounds`,
  `ZeroCouplingSetting.WLConstruction.HasLargeFieldWeight`: the three parts of the estimates, the
  value of the identity (`eq:two-integrals`), the bounds of the terms (`lem:term-bound`) and the
  weight of the large-field terms (`prop:large-field-weight`).

## Main statements

* `ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates.hasStoppingEstimates`: they give
  `RGConstruction.HasStoppingEstimates`, hence the uniform bound and the nonvanishing.
* `ZeroCouplingSetting.WLConstruction.HasStoppingValue.hasStoppingTermEstimates`: the three parts
  give the estimates.

## Implementation notes

* **What is pinned and what is supplied.**  The terms are those of the run: their index type, their
  measures and masses `Z_ℓ`, their labels (Core `def:label`), the term `ℓ₀` and the dressed loops
  `Ŵ_ℓ` (the carried loops of the numerator divided by `∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`).  Existential are
  the objects of the form of the loop on `ℓ₀` which are not yet defined in Lean
  (`TubeSetting.StoppingTermsData`: the costs `C_{A,n}` of the attached weights, the constant
  `E_const`, the leading words and the sum over the families), as before.
* **The value.**  The number of the identity of the run is `W_K(𝒞)` under the
  hypothesis `HasRIntegralsSteps` of the run
  (`WLConstruction.stoppingValue_eq_renormExpect`; the history sets of the terms are proved,
  `CoreTerm.HasHistories`); the estimates assert the equality ([WL] `eq:stopping-identity`, whose
  left side is `W_K(𝒞)`).
* **Stated for the Lean run.**  The estimates speak of the terms of the run of the construction as
  Lean defines it, not of the Core's terms.  They are the statements of [WL] once the step terms of
  the run are the Core's: the new term of a step takes its action, its fluctuation variable and its
  pending data at the base point (`CoreTerm.stepTerm`), where Core `lem:step-term` adds the outer
  variable and the boundary field.  Until this is repaired, the estimates may fail for the present
  definitions.  The statement which asserts them
  (`exists_eventually_hasStoppingTermEstimates_of_hasDensities`, `Proof/RGInduction.lean`) is for
  the constructions whose densities are those of the Core
  (`ZeroCouplingSetting.WLConstruction.HasDensities`), at constants with the conditions of [WL]
  (`WLConstantConditions`) beyond a threshold (`WLThresholds`).
* **The torus.**  The estimates are stated for `m_T + q ≥ 1`, the condition of
  `RGConstruction.HasStoppingEstimates`, under which the torus of the theorem admits the steps up to
  `K'` ([WL] `lem:infinite-volume`, `ParameterConstants.admits_levelTubeSetting`) and the run data
  of the construction have the numbers of the operation of the Core.

## References

* [WL] `sec:identity`, `thm:stopping-identity`, `eq:stopping-identity`, `sec:two-integrals`,
  `lem:term-bound`, `prop:large-field-weight`, `prop:nonvanishing`, `eq:nonvanishing-quantities`.
-/

@[expose] public section

noncomputable section

open Filter

open scoped Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace ZeroCouplingSetting.WLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)
  {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)

/-- **The supplied data of the labelled terms of the run of the target at the stopping step**
(`TubeSetting.StoppingTermsData`): the costs of the attached weights and the form of the normalised
dressed loop on `ℓ₀` ([WL] `def:dressed-loop`, `eq:stopping-identity`). -/
abbrev StoppingTermsData {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) : Type :=
  (w.stoppingTubeSetting hg hle mT q K hK).StoppingTermsData
    (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK)) (w.flowCoeff hg hle K)
    (w.rg.invSq K gbar) (w.stoppingObservable hg hle hK E) (measurable_stoppingObservable hK E)
    (K - w.rg.stoppingIndex gbar q) le_rfl
    (E.loops.map fun p ↦ w.rg.normalisation K q gbar p.1 p.2).prod

/-- **The labelled terms of the run of the target at the stopping step** ([WL] `sec:identity`,
`thm:stopping-identity`): for `m_T + q ≥ 1`, the labelled terms of `ϱ^h_{K'}` of the run of the
target on the torus of the theorem (`stoppingTubeSetting`), with the run data of the construction,
the coefficients of its flow and the history of its running couplings, the normalised carried loops
of the observable `W_𝒞` divided by `∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`, and the identity
`∫ N_{K'} / (∑_ℓ Z_ℓ · κ) = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ` (`TubeSetting.stoppingTermsOfRun`), with the supplied
data `D` of the form of the loop on `ℓ₀`.  The hypotheses of the run are those of the construction
(`isHistory_levelTubeSetting`, `isStepNumbers_levelTubeSetting`,
`isOperationNumbers_levelTubeSetting`) and the bound `‖W_𝒞‖ ≤ 1`. -/
def stoppingTerms {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) (D : w.StoppingTermsData hg hle hK E) :
    StoppingTerms (w.stoppingValue hg hle hK E) L (K - w.rg.stoppingIndex gbar q) :=
  (w.stoppingTubeSetting hg hle mT q K hK).stoppingTermsOfRun
    (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK)) (w.flowCoeff hg hle K)
    (w.rg.invSq K gbar) (w.stoppingObservable hg hle hK E) (measurable_stoppingObservable hK E)
    (w.runFamily.isRunData _) (isOperationNumbers_levelTubeSetting _ hmq)
    (isHistory_levelTubeSetting _) _ le_rfl (isStepNumbers_levelTubeSetting _)
    ⟨1, E.norm_castObservable_le_one _ _⟩ _ D

/-- **The estimates at the stopping step with the labelled terms of the run** ([WL] §8 and the
proof of `prop:nonvanishing`) of a construction of [WL], at the torus size `m_T` and the level `q`
with `m_T + q ≥ 1`: the quantities of the stopping step (`RGConstruction.StoppingQuantities`) and
the constants `C_P`, `C_w`, `B_h` of the large-field weights (`LargeFieldConstants`), such that for
every ensemble `𝒞` at the level `q ≥ q_♯(c_𝒞, ḡ)` with admissible loops and every `K > j_q`

* the number of the identity of the run at the stopping step is the renormalised expectation:
  `∫ N_{K'} / (Z_K ∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)) = W_K(𝒞)` ([WL] `eq:two-integrals`, `eq:stopping-identity`;
  `stoppingValue_eq_renormExpect` proves it under `HasRIntegralsSteps` of the run);
* for some supplied data of the form of the loop on `ℓ₀` (`StoppingTermsData`), the labelled terms
  of the run (`stoppingTerms`) have
  * the bounds of `lem:term-bound` with `B = B_E(𝒞)`, `I = I_*(𝒞)` and `C_w`
    (`StoppingTerms.TermBound`);
  * the bound of `prop:large-field-weight` with `B_h` and `δ = δ̄_LF`
    (`StoppingTerms.LargeFieldWeight`);
  * if the loops have small diameter and `h_y(ḡ) P_q(Cᵢ)² ≤ m_G`, the bound of the leading words
    on `ℓ₀` by `∑ᵢ c_{πᵢ} h_y(ḡ) P_q(Cᵢ)²` (`StoppingTerms.LeadingWordBound`; `lem:flat-holonomy`
    at the background with `y(Cᵢ) ≤ c_{πᵢ} h_y(ḡ) P_q(Cᵢ)²`, `eq:nonvanishing-quantities`).

`I_*(𝒞)` is the source's quantity with the distance `d_×` replaced by its lower bound `a_{K'}`
(`RGConstruction.StoppingQuantities`).

The estimates are stated for the terms of the run as Lean defines it.  They are [WL]'s once the
step terms of the run are the Core's (`lem:step-term`: the action, fluctuation variable and pending
data of the new term, now taken at the base point by `CoreTerm.stepTerm`); until then they may fail
for the present definitions. -/
structure StoppingTermEstimates (Λstar : ℝ) (mT q : ℕ) (hmq : 1 ≤ mT + q)
    extends w.rg.StoppingQuantities Λstar mT q, LargeFieldConstants where
  /-- The labelled terms of the run at the stopping step with their estimates ([WL]
  `thm:stopping-identity`, `lem:term-bound`, `prop:large-field-weight`, and the bound of the leading
  words in the proof of `prop:nonvanishing`). -/
  stoppingTerms_estimates : ∀ g (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀),
    ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar →
    w.rg.constants.qsharp E.repConst g ≤ q → ∀ K (hK : w.rg.stoppingIndex g q < K),
      w.stoppingValue hg hle hK.le E = w.rg.renormExpect mT q g E K ∧
      ∃ D : w.StoppingTermsData hg hle hK.le E,
        (w.stoppingTerms hg hle hmq hK.le E D).TermBound (remainderSum g E.data)
            (insertionTotal g E.data) weightConstant ∧
          (w.stoppingTerms hg hle hmq hK.le E D).LargeFieldWeight historyCoefficient
            (largeFieldWeight g) ∧
          (E.SmallDiameter →
            (∀ p ∈ E.loops, flatRate g * (p.1.perimeter : ℝ) ^ 2 ≤ flatThreshold) →
            (w.stoppingTerms hg hle hmq hK.le E D).LeadingWordBound
              (E.loops.map fun p ↦ p.2.repConst * flatRate g * (p.1.perimeter : ℝ) ^ 2).sum)

/-- **The estimates at the stopping step with the labelled terms of the run at every torus size
and level** (`StoppingTermEstimates`; [WL] §8 and the proof of `prop:nonvanishing`). -/
def HasStoppingTermEstimates (Λstar : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, Nonempty (w.StoppingTermEstimates Λstar mT q hmq)

variable {w} {Λstar : ℝ} {mT q : ℕ} {hmq : 1 ≤ mT + q}

/-- The estimates with the labelled terms of the run give the estimates at the stopping step: the
number of the identity is `W_K(𝒞)`, the convex combination is `StoppingTerms.toStoppingCombination`,
and the lower bound of its term `ℓ₀` is `eq:trivial-term-from-below`
(`StoppingTerms.le_norm_value_trivialTerm`). -/
def StoppingTermEstimates.toStoppingEstimates (S : w.StoppingTermEstimates Λstar mT q hmq) :
    w.rg.StoppingEstimates Λstar mT q where
  toStoppingQuantities := S.toStoppingQuantities
  exists_stoppingCombination g hg hg' E hE hlevel K hK := by
    obtain ⟨hv, D, hT, hLF, hy⟩ := S.stoppingTerms_estimates g hg hg' E hE hlevel K hK
    rw [← hv]
    exact ⟨StoppingTerms.toStoppingCombination hT hLF S.weightConstant_le_historyCoefficient,
      fun hd hf ↦ StoppingTerms.le_norm_value_trivialTerm hT (hy hd hf)
        hLF.mass_trivialTerm_ne_zero⟩

/-- The estimates with the labelled terms of the run at every torus size and level give
`RGConstruction.HasStoppingEstimates`, hence [WL] `thm:uniform-bound`
(`RGConstruction.HasStoppingEstimates.uniformBound`) and `prop:nonvanishing`
(`RGConstruction.HasStoppingEstimates.nonvanishing`). -/
theorem HasStoppingTermEstimates.hasStoppingEstimates (h : w.HasStoppingTermEstimates Λstar) :
    w.rg.HasStoppingEstimates Λstar :=
  fun mT q hq ↦ (h mT q hq).map StoppingTermEstimates.toStoppingEstimates

/-! ### The three parts of the estimates

[WL] proves the estimates at the stopping step in three independent parts: the value of the
identity (`eq:two-integrals`), the bounds of the normalised dressed loops on the terms
(`lem:term-bound`, with the bound of the leading words on `ℓ₀` of the proof of
`prop:nonvanishing` and the quantities of `eq:nonvanishing-quantities`), and the weight of the
large-field terms (`prop:large-field-weight`).  They share the constants `C_w` and `B_h` of the
attached weights: `C_w = C_fam + 1` is a constant of the construction (`eq:carry-product`), and
`prop:large-field-weight` holds for every fixed `B_h`, for `γ_q` small in terms of it. -/

variable (w) in
/-- **The number of the identity at the stopping step is `W_K(𝒞)`** ([WL] `eq:two-integrals`, the
proof of `thm:stopping-identity`): at every torus size `m_T` and level `q` with `m_T + q ≥ 1`,
every coupling `ḡ ∈ (0, γ₀]`, every `K ≥ j_q` and every ensemble `𝒞`, the number
`∫ N_{K'} / (Z_K ∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ))` of the run of the target (`stoppingValue`) is the
renormalised expectation `W_K(𝒞)`.  `stoppingValue_eq_renormExpect` proves it under the hypothesis
`HasRIntegralsSteps` of the run. -/
def HasStoppingValue : Prop :=
  ∀ mT q : ℕ, 1 ≤ mT + q → ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (K : ℕ)
    (hK : w.rg.stoppingIndex g q ≤ K) (E : Ensemble (2 * L ^ (mT + q)) G),
    w.stoppingValue hg hle hK E = w.rg.renormExpect mT q g E K

variable (w) in
/-- **The bounds of the terms at the stopping step with the constant `C_w`** ([WL]
`lem:term-bound` with `B = B_E(𝒞)` of `cor:remainder-sum` and `I = I_*(𝒞)` of
`eq:insertion-total`, the bounds of `eq:nonvanishing-quantities`, and the bound of the leading words
on `ℓ₀` of the proof of `prop:nonvanishing`, from `cor:background-stopping` and
`lem:flat-holonomy`): at every torus size and level with `m_T + q ≥ 1` there are quantities of the
stopping step (`RGConstruction.StoppingQuantities`) such that for every ensemble `𝒞` at a level
`q ≥ q_♯(c_𝒞, ḡ)` with admissible loops and every `K > j_q`, for some supplied data of the form
of the loop on `ℓ₀` the labelled terms of the run have the bounds of `lem:term-bound`
(`StoppingTerms.TermBound`) and, for loops of small diameter with `h_y(ḡ) P_q(Cᵢ)² ≤ m_G`, the
bound of the leading words (`StoppingTerms.LeadingWordBound`).

The quantity `δ̄_LF` of the `StoppingQuantities` is not constrained here: it is that of
`HasLargeFieldWeight`. -/
def HasStoppingTermBounds (Λstar Cw : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∃ Q : w.rg.StoppingQuantities Λstar mT q,
    ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G),
      E.Admissible Λstar → w.rg.constants.qsharp E.repConst g ≤ q →
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K), ∃ D : w.StoppingTermsData hg hle hK.le E,
        (w.stoppingTerms hg hle hmq hK.le E D).TermBound (Q.remainderSum g E.data)
            (Q.insertionTotal g E.data) Cw ∧
          (E.SmallDiameter →
            (∀ p ∈ E.loops, Q.flatRate g * (p.1.perimeter : ℝ) ^ 2 ≤ Q.flatThreshold) →
            (w.stoppingTerms hg hle hmq hK.le E D).LeadingWordBound
              (E.loops.map fun p ↦ p.2.repConst * Q.flatRate g * (p.1.perimeter : ℝ) ^ 2).sum)

variable (w) in
/-- **The weight of the large-field terms at the stopping step with the coefficient `B_h`** ([WL]
`prop:large-field-weight`): at every torus size and level with `m_T + q ≥ 1` there is a number
`δ̄_LF(ḡ) ≥ 0` which tends to zero with `ḡ` (the remark after `prop:large-field-weight`) such that
for every ensemble `𝒞` at a level `q ≥ q_♯(c_𝒞, ḡ)` and every `K > j_q` the labelled terms of the
run have `Z_{ℓ₀} > 0` and the bound `eq:large-field-weight` with `B_h`
and `δ̄_LF(ḡ)` (`StoppingTerms.LargeFieldWeight`), whatever the supplied data of the form of the
loop on `ℓ₀` (which do not enter the masses and the labels of the terms).

The ensemble enters only through the level: `q ≥ q_♯(c_𝒞, ḡ)` makes the coupling `γ_q` of the
stopping scale small ([WL]: "let `γ_q` be small depending also on `B_h`"); the masses and the labels
of the terms do not depend on the loops, and [WL] asks nothing of them. -/
def HasLargeFieldWeight (Bh : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∃ δ : ℝ → ℝ, (∀ g, 0 ≤ δ g) ∧ Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
    ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G),
      w.rg.constants.qsharp E.repConst g ≤ q →
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K) (D : w.StoppingTermsData hg hle hK.le E),
        (w.stoppingTerms hg hle hmq hK.le E D).LargeFieldWeight Bh (δ g)

/-- **The estimates at the stopping step from their three parts** ([WL] §8): the value of the
identity (`HasStoppingValue`, `eq:two-integrals`), the bounds of the terms with the constant `C_w`
of the constants `c` of the large-field weights (`HasStoppingTermBounds`, `lem:term-bound`) and
the weight of the large-field terms with their coefficient `B_h` (`HasLargeFieldWeight`,
`prop:large-field-weight`) give the estimates with the labelled terms of the run
(`HasStoppingTermEstimates`), with the quantities of the bounds of the terms and the `δ̄_LF` of the
weight. -/
theorem HasStoppingValue.hasStoppingTermEstimates (c : LargeFieldConstants)
    (hv : w.HasStoppingValue) (hB : w.HasStoppingTermBounds Λstar c.weightConstant)
    (hC : w.HasLargeFieldWeight c.historyCoefficient) :
    w.HasStoppingTermEstimates Λstar := by
  intro mT q hmq
  obtain ⟨Q, hQ⟩ := hB mT q hmq
  obtain ⟨δ, hδ₀, hδ, hLF⟩ := hC mT q hmq
  refine ⟨{ Q, c with
    largeFieldWeight := δ
    largeFieldWeight_nonneg := hδ₀
    tendsto_largeFieldWeight := hδ
    stoppingTerms_estimates := fun g hg hle E hE hlevel K hK ↦ ?_ }⟩
  obtain ⟨D, hT, hy⟩ := hQ g hg hle E hE hlevel K hK
  exact ⟨hv mT q hmq g hg hle K hK.le E, D, hT, hLF g hg hle E hlevel K hK D, hy⟩

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
