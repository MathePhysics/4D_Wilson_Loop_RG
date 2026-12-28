module

public import CoreLean.WilsonLoop.GaugeGroup.RepConstCharacter
public import CoreLean.WilsonLoop.Proof.ConfinedHistoryVolume
public import CoreLean.WilsonLoop.Core.ComponentCreditSum
public import CoreLean.WilsonLoop.Core.FieldBallVolume
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.LargeFieldLimit
public import CoreLean.WilsonLoop.Proof.RGExistence
public import CoreLean.WilsonLoop.Proof.StoppingQuantitiesAdd
public import CoreLean.WilsonLoop.Proof.StoppingTermParts
public import CoreLean.WilsonLoop.Proof.StoppingTermEstimates

/-!
# The three parts of the estimates at the stopping step — [WL] §5–§8

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) proves the estimates at the
stopping step with the labelled terms of the run of the target
(`ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates`) in three independent parts, each
for every construction of [WL] with the densities of the Core, at constants beyond a threshold
and a small bound `γ_♯` (`ForallWLConstantsBeyond`,
`ZeroCouplingSetting.ForallWLConstructionsBelow`):

* the value of the identity, `eq:two-integrals` with the conservation of the integrals along the
  run (`exists_eventually_hasStoppingValue_of_hasDensities`);
* the bounds of the normalised dressed loops on the terms, `lem:term-bound` with `B_E(𝒞)` of
  `cor:remainder-sum` and `I_*(𝒞)` of `eq:insertion-total`, the bounds
  `eq:nonvanishing-quantities` of these quantities, and the bound of the leading words on `ℓ₀`
  (`cor:background-stopping`, `lem:flat-holonomy`), with a constant `C_w = C_fam + 1` of the
  attached weights chosen with the constants
  (`exists_eventually_hasStoppingTermBounds_of_hasDensities`);
* the weight of the large-field terms, `prop:large-field-weight`, for every coefficient
  `B_h ≥ C_P = 2` of the history volumes (`exists_eventually_hasLargeFieldWeight_of_hasDensities`).

`exists_eventually_hasStoppingTermEstimates_of_hasDensities` (`Proof/RGInduction.lean`) is proved
from them, with the constants `C_P = 2`, `C_w` and `B_h = 2 C_w + 4` of [WL] `app:constants` and
`eq:attached-weight` (`LargeFieldConstants.ofWeightConstant`).

## Main statements

The second statement is proved from its two parts, the term `ℓ₀` and the terms with large fields
(`Proof/StoppingTermParts.lean`), and the third from the bounds of the masses of the terms
(`exists_eventually_hasLargeFieldMassBound_of_hasDensities`, `Proof/LargeFieldMass.lean`); these
inputs are not yet proved, nor is the first statement.  The proofs of the open statements record
the proved infrastructure built for each, so that the dependency graph shows it until the steps
that use it are stated.

* `exists_eventually_hasStoppingValue_of_hasDensities`: [WL] `eq:two-integrals` at the stopping
  step.
* `exists_eventually_hasStoppingTermBounds_of_hasDensities`: [WL] `lem:term-bound`,
  `eq:nonvanishing-quantities` and the bound of the leading words of `prop:nonvanishing`.
* `exists_eventually_hasLargeFieldWeight_of_hasDensities`: [WL] `prop:large-field-weight`.

## Implementation notes

* **The order of the constants.**  `C_fam` is the constant `C_*` of Supplement `S-eq:carry-bound`,
  "independent of `t` and `n`": a constant of the construction.  [WL] uses
  `B_h ≥ C_P + C_w + C_fam + 3` in `prop:large-field-weight`, whose `γ_q` is small "depending also
  on `B_h`".  So `C_w` is chosen after the constants and before the bound `γ_♯`, and the weight of
  the large-field terms holds for every `B_h ≥ C_P` chosen there (`C_P = 2`, `app:constants`),
  below a bound `γ_♯` which depends on it.
* **What the statements assert beyond [WL]** is as for
  `exists_eventually_hasStoppingTermEstimates_of_hasDensities` (`Proof/RGInduction.lean`, module
  docstring): the conditions on the constants of the terms which are debts of
  `WLConstantConditions` are not assumed, and `HasDensities` does not state the values of the
  regular sums (`thm:densities`(iii)), which the upper bound of the masses in the proof of
  `prop:large-field-weight` uses; that debt is part of
  `exists_eventually_hasLargeFieldMassBound_of_hasDensities`.  The terms are those of the run as
  Lean defines it (`Proof/StoppingTermEstimates.lean`, implementation notes).

## References

* [WL] `sec:two-integrals`, `eq:two-integrals`, `thm:stopping-identity`, `cor:remainder-sum`,
  `eq:insertion-total`, `lem:term-bound`, `eq:attached-weight`, `prop:large-field-weight`,
  `cor:background-stopping`, `lem:flat-holonomy`, `prop:nonvanishing`,
  `eq:nonvanishing-quantities`, `app:constants`.
* Supplement `S-eq:carry-bound`.
-/

@[expose] public section

open scoped Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **[WL] `eq:two-integrals` at the stopping step for every construction with the densities of
the Core** (the proof of `thm:stopping-identity`: "`Z_K(𝒞) = ∫ N_{K'}` … `∑_ℓ Z_ℓ = ∫ ϱ_{K'} = Z_K`
… using `eq:two-integrals` and `def:renormalised-expectation`").  For a simple group, every
`Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such that every
construction of [WL] at constants with the conditions of [WL] beyond it, a small bound `γ_♯`, a
small `γ` and the densities of the Core has the value `W_K(𝒞)` of the identity at the stopping
step (`ZeroCouplingSetting.WLConstruction.HasStoppingValue`): at every torus size and level with
`m_T + q ≥ 1`, every `ḡ`, `K ≥ j_q` and ensemble `𝒞`, the number `∫ N_{K'} / (Z_K ∏ᵢ κ)` of the
run of the target is `W_K(𝒞)`.

`ZeroCouplingSetting.WLConstruction.stoppingValue_eq_renormExpect` proves it under one hypothesis
on the run, `TubeSetting.HasRIntegralsSteps`: the hypotheses of Core `lem:r-integrals` for the
terms of the run (`thm:inductive`(i)), by which the `𝐑`-operation keeps the integrals.  That
hypothesis is not stated here as a sorried lemma, because its clause `𝒩^r_X ≠ 0` may assert more
than the Core where the product `Π_X` of Lean does not vanish (ledger #675, #2635). -/
theorem exists_eventually_hasStoppingValue_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) (·.HasStoppingValue) := by
  -- The number of the identity is `W_K(𝒞)` under the hypotheses of `lem:r-integrals` for the terms
  -- of the run (`HasRIntegralsSteps`, ledger #675): along the flow of the target the numerator is
  -- `∫ W_𝒞 ϱ₀` (`eq:numerator-integral`) and the total mass is `∫ ϱ₀`.
  have _ := @ZeroCouplingSetting.WLConstruction.stoppingValue_eq_renormExpect
  have _ := @ParameterConstants.TubeSetting.stoppingValue_eq_expect_div_of_isFlow
  have _ := @ZeroCouplingSetting.WLConstruction.historyCoeff_flowCoeff_eq_zero
  -- The step data exist along the run, `T ϱ = M_* ϱ` (`thm:step-density`, `eq:step-term`), and the
  -- densities of the run of the target are densities of the Core (`HasDensities`).
  have _ := @Density.IsDensity.toMeasure_step
  have _ := @ParameterConstants.TubeSetting.exists_isConstruction_historyDensity
  have _ :=
    @ZeroCouplingSetting.WLConstruction.HasDensities.exists_isHistoryDensities_levelTubeSetting
  sorry

/-- **[WL] `lem:term-bound` with the quantities of `eq:nonvanishing-quantities` and the bound of
the leading words on `ℓ₀`, for every construction with the densities of the Core.**  For a simple
group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such that
for all constants with the conditions of [WL] beyond it there is a constant `C_w ≥ 1` of the
attached weights (`eq:attached-weight`: `C_w = C_fam + 1`, `C_fam` the constant of
`eq:carry-product`) such that every construction of [WL] with these constants, a small bound
`γ_♯`, a small `γ` and the densities of the Core has the bounds of the terms at the stopping step
with `C_w` (`ZeroCouplingSetting.WLConstruction.HasStoppingTermBounds`): at every torus size and
level with `m_T + q ≥ 1` there are quantities `B_E(𝒞)`, `I_*(𝒞)` with the bounds
`eq:nonvanishing-quantities`, and the rates `h_y`, `m_G` of the leading words, such that for every
ensemble `𝒞` at a level `q ≥ q_♯(c_𝒞, ḡ)` with admissible loops and every `K > j_q`, for some data
of the form of the loop on `ℓ₀`, the labelled terms of the run have
`|E_const| ≤ B_E(𝒞)`, `|Ŵ_ℓ| ≤ e^{B_E + I_*} ∏_X ω_A(X)`, `|∑_{𝔅 ≠ ∅} Q w| ≤ e^{I_*} - 1` on
`ℓ₀`, the costs `C_{A,n} ≤ C_w L⁴ (M R_n)⁴` (`StoppingTerms.TermBound`), and, for loops of small
diameter with `h_y(ḡ) P_q(Cᵢ)² ≤ m_G`, `|∏ᵢ f^{(i)} - 1| ≤ ∑ᵢ c_{πᵢ} h_y(ḡ) P_q(Cᵢ)²` on `ℓ₀`
(`StoppingTerms.LeadingWordBound`, from `cor:background-stopping` and `lem:flat-holonomy`).

[WL] states `lem:term-bound` with `B_E(𝒞)`, `I_*(𝒞)` and bounds them in
`eq:nonvanishing-quantities`; the statement has both, with the quantities existential, as in
`RGConstruction.StoppingQuantities`. -/
theorem exists_eventually_hasStoppingTermBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦ ∃ Cw : ℝ, 1 ≤ Cw ∧
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K)
        (·.HasStoppingTermBounds Λstar Cw) := by
  -- [WL] proves `lem:term-bound` on `ℓ₀` and on the other terms separately; the constant `C_w` is
  -- that of the terms with large fields.
  have := hsimple.neZero
  refine ((eventually_hasTrivialTermBounds_of_hasDensities G hsimple Λstar L hΛ hOdd hL).and
    (exists_eventually_hasLargeFieldTermBounds_of_hasDensities G hsimple Λstar L hΛ hOdd hL)).mono
      ?_
  rintro P T C eMc O Hc K - ⟨h, Cw, hCw, hLF⟩
  exact ⟨Cw, hCw, (h.and hLF).mono fun w _ hw ↦
    hw.1.hasStoppingTermBounds (zero_le_one.trans hCw) hw.2⟩

/-- **[WL] `prop:large-field-weight` for every construction with the densities of the Core.**  For a
simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such
that for all constants with the conditions of [WL] beyond it and every coefficient `B_h ≥ C_P = 2`
of the history volumes (`app:constants`), every construction of [WL] with these constants, a small
bound `γ_♯` (depending on `B_h`: "let `γ_q` be small depending also on `B_h`"), a small `γ` and the
densities of the Core has the weight of the large-field terms at the stopping step with `B_h`
(`ZeroCouplingSetting.WLConstruction.HasLargeFieldWeight`): at every torus size and level with
`m_T + q ≥ 1` there is `δ̄_LF(ḡ) ≥ 0`, tending to zero with `ḡ`, such that for every ensemble `𝒞` at
a level `q ≥ q_♯(c_𝒞, ḡ)` and every `K > j_q` the labelled terms of the run have `Z_{ℓ₀} > 0` and
`∑_{ℓ ≠ ℓ₀} Z_ℓ ∏_{X ∈ Z(ℓ)} ω(X) ≤ δ̄_LF(ḡ) Z_{ℓ₀}` for all numbers `1 ≤ ω(X) ≤ e^{B_h P(X)}`
(`StoppingTerms.LargeFieldWeight`).

It is proved from `exists_eventually_hasLargeFieldMassBound_of_hasDensities`, the bounds of the
masses of the terms, which carries the debt: the values of the regular sums (`thm:densities`(iii),
Core `eq:theorem-two`), which `HasDensities` does not state, and the factors of the components.
The sum over the labels and the limit `ḡ → 0` are proved (`Proof/LargeFieldSum.lean`,
`Proof/LargeFieldLimit.lean`). -/
theorem exists_eventually_hasLargeFieldWeight_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦ ∀ Bh : ℝ, 2 ≤ Bh →
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K)
        (·.HasLargeFieldWeight Bh) := by
  obtain ⟨Θ, hΘ⟩ :=
    exists_eventually_hasLargeFieldMassBound_of_hasDensities G hsimple Λstar L hΛ hOdd hL
  refine ⟨Θ, hΘ.mono fun P h T C hC eMc O Hc K hc hadm Bh hBh ↦ ?_⟩
  obtain ⟨cs, hcs, cB, hcB, Cf, hCf, h⟩ := h T C hC eMc O Hc K hc hadm
  obtain ⟨γs, hγs⟩ := h Bh hBh
  refine ⟨γs, hγs.mono fun γ h w hw hγ hR ↦
    haveI := hsimple.neZero
    (h w hw hγ hR).hasLargeFieldWeight hcs hcB hCf ?_⟩
  rw [hw.toPreCouplingConstants_eq]
  exact hC.four_mul_r_add_one_lt

end WilsonLoop

end CoreLean
