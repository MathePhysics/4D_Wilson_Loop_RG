module

public import CoreLean.WilsonLoop.Core.ComponentCredit
public import CoreLean.WilsonLoop.GaugeGroup.HaarChartVolume
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
import CoreLean.WilsonLoop.Proof.HistoryBoundaryCost
import CoreLean.WilsonLoop.Proof.InnerRegularLayers
import CoreLean.WilsonLoop.Proof.LayerComponentCost
public import CoreLean.WilsonLoop.Proof.HistoryChainWeight
public import CoreLean.WilsonLoop.Proof.HistoryConstantDifference
public import CoreLean.WilsonLoop.Proof.HistoryMajorants
public import CoreLean.WilsonLoop.Proof.HistoryReduction
public import CoreLean.WilsonLoop.Proof.HistoryRunMajorants
public import CoreLean.WilsonLoop.Proof.HistoryTermMajorant
public import CoreLean.WilsonLoop.Proof.RGExistence
public import CoreLean.WilsonLoop.Proof.RegularValues
public import CoreLean.WilsonLoop.Proof.StoppingTermEstimates
public import CoreLean.WilsonLoop.Proof.SmallFieldTermInputs

/-!
# The masses of the large-field terms — [WL] `sec:large-field-weight`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) proves
`prop:large-field-weight` by comparing whole integrals: the integral of every term above by the
factors of its components (`eq:term-majorant`), whose sum over the histories with a given region is
bounded with the credits of the Core (`eq:history-payment`), and the integral of `ℓ₀` below by the
Haar volume of a ball of configurations (`eq:trivial-term-lower`), all terms being divided by the
factor `e^{-E^{ℓ₀}}` of the term of small fields.  This file states these bounds for the labelled
terms of a density (`DensityExpansion.HasLargeFieldMassBound`) and for the runs of a construction,
and derives them from the majorants of the terms (`Proof/HistoryMajorants.lean`) and the bound of
`ℓ₀`; the sum over the terms is in `Proof/LargeFieldSum.lean`.

## Main definitions

* `DensityExpansion.HasLargeFieldMassBound`: the bounds of the masses of the labelled terms.
* `CoreTerm.expNegConst`: the factor `e^{-E}` of the constant of a term.
* `LargeFieldMassConstants`: the constants `c_⋆`, `c_𝔅` and `C_f` of these bounds.
* `ParameterConstants.TubeSetting.HasLargeFieldMassBound`,
  `ZeroCouplingSetting.WLConstruction.HasLargeFieldMassBound`: the bounds for a density of a run,
  with the numbers of the Core and of [WL], and for the runs of a construction at the stopping step.
* `ParameterConstants.TubeSetting.HasHistoryMajorants`,
  `ParameterConstants.TubeSetting.HasTrivialTermLowerBound` and their versions at the stopping step
  (`ZeroCouplingSetting.WLConstruction.ForallStoppingRuns`, `Proof/SmallFieldTermInputs.lean`): the
  majorants of the terms with the payment of their histories, and the bound of `ℓ₀` from below,
  with the normalisation of a term of the trivial index (`Density.TermMarks.IsTrivialAt`).

## Main statements

* `Density.HistoryIndexing.hasSmallFieldTerm_iff`: the term of small fields of an indexing is a term
  with the trivial index and without large fields.
* `ParameterConstants.TubeSetting.hasTrivialTermLowerBound_of_hasTrivialTermValues`: the bound of
  `ℓ₀` from below on one run, from the term of small fields and its values.
* `DensityExpansion.HasLargeFieldMassBound.of_hasHistoryMajorants`,
  `ZeroCouplingSetting.WLConstruction.HasHistoryMajorants.hasLargeFieldMassBound`: the majorants
  and the bound of `ℓ₀` give the bounds of the masses.
* `exists_eventually_hasHistoryMajorants_of_hasDensities`: **the majorants and the payment of the
  histories hold for every construction with the densities of the Core** (`eq:term-majorant`,
  `eq:constant-difference`, `eq:history-payment`).  Not proved.
* `exists_eventually_hasTrivialTermLowerBound_of_hasDensities`: **the bound of `ℓ₀` from below**
  (`eq:trivial-term-action`, `eq:trivial-term-lower`), from the trivial index and its values
  (`exists_eventually_hasTrivialTermValues_of_hasDensities`).
* `exists_eventually_hasLargeFieldMassBound_of_hasDensities`: **the bounds hold for every
  construction with the densities of the Core**, from the two statements above.

## References

* [WL] `prop:large-field-weight` and its proof; Core `def:relative-factor`, `def:local-density`,
  `lem:numbers-form`, `prop:large-field-factors`, `prop:summed-factors`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory

open scoped ENNReal NNReal

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The bounds of the masses -/

namespace DensityExpansion

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

/-- **The bounds of the masses of the labelled terms of a density** ([WL], the proof of
`prop:large-field-weight`), with the coefficient `B_h` of the history volumes, the exponent `A` of
the two comparisons, the credit `ι + μ D_n(X) 1_big(X)` of a component `X`
(`CubeSystem.componentCredit`), the radius `r` of the ball of configurations and the number
`s = e^{-E^{ℓ₀}} > 0` which normalises all terms. -/
structure HasLargeFieldMassBound (ϱ : DensityExpansion C G n) (hn : n ≤ C.k)
    (Bh A ι μ r : ℝ) (s : ℝ≥0) : Prop where
  /-- The normalisation is positive. -/
  ne_zero : s ≠ 0
  /-- **The sum over the histories** with the region `U ≠ ∅` of large fields ([WL]
  `eq:term-majorant`, `eq:history-payment`):
  `∑_{Z_n(ℓ) = U} Z_ℓ ∏_{X ∈ Z(ℓ)} e^{B_h P(X)} ≤ s e^A ∏_X e^{-(ι + μ D_n(X) 1_big(X))}`, the last
  product over the components of `U`. -/
  tsum_le : ∀ U : Finset (C.r n hn).Idx, U.Nonempty →
    ∑' ℓ : {ℓ : ϱ.labels // ℓ.1.Z n = (C.r n hn).unionSites U},
        ϱ.labelledTerms.mass ℓ.1 * ENNReal.ofReal (∏ X : ℓ.1.1.largeComponents,
          Real.exp (Bh * ℓ.1.1.historyVolume ((C.pi n ℓ.1.1.ord_le).unionSites X.1))) ≤
      s * ENNReal.ofReal (Real.exp A *
        ∏ X ∈ Cubes.touchComponents U, Real.exp (-C.componentCredit hn ι μ X))
  /-- **The mass of `ℓ₀` from below** ([WL] `eq:trivial-term-action` and the first inequality of
  `eq:trivial-term-lower`, before the Haar volume is inserted): `Z_{ℓ₀}` is at least `s e^{-A}`
  times the Haar volume of the ball of the configurations `V` with `‖V(b) - 1‖ < r` on every
  bond. -/
  le_mass_trivialTerm : s * ENNReal.ofReal (Real.exp (-A)) *
      haarField G (C.cellNum n) {V | ∀ ν x, V ν x ∈ gaugeBall G r} ≤
    ϱ.labelledTerms.mass (ϱ.trivialTerm hn)

/-- **The bounds of the masses from the majorants of the terms** ([WL], the proof of
`prop:large-field-weight`): the majorants and the payment of the histories
(`HasHistoryMajorants`), with a normalisation `s ≠ 0` with which the mass of `ℓ₀` is bounded from
below, give the bounds. -/
theorem HasLargeFieldMassBound.of_hasHistoryMajorants {ϱ : DensityExpansion C G n}
    {hn : n ≤ C.k} {Bh A ι μ r : ℝ} {s : ℝ≥0} {V : ϱ.Index → Finset (C.r n hn).Idx → ℝ≥0∞}
    (h : ϱ.HasHistoryMajorants hn Bh A ι μ s V) (hs : s ≠ 0)
    (hlow : s * ENNReal.ofReal (Real.exp (-A)) *
        haarField G (C.cellNum n) {V | ∀ ν x, V ν x ∈ gaugeBall G r} ≤
      ϱ.labelledTerms.mass (ϱ.trivialTerm hn)) :
    ϱ.HasLargeFieldMassBound hn Bh A ι μ r s where
  ne_zero := hs
  tsum_le := h.tsum_le
  le_mass_trivialTerm := hlow

end DensityExpansion

/-! ### The normalisation by the term of small fields -/

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} (t : CoreTerm C G n)

/-- **The factor `e^{-E}` of the constant `E` of a term** (Core `eq:density`; [WL] the proof of
`prop:large-field-weight`, "The normalisation": the terms are divided by `e^{-E^{ℓ₀}}`, the factor
of the term of small fields). -/
def expNegConst : ℝ≥0 :=
  ⟨Real.exp (-t.action.const), (Real.exp_pos _).le⟩

@[simp]
theorem coe_expNegConst : (t.expNegConst : ℝ) = Real.exp (-t.action.const) :=
  rfl

theorem expNegConst_ne_zero : t.expNegConst ≠ 0 :=
  ne_of_gt (Real.exp_pos _)

end CoreTerm

/-- **The common normalisation of the term majorants on the selected run**
([WL] `eq:constant-difference`, `eq:term-majorant`). Given uniform frame bounds, choose
`C_V` before the run. Use the same action identification and the same term of small
fields for all the large-field terms. The identification for the selected actions and
the pointwise estimate on the support remain inputs from the construction. -/
theorem StepFrame.Run.exists_hasTermMajorants_of_hasNumbersForm (G : GaugeGroup N)
    [NeZero N] [CompactSpace G.carrier] (E B : ℝ) :
    ∃ CV : ℝ, 0 ≤ CV ∧
      ∀ {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L}
        {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn),
        Φ.HasTrivialPairData n hn E B → ∀ i₀ : 𝓡.last.density.Index,
        (𝓡.last.density.term i₀).label = Label.top C n hn →
        𝓡.last.density.HasNumbersForm Φ.c Φ.s.g op K.𝔫.F.γr →
        ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' A : ℝ),
          (∀ i : 𝓡.last.density.Index, (𝓡.last.density.term i).label.Z n ≠ ∅ →
            Φ.HasPointwiseMajorant op heM₁ E₁ β' A (𝓡.last.density.term i) (𝓡.last.form i)) →
          𝓡.HasTermMajorants heM₁ E₁ β' A CV (𝓡.last.density.term i₀).expNegConst := by
  obtain ⟨Creg, Cr, hCV, hbounds⟩ := StepFrame.Run.exists_hasTrivialValueBounds G E B
  refine ⟨Creg + Cr, hCV, ?_⟩
  intro C Φ op hL s₀ K n hn 𝓡 hdata i₀ htop hform heM₁ E₁ β' A hpoint
  have h := 𝓡.hasTrivialPairEstimates hCV htop hform (hbounds 𝓡 hdata i₀ htop)
  exact 𝓡.hasTermMajorants_of_hasPointwiseMajorant hpoint h.hasConstantComparison

/-- **A term of the small fields of an indexing with the marks `HistoryMark`** is a term with the
trivial index and without large fields. -/
theorem Density.HistoryIndexing.hasSmallFieldTerm_iff {C : CubeSystem} {G : GaugeGroup N}
    {n : ℕ} {ϱ : Density C G n} {hn : n ≤ C.k} (I : ϱ.HistoryIndexing hn Density.HistoryMark)
    (h₀ : I.trivialMark = Density.HistoryMark.trivial) :
    I.HasSmallFieldTerm ↔
      ∃ t, Density.TermMarks.IsTrivialAt I.index t ∧ (ϱ.term t).label = Label.top C n hn := by
  rw [Density.HistoryIndexing.HasSmallFieldTerm, h₀]
  rfl

/-- **The constants of the bounds of the masses at the stopping step** ([WL], the proof of
`prop:large-field-weight`), which do not depend on the level, the coupling or the ensemble. -/
structure LargeFieldMassConstants where
  /-- The constant `c_⋆` of the reserve `ι_n = ¼ c_⋆ ℓ_n^{p_⋆}` of a component (Core
  `prop:large-field-factors`). -/
  cstar : ℝ
  /-- `c_⋆ > 0`. -/
  cstar_pos : 0 < cstar
  /-- The constant `c_𝔅` of the radius `r_𝔅 = c_𝔅 g_n` of the ball of configurations ([WL]
  `eq:trivial-term-lower`, `c_𝔅 = 1 / (10 c_h B₃)`). -/
  cB : ℝ
  /-- `c_𝔅 > 0`. -/
  cB_pos : 0 < cB
  /-- The constant `C_f` of the exponent `C_f N_q⁴` of the two comparisons. -/
  Cf : ℝ
  /-- `C_f ≥ 0`. -/
  Cf_nonneg : 0 ≤ Cf

namespace ParameterConstants.TubeSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- **The bounds of the masses of the terms of the density `ϱ^h_n` of a run, with the numbers of
the Core and of [WL]**: for some normalisation `s`, `HasLargeFieldMassBound` with the credits
`ι_n = ¼ c_⋆ ℓ_n^{p_⋆}` and `μ = 2 · 52⁴ ℓ_n^𝖾` for `ℓ_n = log ĝ_n⁻²`, `p_⋆ = 2 p₁ - 14 r`,
`𝖾 = 4 r + 1` (Core `prop:large-field-factors`), the exponent `C_f N_q⁴` with the number `N_q` of
sites per side of the lattice of the order `n`, and the radius `r_𝔅 = c_𝔅 g_n`. -/
def HasLargeFieldMassBound (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (n : ℕ) (hn : n ≤ S.k) (Bh : ℝ) (c : LargeFieldMassConstants) : Prop :=
  ∃ s : ℝ≥0, (S.historyDensity 𝔇 β x n hn).toDensityExpansion.HasLargeFieldMassBound hn Bh
    (c.Cf * (S.cubeSystem.cellNum n : ℝ) ^ 4)
    (c.cstar / 4 * Real.log (S.ref n ^ (-2 : ℤ)) ^ (2 * PC.p₁ - 14 * PC.r))
    (2 * 52 ^ 4 * Real.log (S.ref n ^ (-2 : ℤ)) ^ (4 * PC.r + 1))
    (c.cB * (S.parameterSystem x).coupling n) s

/-- **The majorants of the terms of the density `ϱ^h_n` of a run and the payment of their
histories, with the numbers of the Core and of [WL]** ([WL] `eq:term-majorant`,
`eq:constant-difference`, `eq:history-payment`): for every term `t₀` of the trivial index (the term
of small fields, `Density.TermMarks.IsTrivialAt` for the marks of the run), with the normalisation
`s = e^{-E^{t₀}}` (`CoreTerm.expNegConst`), there are numbers `V(X; t)` with
`DensityExpansion.HasHistoryMajorants`, with the credits `ι_n = ¼ c_⋆ ℓ_n^{p_⋆}` and
`μ = 2 · 52⁴ ℓ_n^𝖾` and the exponent `C_f N_q⁴` of `HasLargeFieldMassBound`. -/
def HasHistoryMajorants (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (n : ℕ) (hn : n ≤ S.k) (Bh cstar Cf : ℝ) : Prop :=
  ∀ i₀, (S.historyMarks 𝔇 β x n hn).IsTrivialAt i₀ →
    ∃ V, (S.historyDensity 𝔇 β x n hn).toDensityExpansion.HasHistoryMajorants hn Bh
      (Cf * (S.cubeSystem.cellNum n : ℝ) ^ 4)
      (cstar / 4 * Real.log (S.ref n ^ (-2 : ℤ)) ^ (2 * PC.p₁ - 14 * PC.r))
      (2 * 52 ^ 4 * Real.log (S.ref n ^ (-2 : ℤ)) ^ (4 * PC.r + 1))
      ((S.historyDensity 𝔇 β x n hn).term i₀).expNegConst V

/-- **The mass of the term of small fields of the density `ϱ^h_n` of a run from below** ([WL]
`eq:trivial-term-action` and the first inequality of `eq:trivial-term-lower`, before the Haar volume
is inserted): there is a term `t₀` of the trivial index, without large fields, whose mass is at
least `e^{-E^{t₀}} e^{-C_f N_q⁴}` times the Haar volume of the ball of the configurations `V` with
`‖V(b) - 1‖ < r_𝔅 = c_𝔅 g_n` on every bond.  The mass of `ℓ₀` is then at least as large
(`DensityExpansion.mass_le_mass_trivialTerm`). -/
def HasTrivialTermLowerBound (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (n : ℕ) (hn : n ≤ S.k) (cB Cf : ℝ) : Prop :=
  ∃ i₀, (S.historyMarks 𝔇 β x n hn).IsTrivialAt i₀ ∧
    ((S.historyDensity 𝔇 β x n hn).term i₀).label = Label.top S.cubeSystem n hn ∧
    ((S.historyDensity 𝔇 β x n hn).term i₀).expNegConst *
        ENNReal.ofReal (Real.exp (-(Cf * (S.cubeSystem.cellNum n : ℝ) ^ 4))) *
        haarField G (S.cubeSystem.cellNum n)
          {V | ∀ ν y, V ν y ∈ gaugeBall G (cB * (S.parameterSystem x).coupling n)} ≤
      ((S.historyDensity 𝔇 β x n hn).toDensityExpansion.term i₀).mass

/-- **The bound of `ℓ₀` from below on one run** ([WL] `eq:trivial-term-action`,
`eq:trivial-term-lower`, the proof of `prop:large-field-weight`): for a family of run data of [WL]
(`RunFamily.IsWLRun`), at the last step `k ≥ 1` of a history, with `γ ≤ a^v_1`, `A₀ ≥ 1` and
`R_k ≥ 7`, a term of small fields of `ϱ^h_k` with the two bounds of Core `eq:theorem-two`
(`Density.HasTrivialTermValues`) has the bound `HasTrivialTermLowerBound` with `c_𝔅 = 1/(10 B₃)`
and `C_f = E (1 - L^{-b})⁻¹ + B + ¾` (`CoreTerm.IsDensityTerm.le_mass_of_noLargeFields`). -/
theorem hasTrivialTermLowerBound_of_hasTrivialTermValues {𝔇 : PC.RunFamily G}
    {P : ZeroCouplingSetting G L} (h𝔇 : 𝔇.IsWLRun P) {x : ℕ → ℝ}
    (hx : S.tube.IsHistory S.K S.k x) (hk : 1 ≤ S.k) (ha : PC.γ ≤ P.K.a₁v) (hA : 1 ≤ PC.A₀)
    (hR : 7 ≤ S.cubeSystem.R S.k) {𝒮 : DensitySpaces N S.cubeSystem} {K₉ ℓr : ℝ}
    {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {D : DensityCouplings N S.cubeSystem}
    (hD : S.IsHistoryDensities (𝔇.runData S) 𝒮 K₉ ℓr β₁ βc x D) {E b B : ℝ} (hE : 0 ≤ E)
    (hb : 0 < b)
    (hv : (S.historyDensity (𝔇.runData S) (β₁ + βc) x S.k le_rfl).HasTrivialTermValues
      (S.historyMarks (𝔇.runData S) (β₁ + βc) x S.k le_rfl) (𝔇.runData S).c D E b B) :
    S.HasTrivialTermLowerBound (𝔇.runData S) (β₁ + βc) x S.k le_rfl (1 / (10 * P.K.B₃))
      (E * (1 - (L : ℝ) ^ (-b))⁻¹ + B + 3 / 4) := by
  obtain ⟨i, ⟨hi, htop, hwgt⟩, hv₁, hr⟩ := hv
  have hc := 𝔇.isRunData S
  have hg := hx.coupling_pos (j := S.k) le_rfl
  have hsmall : (S.parameterSystem x).coupling S.k / (2 * (𝔇.runData S).c.minimiser.B₃) ≤
      (𝔇.runData S).c.a₁v := by
    rw [DensityConstants.a₁v, h𝔇.minimiser_a₁v_eq S, h𝔇.minimiser_B₃_eq S]
    exact (div_le_self hg.le (by linarith [P.K.one_le_B₃])).trans
      ((Tube.coupling_le_gamma (hx.lower_le S.k le_rfl)).trans ha)
  have hε : ENNReal.ofReal ((S.parameterSystem x).coupling S.k / 2) ≤
      (𝔇.runData S).c.ε S.k := by
    rw [hc.ε_eq]
    exact ENNReal.ofReal_le_ofReal (half_coupling_le_ε hx hA le_rfl)
  have hden := hD.isDensity S.k le_rfl
  have hbound := (hden.term i).le_mass_of_noLargeFields (Label.noLargeFields_iff_eq_top.mpr htop)
    ((hden.term i).isPositive hden.real) hwgt hk
    (h𝔇.isStepNumbers S x hx 0 hk).minimiserSetting (PC.κs_pos.trans_eq hc.κs_eq.symm) hR hg
    (congrFun hD.coupling_eq _) hsmall hε hE hb hv₁ hr
  rw [h𝔇.minimiser_B₃_eq S] at hbound
  refine ⟨i, hi, htop, ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal, CoreTerm.coe_expNegConst]
  exact hbound

/-- **The bounds of the masses from the majorants and the bound of `ℓ₀`** ([WL], the proof of
`prop:large-field-weight`): with the normalisation of a term of the trivial index, the majorants of
the terms and the bound of `ℓ₀` from below give the bounds of the masses, with the larger of the
two exponents. -/
theorem HasHistoryMajorants.hasLargeFieldMassBound {S : PC.TubeSetting}
    {𝔇 : RunData S.cubeSystem G}
    {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {n : ℕ} {hn : n ≤ S.k} {Bh Cf₁ Cf₂ : ℝ}
    {c : LargeFieldMassConstants} (h₁ : S.HasHistoryMajorants 𝔇 β x n hn Bh c.cstar Cf₁)
    (h₂ : S.HasTrivialTermLowerBound 𝔇 β x n hn c.cB Cf₂) (hCf₁ : Cf₁ ≤ c.Cf)
    (hCf₂ : Cf₂ ≤ c.Cf) : S.HasLargeFieldMassBound 𝔇 β x n hn Bh c := by
  obtain ⟨i₀, hi₀, htop, hlow⟩ := h₂
  obtain ⟨V, hV⟩ := h₁ i₀ hi₀
  have hN : (0 : ℝ) ≤ (S.cubeSystem.cellNum n : ℝ) ^ 4 := by positivity
  refine ⟨_, .of_hasHistoryMajorants (hV.mono (mul_le_mul_of_nonneg_right hCf₁ hN))
    (CoreTerm.expNegConst_ne_zero _) (le_trans ?_ (hlow.trans
      (DensityExpansion.mass_le_mass_trivialTerm htop)))⟩
  gcongr

end ParameterConstants.TubeSetting

namespace ZeroCouplingSetting.WLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)

/-- **The bounds of the masses of the terms at the stopping step** ([WL], the proof of
`prop:large-field-weight`): at every torus size and level with `m_T + q ≥ 1`, every
`ḡ ≤ γ₀` for which the level is at least `q_♯(c_𝒞, ḡ)` for some ensemble `𝒞`, and every `K > j_q`,
the density `ϱ_{K'}` of the run of the target has the bounds
`ParameterConstants.TubeSetting.HasLargeFieldMassBound` (`ForallStoppingRuns`).  The ensemble
enters only through the level, which makes the coupling `γ_q` of the stopping scale small. -/
def HasLargeFieldMassBound (Bh : ℝ) (c : LargeFieldMassConstants) : Prop :=
  w.ForallStoppingRuns fun S 𝔇 β x n hn ↦ S.HasLargeFieldMassBound 𝔇 β x n hn Bh c

/-- **The majorants of the terms at the stopping step and the payment of their histories**
([WL] `eq:term-majorant`, `eq:constant-difference`, `eq:history-payment`), with the constant `c_⋆`
of the reserve and the constant `C_f` of the exponent:
`ParameterConstants.TubeSetting.HasHistoryMajorants` for the density `ϱ_{K'}` of the run of the
target (`ForallStoppingRuns`). -/
def HasHistoryMajorants (Bh cstar Cf : ℝ) : Prop :=
  w.ForallStoppingRuns fun S 𝔇 β x n hn ↦ S.HasHistoryMajorants 𝔇 β x n hn Bh cstar Cf

/-- **The mass of the term of small fields at the stopping step from below** ([WL]
`eq:trivial-term-action`, `eq:trivial-term-lower`), with the constant `c_𝔅` of the radius of the
ball and the constant `C_f` of the exponent:
`ParameterConstants.TubeSetting.HasTrivialTermLowerBound` for the density `ϱ_{K'}` of the run of the
target (`ForallStoppingRuns`). -/
def HasTrivialTermLowerBound (cB Cf : ℝ) : Prop :=
  w.ForallStoppingRuns fun S 𝔇 β x n hn ↦ S.HasTrivialTermLowerBound 𝔇 β x n hn cB Cf

/-- **The bounds of the masses at the stopping step from the majorants and the bound of `ℓ₀`**
([WL], the proof of `prop:large-field-weight`), with `C_f` at least the two exponents. -/
theorem HasHistoryMajorants.hasLargeFieldMassBound {w : P.WLConstruction T} {Bh Cf₁ Cf₂ : ℝ}
    {c : LargeFieldMassConstants} (h₁ : w.HasHistoryMajorants Bh c.cstar Cf₁)
    (h₂ : w.HasTrivialTermLowerBound c.cB Cf₂) (hCf₁ : Cf₁ ≤ c.Cf) (hCf₂ : Cf₂ ≤ c.Cf) :
    w.HasLargeFieldMassBound Bh c := fun mT q hmq g hg hle E hE K hK ↦
  ParameterConstants.TubeSetting.HasHistoryMajorants.hasLargeFieldMassBound
    (h₁ mT q hmq g hg hle E hE K hK) (h₂ mT q hmq g hg hle E hE K hK) hCf₁ hCf₂

end ZeroCouplingSetting.WLConstruction

/-- **The majorants of the terms at the stopping step and the payment of their histories, for
every construction with the densities of the Core** ([WL] the proof of `prop:large-field-weight`,
"The normalisation", "The upper bound" and "The sum over the histories").  For a simple group, every
`Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such that for all
constants with the conditions of [WL] beyond it there are `c_⋆ > 0` and `C_f ≥ 0`, which do not
depend on `B_h`, `q`, `K` or the ensemble, such that for every `B_h ≥ C_P = 2` every construction
with these constants, a small `γ_♯` (depending on `B_h`), a small `γ` and the densities of the Core
has `ZeroCouplingSetting.WLConstruction.HasHistoryMajorants`.  Not proved.

*A presentation of the sum, not yet a reduction.*  The numbers `V(X; t)` are existential, and with
`V` free the majorants and the payment together are equivalent to the bound of the sum over the
terms with a region, `DensityExpansion.HasLargeFieldMassBound.tsum_le` with the normalisation of the
term of the trivial index (take for `V` the ratio of the two sides at one component; module
docstring of `Proof/HistoryMajorants.lean`).  The statement becomes the two steps of [WL] once `V`
is fixed to `V^ω`.  For the sequences of densities of the Core this is
`StepFrame.Run.HasTermMajorants.hasHistoryMajorants`: the majorants `eq:term-majorant`
(`StepFrame.Run.HasTermMajorants`) and the inequalities of the factors
(`StepFrame.Run.HasPaidFactors`) give `DensityExpansion.HasHistoryMajorants` with `V = V^ω`.

*What it stands for.*  The numbers `V(X; t)` are those of [WL] `eq:history-payment`,
`V^ω_{K'}(X; t) = 𝔗^rel_{K'}(X) e^{credit(X) + (C_V + B_h) P(X)}`, with the relative factor of Core
`def:relative-factor` and the credits of Core `prop:large-field-factors` formed with `C_𝖲 + 2`.
* The majorants are [WL] `eq:term-majorant`, `Z_t ≤ e^{-E^{ℓ₀}} e^{C_K} ∏_X 𝔗^rel(X) e^{C_V P(X)}`:
  the comparison of the constants `eq:constant-difference`, by Core `lem:numbers-form`,
  `lem:cube-count` and the sums of the domains; the regular parts and the `𝐑`-parts by Core
  `eq:theorem-two` (`exists_eventually_hasRegularValues`); the boundary terms by the count
  `eq:countable`; and the integral of the measure of the term by the factors `𝔗(X)` of its
  components (the remark after Core `def:component-factor`).  The exponent is
  `C_𝓔 N_q⁴ ≤ C_f N_q⁴`.
* The payment is [WL] `eq:history-payment`, by the proof of Core `prop:summed-factors` with the
  numbers `V^ω`: the inequality `eq:summed-step` at the steps, by the growth of the history volume,
  and `eq:summed-operation` at the operations.  It is proved for the sequences of densities of the
  Core from these two inequalities (`StepFrame.Run.HasPaidFactors.tsum_prod_le_one`).  There a term
  after an operation has no component of the first class.  The density of the run used here keeps a
  term for every choice of a first class, so that the payment with `V = V^ω` is not
  expected to follow for it: the removed components leave the product, and their number is not
  bounded.
* The history volume in `V^ω` is that of [WL], which continues through the components of the second
  class (`StepFrame.Run.historyVolume`).  The weights `e^{B_h P(X)}` of the statement are formed
  with the volume read from the label of the term (`Label.historyVolume`), which is at most the
  history volume (`StepFrame.Run.historyVolume_label_le_historyVolume`).  As far as the weights are
  concerned, the statement asks no more than [WL]: `B_h ≥ 0`, and the label volume is the smaller
  one, strictly so only for a term with a component of the second class.
* The bound of the majorants by `e^{-(ι + μ D(X) 1_big(X))} V^ω(X; t)` uses that the credits of
  `V^ω` are at least `ι_{K'} + μ_{K'} D_{K'}(X) 1_big(X)`.

*Not more than the source.*  The credits `ι`, `μ` are at most those of the source (the docstring of
`exists_eventually_hasLargeFieldMassBound_of_hasDensities`).  The normalisation is the factor
`e^{-E}` of every term of the trivial index, the term of small fields of the Core. -/
theorem exists_eventually_hasHistoryMajorants_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∃ cstar Cf : ℝ, 0 < cstar ∧ 0 ≤ Cf ∧ ∀ Bh : ℝ, 2 ≤ Bh →
        P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K)
          (·.HasHistoryMajorants Bh cstar Cf) := by
  -- The masses and the labels of the terms are those of the densities of the run, which are
  -- densities of the Core (`HasDensities`, [WL] `thm:densities`), with the coefficients of the
  -- flow.
  have _ :=
    @ZeroCouplingSetting.WLConstruction.HasDensities.exists_isHistoryDensities_levelTubeSetting
  have _ := @ParameterConstants.TubeSetting.IsHistoryDensities.isConstructionDensity
  have _ := @ZeroCouplingSetting.WLConstruction.flowCoeff_eq_add
  have _ := @ParameterConstants.TubeSetting.IsHistoryDensities.historyCoeff_eq_couplingDefect
  -- `thm:densities` applies with `b̄ = b' + C_W` (`prop:construction-admissible`).
  have _ := @WLConstantConditions.A_add_δ_add_CW_le
  -- The values of the first family of regular terms at the backgrounds (Core `eq:theorem-two`).
  have _ := @exists_eventually_hasRegularValues
  -- Their right sides at `Ω = Λ_j^{∼-1}` summed over the scales and the layers, the collars
  -- included ([WL] `prop:large-field-weight`), for the nested labels of the terms.
  have _ := @Label.IsNested.sum_innerΛ_layers_le
  -- The sum of Core `eq:theorem-two` over the layers is paid by the numbers `𝖤(X)` of the
  -- components and one torus allowance for the last layer, with the coefficient bounded by
  -- `StepFrame.IsFor.cell_le` (the upper bound of `prop:large-field-weight`).
  have _ := @CoreTerm.sum_layerCount_le_sum_cellCost
  -- The factors `𝔗(X)` of the components (Core `def:component-factor`).
  have _ := @DensityTerm.ComponentForm.OuterSplitting.componentFactor
  have _ := @ParameterConstants.TubeSetting.historyForm
  -- The terms of the run at the stopping step, and the history volumes of their components
  -- (`eq:history-quantities`).
  have _ := @ZeroCouplingSetting.WLConstruction.stoppingTerms
  have _ := @StoppingTerms.historyVolume
  -- At B₀ ≥ 0 and κ ≥ κ_c + 1 the last density supplies the boundary estimate by
  -- Core `eq:countable`. It remains to control the regular and action terms on the support.
  have _ := @StepFrame.Run.hasPointwiseMajorant_of_regular_action
  -- On the selected last density, combine the three estimates on the support and integrate
  -- with `eq:constant-difference` at E₀ = t₀.action.const. The construction must supply
  -- `Density.HasNumbersForm` and `StepFrame.HasTrivialPairData` on that same run.
  have _ := @StepFrame.Run.hasPointwiseMajorant_of_estimates
  have _ := @StepFrame.Run.exists_hasTermMajorants_of_hasNumbersForm
  -- The majorants and the payment of the histories with the numbers `V^ω` (`eq:term-majorant`,
  -- `eq:history-payment`), for the sequences of densities of the Core; to be used once the run here
  -- is such a sequence.
  have _ := @StepFrame.Run.HasTermMajorants.hasHistoryMajorants
  -- On the post-operation density of the chosen run, the chain comparison and the count
  -- suffice for the payment in `DensityExpansion.HasHistoryMajorants.of_largeComponents`.
  have _ := @StepFrame.Run.tsum_prod_weightedFactor_le_one
  -- On the selected run take s = t₀.expNegConst. The same credits give the fixed
  -- witness and the sum with the continued volume before grouping by label.
  have _ := @ParameterConstants.TubeSetting.HistoryRun.IsWL.hasHistoryMajorants_of_isSummedSystem
  sorry

open Filter Topology in
/-- **The mass of `ℓ₀` at the stopping step from below, for every construction with the densities
of the Core** ([WL] the proof of `prop:large-field-weight`, "The lower bound").  For a simple group,
every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such that for all
constants with the conditions of [WL] beyond it there are `c_𝔅 > 0` and `C_f ≥ 0`, which do not
depend on `q`, `K` or the ensemble, such that every construction with these constants, a small
`γ_♯`, a small `γ` and the densities of the Core has
`ZeroCouplingSetting.WLConstruction.HasTrivialTermLowerBound`.

On each stopping run apply
`ParameterConstants.TubeSetting.hasTrivialTermLowerBound_of_hasTrivialTermValues` to the term of
small fields and its values (`exists_eventually_hasTrivialTermValues_of_hasDensities`, assembled
from three open statements in `Proof/SmallFieldTermInputs.lean`). Unitarity and the normalised
Hilbert–Schmidt identity give the radius `g_{K'} / (10 B₃)` and action cost `¾ N_q⁴` in
`eq:trivial-term-action`. Sum the first family with ratio `L^{-b}` and add the remaining cost
`B N_q⁴`. This gives the first inequality of `eq:trivial-term-lower` for one term. The mass of
`ℓ₀` is at least as large. -/
theorem exists_eventually_hasTrivialTermLowerBound_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∃ cB Cf : ℝ, 0 < cB ∧ 0 ≤ Cf ∧
        P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K)
          (·.HasTrivialTermLowerBound cB Cf) := by
  have := hsimple.neZero
  have hA : ForallWLConstantsBeyond G L fun _ _ C _ _ _ _ ↦ 1 ≤ C.A₀ :=
    ⟨fun _ ↦ { (default : WLThresholds) with A₀ := fun _ ↦ 1 },
      Filter.Eventually.of_forall fun _ _ _ _ _ _ _ _ _ h ↦ h.A₀_le⟩
  refine (hA.and (exists_eventually_hasTrivialTermValues_of_hasDensities G hsimple Λstar L hΛ
    hOdd hL)).mono ?_
  rintro P T C eMc O Hc K _ ⟨hA₀, hvals⟩
  obtain ⟨E, b, B, hE, hb, hB, γs, hev⟩ := hvals
  have hq := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg C.one_lt_cast_L (neg_neg_of_pos hb))
  have hpos := P.K.B₃_pos
  refine ⟨1 / (10 * P.K.B₃), E * (1 - (L : ℝ) ^ (-b))⁻¹ + B + 3 / 4, by positivity,
    by positivity, γs, ?_⟩
  have ha : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ < P.K.a₁v :=
    nhdsWithin_le_nhds (gt_mem_nhds P.K.a₁v_pos)
  filter_upwards [hev, ParameterConstants.TubeSetting.eventually_le_R 7, ha] with
    γ hv hR ha w hw hs hd
  intro mT q hmq g hg hle A hq' k hk
  obtain ⟨𝒮, D, hD, ht⟩ := hv w hw hs hd mT q hmq g hg hle A hq' k hk
  obtain ⟨_, heq⟩ := hw.exists_PC_eq
  have hgγ : w.PC.γ = γ := by rw [heq]; rfl
  exact ParameterConstants.TubeSetting.hasTrivialTermLowerBound_of_hasTrivialTermValues _
    w.isWLConstruction.isWLRun
    (ZeroCouplingSetting.WLConstruction.isHistory_levelTubeSetting (by omega))
    (Nat.sub_pos_of_lt hk) (hgγ.trans_le ha.le) (by rw [heq]; exact hA₀)
    (by exact_mod_cast hR w.PC hgγ.le _ _) hD hE hb ht

/-- **The bounds of the masses of the terms at the stopping step, for every construction with the
densities of the Core** ([WL], the proof of `prop:large-field-weight`).  For a simple group, every
`Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such that for all
constants with the conditions of [WL] beyond it there are `c_⋆, c_𝔅 > 0` and `C_f ≥ 0`
(`LargeFieldMassConstants`), which do not depend on `B_h`, `q`, `K` or the ensemble, such that for
every `B_h ≥ C_P = 2` every construction with these constants, a small `γ_♯` (depending on `B_h`), a
small `γ` and the densities of the Core has the bounds
`ZeroCouplingSetting.WLConstruction.HasLargeFieldMassBound`.  Proved from the majorants of the terms
(`exists_eventually_hasHistoryMajorants_of_hasDensities`) and the bound of `ℓ₀` from below
(`exists_eventually_hasTrivialTermLowerBound_of_hasDensities`), with `C_f` the larger of their two
exponents.

*What it stands for.*
* The sum over the histories (`DensityExpansion.HasLargeFieldMassBound.tsum_le`) is [WL]
  `eq:term-majorant`, which bounds the mass of a term by the relative factors `𝔗^rel(X)` (Core
  `def:relative-factor`) and `e^{C_V P(X)}` of its components and contains the comparison
  `eq:constant-difference` of the constants, together with [WL] `eq:history-payment`, the bound of
  the sum over the histories with a given region, by the proof of Core `prop:summed-factors` with
  the weights `e^{(C_V + B_h) P(X)}`.
* The bound of `ℓ₀` from below (`DensityExpansion.HasLargeFieldMassBound.le_mass_trivialTerm`) is
  [WL] `eq:trivial-term-action` and the first inequality of `eq:trivial-term-lower`: for
  `r_𝔅 = g_{K'} / (10 c_h B₃)` the test functions are one on the ball, and the exponent is at least
  `-(¾ c_h² + C_𝓔) N_q⁴`, so that `C_f = C_𝓔 + ¾ c_h²` serves in both parts.

*One normalisation.*  Both parts are for the terms divided by the same number `s = e^{-E^{ℓ₀}}`,
which is chosen before them; for two numbers they would not bound a quotient.  So the two statements
from which this one is proved use the factor `e^{-E}` of the constant of a term of the trivial index
(`CoreTerm.expNegConst`, `Density.TermMarks.IsTrivialAt`): the bound of `ℓ₀` for one such term,
and the majorants for every such term (at most one term has the trivial index, as the index
determines the term; `Density.TermMarks.IsTrivialAt`).

*Not more than the source.*
* The credits are at most those of the source, where `μ_j = 2 ρ_j 52⁴ (C_𝖲 + 2) ℓ_j^𝖾` with
  `ρ_j ≥ 1`, and which has the part of the clock in addition.  The size at the last order of the
  setting is `100`, and the Core has `78` at a rare step, so that a component which is big here is
  big there.
* Several terms of the density can have the same label, since the `𝐑`-operation gives the label of
  the remaining regions to the parts of the terms whose components it removes.  The statement is for
  the masses of the *labelled* terms, the sums over the terms with a given label: the terms of the
  Core, which the exponentiation has summed (`prop:summed-factors`).  For the bound from below this
  is the sum over all terms with the label of `ℓ₀`, which are positive; the bound from above is not
  asked for `ℓ₀`.

*Why the two parts do not follow from the hypotheses at hand.*  `HasDensities`
(`ZeroCouplingSetting.WLConstruction.HasDensities`) contains neither the values of the regular
terms (`thm:densities`(iii), Core `eq:theorem-two`), which both parts use, nor the factors of the
components.  The values of the first family are `exists_eventually_hasRegularValues`, for spaces of
pairs whose numbers do not depend on the torus, which `HasDensities` does not say.  The terms are
those of the run as Lean defines it (`Proof/StoppingTermEstimates.lean`, implementation notes). -/
theorem exists_eventually_hasLargeFieldMassBound_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∃ c : LargeFieldMassConstants, ∀ Bh : ℝ, 2 ≤ Bh →
        P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K)
          (·.HasLargeFieldMassBound Bh c) := by
  have := hsimple.neZero
  refine ((exists_eventually_hasHistoryMajorants_of_hasDensities G hsimple Λstar L hΛ hOdd hL).and
    (exists_eventually_hasTrivialTermLowerBound_of_hasDensities G hsimple Λstar L hΛ hOdd
      hL)).mono ?_
  rintro P T C eMc O Hc K - ⟨⟨cstar, Cf₁, hcstar, hCf₁, h₁⟩, cB, Cf₂, hcB, hCf₂, h₂⟩
  refine ⟨⟨cstar, hcstar, cB, hcB, max Cf₁ Cf₂, hCf₁.trans (le_max_left _ _)⟩, fun Bh hBh ↦ ?_⟩
  exact ((h₁ Bh hBh).and h₂).mono fun w _ h ↦
    h.1.hasLargeFieldMassBound h.2 (le_max_left _ _) (le_max_right _ _)

end WilsonLoop

end CoreLean
