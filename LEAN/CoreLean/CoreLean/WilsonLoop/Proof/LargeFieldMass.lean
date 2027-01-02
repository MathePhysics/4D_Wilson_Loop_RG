module

public import CoreLean.WilsonLoop.Core.ComponentCredit
public import CoreLean.WilsonLoop.GaugeGroup.HaarChartVolume
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.HistoryMajorants
public import CoreLean.WilsonLoop.Proof.HistoryReduction
public import CoreLean.WilsonLoop.Proof.LargeFieldMassBound
public import CoreLean.WilsonLoop.Proof.RGExistence
public import CoreLean.WilsonLoop.Proof.StoppingTermEstimates
public import CoreLean.WilsonLoop.Proof.SmallFieldTermInputs
public import CoreLean.WilsonLoop.Proof.SummedRunMass

/-!
# The masses of the large-field terms — [WL] `sec:large-field-weight`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) proves
`prop:large-field-weight` by comparing whole integrals: the integral of every term above by the
factors of its components (`eq:term-majorant`), whose sum over the histories with a given region is
bounded with the credits of the Core (`eq:history-payment`), and the integral of `ℓ₀` below by the
Haar volume of a ball of configurations (`eq:trivial-term-lower`), all terms being divided by the
factor `e^{-E^{ℓ₀}}` of the term of small fields.  This file specialises the bounds of
`DensityExpansion.HasHistoryMassBound` and `DensityExpansion.HasLargeFieldMassBound` to the runs of
a construction.  The stopping-scale estimate is reduced to the estimates on the Core runs, whose
masses for labels with histories are those of the construction's run (`Proof/SummedRunMass.lean`);
these estimates remain open.  The sum over the terms is in `Proof/LargeFieldSum.lean`.

In [WL] `sec:identity`, the term `ℓ₀` collects all histories whose large-field components have been
treated.  The unsummed density `historyDensity` keeps the first-class choices separate.  Its term
of the trivial index represents only the pure history.  The bounds on a summed run transfer with
their common normalisation if the two densities have equal masses for every label with its history
by descent (`DensityExpansion.HasHistoryMassBound.of_sameHistoryMasses`).  Such a summed run is
given by `exists_eventually_hasHistorySummedRuns_of_hasDensities`, from the estimates on the Core
runs, which are not proved.  The lower bound of the term of small fields is proved on the Core runs
too, where Core `eq:theorem-two` speaks of its regular values.

## Main definitions

* `Density.HasTrivialTermLowerBound`: the lower bound for a term of the trivial index of a marked
  density, with its own normalisation.
* `ParameterConstants.TubeSetting.HasHistoryMajorants`,
  `ParameterConstants.TubeSetting.HasTrivialTermLowerBound` and their versions at the stopping step
  (`ZeroCouplingSetting.WLConstruction.ForallStoppingRuns`, `Proof/SmallFieldTermInputs.lean`): the
  majorants with the payment of histories and the lower bound for the pure history,
  with the normalisation of a term of the trivial index (`Density.TermMarks.IsTrivialAt`).
* `ZeroCouplingSetting.WLConstruction.HasCoreTrivialTermLowerBound`: the lower bound for every Core
  run of a stopping run.

## Main statements

* `Density.HistoryIndexing.hasSmallFieldTerm_iff`: the term of small fields of an indexing is a term
  with the trivial index and without large fields.
* `ParameterConstants.TubeSetting.IsHistoryCoreRun.hasTrivialTermLowerBound` and
  `exists_eventually_hasTrivialTermLowerBound_of_hasDensities` bound the term of small fields of a
  Core run from below given its regular values (`eq:trivial-term-action`, `eq:trivial-term-lower`).
* `ZeroCouplingSetting.WLConstruction.HasHistoryMajorants.hasLargeFieldMassBound` combines
  the majorants and the lower bound for the pure history at its own normalisation.
* `exists_eventually_hasHistoryMassBound_of_hasDensities`: the bounds at the stopping step, with
  the history volumes by descent, for every construction with the densities of the Core, from the
  summed runs of `exists_eventually_hasHistorySummedRuns_of_hasDensities`.
* `exists_eventually_hasLargeFieldMassBound_of_hasDensities`: the same with the volumes read from
  the labels, a consequence.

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

/-! ### The term of small fields and the constants of the bounds -/

/-- **A term of the small fields of an indexing with the marks `HistoryMark`** is a term with the
trivial index and without large fields. -/
theorem Density.HistoryIndexing.hasSmallFieldTerm_iff {C : CubeSystem} {G : GaugeGroup N}
    {n : ℕ} {ϱ : Density C G n} {hn : n ≤ C.k} (I : ϱ.HistoryIndexing hn Density.HistoryMark)
    (h₀ : I.trivialMark = Density.HistoryMark.trivial) :
    I.HasSmallFieldTerm ↔
      ∃ t, Density.TermMarks.IsTrivialAt I.index t ∧ (ϱ.term t).label = Label.top C n hn := by
  rw [Density.HistoryIndexing.HasSmallFieldTerm, h₀]
  rfl

/-- **The mass of a term of small fields of a marked density from below** ([WL]
`eq:trivial-term-action` and the first inequality of `eq:trivial-term-lower`, before the Haar volume
is inserted): there is a term `t₀` of the trivial index, without large fields, whose mass is at
least `e^{-E^{t₀}} e^{-C_f N_q⁴}` times the Haar volume of the ball of the configurations `V` with
`‖V(b) - 1‖ < r_𝔅 = c_𝔅 g` on every bond, for the coupling `g`.  The mass of `ℓ₀` is then at least
as large (`DensityExpansion.mass_le_mass_trivialTerm`). -/
def Density.HasTrivialTermLowerBound {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]
    {n : ℕ} (ϱ : Density C G n) {hn : n ≤ C.k} (𝔥 : ϱ.TermMarks hn) (g cB Cf : ℝ) : Prop :=
  ∃ i₀, 𝔥.IsTrivialAt i₀ ∧ (ϱ.term i₀).label = Label.top C n hn ∧
    (ϱ.term i₀).expNegConst * ENNReal.ofReal (Real.exp (-(Cf * (C.cellNum n : ℝ) ^ 4))) *
        haarField G (C.cellNum n) {V | ∀ ν y, V ν y ∈ gaugeBall G (cB * g)} ≤
      (ϱ.toDensityExpansion.term i₀).mass

namespace ParameterConstants.TubeSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- **The majorants of the terms of the density `ϱ^h_n` of a run and the payment of their
histories, with the numbers of the Core and of [WL]** ([WL] `eq:term-majorant`,
`eq:constant-difference`, `eq:history-payment`): for every term `t₀` of the trivial index (the term
of small fields, `Density.TermMarks.IsTrivialAt` for the marks of the run), with the normalisation
`s = e^{-E^{t₀}}` (`CoreTerm.expNegConst`), there are numbers `V(X; t)` with
`DensityExpansion.HasHistoryMajorants`, with the credits `ι_n = ¼ c_⋆ ℓ_n^{p_⋆}` and
`μ = 2 · 52⁴ ℓ_n^𝖾` and the exponent `C_f N_q⁴` of `HasLargeFieldMassBound`.
The majorants with this pure-history normalisation are not expected to hold for the unsummed
density. -/
def HasHistoryMajorants (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (n : ℕ) (hn : n ≤ S.k) (Bh cstar Cf : ℝ) : Prop :=
  ∀ i₀, (S.historyMarks 𝔇 β x n hn).IsTrivialAt i₀ →
    ∃ V, (S.historyDensity 𝔇 β x n hn).toDensityExpansion.HasHistoryMajorants hn Bh
      (Cf * (S.cubeSystem.cellNum n : ℝ) ^ 4)
      (cstar / 4 * Real.log (S.ref n ^ (-2 : ℤ)) ^ (2 * PC.p₁ - 14 * PC.r))
      (2 * 52 ^ 4 * Real.log (S.ref n ^ (-2 : ℤ)) ^ (4 * PC.r + 1))
      ((S.historyDensity 𝔇 β x n hn).term i₀).expNegConst V

/-- **The mass of the term of small fields of the density `ϱ^h_n` of a run from below** ([WL]
`eq:trivial-term-action`, `eq:trivial-term-lower`): `Density.HasTrivialTermLowerBound` for the marks
of the history and the coupling `g_n`, so for the pure history before summing over the first-class
choices. -/
def HasTrivialTermLowerBound (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (n : ℕ) (hn : n ≤ S.k) (cB Cf : ℝ) : Prop :=
  (S.historyDensity 𝔇 β x n hn).HasTrivialTermLowerBound (S.historyMarks 𝔇 β x n hn)
    ((S.parameterSystem x).coupling n) cB Cf

variable {S} in
/-- **The lower bound for the term of small fields on a Core run** ([WL] `eq:trivial-term-action`,
`eq:trivial-term-lower`, the proof of `prop:large-field-weight`): at the last step `k ≥ 1` of a
history of the tube, with `A₀ ≥ 1`, a term of small fields with the two bounds of Core
`eq:theorem-two` (`Density.HasTrivialTermValues`) has the bound `Density.HasTrivialTermLowerBound`
with `c_𝔅 = 1/(10 B₃)`, for the constant `B₃` of the run data, and `C_f = E (1 - L^{-b})⁻¹ + B + ¾`
(`StepFrame.Run.le_mass_of_noLargeFields`). -/
theorem IsHistoryCoreRun.hasTrivialTermLowerBound {𝔇 : RunData S.cubeSystem G}
    {K : DensityConstructionConstants} {F : CoreRunNumbers G L} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ}
    {x : ℕ → ℝ} {R : S.HistoryRun G} (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) (hR : S.IsRunData 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hk : 1 ≤ S.k) (hA : 1 ≤ PC.A₀) {E b B : ℝ} (hE : 0 ≤ E)
    (hb : 0 < b)
    (hv : (R.density S.k le_rfl).density.HasTrivialTermValues (R.density S.k le_rfl).index R.Φ.c
      (R.density S.k le_rfl).density.couplings E b B) :
    (R.density S.k le_rfl).density.HasTrivialTermLowerBound (R.density S.k le_rfl).index
      ((S.parameterSystem x).coupling S.k) (1 / (10 * 𝔇.c.minimiser.B₃))
      (E * (1 - (L : ℝ) ^ (-b))⁻¹ + B + 3 / 4) := by
  obtain ⟨i, ⟨hi, htop, -⟩, hv, hr⟩ := hv
  have hB₃ : R.Φ.c.minimiser.B₃ = 𝔇.c.minimiser.B₃ :=
    congrArg (fun σ : Σ r, MinimiserConstants G r S.cubeSystem.L ↦ σ.2.B₃)
      h.hasNumbersOf.minimiser_eq
  have hbound := R.run.le_mass_of_noLargeFields hk i (Label.noLargeFields_iff_eq_top.mpr htop)
    (hx.coupling_pos (j := S.k) le_rfl) (h.isWL.coupling_eq S.k le_rfl S.k le_rfl)
    (h.half_coupling_le hR hx hA le_rfl) hE hb hv hr
  rw [hB₃] at hbound
  exact ⟨i, hi, htop, hbound⟩

/-- **The bounds of the masses from the majorants and the pure history** ([WL], the proof of
`prop:large-field-weight`): with the normalisation of a term of the trivial index, the majorants
and the lower bound for the pure history give the bounds of the masses with any exponent at least
as large as both exponents.
The majorants with this pure-history normalisation are not expected to hold for the unsummed
density. -/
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

/-- **The majorants of the terms at the stopping step and the payment of their histories**
([WL] `eq:term-majorant`, `eq:constant-difference`, `eq:history-payment`), with the constant `c_⋆`
of the reserve and the constant `C_f` of the exponent:
`ParameterConstants.TubeSetting.HasHistoryMajorants` for the density `ϱ_{K'}` of the run of the
target (`ForallStoppingRuns`).
The majorants with this pure-history normalisation are not expected to hold for the unsummed
density. -/
def HasHistoryMajorants (Bh cstar Cf : ℝ) : Prop :=
  w.ForallStoppingRuns fun S 𝔇 β x n hn ↦ S.HasHistoryMajorants 𝔇 β x n hn Bh cstar Cf

/-- **The mass of the term of small fields at the stopping step from below** ([WL]
`eq:trivial-term-action`, `eq:trivial-term-lower`), with the constant `c_𝔅` of the radius of the
ball and the constant `C_f` of the exponent:
`ParameterConstants.TubeSetting.HasTrivialTermLowerBound` for the density `ϱ_{K'}` of the run of the
target (`ForallStoppingRuns`). -/
def HasTrivialTermLowerBound (cB Cf : ℝ) : Prop :=
  w.ForallStoppingRuns fun S 𝔇 β x n hn ↦ S.HasTrivialTermLowerBound 𝔇 β x n hn cB Cf

/-- **The mass of the term of small fields of every Core run of a stopping run from below** ([WL]
`eq:trivial-term-action`, `eq:trivial-term-lower`; Core `lem:numbers-form`):
`Density.HasTrivialTermLowerBound` for the density `ϱ_{K'}` of the Core runs with the constants `K`
and the numbers `F`, whose term of the trivial index has the constant `E^{ℓ₀}` of [WL], after
summing over the first-class choices. -/
def HasCoreTrivialTermLowerBound (K : DensityConstructionConstants) (F : CoreRunNumbers G L)
    (cB Cf : ℝ) : Prop :=
  w.ForallStoppingRuns fun S _ _ x n hn ↦ ∀ R : S.HistoryRun G, w.IsCoreRun K F S x R →
    (R.density n hn).density.HasTrivialTermLowerBound (R.density n hn).index
      ((S.parameterSystem x).coupling n) cB Cf

/-- **The bounds of the masses at the stopping step from the majorants and the pure history**
([WL], the proof of `prop:large-field-weight`), with `C_f` at least the two exponents.
The majorants with this pure-history normalisation are not expected to hold for the unsummed
density. -/
theorem HasHistoryMajorants.hasLargeFieldMassBound {w : P.WLConstruction T} {Bh Cf₁ Cf₂ : ℝ}
    {c : LargeFieldMassConstants} (h₁ : w.HasHistoryMajorants Bh c.cstar Cf₁)
    (h₂ : w.HasTrivialTermLowerBound c.cB Cf₂) (hCf₁ : Cf₁ ≤ c.Cf) (hCf₂ : Cf₂ ≤ c.Cf) :
    w.HasLargeFieldMassBound Bh c := fun mT q hmq g hg hle E hE K hK ↦
  ParameterConstants.TubeSetting.HasHistoryMajorants.hasLargeFieldMassBound
    (h₁ mT q hmq g hg hle E hE K hK) (h₂ mT q hmq g hg hle E hE K hK) hCf₁ hCf₂

end ZeroCouplingSetting.WLConstruction

/-- **The lower bound for the term of small fields at the stopping step, for every construction with
the densities of the Core** ([WL] the proof of `prop:large-field-weight`, "The lower bound").
For a simple group, `Λ_* ≥ 2` and odd `L ≥ L₀(Λ_*)` there is a threshold such that for all
constants with the conditions of [WL] beyond it there are `c_𝔅 > 0` and `C_f ≥ 0`, which do not
depend on `q`, `K` or the ensemble, such that every construction with these constants, a small
`γ_♯`, a small `γ` and the densities of the Core has
`ZeroCouplingSetting.WLConstruction.HasCoreTrivialTermLowerBound`.

On each Core run of a stopping run apply
`ParameterConstants.TubeSetting.IsHistoryCoreRun.hasTrivialTermLowerBound` to the term of small
fields and its values (`exists_eventually_hasTrivialTermValues_of_hasDensities`, which rests on a
bound not proved).  Unitarity and the normalised Hilbert–Schmidt identity give the radius
`g_{K'} / (10 B₃)` and action cost `¾ N_q⁴` in `eq:trivial-term-action`. Sum the first family with
ratio `L^{-b}` and add the remaining cost `B N_q⁴`. This gives the first inequality of
`eq:trivial-term-lower` for one term, with the normalisation `e^{-E^{ℓ₀}}` of that term. The mass of
`ℓ₀` is at least as large.

The run data are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆`, `s`, `M₀ > 0`
(`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`; Core `def:step-regions`(vi), `eq:a-star`,
`sec:constants`), in the order of `ForallFixedNumbersBeyond`, as for the values of the term. -/
theorem exists_eventually_hasTrivialTermLowerBound_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ cB Cf : ℝ, 0 < cB ∧ 0 ≤ Cf ∧
        P.ForallWLConstructionsBelow T C eMc O Hc
          (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p)
          (·.HasCoreTrivialTermLowerBound K p.core cB Cf) := by
  have := hsimple.neZero
  have hA : ForallWLConstantsBeyond G L fun _ _ C _ _ _ _ ↦ 1 ≤ C.A₀ :=
    ⟨fun _ ↦ { (default : WLThresholds) with A₀ := fun _ ↦ 1 },
      Filter.Eventually.of_forall fun _ _ _ _ _ _ _ _ _ h ↦ h.A₀_le⟩
  refine (hA.forallFixedNumbersBeyond.and (exists_eventually_hasTrivialTermValues_of_hasDensities G
    hsimple Λstar L hΛ hOdd hL)).mono ?_
  rintro P T C eMc O Hc K p _ ⟨hA₀, E, b, B, hE, hb, hB, γs, hev⟩
  have hq := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg C.one_lt_cast_L (neg_neg_of_pos hb))
  have hpos := P.K.B₃_pos
  refine ⟨1 / (10 * P.K.B₃), E * (1 - (L : ℝ) ^ (-b))⁻¹ + B + 3 / 4, by positivity,
    by positivity, γs, hev.mono fun γ hv w hw hs hd ↦ ?_⟩
  intro mT q hmq g hg hle A hq' k hk R hR
  obtain ⟨_, heq⟩ := hw.exists_PC_eq
  have hlow := ParameterConstants.TubeSetting.IsHistoryCoreRun.hasTrivialTermLowerBound hR
    (w.runFamily.isRunData _)
    (ZeroCouplingSetting.WLConstruction.isHistory_levelTubeSetting (by omega))
    (Nat.sub_pos_of_lt hk) (by rw [heq]; exact hA₀) hE hb
    (hv w hw hs hd mT q hmq g hg hle A hq' k hk R hR)
  rwa [(w.hasPreCouplingNumbers _).B₃_eq] at hlow

/-- **The bounds of the masses of the terms at the stopping step with the history volumes by
descent, for every construction with the densities of the Core** ([WL], the proof of
`prop:large-field-weight`, `eq:history-quantities`).  For a simple group, every
`Λ_* ≥ 2`, every odd `L ≥ L₀(Λ_*)` and every large `K_m` there is a threshold of the constants such
that for all constants with the conditions of [WL] beyond it and every `a_⋆ > 0` there are
`c_⋆, c_𝔅 > 0` and `C_f ≥ 0` (`LargeFieldMassConstants`), which do not depend on `B_h`, `q`, `K` or
the ensemble, such that for every `B_h ≥ C_P = 2` every construction with these constants, a small
`γ_♯` (depending on `B_h`), a small `γ`, the densities of the Core and the numbers `K_m`, `a_⋆`,
`s`, `M₀` of its run data (`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`, assumed here) has
the bounds `ZeroCouplingSetting.WLConstruction.HasHistoryMassBound`.  It is proved from
`exists_eventually_hasHistorySummedRuns_of_hasDensities`, which rests on
`exists_eventually_hasRunMassInputs_of_hasDensities`, not proved.  The order of the constants is
that of `ForallFixedNumbersBeyond`.

*What it stands for.*
* The sum over the histories (`DensityExpansion.HasHistoryMassBound.tsum_le`) is [WL]
  `eq:term-majorant`, which bounds the mass of a term by the relative factors `𝔗^rel(X)` (Core
  `def:relative-factor`) and `e^{C_V P(X)}` of its components and contains the comparison
  `eq:constant-difference` of the constants, together with [WL] `eq:history-payment`, the bound of
  the sum over the histories with a given region, by the proof of Core `prop:summed-factors` with
  the weights `e^{(C_V + B_h) P(X)}`.
* The bound of `ℓ₀` from below (`DensityExpansion.HasHistoryMassBound.le_mass_trivialTerm`) is
  [WL] `eq:trivial-term-action` and the first inequality of `eq:trivial-term-lower`: for
  `r_𝔅 = g_{K'} / (10 c_h B₃)` the test functions are one on the ball, and the exponent is at least
  `-(¾ c_h² + C_𝓔) N_q⁴`, so that `C_f = C_𝓔 + ¾ c_h²` serves in both parts.

*One normalisation.*  The two bounds must use the same `s` to bound the quotient.  The statement
allows any such `s ≠ 0`.  In [WL] it is `e^{-E^{ℓ₀}}` after summing over the first-class choices
(Core `eq:r-exponentiation`).  The pure history in `historyDensity` omits these contributions.
Its own `expNegConst` is not expected to suffice for the upper bound uniformly in `K`.

*Comparison with [WL].*
* The credits are at most those of the source, where `μ_j = 2 ρ_j 52⁴ (C_𝖲 + 2) ℓ_j^𝖾` with
  `ρ_j ≥ 1`, and which has the part of the clock in addition.  The size at the last order of the
  setting is `100`, and the Core has `78` at a rare step, so that a component which is big here is
  big there.
* The weights use the volumes `P(X)` of [WL], which continue through the components of the second
  class (`ParameterConstants.TubeSetting.descentRegions`).
* The upper bound sums over the terms and the lower bound uses the whole mass at `Label.top`.
  `ParameterConstants.TubeSetting.HistoryRun.IsWL.exists_hasHistoryMassBound` gives both
  bounds on a summed run under its hypotheses.  They transfer to `historyDensity` by
  `DensityExpansion.HasHistoryMassBound.of_sameHistoryMasses`, as the summed run of
  `ZeroCouplingSetting.WLConstruction.HasHistorySummedRuns` has the same mass for every label with
  its history. -/
theorem exists_eventually_hasHistoryMassBound_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ c : LargeFieldMassConstants, ∀ Bh : ℝ, 2 ≤ Bh →
        P.ForallWLConstructionsBelow T C eMc O Hc
          (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p)
          (·.HasHistoryMassBound Bh c) := by
  have := hsimple.neZero
  refine (exists_eventually_hasHistorySummedRuns_of_hasDensities G hsimple Λstar L hΛ hOdd
    hL).mono
    fun P T C eMc O Hc K p _ ⟨k, hk⟩ ↦ ?_
  obtain ⟨c, hc⟩ := hk.exists_hasHistoryMassBound
  exact ⟨c, fun Bh hBh ↦ hc Bh (zero_le_two.trans hBh)⟩

/-- **The bounds of the masses of the terms at the stopping step with the volumes read from the
labels, for every construction with the densities of the Core** ([WL], the proof of
`prop:large-field-weight`): `exists_eventually_hasHistoryMassBound_of_hasDensities`, with the same
constants, for the smaller volumes `Label.historyVolume`
(`ZeroCouplingSetting.WLConstruction.HasLargeFieldMassBound`).  It rests on
`exists_eventually_hasRunMassInputs_of_hasDensities`, which is not proved. -/
theorem exists_eventually_hasLargeFieldMassBound_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ c : LargeFieldMassConstants, ∀ Bh : ℝ, 2 ≤ Bh →
        P.ForallWLConstructionsBelow T C eMc O Hc
          (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p)
          (·.HasLargeFieldMassBound Bh c) := by
  have := hsimple.neZero
  exact (exists_eventually_hasHistoryMassBound_of_hasDensities G hsimple Λstar L hΛ hOdd hL).mono
    fun _ _ _ _ _ _ _ _ _ ⟨c, hc⟩ ↦ ⟨c, fun Bh hBh ↦ (hc Bh hBh).mono fun _ _ h ↦
      h.hasLargeFieldMassBound (zero_le_two.trans hBh)⟩

end WilsonLoop

end CoreLean
