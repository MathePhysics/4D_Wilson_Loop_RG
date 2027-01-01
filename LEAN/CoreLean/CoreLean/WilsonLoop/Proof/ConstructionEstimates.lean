module

public import CoreLean.WilsonLoop.Proof.ConstantThresholds
public import CoreLean.WilsonLoop.Proof.RunDensities

/-!
# Estimates of every construction of [WL] beyond a threshold of the constants

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) proves its estimates along
the run of the construction for constants chosen in the order of `app:constants`: each estimate
imposes lower bounds on the constants which are chosen large, in terms of the earlier stages, an
upper bound `γ_♯` on the coupling of the stopping scale (`sec:cauchy-proof`), and smallness of `γ`,
which is chosen last.  The statements of the estimates of §5–§11 for every construction of [WL]
with the densities of the Core (`Proof/RGInduction.lean`) therefore share one prefix of
quantifiers: there is a threshold `Θ` of the constants (`WLThresholds`), a function of the numbers
of `thm:minimiser`, such that at the settings `P` of the construction, for all constants with the
conditions of `app:conditions` beyond `Θ`, there is a bound `γ_♯¹` such that for every small `γ`
every construction of [WL] with these constants at `γ`, a bound `γ_♯ ≤ γ_♯¹` and the densities of
the Core has the estimate.

This file names the two halves of that prefix, so that each estimate is stated once and the
estimates combine by one lemma each.

## Main definitions

* `ZeroCouplingSetting.ForallWLConstructionsBelow P T C eMc O Hc R Q`: there is a bound `γ_♯¹`
  such that for every small `γ` every construction of [WL] at `P` with the constants `C` at `γ`,
  the numbers `M_c`, `O`, `Hc`, a bound `γ_♯ ≤ γ_♯¹` and the property `R` has `Q`; the estimates
  take for `R` the densities of the Core at the constants `K` (`WLConstruction.HasDensities K`).
* `ForallWLConstantsBeyond G L R`: there is a threshold `Θ` such that at the settings of the
  construction every choice of the constants with the stage 0 inequalities and the conditions of
  `app:conditions` beyond `Θ` has the property `R`.

* `FixedNumbers`, `RunData.HasFixedNumbers`, `ZeroCouplingSetting.WLConstruction.HasFixedNumbers`:
  the factor `K_m` of the second threshold and the constant `a_⋆` of the operations, and the run
  data which have them.  An estimate whose constants may depend on them takes this as a premise.
* `ForallFixedNumbersBeyond G L R`: for every large `K_m` there is a threshold such that every
  choice of the constants beyond it has the property `R` at every pair `(K_m, a_⋆)` with this `K_m`.

## Main statements

* `ZeroCouplingSetting.ForallWLConstructionsBelow.and`: two properties of every construction
  below two bounds hold together below the least of them.
* `ZeroCouplingSetting.ExistsWLConstructionBelow.and_of_forall`: a property of every construction
  with given constants and a small bound `γ_♯` holds for the constructions which exist for every
  small bound.
* `ForallWLConstantsBeyond.and`: two properties of the constants beyond two thresholds hold
  together beyond their supremum (`WLThresholds.admits_sup`).
* `ForallFixedNumbersBeyond.and`: the same for two properties at the numbers `(K_m, a_⋆)`.

## Implementation notes

* The property `R` of the constants sees all of them and the setting, so that a statement may
  choose numbers after the constants and before the bound `γ_♯` (for instance the coefficient
  `B_h` of [WL] `prop:large-field-weight`, which `γ_q` is small in terms of).
* The premise `R` of `ForallWLConstructionsBelow` is, for the estimates of [WL] after §4, the
  densities of the Core (`ZeroCouplingSetting.WLConstruction.HasDensities`) at the constants `K` of
  the densities, which these estimates use through `thm:densities`; for the existence
  (`ExistsWLConstructionBelow.and_of_forall`) it is the property which the existence provides.

## References

* [WL] `app:constants`, `app:conditions`, `sec:cauchy-proof`, `thm:densities`.
-/

@[expose] public section

open Filter

open scoped NNReal Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ}

/-! ### The numbers fixed before the coupling -/

/-- **The factor `K_m` of the second threshold and the constant `a_⋆` of the operations** (Core
`def:step-regions`(vi), `eq:a-star`), with the two requirements `K_m ≥ 1` and `a_⋆ > 0`.  The
sources fix both before `γ` ([WL] `app:constants`; Core `sec:labels`). -/
structure FixedNumbers where
  /-- The factor `K_m` of the second threshold `ϑ_n / K_m`. -/
  Km : ℝ≥0
  one_le_Km : 1 ≤ Km
  /-- The constant `a_⋆` of the operations. -/
  aStar : ℝ
  aStar_pos : 0 < aStar

/-- **The run data have the numbers `K_m` and `a_⋆`, at every order** (Core `def:step-regions`(vi),
`eq:a-star`).  The constants of the estimates may depend on them. -/
structure RunData.HasFixedNumbers {C : CubeSystem} (𝔇 : RunData C G) (p : FixedNumbers) : Prop where
  /-- The factor of the second threshold is `K_m`. -/
  Km_eq : 𝔇.Km = p.Km
  /-- The constant of the operation of every order is `a_⋆`. -/
  aStar_eq : ∀ j, (𝔇.op j).aStar = p.aStar

/-- Run data with prescribed numbers of the run and of the operations, as
`PreCouplingConstants.eventually_exists_isWLRun` gives them, have the two fixed numbers. -/
theorem RunData.HasRunNumbers.hasFixedNumbers {C : CubeSystem} {𝔇 : RunData C G} {R : RunNumbers}
    {p : FixedNumbers} {M₀ : ℝ} (h : 𝔇.HasRunNumbers R) (hR : R.Km = p.Km)
    (hop : 𝔇.c.HasOperationNumbers M₀ p.aStar) : 𝔇.HasFixedNumbers p :=
  ⟨h.Km_eq.trans hR, fun j ↦ (hop j).2⟩

namespace ZeroCouplingSetting

variable [NeZero L]

/-- The run data of the construction have the numbers `K_m` and `a_⋆` on every tube setting
([WL] `app:constants`; Core `def:step-regions`(vi), `eq:a-star`). -/
def WLConstruction.HasFixedNumbers {P : ZeroCouplingSetting G L} {T : TermConstants}
    (w : P.WLConstruction T) (p : FixedNumbers) : Prop :=
  ∀ S, (w.runFamily.runData S).HasFixedNumbers p

/-- **Every construction of [WL] with given constants, a small bound `γ_♯` and the property `R`
has the property `Q`** ([WL] `app:constants`, `sec:cauchy-proof`): there is a bound `γ_♯¹` on the
coupling of the stopping scale such that for every small `γ > 0` every construction of [WL] at `P`
(`ZeroCouplingSetting.WLConstruction`) with the constants `C` at `γ` and the numbers `M_c`, `O`,
`Hc` (`WLConstruction.HasConstants`), a bound `γ_♯ ≤ γ_♯¹` and the property `R` has `Q`.  The
estimates of [WL] after §4 take for `R` the densities of the Core at the constants `K`
(`WLConstruction.HasDensities K`).  The order is that of [WL]: `γ_♯` is chosen after the constants
and before `γ` (`ExistsWLConstructionBelow` is the existence in the same order). -/
def ForallWLConstructionsBelow (P : ZeroCouplingSetting G L) (T : TermConstants)
    (C : PreCouplingConstants L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (R Q : P.WLConstruction T → Prop) : Prop :=
  ∃ γs : StoppingCouplingBound, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ w : P.WLConstruction T,
    w.HasConstants C eMc O Hc γ → w.γsharp ≤ γs → R w → Q w

namespace ForallWLConstructionsBelow

variable {P : ZeroCouplingSetting G L} {T : TermConstants} {C : PreCouplingConstants L}
  {eMc : ℕ} {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {R R' Q Q' : P.WLConstruction T → Prop}

/-- A property which every construction with the property `R` has holds below every bound. -/
theorem of_forall (h : ∀ w : P.WLConstruction T, R w → Q w) :
    P.ForallWLConstructionsBelow T C eMc O Hc R Q :=
  ⟨.const 1 one_pos, .of_forall fun _ w _ _ hw ↦ h w hw⟩

/-- A property which follows from `Q` for the constructions with the property `R`. -/
theorem mono (h : P.ForallWLConstructionsBelow T C eMc O Hc R Q)
    (hQ : ∀ w : P.WLConstruction T, R w → Q w → Q' w) :
    P.ForallWLConstructionsBelow T C eMc O Hc R Q' :=
  let ⟨γs, hγs⟩ := h
  ⟨γs, hγs.mono fun _ h w hw hγ hR ↦ hQ w hR (h w hw hγ hR)⟩

/-- A property of the constructions with the property `R` holds for those with a property `R'`
which implies `R`. -/
theorem mono_left (h : P.ForallWLConstructionsBelow T C eMc O Hc R Q)
    (hR : ∀ w : P.WLConstruction T, R' w → R w) :
    P.ForallWLConstructionsBelow T C eMc O Hc R' Q :=
  let ⟨γs, hγs⟩ := h
  ⟨γs, hγs.mono fun _ h w hw hγ hR' ↦ h w hw hγ (hR w hR')⟩

/-- **Two properties of every construction below two bounds hold together below the least of
them** ([WL] `sec:cauchy-proof`: `γ_♯(c)` is the least of the requirements). -/
theorem and (h : P.ForallWLConstructionsBelow T C eMc O Hc R Q)
    (h' : P.ForallWLConstructionsBelow T C eMc O Hc R Q') :
    P.ForallWLConstructionsBelow T C eMc O Hc R fun w ↦ Q w ∧ Q' w := by
  obtain ⟨γs, hγs⟩ := h
  obtain ⟨γs', hγs'⟩ := h'
  refine ⟨γs ⊓ γs', ?_⟩
  filter_upwards [hγs, hγs'] with γ h h' w hw hγ hR
  exact ⟨h w hw (hγ.trans inf_le_left) hR, h' w hw (hγ.trans inf_le_right) hR⟩

end ForallWLConstructionsBelow

namespace ExistsWLConstructionBelow

variable {P : ZeroCouplingSetting G L} {T : TermConstants} {CW : ℝ}
  {Φ : PreCouplingConstants L → ℕ → OldTestsConstants → HistoryPlaquetteConstants → Prop}
  {Q Q' : P.WLConstruction T → Prop}

/-- **A property of every construction with given constants and a small bound `γ_♯` holds for the
constructions which exist for every small bound.**  If, for all constants `C` with the stage 0
inequalities and all numbers `M_c`, `O`, `Hc` which satisfy `Φ`, every construction of [WL] at `P`
with these constants, a small bound `γ_♯`, a small `γ` and the property `Q` has the property `Q'`
(`ForallWLConstructionsBelow`), then the constructions with `Q` for every small bound have `Q` and
`Q'` for every small bound: below the least of the two bounds.  This is how the existence of the
construction and the estimates of [WL] for every construction combine ([WL] `app:constants`:
`γ_♯` is chosen after the constants and before `γ`). -/
theorem and_of_forall (h : P.ExistsWLConstructionBelow T CW Φ Q)
    (hQ : ∀ C : PreCouplingConstants L, C.toConstructionExponents.IsStageZero →
      ∀ (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants), Φ C eMc O Hc →
      P.ForallWLConstructionsBelow T C eMc O Hc Q Q') :
    P.ExistsWLConstructionBelow T CW Φ fun w ↦ Q w ∧ Q' w := by
  obtain ⟨C, eMc, O, Hc, γs₀, hCW, hstage, hΦ, hC⟩ := h
  obtain ⟨γs₁, hγs₁⟩ := hQ C hstage eMc O Hc hΦ
  refine ⟨C, eMc, O, Hc, γs₀ ⊓ γs₁, hCW, hstage, hΦ, fun γs hγs ↦ ?_⟩
  refine (hC γs (hγs.trans inf_le_left)).and_of_eventually ?_
  filter_upwards [hγs₁] with γ h₁ w hw hwγs hQw
  exact h₁ w hw (hwγs.trans_le (hγs.trans inf_le_right)) hQw

end ExistsWLConstructionBelow

end ZeroCouplingSetting

variable (G L) in
/-- **Every choice of the constants of the construction beyond a threshold has the property `R`**
([WL] `app:constants`, `app:conditions`): there is a threshold `Θ` on the constants
(`WLThresholds`), a function of the log radius and the numbers of `thm:minimiser`, such that at the
settings `P` of the construction (`ZeroCouplingSetting.wlRegime`), for all constants `T` of the
terms, `C` with the stage 0 inequalities, `M_c`, `O`, `Hc` and `K` of the construction which
satisfy the conditions of [WL] `app:conditions` (`WLConstantConditions`) and are beyond the
threshold of `P` (`WLThresholds.Admits`), the property `R` holds.

The thresholds are chosen before the setting `P`: the exponent of the block size of the constants
of a construction is the number `e` of `P`, so a threshold of the block size chosen after `P` could
exceed it at every rate (`Proof/RGInduction.lean`, module docstring).  The estimates of [WL] are
`R = fun P T C eMc O Hc K ↦ P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) Q`, with
numbers chosen in between where the source chooses them after the constants and before `γ_♯`. -/
def ForallWLConstantsBeyond
    (R : ZeroCouplingSetting G L → TermConstants → PreCouplingConstants L → ℕ →
      OldTestsConstants → HistoryPlaquetteConstants → DensityConstructionConstants → Prop) :
    Prop :=
  ∃ Θ : (Σ r, MinimiserConstants G r L) → WLThresholds,
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∀ (T : TermConstants) (C : PreCouplingConstants L),
      C.toConstructionExponents.IsStageZero → ∀ (eMc : ℕ) (O : OldTestsConstants)
        (Hc : HistoryPlaquetteConstants) (K : DensityConstructionConstants),
        WLConstantConditions T C eMc O K → (Θ ⟨P.r, P.K⟩).Admits C eMc O K →
          R P T C eMc O Hc K

namespace ForallWLConstantsBeyond

variable {R R' : ZeroCouplingSetting G L → TermConstants → PreCouplingConstants L → ℕ →
  OldTestsConstants → HistoryPlaquetteConstants → DensityConstructionConstants → Prop}

/-- A property of all constants with the conditions of [WL] holds beyond a threshold: any
threshold serves, and the proof takes the default one. -/
theorem of_forall (h : ∀ P T C eMc O Hc K, WLConstantConditions T C eMc O K → R P T C eMc O Hc K) :
    ForallWLConstantsBeyond G L R :=
  ⟨default, Filter.Eventually.of_forall fun P T C _ eMc O Hc K hc _ ↦ h P T C eMc O Hc K hc⟩

/-- A property which follows from `R` for the constants with the conditions of [WL]. -/
theorem mono (h : ForallWLConstantsBeyond G L R)
    (hR : ∀ P T C eMc O Hc K, WLConstantConditions T C eMc O K →
      R P T C eMc O Hc K → R' P T C eMc O Hc K) :
    ForallWLConstantsBeyond G L R' :=
  let ⟨Θ, hΘ⟩ := h
  ⟨Θ, hΘ.mono fun P h T C hC eMc O Hc K hc hΘ ↦ hR P T C eMc O Hc K hc (h T C hC eMc O Hc K hc hΘ)⟩

/-- **Two properties of the constants beyond two thresholds hold together beyond their supremum**
(`WLThresholds.admits_sup`): the conditions of two estimates of [WL] on the constants are met
together. -/
theorem and (h : ForallWLConstantsBeyond G L R) (h' : ForallWLConstantsBeyond G L R') :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      R P T C eMc O Hc K ∧ R' P T C eMc O Hc K := by
  obtain ⟨Θ, hΘ⟩ := h
  obtain ⟨Θ', hΘ'⟩ := h'
  refine ⟨fun σ ↦ Θ σ ⊔ Θ' σ, ?_⟩
  filter_upwards [hΘ, hΘ'] with P h h' T C hC eMc O Hc K hc hadm
  exact ⟨h T C hC eMc O Hc K hc hadm.of_sup_left, h' T C hC eMc O Hc K hc hadm.of_sup_right⟩

end ForallWLConstantsBeyond

/-- **All constants beyond a threshold, and all numbers `(K_m, a_⋆)` with `K_m` large** ([WL]
`app:constants`; Core `def:step-regions`(vi), `eq:a-star`): there is a bound `K₀` such that for
every `K_m ≥ K₀` there is a threshold of the constants (`ForallWLConstantsBeyond`, which may depend
on `K_m`) beyond which the property `R` holds at every `a_⋆ > 0`.

The Core takes `K_m = max {1, 8 √N B₇² N_δ², 8 C_W}`, and its estimates use this lower bound
(`lem:inner-mean`, `lem:mean-admissible`); its numbers depend on `L` and `G` only, and so may `K₀`.
Here `a_⋆` comes after all the constants; the sources fix it before `κ₀`, `E₀`, `A₀`, `A₁`,
`C^α_0`. -/
def ForallFixedNumbersBeyond (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) [NeZero L]
    (R : ZeroCouplingSetting G L → TermConstants → PreCouplingConstants L → ℕ →
      OldTestsConstants → HistoryPlaquetteConstants → DensityConstructionConstants →
      FixedNumbers → Prop) : Prop :=
  ∃ K₀ : ℝ≥0, ∀ Km : ℝ≥0, K₀ ≤ Km → ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
    ∀ p : FixedNumbers, p.Km = Km → R P T C eMc O Hc K p

/-- A property of the constants beyond a threshold holds at all numbers `(K_m, a_⋆)`. -/
theorem ForallWLConstantsBeyond.forallFixedNumbersBeyond [NeZero L]
    {R : ZeroCouplingSetting G L → TermConstants → PreCouplingConstants L → ℕ →
      OldTestsConstants → HistoryPlaquetteConstants → DensityConstructionConstants → Prop}
    (h : ForallWLConstantsBeyond G L R) :
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K _ ↦ R P T C eMc O Hc K :=
  ⟨0, fun _ _ ↦ h.mono fun _ _ _ _ _ _ _ _ h _ _ ↦ h⟩

namespace ForallFixedNumbersBeyond

variable [NeZero L]
  {R R' : ZeroCouplingSetting G L → TermConstants → PreCouplingConstants L → ℕ →
    OldTestsConstants → HistoryPlaquetteConstants → DensityConstructionConstants →
    FixedNumbers → Prop}

/-- A property which follows from `R` for the constants with the conditions of [WL]. -/
theorem mono (h : ForallFixedNumbersBeyond G L R)
    (hR : ∀ P T C eMc O Hc K p, WLConstantConditions T C eMc O K →
      R P T C eMc O Hc K p → R' P T C eMc O Hc K p) :
    ForallFixedNumbersBeyond G L R' :=
  let ⟨K₀, h⟩ := h
  ⟨K₀, fun Km hKm ↦ (h Km hKm).mono fun P T C eMc O Hc K hc h p hp ↦
    hR P T C eMc O Hc K p hc (h p hp)⟩

/-- Two properties hold together for `K_m` beyond the larger of their bounds. -/
theorem and (h : ForallFixedNumbersBeyond G L R) (h' : ForallFixedNumbersBeyond G L R') :
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      R P T C eMc O Hc K p ∧ R' P T C eMc O Hc K p := by
  obtain ⟨K₀, h⟩ := h
  obtain ⟨K₀', h'⟩ := h'
  refine ⟨K₀ ⊔ K₀', fun Km hKm ↦
    ((h Km (le_sup_left.trans hKm)).and (h' Km (le_sup_right.trans hKm))).mono ?_⟩
  exact fun _ _ _ _ _ _ _ _ h p hp ↦ ⟨h.1 p hp, h.2 p hp⟩

end ForallFixedNumbersBeyond

end WilsonLoop

end CoreLean
