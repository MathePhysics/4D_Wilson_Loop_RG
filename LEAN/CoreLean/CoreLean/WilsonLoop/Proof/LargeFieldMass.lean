module

public import CoreLean.WilsonLoop.Core.ComponentCredit
public import CoreLean.WilsonLoop.GaugeGroup.HaarChartVolume
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.RGExistence
public import CoreLean.WilsonLoop.Proof.RegularValues
public import CoreLean.WilsonLoop.Proof.StoppingTermEstimates

/-!
# The masses of the large-field terms — [WL] `sec:large-field-weight`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) proves
`prop:large-field-weight` by comparing whole integrals: the integral of every term above by the
factors of its components (`eq:term-majorant`), whose sum over the histories with a given region is
bounded with the credits of the Core (`eq:history-payment`), and the integral of `ℓ₀` below by the
Haar volume of a ball of configurations (`eq:trivial-term-lower`).  This file states these bounds
for the labelled terms of a density (`DensityExpansion.HasLargeFieldMassBound`) and for the runs of
a construction; the sum over the terms is in `Proof/LargeFieldSum.lean`.

## Main definitions

* `DensityExpansion.HasLargeFieldMassBound`: the bounds of the masses of the labelled terms.
* `LargeFieldMassConstants`: the constants `c_⋆`, `c_𝔅` and `C_f` of these bounds.
* `ParameterConstants.TubeSetting.HasLargeFieldMassBound`,
  `ZeroCouplingSetting.WLConstruction.HasLargeFieldMassBound`: the bounds for a density of a run,
  with the numbers of the Core and of [WL], and for the runs of a construction at the stopping step.

## Main statements

* `exists_eventually_hasLargeFieldMassBound_of_hasDensities`: **the bounds hold for every
  construction with the densities of the Core** (`eq:term-majorant`, `eq:history-payment`,
  `eq:trivial-term-lower`).  Not proved.

## References

* [WL] `prop:large-field-weight` and its proof; Core `def:relative-factor`,
  `prop:large-field-factors`, `prop:summed-factors`.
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

end DensityExpansion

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

end ParameterConstants.TubeSetting

namespace ZeroCouplingSetting.WLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)

/-- **The bounds of the masses of the terms at the stopping step** ([WL], the proof of
`prop:large-field-weight`): at every torus size and level with `m_T + q ≥ 1`, every
`ḡ ≤ γ₀` for which the level is at least `q_♯(c_𝒞, ḡ)` for some ensemble `𝒞`, and every `K > j_q`,
the density `ϱ_{K'}` of the run of the target has the bounds
`ParameterConstants.TubeSetting.HasLargeFieldMassBound`.  The ensemble enters only through the
level, which makes the coupling `γ_q` of the stopping scale small. -/
def HasLargeFieldMassBound (Bh : ℝ) (c : LargeFieldMassConstants) : Prop :=
  ∀ mT q : ℕ, 1 ≤ mT + q → ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    (E : Ensemble (2 * L ^ (mT + q)) G), w.rg.constants.qsharp E.repConst g ≤ q →
    ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K),
      (w.stoppingTubeSetting hg hle mT q K hK.le).HasLargeFieldMassBound
        (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK.le)) (w.flowCoeff hg hle K)
        (w.rg.invSq K g) (K - w.rg.stoppingIndex g q) le_rfl Bh c

end ZeroCouplingSetting.WLConstruction

/-- **The bounds of the masses of the terms at the stopping step, for every construction with the
densities of the Core** ([WL], the proof of `prop:large-field-weight`).  For a simple group, every
`Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such that for all
constants with the conditions of [WL] beyond it there are `c_⋆, c_𝔅 > 0` and `C_f ≥ 0`
(`LargeFieldMassConstants`), which do not depend on `B_h`, `q`, `K` or the ensemble, such that for
every `B_h ≥ C_P = 2` every construction with these constants, a small `γ_♯` (depending on `B_h`), a
small `γ` and the densities of the Core has the bounds
`ZeroCouplingSetting.WLConstruction.HasLargeFieldMassBound`.  Not proved.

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

*Why they are one statement.*  Both parts are for the terms divided by the same number
`s = e^{-E^{ℓ₀}}`, which is chosen before them; for two numbers they would not bound a quotient.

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

*Why it does not follow from the hypotheses at hand.*  `HasDensities`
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
  -- The masses and the labels of the terms are those of the densities of the run, which are
  -- densities of the Core (`HasDensities`, [WL] `thm:densities`), with the coefficients of the
  -- flow.
  have _ :=
    @ZeroCouplingSetting.WLConstruction.HasDensities.exists_isHistoryDensities_levelTubeSetting
  have _ := @ParameterConstants.TubeSetting.IsHistoryDensities.isConstructionDensity
  have _ := @ZeroCouplingSetting.WLConstruction.stoppingTerms
  -- The values of the first family of regular terms at the backgrounds (Core `eq:theorem-two`).
  have _ := @exists_eventually_hasRegularValues
  -- The history volumes of the components are defined from the labels (`eq:history-quantities`).
  have _ := @StoppingTerms.historyVolume
  sorry

end WilsonLoop

end CoreLean
