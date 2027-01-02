module

public import CoreLean.WilsonLoop.Proof.ChainCoefficients
public import CoreLean.WilsonLoop.Proof.HistoryCoreRun
public import CoreLean.WilsonLoop.Proof.StoppingRun

/-!
# The Core runs of a construction of [WL] — `thm:densities`, `lem:infinite-volume`(i)

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) runs the construction of the
Core on the tube of a target: `thm:densities` (Core `thm:inductive`) says that the measures
`ϱ^h_n` of a history `h` of the tube are densities of the order `n` with the constants of the
construction, with shared data (the families of the regular terms of the steps and their
coefficients) which do not depend on the term or on `n`; `prop:construction-admissible` says that
this holds for every history of every tube, with constants which depend on none of them; and
`lem:infinite-volume`(i) says that on every torus which admits the steps the coefficients
`β_{j+1}(h)`, `β^c_{j+1}(h)` of `eq:beta-definition`, which no torus enters, are coefficients of
the two families of the torus with the reference length of half its side (Core
`def:reference-coefficient`; for the second family this is Core `eq:collected-coefficient`).
Sections 5 to 11 of [WL] use the densities of the run through these statements.

This file states them as a property of a construction of [WL]
(`ZeroCouplingSetting.WLConstruction.HasDensities`), so that the existence of the construction with
its densities (the Core, with [WL] `sec:the-construction` and `sec:flow-coefficients`) and the
estimates of [WL] along the run can be stated apart.  The densities are those of a run of Core
`thm:inductive`, given by existence for each history
(`ZeroCouplingSetting.WLConstruction.IsCoreRun`, `Proof/HistoryCoreRun.lean`).  The run of the
construction itself (`TubeSetting.historyDensity`) is used for its measures only: the Core run is
assumed to have the same laws of the retained states and the pending family.

## Main definitions

* `ZeroCouplingSetting.WLConstruction.HasDensities`: **[WL] `thm:densities`(ii) with
  `lem:infinite-volume`(i) for a construction**, at given constants `K` of the construction and
  numbers `F` of the Core runs: on every torus which admits the steps, every history of the tube of
  a target has a Core run with these constants and numbers, the coefficients `β_{k+1}`,
  `β^c_{k+1}` of the construction and the joint laws of its run.

## Main statements

* `ZeroCouplingSetting.WLConstruction.HasDensities.tendsto_familyCoeff_βc`: **[WL]
  `eq:beta-definition` for the second family**: `β^c_{j+1}(h)` is the limit, along the covers of a
  torus, of the coefficients of the second families of all Core runs of the history.
* `ZeroCouplingSetting.WLConstruction.HasDensities.exists_isCoreRun_cover`: such Core runs exist on
  every cover.
* `ZeroCouplingSetting.WLConstruction.HasDensities.exists_isCoreRun_levelTubeSetting`: the Core run
  of the target on the torus of the theorem.
* `ParameterConstants.TubeSetting.tendsto_familyCoeff_Ec_cover`: the same limit for shared data of
  the densities of the construction's own run (`TubeSetting.IsHistoryDensities`).

## Implementation notes

* **Why the densities are not those of the construction's run.**  The step of
  `TubeSetting.historyDensity` has the measure of the Core's step, but its terms
  (`CoreTerm.stepTerm`) keep the action of the old term, where Core `lem:step-term` has the action
  of `eq:step-exponent`.  So its terms do not satisfy Core `def:density` at a positive order, and
  the property is stated for a Core run with the same joint laws.
* **What is assumed of the Core run beyond `StepFrame.Run`.**  Five clauses of `IsCoreRun` are
  results of the Core which its run does not record: the agreement of the couplings of successive
  densities at the lower scales (`TubeSetting.IsHistoryCoreRun.couplings_eqUpTo`; Core
  `thm:step-density`(ii)), the form of the constants of the terms
  (`TubeSetting.IsHistoryCoreRun.hasNumbersForm`; Core `lem:numbers-form`), the independence of
  the spaces of pairs from the reference sequence (`TubeSetting.IsHistoryCoreRun.seqAgree`; Core
  `def:pair-space`), the first two collection radii of the frame at every scale
  (`TubeSetting.IsHistoryCoreRun.collectionRadii_eq`; Core `lem:collection-depth`) and the radii of
  the pairs of the constructions (`TubeSetting.IsHistoryCoreRun.hasOperationRadii`; Core
  `def:evaluation-pairs`, `thm:step-density`), both at the numbers `F.radii` fixed before `γ`.
* **The laws are assumed.**  That the Core run has the laws of the construction's run, with the
  pending family, is a clause of `IsCoreRun` (`TubeSetting.IsHistoryCoreRun.hasPendingLaws`;
  expected from Core `thm:step-density`, `thm:r-operation`(i), (v), `eq:r-exponentiation`).  At
  order zero it holds (`TubeSetting.HistoryRun.IsWL.hasPendingLaws_of_k_eq_zero`).  It gives the
  joint laws of the block field and the background
  (`TubeSetting.IsHistoryCoreRun.hasJointLaws`).
* **What the property says of `β^c`.**  `ConstructionConstants.IsCollectedCoeff` (a field of
  `RGConstruction.IsWLConstruction`) holds for `β^c ≡ 0`.  Here `β^c_{j+1}(h)` is a coefficient,
  with the reference length of half the side, of the second family of a Core run on every torus
  which admits the steps; along the covers of a torus the reference error tends to zero, so
  `β^c_{j+1}(h)` is the limit of the coefficients of the second families of all such runs
  (`HasDensities.tendsto_familyCoeff_βc`), as in `eq:beta-definition`.  This determines `β^c` as
  far as the Core runs determine their second families, which are existential on each torus; to
  determine it fully the property needs the independence of the second family of the torus.
* **The constants.**  The property is at given constants `K` of the densities and numbers `F` of the
  Core runs, both fixed before `γ`; the estimates may depend on them.  The conditions on `K` ([WL]
  `app:conditions`: the lower bounds of the rate `κ`, `b̄ = b^* + C_W`, the constants of the terms)
  are `WLConstantConditions` (`Proof/ConstantConditions.lean`), not fields: for a degenerate rate
  `κ` the bounds of the classes, and with them the property, say little.
* **What is weaker than [WL] `thm:densities`, each a debt.**
  * The data of the frame of the Core run other than the numbers are existential: the setting of
    the pairs of configurations beyond the numbers `F`, the data from which the sets of derived
    pairs are built and the classes of the relic terms.  The run is given for each history, so these
    data may change from one history of a tube setting to another.
  * "For fixed coefficients of all earlier steps the regular terms are independent of the torus"
    (`thm:densities`(ii), `lem:infinite-volume`(ii)) is not stated: the Core runs are existential on
    each torus.  The comparison of two cutoffs ([WL] §9–§11) uses it.
  * The values of the regular sums (`thm:densities`(iii), `eq:balaban-theorem-two`; Core
    `eq:theorem-two`) are not a clause.  The Core derives them from the data of (ii), the
    coefficients with a reference length and the regularity of the backgrounds
    (`sec:regular-values`).  [WL] `prop:large-field-weight` uses them.
  * Positivity and the total mass (`thm:densities`(i)) are not a clause: the mass of the run is
    proved for the run data (`Proof/RunTotalMass.lean`).
* **Histories of the tube of a target only.**  The coefficients `β^c K ḡ k h` of a construction are
  those of the tube of the target `(K, ḡ)`, so the property speaks of the tube settings with this
  tube; `prop:construction-admissible` has every tube of the class.
* **The reference length** is in the units of the fine lattice, as in
  `ZeroCouplingSetting.exists_hasFirstFamilyCoefficients_historyStepBeta`: `ℓ_𝕋/2` is
  `S.cubeSystem.size / 2`.

## References

* [WL] `thm:densities`, `def:construction`, `prop:construction-admissible`, `eq:beta-definition`,
  `lem:infinite-volume`, `app:conditions`.
* Core `thm:inductive`, `thm:step-density`, `thm:collected-step`, `eq:collected-coefficient`,
  `def:density`, `def:reference-coefficient`, `sec:regular-values`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-! ### The second coefficients along the covers of a torus -/

/-- **`β^c_{j+1}(h)` is the limit of the coefficients of the second families along the covers**
([WL] `eq:beta-definition`, `lem:infinite-volume`(i), (iii)): if on every cover `L^n 𝕋` of the torus
the densities of the history `h` are densities with shared data `D n`, with the coefficients
`β^c(h)` and the reference length of half the side, for run data whose bound of the second family
of the scale `j + 1` is the same on all covers, then the coefficients of the second families of
`D n` tend to `β^c_j(h)` (`tendsto_familyCoeff_cover`).  So the second families of the densities
on the covers determine `β^c` on the histories. -/
theorem tendsto_familyCoeff_Ec_cover (S : PC.TubeSetting) {K₉ Ebound : ℝ}
    {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {j : ℕ} (hj : j < S.k)
    (𝔇 : ∀ n, RunData (S.cover n).cubeSystem G)
    (𝒮 : ∀ n, DensitySpaces N (S.cover n).cubeSystem)
    (D : ∀ n, DensityCouplings N (S.cover n).cubeSystem)
    (hE : ∀ n, (𝔇 n).c.Ec (j + 1) = Ebound)
    (h : ∀ n, (S.cover n).IsHistoryDensities (𝔇 n) (𝒮 n) K₉ ((S.cover n).cubeSystem.size / 2)
      β₁ βc x (D n)) :
    Tendsto (fun n ↦ (𝔇 n).c.familyCoeff hj ((D n).Ec (j + 1) hj)) atTop (𝓝 (βc j x : ℂ)) :=
  S.tendsto_familyCoeff_cover hj (fun n ↦ (𝔇 n).c) (fun n ↦ (D n).Ec (j + 1) hj)
    fun n ↦ hE n ▸ (h n).isRefCoeff_βc hj

end ParameterConstants.TubeSetting

/-! ### The densities of a construction of [WL] -/

namespace ZeroCouplingSetting.WLConstruction

open ConstructionConstants

variable {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}
  (w : P.WLConstruction T)

/-- **The densities of a construction of [WL] are those of the Core** ([WL] `thm:densities`(ii),
`def:construction`, `prop:construction-admissible`, `lem:infinite-volume`(i); Core `thm:inductive`),
at the constants `K` of the construction (the rate `κ`, the number `b̄`, the number `C_* M⁶ C₉` of
the coefficients, the numbers `θ`, `ρ̄` of the collection) and the numbers `F` of the Core runs
(`CoreRunNumbers`), which are chosen before `γ`.

The densities of a history are those of a run of Core `thm:inductive` with the numbers `F`, the
coefficients of `def:construction` and the laws of the construction's run with the pending family
(`ZeroCouplingSetting.WLConstruction.IsCoreRun`).  The construction's run
(`TubeSetting.historyDensity`) is used for its measures only.  The laws are assumed here (expected
from Core `thm:step-density`, `thm:r-operation`(i), (v), `eq:r-exponentiation`), and so are the
agreement of the couplings at the lower scales (Core `thm:step-density`(ii)), the numbers form
(Core `lem:numbers-form`), the agreement of the spaces of pairs over the reference sequences
(Core `def:pair-space`), the first two collection radii (`collectionRadii_eq`; Core
`lem:collection-depth`) and the radii of the pairs of the constructions (`hasOperationRadii`; Core
`def:evaluation-pairs`, `thm:step-density`) of the Core run.

The coefficients `β^c` of the construction are tied to these densities: on every cover of a torus
they are coefficients of the second families of a Core run, so they are the limits of these
(`HasDensities.tendsto_familyCoeff_βc`, [WL] `eq:beta-definition`), while
`ConstructionConstants.IsCollectedCoeff` alone holds for `β^c ≡ 0`.

The conditions of [WL] on the constants `K` (`b̄ = b^* + C_W`, the constants of the terms, the
lower bounds of `κ`) are not fields: they are `WLConstantConditions`.  What of `thm:densities` is
not stated (the independence of the regular terms of the torus, the values of the regular sums
(iii)) is listed in the module docstring. -/
structure HasDensities (K : DensityConstructionConstants) (F : CoreRunNumbers G L) : Prop where
  /-- The constants of the run data are those of the constants of the construction ([WL]
  `def:construction`). -/
  isConstructionConstants : ∀ S : w.PC.TubeSetting,
    (w.runFamily.runData S).c.IsConstructionConstants K S.ref
  /-- On every torus which admits the steps, every history of the tube of a target has a Core run
  with the numbers `F`, the coefficients of the construction, as coefficients of its families with
  the reference length of half the side, and the laws, with the pending family, of the
  construction's run ([WL]
  `thm:densities`(ii), `def:construction`, `lem:infinite-volume`(i)). -/
  exists_isCoreRun : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ w.PC.γ₀)
    (S : w.PC.TubeSetting), S.tube = tube hg hle → S.Admits →
    ∀ x : ℕ → ℝ, S.tube.IsHistory S.K S.k x →
      ∃ R : S.HistoryRun G, w.IsCoreRun K F S x R

variable {w}

/-- **The coefficients of the flow of the target are the sum of those of the two families** ([WL]
`def:construction`, `eq:beta-definition`), in the form in which `IsCoreRun` has them. -/
theorem flowCoeff_eq_add {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀) (K : ℕ) :
    w.flowCoeff hg hle K =
      P.historyStepBeta (w.PC.tubeThreshold (tube hg (w.le_γ₀ hle)) K) + w.βc K gbar :=
  rfl

namespace HasDensities

variable {K : DensityConstructionConstants} {F : CoreRunNumbers G L}

/-- **The Core run of the target on the torus of the theorem** ([WL] `thm:densities`(ii),
`lem:infinite-volume`: "`𝕋` admits the steps up to `K'`"), for `m_T + q ≥ 1` and every order
`k ≤ K - j_q`, at the history of the running couplings.  The joint laws are those of the densities
formed with the coefficients of the flow (`flowCoeff_eq_add`). -/
theorem exists_isCoreRun_levelTubeSetting (h : w.HasDensities K F) {gbar : ℝ} (hg : 0 < gbar)
    (hle : gbar ≤ w.rg.constants.γ₀) {K' q mT k : ℕ} (hk : k + w.rg.stoppingIndex gbar q ≤ K')
    (hmq : 1 ≤ mT + q) :
    ∃ R : (w.levelTubeSetting hg hle K' q mT k hk).HistoryRun G,
      w.IsCoreRun K F (w.levelTubeSetting hg hle K' q mT k hk) (w.rg.invSq K' gbar) R :=
  h.exists_isCoreRun gbar hg (w.le_γ₀ hle) (w.levelTubeSetting hg hle K' q mT k hk) rfl
    (ParameterConstants.admits_levelTubeSetting _ hmq) _ (isHistory_levelTubeSetting hk)

/-- **The Core runs of a history on the covers of a torus** ([WL] `thm:densities`(ii),
`lem:infinite-volume`(i)): for a tube setting with the tube of a target on a torus which admits the
steps and a history `h` of the tube, there are Core runs of `h` on the covers `L^n 𝕋`, with the
same constants, numbers and coefficients on all of them. -/
theorem exists_isCoreRun_cover (h : w.HasDensities K F) {gbar : ℝ} (hg : 0 < gbar)
    (hle : gbar ≤ w.PC.γ₀) {S : w.PC.TubeSetting} (hS : S.tube = tube hg hle) (hA : S.Admits)
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) :
    ∃ R : ∀ n, (S.cover n).HistoryRun G, ∀ n, w.IsCoreRun K F (S.cover n) x (R n) :=
  Classical.skolem.1 fun n ↦ h.exists_isCoreRun gbar hg hle (S.cover n) hS (hA.cover n) x hx

/-- **`β^c_{j+1}(h)` is the limit of the coefficients of the second families of the Core runs along
the covers of a torus** ([WL] `eq:beta-definition`, `lem:infinite-volume`(i)): for a tube setting
of a construction and *all* Core runs `R n` of `h` on the covers `L^n 𝕋`, the coefficients of the
second families of the scale `j + 1` of `R n` tend to `β^c_j(h)`.  Such runs exist for a
construction with the densities of the Core (`exists_isCoreRun_cover`), so its `β^c` are determined
by the second families of the densities, as far as these are.

The limit is a property of the Core runs alone; the hypothesis `_h` is not used. -/
theorem tendsto_familyCoeff_βc (_h : w.HasDensities K F) {S : w.PC.TubeSetting} {x : ℕ → ℝ}
    {j : ℕ} (hj : j < S.k) {R : ∀ n, (S.cover n).HistoryRun G}
    (hR : ∀ n, w.IsCoreRun K F (S.cover n) x (R n)) :
    Tendsto (fun n ↦ (R n).Φ.c.familyCoeff hj
      (((R n).density (j + 1) hj).density.couplings.Ec (j + 1) hj))
      atTop (𝓝 (w.βc S.K S.tube.gbar j x : ℂ)) := by
  exact S.tendsto_familyCoeff_cover hj (fun n ↦ (R n).Φ.c)
    (fun n ↦ ((R n).density (j + 1) hj).density.couplings.Ec (j + 1) hj)
    (K₉ := K.refCoeff) (Ebound := K.terms.Ec (S.ref (j + 1))) fun n ↦
      (hR n).isRefCoeff_βc hj

end HasDensities

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
