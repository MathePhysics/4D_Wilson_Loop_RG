module

public import CoreLean.WilsonLoop.Proof.ChainCoefficients
public import CoreLean.WilsonLoop.Proof.StoppingRun

/-!
# The densities of the run of a construction of [WL] — `thm:densities`, `lem:infinite-volume`(i)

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
estimates of [WL] along the run can be stated apart.  The densities of one history with their
shared data are `ParameterConstants.TubeSetting.IsHistoryDensities`
(`Proof/HistoryDensityIsDensity.lean`), the conclusion of Core `thm:inductive`.

## Main definitions

* `ZeroCouplingSetting.WLConstruction.HasDensities`: **[WL] `thm:densities`(ii) with
  `lem:infinite-volume`(i) for a construction**, at given constants of the construction: on every
  torus which admits the steps, the densities of every history of the tube of a target, formed
  with the coefficients `β_{k+1} + β^c_{k+1}` of the construction, are densities, and `β_{k+1}`,
  `β^c_{k+1}` are coefficients of their families with the reference length of half the side.

## Main statements

* `ParameterConstants.TubeSetting.tendsto_familyCoeff_Ec_cover`,
  `ZeroCouplingSetting.WLConstruction.HasDensities.tendsto_familyCoeff_βc`: **[WL]
  `eq:beta-definition` for the second family**: `β^c_{j+1}(h)` is the limit, along the covers of a
  torus, of the coefficients of the second families of all shared data of the densities.
* `ZeroCouplingSetting.WLConstruction.HasDensities.exists_isHistoryDensities_cover`: such shared
  data exist on every cover.
* `ZeroCouplingSetting.WLConstruction.HasDensities.exists_isHistoryDensities_levelTubeSetting`:
  the densities of the run of the target on the torus of the theorem.

## Implementation notes

* **What the property says of `β^c`.**  `ConstructionConstants.IsCollectedCoeff` (a field of
  `RGConstruction.IsWLConstruction`) holds for `β^c ≡ 0`.  Here `β^c_{j+1}(h)` is a coefficient,
  with the reference length of half the side, of the second family of shared data of the
  densities on every torus which admits the steps; along the covers of a torus the reference error
  tends to zero, so `β^c_{j+1}(h)` is the limit of the coefficients of the second families of all
  such data (`HasDensities.tendsto_familyCoeff_βc`), as in `eq:beta-definition`.  This determines
  `β^c` only up to the freedom of the second family of a step: the characterisation of the families
  of a step leaves the second free up to a family of polymers
  (`Density.IsStepFamilies.add_ofPolymer`), within the bounds of its class, and the shared data and
  the classes are existential on each torus.  To determine it fully the property needs the
  increment `𝖤_c − 𝖤` of Core `thm:collected-step`, or the independence of the second family of
  the torus; both are debts (ledger #2114).
* **The constants.**  The property is at given constants `K` of the densities.  The conditions on
  them ([WL] `app:conditions`: the lower bounds of the rate `κ`, `b̄ = b^* + C_W`, the constants of
  the terms) are `WLConstantConditions` (`Proof/ConstantConditions.lean`), not fields: for a
  degenerate rate `κ` the bounds of the classes, and with them the property, say little.
* **What is weaker than [WL] `thm:densities`, each a debt.**
  * The spaces of pairs are the Core's (`DensitySpaces.core`) with the constant `β = 3/80` of the
    cascade, but their remaining parameters (the fixed data of the condition (iv), the sets
    `𝔓_j(X)` and the classes of families of the derived and relic terms) are existential on each
    tube setting, as they are not yet tied to the run data (ledger #89).
  * "For fixed coefficients of all earlier steps the regular terms are independent of the torus"
    (`thm:densities`(ii), `lem:infinite-volume`(ii)) is not stated: the shared data are existential
    on each torus, and the characterisation of the families of a step does not determine the second
    family (`Density.IsStepFamilies.add_ofPolymer`).  The comparison of two cutoffs ([WL] §9–§11)
    uses it.
  * The values of the regular sums (`thm:densities`(iii), `eq:balaban-theorem-two`; Core
    `eq:theorem-two`) are not a clause.  The Core derives them from the data of (ii), the
    coefficients with a reference length and the regularity of the backgrounds
    (`sec:regular-values`); that the data stated here suffice for that derivation is not checked.
    Their statement in Lean needs the counts `N_i(S)` and the enlargements `Ω^∼` of the unions of
    cubes, which are not yet defined.  [WL] `prop:large-field-weight` uses them.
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
  `def:reference-coefficient`, `sec:regular-values`.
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
`prop:construction-admissible`, `lem:infinite-volume`(i); Core `thm:inductive`, `thm:step-density`,
`thm:collected-step`, `eq:collected-coefficient`), at the constants `K` of the construction (the
rate `κ`, the number `b̄`, the number `C_* M⁶ C₉` of the coefficients, the numbers `θ`, `ρ̄` of the
collection), which are chosen before `γ`:

* the constants of the run data on every tube setting are those of `K`
  (`DensityConstants.IsConstructionConstants`);
* for every target `(K, ḡ)` and every tube setting with its tube on a torus which admits the steps
  (`TubeSetting.Admits`), there are spaces of the Core with the constant `β = 3/80` of the cascade
  such that for every history `h` of the tube there are shared data with which the densities
  `ϱ^h_n`, `n ≤ k`, formed with the coefficients `β_{j+1}(h) + β^c_{j+1}(h)` of the construction
  (`ParameterConstants.flowCoeff`), are densities of the order `n`, with the families of the steps,
  and of whose families `β_{j+1}(h)` and `β^c_{j+1}(h)` are coefficients with the reference
  length of half the side of the torus (`TubeSetting.IsHistoryDensities`).

The last clause ties the coefficients `β^c` of the construction to its densities: it holds on
every cover of a torus, so `β^c_{j+1}(h)` is the limit of the coefficients of the second families
of the shared data (`HasDensities.tendsto_familyCoeff_βc`, [WL] `eq:beta-definition`), while
`ConstructionConstants.IsCollectedCoeff` alone holds for `β^c ≡ 0`.  It determines `β^c` up to the
freedom of the second family of a step within the bounds of its class
(`Density.IsStepFamilies.add_ofPolymer`), not fully (module docstring).

The conditions of [WL] on the constants `K` (`b̄ = b^* + C_W`, the constants of the terms, the
lower bounds of `κ`) are not fields: they are `WLConstantConditions`.  What of `thm:densities` is
not stated (the parameters of the spaces, the independence of the regular terms of the torus, the
values of the regular sums (iii)) is listed in the module docstring.

The property speaks of the densities of the run as Lean defines it (`TubeSetting.historyDensity`,
with the step term `CoreTerm.stepTerm`); see `RunData.StepDensityHolds` for what is known to stand
between the present step term and the Core's. -/
structure HasDensities (K : DensityConstructionConstants) : Prop where
  /-- The constants of the run data are those of the constants of the construction. -/
  isConstructionConstants : ∀ S : w.PC.TubeSetting,
    (w.runFamily.runData S).c.IsConstructionConstants K S.ref
  /-- The densities of the histories of the tube of a target are densities, and the coefficients
  of the construction are coefficients of their families with the reference length of half the
  side ([WL] `thm:densities`(ii), `lem:infinite-volume`(i)). -/
  exists_isHistoryDensities : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ w.PC.γ₀)
    (S : w.PC.TubeSetting), S.tube = tube hg hle → S.Admits →
    ∃ (Pp : PairSpaceParams N S.cubeSystem G)
      (derived : (j : ℕ) → (hj : j ≤ S.cubeSystem.k) → PairSets N (S.cubeSystem.pi j hj))
      (families : (j : ℕ) → (hj : j ≤ S.cubeSystem.k) → (X : Finset (S.cubeSystem.pi j hj).Idx) →
        Set (PolydiscFamily (PairOn N ((S.cubeSystem.pi j hj).unionSites X))))
      (relicFamilies : (m : ℕ) → (Y : Finset (Site S.cubeSystem.size)) →
        Set (PolydiscFamily (PairOn N Y × (Site S.cubeSystem.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) ×
          (Fin m → Form1 N S.cubeSystem.size)))),
      Pp.β = wlCascadeBeta ∧ ∀ x : ℕ → ℝ, S.tube.IsHistory S.K S.k x →
        ∃ D : DensityCouplings N S.cubeSystem,
          S.IsHistoryDensities (w.runFamily.runData S)
            (DensitySpaces.core Pp S.ref derived families relicFamilies) K.refCoeff
            (S.cubeSystem.size / 2) (P.historyStepBeta (w.PC.tubeThreshold S.tube S.K))
            (w.βc S.K S.tube.gbar) x D

variable {w}

/-- **The coefficients of the flow of the target are the sum of those of the two families** ([WL]
`def:construction`, `eq:beta-definition`), in the form in which `HasDensities` has them. -/
theorem flowCoeff_eq_add {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀) (K : ℕ) :
    w.flowCoeff hg hle K =
      P.historyStepBeta (w.PC.tubeThreshold (tube hg (w.le_γ₀ hle)) K) + w.βc K gbar :=
  rfl

namespace HasDensities

variable {K : DensityConstructionConstants}

/-- **The densities of the run of the target on the torus of the theorem are densities** ([WL]
`thm:densities`(ii), `lem:infinite-volume`: "`𝕋` admits the steps up to `K'`"), for `m_T + q ≥ 1`
and every order `k ≤ K - j_q`: with shared data `D`, of whose families the coefficients of the flow
are coefficients with the reference length of half the side.  The densities are those formed with
the coefficients of the flow (`flowCoeff_eq_add`) at the history of the running couplings. -/
theorem exists_isHistoryDensities_levelTubeSetting (h : w.HasDensities K) {gbar : ℝ}
    (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀) {K' q mT k : ℕ}
    (hk : k + w.rg.stoppingIndex gbar q ≤ K') (hmq : 1 ≤ mT + q) :
    ∃ (𝒮 : DensitySpaces N (w.levelTubeSetting hg hle K' q mT k hk).cubeSystem)
      (D : DensityCouplings N (w.levelTubeSetting hg hle K' q mT k hk).cubeSystem),
      (w.levelTubeSetting hg hle K' q mT k hk).IsHistoryDensities
        (w.runFamily.runData (w.levelTubeSetting hg hle K' q mT k hk)) 𝒮 K.refCoeff
        ((w.levelTubeSetting hg hle K' q mT k hk).cubeSystem.size / 2)
        (P.historyStepBeta (w.PC.tubeThreshold (tube hg (w.le_γ₀ hle)) K')) (w.βc K' gbar)
        (w.rg.invSq K' gbar) D := by
  obtain ⟨Pp, derived, families, relicFamilies, -, hx⟩ :=
    h.exists_isHistoryDensities gbar hg (w.le_γ₀ hle) (w.levelTubeSetting hg hle K' q mT k hk) rfl
      (ParameterConstants.admits_levelTubeSetting _ hmq)
  obtain ⟨D, hD⟩ := hx _ (isHistory_levelTubeSetting hk)
  exact ⟨_, D, hD⟩

/-- **The densities of a history on the covers of a torus are densities** ([WL] `thm:densities`(ii),
`lem:infinite-volume`(i)): for a tube setting with the tube of a target on a torus which admits
the steps and a history `h` of the tube, there are spaces and shared data `D n` on the covers
`L^n 𝕋` with which the densities of `h` are densities, with the coefficients of the construction
and the reference length of half the side (`TubeSetting.IsHistoryDensities`). -/
theorem exists_isHistoryDensities_cover (h : w.HasDensities K) {gbar : ℝ} (hg : 0 < gbar)
    (hle : gbar ≤ w.PC.γ₀) {S : w.PC.TubeSetting} (hS : S.tube = tube hg hle) (hA : S.Admits)
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) :
    ∃ (𝒮 : ∀ n, DensitySpaces N (S.cover n).cubeSystem)
      (D : ∀ n, DensityCouplings N (S.cover n).cubeSystem),
      ∀ n, (S.cover n).IsHistoryDensities (w.runFamily.runData (S.cover n)) (𝒮 n) K.refCoeff
        ((S.cover n).cubeSystem.size / 2) (P.historyStepBeta (w.PC.tubeThreshold S.tube S.K))
        (w.βc S.K S.tube.gbar) x (D n) := by
  have hex : ∀ n, ∃ (𝒮 : DensitySpaces N (S.cover n).cubeSystem)
      (D : DensityCouplings N (S.cover n).cubeSystem),
      (S.cover n).IsHistoryDensities (w.runFamily.runData (S.cover n)) 𝒮 K.refCoeff
        ((S.cover n).cubeSystem.size / 2) (P.historyStepBeta (w.PC.tubeThreshold S.tube S.K))
        (w.βc S.K S.tube.gbar) x D := fun n ↦ by
    obtain ⟨Pp, derived, families, relicFamilies, -, hD⟩ :=
      h.exists_isHistoryDensities gbar hg hle (S.cover n) hS (hA.cover n)
    obtain ⟨D, hD⟩ := hD x hx
    exact ⟨_, D, hD⟩
  choose 𝒮 D hD using hex
  exact ⟨𝒮, D, hD⟩

/-- **`β^c_{j+1}(h)` is the limit of the coefficients of the second families of the densities
along the covers of a torus** ([WL] `eq:beta-definition`, `lem:infinite-volume`(i)): for a tube
setting of a construction with the densities of the Core and *all* shared data `D n` with which
the densities of `h` on the covers `L^n 𝕋` are densities, with second coefficients `β^c(h)` and the
reference length of half the side (`TubeSetting.IsHistoryDensities`), the coefficients of the
second families of `D n` of the scale `j + 1` tend to `β^c_j(h)`.  Such data exist with the
coefficients of the construction (`exists_isHistoryDensities_cover`), so these are determined by
the second families of the densities, as far as these are. -/
theorem tendsto_familyCoeff_βc (h : w.HasDensities K) {S : w.PC.TubeSetting} {K₉ : ℝ}
    {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {j : ℕ} (hj : j < S.k)
    {𝒮 : ∀ n, DensitySpaces N (S.cover n).cubeSystem}
    {D : ∀ n, DensityCouplings N (S.cover n).cubeSystem}
    (hD : ∀ n, (S.cover n).IsHistoryDensities (w.runFamily.runData (S.cover n)) (𝒮 n) K₉
      ((S.cover n).cubeSystem.size / 2) β₁ βc x (D n)) :
    Tendsto (fun n ↦ (w.runFamily.runData (S.cover n)).c.familyCoeff hj ((D n).Ec (j + 1) hj))
      atTop (𝓝 (βc j x : ℂ)) :=
  S.tendsto_familyCoeff_Ec_cover (Ebound := K.terms.Ec (S.ref (j + 1))) hj _ 𝒮 D
    (fun n ↦ (h.isConstructionConstants (S.cover n)).Ec_eq (j + 1) hj) hD

end HasDensities

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
