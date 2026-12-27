module

public import CoreLean.WilsonLoop.Core.ActivityContinuity
public import CoreLean.WilsonLoop.Core.OneLoopWindow
public import CoreLean.WilsonLoop.Core.RTerm
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientChain
public import CoreLean.WilsonLoop.Proof.HistoryDensityIsDensity
public import CoreLean.WilsonLoop.Proof.HistoryStepBetaContinuity
public import CoreLean.WilsonLoop.Proof.LevelTubeSetting
public import CoreLean.WilsonLoop.Proof.PlaquetteHistories
public import CoreLean.WilsonLoop.Proof.RunFamily
public import CoreLean.WilsonLoop.Statement

/-!
# The construction of [WL], characterised by its defining identities — `def:construction`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) defines one RG construction
(`def:construction`): the running couplings `g_k = x_k^{-1/2}` of the target `(K, ḡ)` follow the
flow `x_{k+1} = x_k - β_{k+1} - β^c_{k+1}` with the coefficients of `eq:beta-definition` and end at
`g_K = ḡ` (`thm:coupling-flow`), the stopping index is that of `def:stopping-index`, and the step
factors `κ_j(C, χ)` of `def:step-factor` are those which the conditional words of the run recover
(`eq:recover-step`), whose sums over the steps are the coefficients of `eq:mass-and-corner`.

This file states these defining identities about the data of an `RGConstruction`, as a predicate
`RGConstruction.IsWLConstruction`, so that the main theorem can speak of the RG constructions
which *are* the construction of [WL], and the proofs of its estimates can use exactly these
properties.  The predicate is stated relative to

* the constants `PC` of the construction (the tubes, the cube systems, the thresholds);
* the setting `P` of the coefficients of the first family (`ZeroCouplingSetting`), from which
  `β_{k+1}` is *defined* (`ZeroCouplingSetting.historyStepBeta`, [WL] `eq:beta-definition`);
* the constants `T` of the terms ([WL] `app:constants`, stage 4; `TermConstants`);
* the coefficients `β^c` of the second family, which are not yet defined in Lean (they need the
  collected families of Core `thm:collected-step`): an argument, with the properties of
  `ConstructionConstants.IsCollectedCoeff`;
* run data `𝔇` of the tubes on every tube setting (`ParameterConstants.RunFamily`), pinned to `P`,
  to the bounds of the families and to the Core's hypotheses of the steps as far as the run data
  are formalised (`ParameterConstants.RunFamily.IsWLRun`,
  `ParameterConstants.RunFamily.HasTermBounds`).

## Main definitions

* `ParameterConstants.tubeThreshold`: the thresholds `ϑ_j` of a tube at a cutoff.
* `ParameterConstants.flowCoeff`: `β_{k+1}(h) + β^c_{k+1}(h)` of a tube at a cutoff.
* `ConstructionConstants.IsCollectedCoeff`: what the construction says of `β^c`: it reads the
  history up to its step, it is continuous on the histories, and
  `|β^c_{k+1}| ≤ C₉ C_δ E^c_0 ĝ_{k+1}^{κ₀-4}` for the constants of the terms (`TermConstants`).
* `RGConstruction.invSq`: `x_k = g_k⁻²`.
* `RGConstruction.IsWLConstruction`: **the construction of [WL]**.
* `ZeroCouplingSetting.WLConstruction`: a construction of [WL] at a setting, bundled with the data
  of the predicate (the constants `PC`, `β^c`, the run data `𝔇`) and the bound `γ_♯` of its level
  threshold.
* `ZeroCouplingSetting.ExistsWLConstruction`: with the constants fixed before `γ`, there is a
  construction of [WL] with a given property at every small `γ > 0`.

## Main statements

* `RGConstruction.IsWLConstruction.exists_eq_rgConstruction`,
  `ZeroCouplingSetting.WLConstruction.eq_rgConstruction`: the constants and the stopping index are
  those of `Parameters.rgConstruction`, with a bound `γ_♯` (that of the bundle).
* `RGConstruction.IsWLConstruction.invSq_eq_flow`,
  `RGConstruction.IsWLConstruction.invSq_zero_mem_flowSolutions`: the running couplings are the
  flow of the coefficients from the bare coupling, which solves the problem of
  [WL] `thm:coupling-flow`.
* `RGConstruction.IsWLConstruction.couplingFlow`: **[WL] `thm:coupling-flow`** for it.
* `RGConstruction.IsWLConstruction.runningCoupling_eq_of_runningCoupling_zero_eq`,
  `RGConstruction.IsWLConstruction.stepFactor_eq_of_runningCoupling_eq`,
  `RGConstruction.IsWLConstruction.stepFactor_eq_of_constants_eq_of_runningCoupling_eq`: the
  uniqueness which the source implies: the bare coupling determines the running couplings, and
  these determine the step factors on the loops of the chain.
* `FlowData.isWLConstruction_rgConstructionOfSteps`: a reduction: the RG construction of step
  coefficients of a `FlowData` with the coefficients `β_{k+1} + β^c_{k+1}`, whose runs have the
  exact factorisation of `thm:flat-part`, is a construction of [WL].
* `RGConstruction.IsWLConstruction.isChainLoopAt`: the loops of the ensembles of [WL] `thm:main`
  are loops of the chain, so the step factors are the recovered ones on all of them.
* `RGConstruction.IsWLConstruction.layerCondition`: the construction forces the layer condition
  `L³ (R₂ + 1) M₁ ≤ M` on the setting `P`, so its settings are those of
  `ZeroCouplingSetting.wlRegime`.
* `exists_isWLConstruction_of_window`, `exists_isWLConstruction`: the construction of [WL] exists
  at the settings of `ZeroCouplingSetting.wlRegime`, for every constant of the one-loop window, and
  with the constant of the window of the setting (the first is open; the second follows from it and
  `exists_abs_sum_zeroCouplingCoeff_sub_le`).

The run data of the tubes (`ParameterConstants.RunFamily`) and the conditions on them
(`ParameterConstants.RunFamily.IsWLRun`, `ParameterConstants.RunFamily.HasTermBounds`) are in
`Proof/RunFamily.lean`.

## Implementation notes

* **Characterised, not defined.**  The predicate states the identities by which [WL] defines the
  data of the `RGConstruction`: the constants, the stopping index, the flow of the couplings with
  the coefficients `β_{k+1} + β^c_{k+1}`, and the step factors recovered from the run.  The step
  coefficients `μ`, `ζ` are pinned through the step factors they give on the loops of the chain
  (`RGConstruction.HasRunRecoveredStepFactorsAt`): the recovery fixes `κ_j(C, χ)` and leaves the
  gauge freedom `a_{±μ} ↦ a_{±μ} ± 2πik/p`, `ζ_{v,w} ↦ ζ_{v,w} + φ(w) - φ(v)` of the coefficients,
  which the normalisation does not see.  The bare coupling is one of the solutions of
  `thm:coupling-flow` ([WL] asserts a solution, not its uniqueness).
* **What is weaker than [WL], each a debt.**
  * `β^c` is pinned only by `ConstructionConstants.IsCollectedCoeff`: causality, continuity on the
    histories and the bound `C₉ C_δ E^c_0 ĝ^{κ₀-4}`, for constants `T` of the terms which the
    leaves choose before `γ` (`ZeroCouplingSetting.ExistsWLConstruction`, [WL] `app:constants`),
    but whose `C₉`, `δ₄` (Core `prop:polarisation`(i)) and lower bound of `E^c_0` (Core
    `eq:collected-constant`) are not formalised.  These are satisfied by `β^c ≡ 0`, so the
    predicate does not determine the second family; `β^c` is to be defined from the collected
    families of Core `thm:collected-step` (ledger #113), and the field is then to become an
    identity.
  * The run data are pinned by `TubeSetting.IsRunData`, by `RunFamily.IsWLRun` (the numbers of
    `thm:minimiser`, the log radius and the transport rule of `P`, the Core's hypotheses of the
    steps, the numbers `s`, `M₀`, `β` of the operation, the hypotheses of `prop:history-regular`(i)
    and, on the tori which admit the step, those of `thm:r-operation` on the numbers) and
    by `RunFamily.HasTermBounds` (`E₀`, `E^c_j`, `ϱ_j`). In particular `0 < a_⋆ ≤ a_∘` at
    every order (Core `eq:a-star`). The further bound `a_⋆ ≤ c_⋆ e^{-224 κ₁}` of [WL]
    `app:conditions`, stage 5, remains to be imposed when the boundary constants are fixed.
    The range `r_m` of the mean, the width of the operation, the value of `K_m` and the other
    constants of the families are free. The separation `R` of `P` is not tied to the cube systems.
* **The block size.**  The setting `P` of the first family and the constants `PC` have one block
  size `M = L^m` in [WL]; the predicate pins `P.e = m` (`IsWLConstruction.e_eq`).  With the
  numbers of `thm:minimiser` shared with the run data, this forces the layer condition
  `L³ (R₂ + 1) M₁ ≤ M` on `P` (`IsWLConstruction.layerCondition`, Core `eq:layer-condition`,
  `eq:block-size`): the constructions of [WL] exist at the settings of
  `ZeroCouplingSetting.wlRegime`, where `M` is chosen after the numbers of `thm:minimiser`
  ([WL] Appendix A, Stage 3), not at all those of `ZeroCouplingSetting.regime`.
* **The window.**  The constant `C_W` of the constants is that of the one-loop window of the
  coefficients at zero coupling of `P` (`IsWLConstruction.oneLoopWindow`, [WL]
  `thm:one-loop-window`), so that a statement about the constructions of [WL] does not take the
  window as a hypothesis.

## References

* [WL] `def:construction`, `def:tube-parameters`, `def:stopping-index`, `thm:coupling-flow`,
  `sec:flow-coefficients`, `eq:beta-definition`, `prop:coefficients`, `def:step-factor`,
  `eq:step-factor`, `eq:recover-step`, `def:normalisation`, `eq:mass-and-corner`,
  `eq:tube-class-constants`.
* Core `thm:collected-step`, `prop:polarisation`, `thm:minimiser`, `thm:inductive`,
  `def:other-terms`.
-/

@[expose] public section

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- The coefficients `β_{k+1}` of the first family of a history read the history up to `k`
(`ZeroCouplingSetting.historyStepBeta_congr`). -/
theorem ZeroCouplingSetting.isCausalCoeff_historyStepBeta [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L) (ϑ : ℕ → ℝ) :
    IsCausalCoeff (P.historyStepBeta ϑ) :=
  fun _ _ _ h ↦ ZeroCouplingSetting.historyStepBeta_congr h

/-! ### The coefficients of the flow of a tube -/

/-- **What the construction says of the coefficients `β^c` of the second family** ([WL]
`eq:beta-definition`, `prop:coefficients` and its proof; Core `thm:collected-step`(i),
`prop:polarisation`), for the constants `T` of the terms, with `βc K ḡ k h` the coefficient
`β^c_{k+1}(h)` of the history `h` of the tube of the target `(K, ḡ)`:

* it reads the history `(x₀, …, x_k)` only ("a function of the history");
* it is continuous on the histories `H_k` (the proof of `prop:coefficients`(ii), by Core
  `prop:coupling-continuity`);
* `|β^c_{k+1}(h)| ≤ C₉ C_δ E^c_{k+1}` on `H_k`, `E^c_{k+1} = E^c_0 ĝ_{k+1}^{κ₀ - 4}` (the proof of
  `prop:coefficients`(i), from Core `prop:polarisation`(i) and `thm:collected-step`(i)).

[WL] defines `β^c_{k+1}` as the limit of the moments of the second family (`eq:beta-definition`),
which needs the collected families of Core `thm:collected-step` and is not yet formalised; these
are the properties of it which the construction uses.  Once the second families of the steps on the
tori of the chain are given, a coefficient of them on every cover is their limit and is unique
(`TubeSetting.tendsto_familyCoeff_cover`, `TubeSetting.eq_of_isRefCoeff_cover`), and the bound
`abs_le` follows from Core `prop:polarisation`(i) on every cover
(`TubeSetting.abs_le_of_isRefCoeff_cover_of_isPolarisationConstants`). -/
structure ConstructionConstants.IsCollectedCoeff {L : ℕ} (C : ConstructionConstants L)
    (T : TermConstants) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ) : Prop where
  /-- `β^c_{k+1}` reads the history `(x₀, …, x_k)` only. -/
  isCausal : ∀ (K : ℕ) (gbar : ℝ), IsCausalCoeff (βc K gbar)
  /-- `β^c_{k+1}` is continuous on the histories `H_k` of the tube of the target. -/
  continuousOn : ∀ (K : ℕ) (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ C.γ₀) (k : ℕ), k < K →
    ContinuousOn (βc K gbar k) ((ConstructionConstants.tube hg hle).histories K k)
  /-- `|β^c_{k+1}(h)| ≤ C₉ C_δ E^c_{k+1}` on the histories `H_k` of the tube of the target. -/
  abs_le : ∀ (K : ℕ) (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ C.γ₀) (k : ℕ), k < K →
    ∀ x ∈ (ConstructionConstants.tube hg hle).histories K k,
      |βc K gbar k x| ≤ T.C₉ * T.Cδ * T.Ec ((ConstructionConstants.tube hg hle).ref (K - (k + 1)))

namespace ParameterConstants

variable {L : ℕ} (PC : ParameterConstants L)

/-- **The thresholds `ϑ_j = (A₁/A₀) ε_j` of a tube at the cutoff `K`** ([WL]
`def:tube-parameters`(ii)), `ε_j = A₀ ĝ_j (log ĝ_j⁻²)^{p₀}` at the reference coupling
`ĝ_j = ĝ(K - j)` of the scale `j`: the thresholds of the fluctuation fields of the construction,
at which the coefficients `β_{j+1}` of the first family are defined
(`ZeroCouplingSetting.stepCutoff`) and which the run data carry (`TubeSetting.IsRunData.ϑ_eq`). -/
def tubeThreshold (tube : Tube PC.toTubeClass) (K j : ℕ) : ℝ :=
  PC.A₁ / PC.A₀ * couplingThreshold PC.A₀ PC.p₀ (tube.ref (K - j))

theorem tubeThreshold_pos (tube : Tube PC.toTubeClass) (K j : ℕ) :
    0 < PC.tubeThreshold tube K j :=
  mul_pos (div_pos PC.A₁_pos PC.A₀_pos)
    (couplingThreshold_pos PC.A₀_pos (tube.ref_pos _) ((tube.ref_le_gamma _).trans_lt PC.γ_lt_one))

variable {PC}

/-- The thresholds of the system of parameters of a tube setting are those of its tube. -/
theorem TubeSetting.parameterSystem_ϑ_eq_tubeThreshold (S : PC.TubeSetting) (x : ℕ → ℝ) (j : ℕ) :
    (S.parameterSystem x).ϑ j = PC.tubeThreshold S.tube S.K j :=
  rfl

/-- The thresholds of run data of a tube setting are those of its tube. -/
theorem TubeSetting.IsRunData.ϑ_eq_tubeThreshold {G : GaugeGroup N} [CompactSpace G.carrier]
    [NeZero N] {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} (h : S.IsRunData 𝔇) (j : ℕ) :
    𝔇.c.ϑ j = ENNReal.ofReal (PC.tubeThreshold S.tube S.K j) :=
  h.ϑ_eq j

variable (PC) {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]

/-- **The coefficient `β_{k+1}(h) + β^c_{k+1}(h)` of the flow of a tube at the cutoff `K`** ([WL]
`def:construction`, `eq:beta-definition`): the coefficient of the first family of the history,
defined from the setting `P` at the thresholds of the tube
(`ZeroCouplingSetting.historyStepBeta`), plus the coefficient `βc K ḡ k h` of the second family. -/
def flowCoeff (P : ZeroCouplingSetting G L) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ)
    (tube : Tube PC.toTubeClass) (K k : ℕ) (x : ℕ → ℝ) : ℝ :=
  P.historyStepBeta (PC.tubeThreshold tube K) k x + βc K tube.gbar k x

variable {PC} in
/-- The coefficient of the flow reads the history up to its step, if that of the second family
does. -/
theorem isCausalCoeff_flowCoeff {P : ZeroCouplingSetting G L} {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ}
    (hβc : ∀ K gbar, IsCausalCoeff (βc K gbar)) (tube : Tube PC.toTubeClass) (K : ℕ) :
    IsCausalCoeff (PC.flowCoeff P βc tube K) :=
  (P.isCausalCoeff_historyStepBeta _).add (hβc K tube.gbar)

variable (G)

/-- **Every constants of the construction have a tube setting**: the tube of the target `(0, γ₀)`
at the cutoff `0`, of order `0`, on a torus which the grid of the scale `0` fits. -/
theorem nonempty_tubeSetting : Nonempty PC.TubeSetting :=
  let ⟨S, _⟩ := PC.exists_tubeSetting_isHistory (le_refl 0)
  ⟨S⟩

end ParameterConstants

/-! ### The construction of [WL] -/

namespace RGConstruction

variable {G : GaugeGroup N} {L : ℕ} (rg : RGConstruction G L)

/-- **The inverse squares `x_k = g_k⁻²`** of the running couplings of the run at the cutoff `K`
for the coupling `ḡ` ([WL] `def:construction`). -/
def invSq (K : ℕ) (gbar : ℝ) (k : ℕ) : ℝ := rg.runningCoupling K gbar k ^ (-2 : ℤ)

open ConstructionConstants

variable [NeZero N] [CompactSpace G.carrier] [NeZero L]

/-- **The RG construction of [WL]** (`def:construction`), for the constants `PC` of the
construction, the setting `P` of the coefficients of the first family, the coefficients `βc` of the
second family and the run data `𝔇` of the tubes: for every target `(K, ḡ)` with `ḡ ∈ (0, γ₀]`,
with the tube of the target (`ConstructionConstants.tube`),

* **the constants and the stopping index** are those of the construction: `rg` is
  `Parameters.rgConstruction` of the constants with a bound `γ_♯` on the coupling of the stopping
  scale (`exists_eq_rgConstruction`): the window constants `b = A - δ'`, `b' = A + δ'`, `C_W`, the
  bound `γ₀`, the level threshold of `eq:level-threshold` for `γ_♯`, and the stopping index of
  `def:stopping-index`.  [WL] derives `γ_♯` from the constants of the construction and `Λ_*`
  (`sec:cauchy-proof`), so the predicate asks for some `γ_♯`; the bundle
  `ZeroCouplingSetting.WLConstruction` records it, and `ZeroCouplingSetting.ExistsWLConstruction`
  chooses it before `γ`;
* **`A = 2 c ln L`** with the one-loop coefficient `c` of `G` ([WL] `eq:tube-class-constants`,
  `b_* = c ln L`, `b^* = 3 c ln L`; `thm:coupling-flow`);
* **one block size**: the block size `M = L^e` of the setting of the first family is that of the
  construction, `M = L^m`;
* **the softness** `κ_s = β/30` of the test functions, with the constant `β = 3/80` of the cascade
  ([WL] `eq:soft-width`, `app:constants`, stage 0);
* **the window** (`thm:one-loop-window`): `C_W` is a constant of the one-loop window of the
  coefficients `b_{j+1}` at zero coupling of `P`, `|∑_{j=m+1}^{n} b_j - A (n - m)| ≤ C_W`;
* **the second family** (`eq:beta-definition`, `prop:coefficients`, Core `thm:collected-step`),
  for the constants `T` of the terms ([WL] Appendix A, stage 4: `κ₀ ≥ 13`, `E₀`, `E^c_0`, and the
  constants `C₉`, `δ₄` of Core `prop:polarisation`(i)): `β^c` has the properties of
  `IsCollectedCoeff`, among them `|β^c_{k+1}| ≤ C₉ C_δ E^c_{k+1}`; the run data have the bounds
  `E₀`, `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}` and `ϱ_j = ĝ_j^{κ₀}` (`RunFamily.HasTermBounds`); and
  `E^c_0 γ^{κ₀ - 4} ≤ E₀` (Core `eq:collected-constant`), a condition on `γ`, which is chosen
  after `T` (`ZeroCouplingSetting.ExistsWLConstruction`);
* **the run data** are those of the construction with the setting `P` (`RunFamily.IsWLRun`), with
  one block size `M_c = L^{eMc}` and one choice `O` of the numbers of `lem:old-tests` on all the
  tube settings (`RunData.HasPreCouplingNumbers`): [WL] `app:constants` fixes `M_c` at stage 3
  and the numbers of the Core before `γ`, among the constants of the construction, and the
  estimates along the run (`ParameterConstants.ChainRunSetting`, `exists_isEnsembleDressedAt`)
  are stated for them; the bundle `ZeroCouplingSetting.WLConstruction` records them, and
  `ZeroCouplingSetting.ExistsWLConstruction` chooses them before `γ`;
* **the couplings** (`def:construction`, `thm:coupling-flow`): the running couplings
  `g_0, …, g_K` are positive, `g_K = ḡ`, the inverse squares `x_k = g_k⁻²` form a history of the
  tube ("the couplings are defined up to the step `k ≤ K` as long as `(x₀, …, x_k)` is a history"),
  and `x_{k+1} = x_k - β_{k+1}(x) - β^c_{k+1}(x)` for `k < K`, with `β_{k+1}` defined from `P` at
  the thresholds of the tube (`ParameterConstants.flowCoeff`, [WL] `eq:beta-definition`);
* **the step factors** (`def:step-factor`, `eq:recover-step`): for every loop `C` of the tori of
  the chain whose chord–arc constant is at most a `Λ_* ≥ 2` with `L ≥ L₀(Λ_*)`, every
  representation `π` and every level `q ≥ q_♯(c_π, ḡ)`, the factor of every step
  `j + 1 ≤ K - j_q` is the factor recovered from the ratios of the conditional words of the run of
  the target, on the run data `𝔇`, with these coefficients and couplings
  (`RGConstruction.HasRunRecoveredStepFactorsAt`).  Their logarithms summed over the steps are the
  coefficients of `eq:mass-and-corner` (`RGConstruction.normalisation_eq_kappa`).

**The range of the recovery.**  [WL] defines the step factors for the loops and the
representations of the ensembles of `thm:main` (`def:step-factor`: `1 ≤ j ≤ K'`), and derives
`eq:recover-step` from `thm:flat-part` and `prop:r-flat-part`, which hold for `L ≥ L₀(Λ_*)`, for
admissible loops and for `γ_q` small depending on `c_𝒞`, the condition `q ≥ q_♯(c_𝒞, ḡ)` of
`thm:main`.  The predicate pins the step factors on exactly that range, without condition there.
`BoundAndLimit` and `Nonvanishing` speak of the same range: an ensemble with `q ≥ q_♯(c_𝒞, ḡ)` has
`q ≥ q_♯(c_π, ḡ)` for each of its representations, `q_♯` being nondecreasing in `c`.  Outside it the
step coefficients of the source are not defined, and requiring the recovery there could make the
predicate unsatisfiable (the words need not factorise).  Since `blockingThreshold` is monotone on
`[0, ∞)` and `Loop.ChordArcLE` is monotone in the constant (`Loop.ChordArcLE.mono`), the
quantification over `Λ_* ≥ 2` with `L₀(Λ_*) ≤ L` amounts to one bound on the chord–arc constant of
the loop, determined by `L`.

What is left free: the bare coupling among the solutions of `thm:coupling-flow` ([WL] asserts a
solution, not its uniqueness; `invSq_zero_mem_flowSolutions`); the coefficients `μ`, `ζ` up to the
gauge freedom which the step factors do not see (`Proof/RecoveredStepFactor.lean`); the values of
the data outside the targets, the steps `k ≤ K`, the characters and the loops of the chain, which
nothing reads.  What is weaker than [WL], each a debt: `β^c` is pinned only by `IsCollectedCoeff`,
which `β^c ≡ 0` satisfies, and the run data only as far as `IsRunData`, `IsWLRun` and
`HasTermBounds` go (see the module docstring). -/
structure IsWLConstruction (PC : ParameterConstants L) (T : TermConstants)
    (P : ZeroCouplingSetting G L) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ) (𝔇 : PC.RunFamily G) : Prop where
  /-- The constants of Theorem 1.5 are those of the construction, with a bound `γ_♯` on the
  coupling of the stopping scale ([WL] `eq:level-threshold`, `sec:cauchy-proof`). -/
  exists_constants_eq : ∃ γs : StoppingCouplingBound, rg.constants = (PC.toParameters γs).constants
  /-- The stopping index is that of [WL] `def:stopping-index`. -/
  stoppingIndex_eq : rg.stoppingIndex = PC.stoppingData.stoppingIndex
  /-- `A = 2 c ln L` ([WL] `eq:tube-class-constants`). -/
  A_eq : PC.A = 2 * G.oneLoopCoefficient * Real.log L
  /-- The first family is formed with the block size of the construction. -/
  e_eq : P.e = PC.m
  /-- `κ_s = β/30 = 1/800` ([WL] `eq:soft-width`). -/
  κs_eq : PC.κs = wlCascadeBeta / 30
  /-- `|∑_{j=m+1}^{n} b_j - A (n - m)| ≤ C_W` for the coefficients at zero coupling of `P`
  ([WL] `thm:one-loop-window`). -/
  oneLoopWindow : ∀ m n : ℕ, m < n →
    |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j - PC.A * ((n : ℝ) - m)| ≤ PC.CW
  /-- `β^c` has the properties of the second family for the constants of the terms ([WL]
  `eq:beta-definition`, `prop:coefficients`, Appendix A). -/
  isCollectedCoeff : PC.IsCollectedCoeff T βc
  /-- The families of the run data have the bounds of the constants of the terms ([WL]
  `eq:regular-part`, `eq:r-bound`; Core `thm:collected-step`). -/
  hasTermBounds : 𝔇.HasTermBounds T
  /-- `E^c_0 γ^{κ₀ - 4} ≤ E₀` (Core `eq:collected-constant`). -/
  Ec_γ_le_E₀ : T.Ec PC.γ ≤ T.E₀
  /-- The run data are those of the construction with the setting `P`. -/
  isWLRun : 𝔇.IsWLRun P
  /-- The run data have one block size `M_c = L^{eMc}` and one choice `O` of the numbers of
  `lem:old-tests` on all the tube settings ([WL] `app:constants`, stage 3; Core `lem:old-tests`).
  The bundle `ZeroCouplingSetting.WLConstruction` records them. -/
  exists_hasPreCouplingNumbers : ∃ (eMc : ℕ) (O : OldTestsConstants), ∀ S : PC.TubeSetting,
    (𝔇.runData S).HasPreCouplingNumbers P.K eMc O
  /-- The running couplings `g_0, …, g_K` are positive. -/
  runningCoupling_pos : ∀ gbar : ℝ, 0 < gbar → gbar ≤ PC.γ₀ → ∀ K k : ℕ, k ≤ K →
    0 < rg.runningCoupling K gbar k
  /-- `g_K = ḡ` ([WL] `thm:coupling-flow`). -/
  runningCoupling_self : ∀ gbar : ℝ, 0 < gbar → gbar ≤ PC.γ₀ → ∀ K : ℕ,
    rg.runningCoupling K gbar K = gbar
  /-- `(x₀, …, x_K)` is a history of the tube of the target ([WL] `def:construction`). -/
  isHistory : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀) (K : ℕ),
    (tube hg hle).IsHistory K K (rg.invSq K gbar)
  /-- `x_{k+1} = x_k - β_{k+1}(x) - β^c_{k+1}(x)` ([WL] `def:construction`,
  `eq:beta-definition`). -/
  invSq_succ : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀) (K k : ℕ), k < K →
    rg.invSq K gbar (k + 1) =
      rg.invSq K gbar k - PC.flowCoeff P βc (tube hg hle) K k (rg.invSq K gbar)
  /-- The step factors are those recovered from the words of the run of the target, for the
  admissible loops and the levels `q ≥ q_♯(c_π, ḡ)` ([WL] `def:step-factor`,
  `eq:recover-step`). -/
  hasRunRecoveredStepFactorsAt : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀)
    (Λstar : ℝ), 2 ≤ Λstar → blockingThreshold Λstar ≤ L →
    ∀ (K q n : ℕ) [NeZero n] (C : Loop n) (π : Irrep G), C.ChordArcLE Λstar →
      rg.constants.qsharp π.repConst gbar ≤ q →
      rg.HasRunRecoveredStepFactorsAt
        (𝔇.chainRun (tube hg hle) K (PC.flowCoeff P βc (tube hg hle) K) (rg.invSq K gbar)) q C π

namespace IsWLConstruction

variable {rg} {PC : ParameterConstants L} {T : TermConstants} {P : ZeroCouplingSetting G L}
  {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ} {𝔇 : PC.RunFamily G}
  (h : rg.IsWLConstruction PC T P βc 𝔇)
include h

/-- **The construction of [WL] is `Parameters.rgConstruction` of its constants** for a bound
`γ_♯`, with its own running couplings and step coefficients: its constants, level threshold and
stopping index are those of [WL]. -/
theorem exists_eq_rgConstruction : ∃ γs : StoppingCouplingBound,
    rg = (PC.toParameters γs).rgConstruction G rg.runningCoupling rg.stepMass rg.stepCorner := by
  obtain ⟨γs, hc⟩ := h.exists_constants_eq
  refine ⟨γs, ?_⟩
  obtain ⟨c, g, j, hj, μ, ζ⟩ := rg
  obtain rfl : c = _ := hc
  obtain rfl : j = _ := h.stoppingIndex_eq
  rfl

/-- The bound `γ₀` of the couplings is that of the constants. -/
theorem γ₀_eq : rg.constants.γ₀ = PC.γ₀ := by
  obtain ⟨γs, hc⟩ := h.exists_constants_eq
  rw [hc]
  rfl

/-- `β^c_{k+1}` reads the history up to its step. -/
theorem isCausalCoeff_βc (K : ℕ) (gbar : ℝ) : IsCausalCoeff (βc K gbar) :=
  h.isCollectedCoeff.isCausal K gbar

/-- **The bounds of the second family of the run data are at most `E₀`** (the hypothesis of Core
`thm:collected-step`, from `eq:collected-constant`). -/
theorem Ec_le_E₀ (S : PC.TubeSetting) (j : ℕ) : (𝔇.runData S).c.Ec j ≤ (𝔇.runData S).c.E₀ :=
  h.hasTermBounds.Ec_le_E₀ h.Ec_γ_le_E₀ S j

/-- **The setting of the first family has the layer condition** `L³ (R₂ + 1) M₁ ≤ M`
(`ParameterConstants.RunFamily.IsWLRun.layerCondition`): the construction of [WL] forces it, so
its settings are those of `ZeroCouplingSetting.wlRegime`
(`ZeroCouplingSetting.eventually_layerCondition`) rather than of `ZeroCouplingSetting.regime`. -/
theorem layerCondition : P.LayerCondition :=
  let ⟨S⟩ := PC.nonempty_tubeSetting
  h.isWLRun.layerCondition S h.e_eq

variable {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀)
include hg hle

/-- `g_k = x_k^{-1/2}` for `k ≤ K`. -/
theorem runningCoupling_eq {K k : ℕ} (hk : k ≤ K) :
    rg.runningCoupling K gbar k = (√(rg.invSq K gbar k))⁻¹ :=
  (inv_sqrt_zpow_neg_two_self (h.runningCoupling_pos gbar hg hle K k hk).le).symm

/-- `x_K = ḡ⁻²`. -/
theorem invSq_self (K : ℕ) : rg.invSq K gbar K = gbar ^ (-2 : ℤ) := by
  rw [invSq, h.runningCoupling_self gbar hg hle K]

/-- **The running couplings are the flow of the coefficients from the bare coupling** ([WL]
`def:construction`): `x_k` is the flow of `β_{k+1} + β^c_{k+1}` from `x₀ = g₀⁻²`, for `k ≤ K`. -/
theorem invSq_eq_flow (K : ℕ) :
    ∀ k ≤ K, rg.invSq K gbar k =
      flow (PC.flowCoeff P βc (tube hg hle) K) (rg.invSq K gbar 0) k :=
  (ParameterConstants.isCausalCoeff_flowCoeff h.isCausalCoeff_βc _ K).eq_flow
    (h.invSq_succ gbar hg hle K)

/-- **The bare coupling solves the problem of [WL] `thm:coupling-flow`**: the flow of the
coefficients from `x₀ = g₀⁻²` is a history of the tube of the target and ends at `ḡ⁻²`
(`Tube.flowSolutions`). -/
theorem invSq_zero_mem_flowSolutions (K : ℕ) :
    rg.invSq K gbar 0 ∈ (tube hg hle).flowSolutions K (PC.flowCoeff P βc (tube hg hle) K) := by
  have hflow := h.invSq_eq_flow hg hle K
  refine ⟨(h.isHistory gbar hg hle K).congr fun j hj ↦ hflow j hj, ?_⟩
  rw [← hflow K le_rfl, h.invSq_self hg hle]
  rfl

/-- **The bare coupling determines the running couplings**: two constructions of [WL] with the
same data and the same bare coupling `g₀(K, ḡ)` have the same couplings `g_0, …, g_K`. -/
theorem runningCoupling_eq_of_runningCoupling_zero_eq {rg' : RGConstruction G L}
    (h' : rg'.IsWLConstruction PC T P βc 𝔇) {K : ℕ}
    (h0 : rg.runningCoupling K gbar 0 = rg'.runningCoupling K gbar 0) {k : ℕ} (hk : k ≤ K) :
    rg.runningCoupling K gbar k = rg'.runningCoupling K gbar k := by
  rw [h.runningCoupling_eq hg hle hk, h'.runningCoupling_eq hg hle hk,
    h.invSq_eq_flow hg hle K k hk, h'.invSq_eq_flow hg hle K k hk, invSq, invSq, h0]

/-- **The running couplings determine the step factors**: two constructions of [WL] with the same
data and the same running couplings of the target `(K, ḡ)` have the same factor of every step
`j + 1 ≤ K - j_q` on every admissible loop of the tori of the chain with a representation `π` at a
level `q` beyond the level thresholds `q_♯(c_π, ḡ)` of both ([WL] `eq:recover-step`).  The two
thresholds agree when the two constructions have the same bound `γ_♯`, which
`RGConstruction.IsWLConstruction` leaves free. -/
theorem stepFactor_eq_of_runningCoupling_eq {rg' : RGConstruction G L}
    (h' : rg'.IsWLConstruction PC T P βc 𝔇) {Λstar : ℝ} (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) {K q n : ℕ} [NeZero n] {C : Loop n} {π : Irrep G}
    (hCΛ : C.ChordArcLE Λstar) (hq : rg.constants.qsharp π.repConst gbar ≤ q)
    (hq' : rg'.constants.qsharp π.repConst gbar ≤ q)
    (hrun : rg.runningCoupling K gbar = rg'.runningCoupling K gbar)
    (hC : rg.IsChainLoopAt (tube hg hle) K q n) {j : ℕ}
    (hj : j < K - rg.stoppingIndex gbar q) :
    rg.stepFactor K q gbar j C π = rg'.stepFactor K q gbar j C π := by
  have hs : rg.stoppingIndex = rg'.stoppingIndex :=
    h.stoppingIndex_eq.trans h'.stoppingIndex_eq.symm
  have hx : rg.invSq K gbar = rg'.invSq K gbar := funext fun k ↦ by rw [invSq, invSq, hrun]
  have hC' : rg'.IsChainLoopAt (tube hg hle) K q n := by
    unfold IsChainLoopAt
    rw [← hs]
    exact hC
  refine (h.hasRunRecoveredStepFactorsAt gbar hg hle Λstar hΛ hL K q n C π hCΛ hq hC j hj).trans ?_
  rw [hx]
  exact (h'.hasRunRecoveredStepFactorsAt gbar hg hle Λstar hΛ hL K q n C π hCΛ hq' hC' j
    (hs ▸ hj)).symm

/-- **The running couplings determine the step factors**, for two constructions of [WL] with the
same constants (`stepFactor_eq_of_runningCoupling_eq`): their level thresholds `q_♯(c_π, ḡ)`
agree. -/
theorem stepFactor_eq_of_constants_eq_of_runningCoupling_eq {rg' : RGConstruction G L}
    (h' : rg'.IsWLConstruction PC T P βc 𝔇) (hc : rg.constants = rg'.constants) {Λstar : ℝ}
    (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) {K q n : ℕ} [NeZero n] {C : Loop n}
    {π : Irrep G} (hCΛ : C.ChordArcLE Λstar) (hq : rg.constants.qsharp π.repConst gbar ≤ q)
    (hrun : rg.runningCoupling K gbar = rg'.runningCoupling K gbar)
    (hC : rg.IsChainLoopAt (tube hg hle) K q n) {j : ℕ}
    (hj : j < K - rg.stoppingIndex gbar q) :
    rg.stepFactor K q gbar j C π = rg'.stepFactor K q gbar j C π :=
  h.stepFactor_eq_of_runningCoupling_eq hg hle h' hΛ hL hCΛ hq (hc ▸ hq) hrun hC hj

/-- **The steps of the loops of the theorem have tube settings** ([WL] `lem:infinite-volume`: "`𝕋`
admits the steps up to `K'`"): for a loop of the lattice of the level `q` of the torus of side
`2 L^{m_T + q}`, read on the lattice of the step `j + 1 ≤ K - j_q`, there is a tube setting of the
order `j + 1` on that torus, of side `2 L^{m_T + K - j}` (`ParameterConstants.levelTubeSetting`).
For `m_T + q ≥ 1` the torus admits the step in the sense of [WL], `ℓ ≥ 2 L⁴ M R`
(`TubeSetting.Admits`, `ParameterConstants.admits_levelTubeSetting`); this is the condition under
which [WL] proves it. -/
theorem exists_isStepSetting (K q mT : ℕ) {j : ℕ} (hj : j < K - rg.stoppingIndex gbar q) :
    ∃ S : PC.TubeSetting,
      ParameterConstants.IsStepSetting (tube hg hle) K j (L ^ (K - q - j) * (2 * L ^ (mT + q))) S ∧
        (1 ≤ mT + q → S.Admits) := by
  rw [h.stoppingIndex_eq] at hj
  have hk : j + 1 + PC.stoppingData.stoppingIndex gbar q ≤ K := by omega
  exact ⟨PC.levelTubeSetting hg hle K q mT (j + 1) hk,
    ⟨rfl, rfl, rfl, ParameterConstants.cellNum_levelTubeSetting hk (Nat.le_succ j)⟩,
    ParameterConstants.admits_levelTubeSetting hk⟩

/-- **The loops of the theorem are loops of the chain**: a loop of the lattice of the level `q` of
the torus of side `2 L^{m_T + q}` (the loops of the ensembles of [WL] `thm:main`), read on the
lattice of every step `j + 1 ≤ K - j_q`, lies on a torus of the chain
(`RGConstruction.IsChainLoopAt`, `exists_isStepSetting`).  Hence the step factors of the
construction are the recovered ones (`IsWLConstruction.hasRunRecoveredStepFactorsAt`) on every loop
of the ensembles of `thm:main`, without condition. -/
theorem isChainLoopAt (K q mT : ℕ) : rg.IsChainLoopAt (tube hg hle) K q (2 * L ^ (mT + q)) :=
  fun _ hj ↦ let ⟨S, hS, _⟩ := h.exists_isStepSetting hg hle K q mT hj; ⟨S, hS⟩

omit hg hle

/-- **The constants of the window are those of [WL] `thm:coupling-flow`**: `b = 2 c ln L - δ'`,
`b' = 2 c ln L + δ'` with `0 ≤ δ' ≤ (2/5) c ln L`. -/
theorem hasOneLoopRate : rg.constants.HasOneLoopRate G.oneLoopCoefficient L := by
  obtain ⟨γs, hc⟩ := h.exists_constants_eq
  rw [hc]
  exact PC.toConstructionConstants.hasOneLoopRate_constants h.A_eq γs

/-- **[WL] `thm:coupling-flow` for the construction of [WL]**: the constants of the window are
those of the one-loop coefficient of `G`, and for every `ḡ ∈ (0, γ₀]` and every `K` the running
couplings are positive, `g_K = ḡ`, and they satisfy the window `eq:coupling-window`, which is the
statement that their inverse squares form a history of the tube of the target. -/
theorem couplingFlow : rg.CouplingFlow G.oneLoopCoefficient := by
  refine couplingFlow_of_histories h.hasOneLoopRate fun gbar hg hle K ↦ ?_
  rw [h.γ₀_eq] at hle
  obtain ⟨γs, hc⟩ := h.exists_constants_eq
  refine ⟨_, tube hg hle, rg.invSq K gbar, rfl, ?_, ?_, ?_, h.isHistory gbar hg hle K,
    h.invSq_self hg hle K, fun k hk ↦ h.runningCoupling_eq hg hle hk⟩ <;>
    rw [hc] <;> rfl

end IsWLConstruction

end RGConstruction

/-! ### Constructions of [WL] from the data of the flow -/

namespace FlowData

open ConstructionConstants

variable {L : ℕ} [NeZero L] {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]

/-- **A reduction: the RG construction of step coefficients of a `FlowData` is a construction of
[WL]** if the data are those of [WL], for every bound `γ_♯` of the level threshold: the constants
of `F` are those of `PC`, its coefficients at
zero coupling are those of the setting `P` (whose block size is that of `PC`), the softness of
`PC` is `κ_s = β/30`, its coefficients of the flow are `β_{k+1} + β^c_{k+1}` (`flowCoeff`), `β^c`
and the run data `𝔇` have the properties of the second family and of the run of the construction
for constants `T` of the terms with `E^c_0 γ^{κ₀ - 4} ≤ E₀` (with one `M_c` and one `O` on all the
tube settings, which `PreCouplingConstants.eventually_exists_isWLRun` gives), and on the run of
every target, on
the run data `𝔇` and on the loops and levels of the range of the recovery, the ratios of the
conditional words have the exact factorisation with the coefficients of the step coefficients
`c` ([WL] `thm:flat-part`, `prop:r-flat-part`, `lem:coefficients`).  The window and the flow are
those of `F` (`FlowData.couplingFlow`), and the recovery is
`hasRunRecoveredStepFactorsAt_rgConstructionOfSteps`.
This is the form in which the construction of [WL] is to be exhibited
(`exists_isWLConstruction_of_window`); the hypotheses `hβ` ([WL] `prop:coefficients` for the
coefficients of `F`) and `hD` (`thm:flat-part`) are the content. -/
theorem isWLConstruction_rgConstructionOfSteps {PC : ParameterConstants L}
    {P : ZeroCouplingSetting G L} (F : FlowData G.oneLoopCoefficient L (zeroCouplingCoeff P))
    (hFC : F.toConstructionConstants = PC.toConstructionConstants) (he : P.e = PC.m)
    (hκs : PC.κs = wlCascadeBeta / 30) {T : TermConstants} (hγ : T.Ec PC.γ ≤ T.E₀)
    {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ} {𝔇 : PC.RunFamily G} (hβc : PC.IsCollectedCoeff T βc)
    (hT : 𝔇.HasTermBounds T) (h𝔇 : 𝔇.IsWLRun P) {eMc : ℕ} {O : OldTestsConstants}
    (hO : ∀ S : PC.TubeSetting, (𝔇.runData S).HasPreCouplingNumbers P.K eMc O)
    (hβ : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀) (K : ℕ),
      F.β K gbar = PC.flowCoeff P βc (tube hg hle) K) (γs : StoppingCouplingBound)
    (c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool))
    (hD : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀) (Λstar : ℝ), 2 ≤ Λstar →
      blockingThreshold Λstar ≤ L → ∀ (K q n : ℕ) [NeZero n] (C : Loop n) (π : Irrep G),
      C.ChordArcLE Λstar → (F.rgConstructionOfSteps G γs c).constants.qsharp π.repConst gbar ≤ q →
      (F.rgConstructionOfSteps G γs c).IsChainLoopAt (tube hg hle) K q n →
      ∀ j < K - (F.rgConstructionOfSteps G γs c).stoppingIndex gbar q, ∃ E : LoopFunctional,
        ((𝔇.chainRun (tube hg hle) K (PC.flowCoeff P βc (tube hg hle) K)
          ((F.rgConstructionOfSteps G γs c).invSq K gbar)).wordRatio π j).IsFlatFactorisation L
          (PC.squareUnit (tube hg hle) K (j + 1)) (L ^ (K - q - j) * n)
          (c K gbar (j + 1) π.character).stepMass (c K gbar (j + 1) π.character).stepCorner E ∧
        ((𝔇.chainRun (tube hg hle) K (PC.flowCoeff P βc (tube hg hle) K)
          ((F.rgConstructionOfSteps G γs c).invSq K gbar)).wordRatio π j).IsFlatOnDilations L
          (L ^ (K - q - j) * n)
          (c K gbar (j + 1) π.character).stepMass
          (c K gbar (j + 1) π.character).stepCorner E
          (C.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))) :
    (F.rgConstructionOfSteps G γs c).IsWLConstruction PC T P βc 𝔇 := by
  obtain ⟨FC, A_eq, β, hsum, hcont, habs⟩ := F
  subst hFC
  set F : FlowData G.oneLoopCoefficient L (zeroCouplingCoeff P) :=
    ⟨PC.toConstructionConstants, A_eq, β, hsum, hcont, habs⟩
  have hflow := F.couplingFlow G γs (fun K gbar j χ ↦ (c K gbar j χ).stepMass)
    (fun K gbar j χ ↦ (c K gbar j χ).stepCorner)
  have hcausal : ∀ K gbar, IsCausalCoeff (βc K gbar) := hβc.isCausal
  -- `x_k = g_k⁻²` is the flow of `F` up to the cutoff.
  have hx : ∀ (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ PC.γ₀) (K k : ℕ), k ≤ K →
      (F.rgConstructionOfSteps G γs c).invSq K gbar k = F.invSq K gbar k :=
    fun gbar hg hle K k hk ↦ inv_sqrt_zpow_neg_two ((F.isHistory_invSq hg hle K).pos hk).le
  refine
    { exists_constants_eq := ⟨γs, rfl⟩
      stoppingIndex_eq := rfl
      A_eq := A_eq
      e_eq := he
      κs_eq := hκs
      oneLoopWindow := hsum
      isCollectedCoeff := hβc
      hasTermBounds := hT
      Ec_γ_le_E₀ := hγ
      isWLRun := h𝔇
      exists_hasPreCouplingNumbers := ⟨eMc, O, hO⟩
      runningCoupling_pos := fun gbar hg hle K k hk ↦ ((hflow.2 gbar hg hle K).2 k hk).1
      runningCoupling_self := fun gbar hg hle K ↦ (hflow.2 gbar hg hle K).1
      isHistory := fun gbar hg hle K ↦
        (F.isHistory_invSq hg hle K).congr fun k hk ↦ (hx gbar hg hle K k hk).symm
      invSq_succ := fun gbar hg hle K k hk ↦ ?_
      hasRunRecoveredStepFactorsAt := fun gbar hg hle Λstar hΛ hL K q n _ C π hCΛ hq ↦ ?_ }
  · have hcaus : IsCausalCoeff (F.β K gbar) :=
      hβ gbar hg hle K ▸ ParameterConstants.isCausalCoeff_flowCoeff hcausal _ K
    rw [hx gbar hg hle K (k + 1) hk, hx gbar hg hle K k hk.le, F.invSq_succ hg hle,
      ← hβ gbar hg hle K]
    congr 1
    refine hcaus k _ _ fun j hj ↦ ?_
    rw [flowState_apply_of_le _ _ hj, ← F.invSq_eq hg hle, hx gbar hg hle K j (hj.trans hk.le)]
  · have hL2 : (2 : ℝ) ≤ L := le_trans (by norm_num) ((two_pow_le_blockingThreshold Λstar).trans hL)
    exact F.hasRunRecoveredStepFactorsAt_rgConstructionOfSteps γs c
      (𝔇.chainRun (tube hg hle) K (PC.flowCoeff P βc (tube hg hle) K)
        ((F.rgConstructionOfSteps G γs c).invSq K gbar)) (by exact_mod_cast hL2)
      ((F.rgConstructionOfSteps G γs c).level_le_stoppingIndex gbar q hg hle) C π
      (hD gbar hg hle Λstar hΛ hL K q n C π hCΛ hq)

end FlowData

/-! ### Constructions of [WL] at a setting -/

namespace ZeroCouplingSetting

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]

/-- **A construction of [WL] at the setting `P`** ([WL] `def:construction`), with the data which
`RGConstruction.IsWLConstruction` is relative to: the constants `PC` of the construction after the
choice of `γ` ([WL] `app:constants`, stage 6), the coefficients `β^c` of the second family, the run
data `𝔇` of the tubes (`ParameterConstants.RunFamily`), and an RG construction which is the
construction of [WL] with these data and the constants `T` of the terms; and the witnesses of the
two existential clauses of `IsWLConstruction`: the bound `γ_♯` of its level threshold
(`exists_constants_eq`), which [WL] derives from the constants of the construction and `Λ_*`
(`sec:cauchy-proof`), and the block size `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests` of
its run data (`exists_hasPreCouplingNumbers`), which [WL] fixes before `γ` (`app:constants`, stage
3); and numbers `Hc` of Core `prop:history-regular`(ii) with which its run data have the hypotheses
of the part (ii) (`TubeSetting.HasPlaquetteHistories`), which the Core chooses after `M_c` and `O`,
and so before `γ`.  The estimates along the run are stated for these numbers
(`WLConstruction.levelChainRunSetting`).

The statements about the construction of [WL] are statements about these bundles, not about the
RG construction alone: [WL] reads its estimates off the densities of the run (`thm:densities`,
`thm:stopping-identity`), which are formed with `PC`, `β^c` and `𝔇`. -/
structure WLConstruction (P : ZeroCouplingSetting G L) (T : TermConstants) where
  /-- The constants of the construction after the choice of `γ`. -/
  PC : ParameterConstants L
  /-- The coefficients `β^c_{k+1}` of the second family ([WL] `eq:beta-definition`). -/
  βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ
  /-- The run data of the tubes on every tube setting. -/
  runFamily : PC.RunFamily G
  /-- The RG construction. -/
  rg : RGConstruction G L
  /-- It is the construction of [WL] with these data ([WL] `def:construction`). -/
  isWLConstruction : rg.IsWLConstruction PC T P βc runFamily
  /-- The bound `γ_♯(c)` on the coupling of the stopping scale ([WL] `sec:cauchy-proof`). -/
  γsharp : StoppingCouplingBound
  /-- The level threshold is that of `eq:level-threshold` with the bound `γ_♯`. -/
  constants_eq : rg.constants = (PC.toParameters γsharp).constants
  /-- The block size `M_c = L^{eMc}` of the run data. -/
  eMc : ℕ
  /-- The numbers of `lem:old-tests` of the run data. -/
  O : OldTestsConstants
  /-- The run data have the block size `M_c` and the numbers `O` on every tube setting. -/
  hasPreCouplingNumbers : ∀ S : PC.TubeSetting,
    (runFamily.runData S).HasPreCouplingNumbers P.K eMc O
  /-- The numbers of Core `prop:history-regular`(ii) of the run data. -/
  Hc : HistoryPlaquetteConstants
  /-- On every tube setting, Core `prop:history-regular`(ii) holds with the numbers `Hc` at the
  numbers of the run data, and the run data satisfy its hypotheses with `Hc`. -/
  hasPlaquetteHistories : ∀ S : PC.TubeSetting, S.HasPlaquetteHistories (runFamily.runData S) Hc

namespace WLConstruction

variable {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)

/-- **A construction of [WL] is `Parameters.rgConstruction` of its constants and its bound `γ_♯`**,
with its own running couplings and step coefficients. -/
theorem eq_rgConstruction : w.rg = (w.PC.toParameters w.γsharp).rgConstruction G
    w.rg.runningCoupling w.rg.stepMass w.rg.stepCorner := by
  obtain ⟨PC, βc, 𝔇, ⟨c, g, j, hj, μ, ζ⟩, h, γs, hc, -⟩ := w
  obtain rfl : c = _ := hc
  obtain rfl : j = _ := h.stoppingIndex_eq
  rfl

end WLConstruction

/-- **Constructions of [WL] at the setting `P` for all small `γ > 0`, with one choice of the
constants before `γ`.** Given the constants `T` of the terms and the window constant `C_W`,
choose a single `C` with this `C_W` satisfying `ConstructionExponents.IsStageZero`, a block size
`M_c = L^{eMc}`, numbers `O` of `lem:old-tests` and numbers `Hc` of Core `prop:history-regular`(ii),
and then a bound `γ_♯` on the coupling of the stopping scale. For every small `γ > 0` the coupling
conditions hold, and there is a construction of [WL] at `P` (`ZeroCouplingSetting.WLConstruction`:
coefficients `β^c` of the second family, run data `𝔇` of the tubes and an RG construction of [WL]
with these data, `RGConstruction.IsWLConstruction`) with the constants `C` at `γ`, the bound
`γ_♯`, run data with the numbers `M_c` and `O` and the hypotheses of `prop:history-regular`(ii)
with `Hc`, and the property `Q`.  The property sees the whole construction, so
that it can speak of the densities of its run, not only of the RG construction.

Here `C` comes after `T` and `C_W`, so its exponents and `eM₂` may depend on both.
[WL] `app:constants` fixes the exponents at stage 0 and `M₂ = L^{eM₂}` at stage 3, before `T`
at stage 4. The predicate leaves these dependencies free. [WL] fixes `M_c` at stage 3 and the
numbers of the Core with the constants, before `γ`; the Core chooses the numbers `Hc` of
`prop:history-regular`(ii) after `M_c` and `O`
(`PreCouplingConstants.eventually_hasPlaquetteHistories`), for numbers of `thm:minimiser` beyond
thresholds and `M_c` large, which the settings of `ZeroCouplingSetting.wlRegime` and the choice of
`M_c` provide. The proof of `thm:main` determines `γ_♯` from
the constants of the construction and `Λ_*` (`sec:cauchy-proof`): it is chosen after `C`, `M_c`
and `O`, and before `γ`. The predicate requires the stage 0 inequalities of the chosen `C`, whereas
`RGConstruction.IsWLConstruction` alone does not require them.

Stage 6 of [WL] `app:constants` chooses `C_W`, then the constants `A₀`, `A₁`,
`C^α_0`, `C^α_1` of the thresholds and radii, then `γ` small in terms of everything before it.
Thus `C₉ C_δ E^c_0 γ^{κ₀ - 4}` bounds `|β^c_{k+1}|` with a fixed coefficient and tends to zero
with `γ` ([WL] `prop:coefficients`(i)). As in `FlowConstants`, `C.δ` is a fixed upper bound for
the function `δ'(γ)` of that proposition, valid for all sufficiently small `γ`. -/
def ExistsWLConstruction (P : ZeroCouplingSetting G L) (T : TermConstants) (CW : ℝ)
    (Q : P.WLConstruction T → Prop) : Prop :=
  ∃ (C : PreCouplingConstants L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (γs : StoppingCouplingBound),
    C.CW = CW ∧ C.toConstructionExponents.IsStageZero ∧
    ∀ᶠ γ in 𝓝[>] 0, ∃ hγ : C.IsSmallCoupling γ, ∃ w : P.WLConstruction T,
      w.PC = C.toParameterConstants γ hγ ∧ w.eMc = eMc ∧ w.O = O ∧ w.Hc = Hc ∧ w.γsharp = γs ∧
        Q w

namespace ExistsWLConstruction

variable {P : ZeroCouplingSetting G L} {T : TermConstants} {CW : ℝ}
  {Q Q' : P.WLConstruction T → Prop}

/-- A property of the constructions of [WL] at `P` which follows from `Q` for them. -/
theorem mono (h : P.ExistsWLConstruction T CW Q) (hQ : ∀ w, Q w → Q' w) :
    P.ExistsWLConstruction T CW Q' := by
  obtain ⟨C, eMc, O, Hc, γs, hCW, hstage, hC⟩ := h
  refine ⟨C, eMc, O, Hc, γs, hCW, hstage, ?_⟩
  filter_upwards [hC] with γ ⟨hγ, w, hw, hM, hO, hHc, hγs, hQw⟩
  exact ⟨hγ, w, hw, hM, hO, hHc, hγs, hQ w hQw⟩

/-- The construction at one `γ`, forgetting the window constant and stage 0 bounds. -/
theorem exists_wlConstruction (h : P.ExistsWLConstruction T CW Q) :
    ∃ w : P.WLConstruction T, Q w :=
  let ⟨_, _, _, _, _, _, _, hC⟩ := h
  let ⟨_, _, w, _, _, _, _, _, hQ⟩ := hC.exists
  ⟨w, hQ⟩

end ExistsWLConstruction

end ZeroCouplingSetting

/-! ### The existence of the construction -/

/-- **The construction of [WL] exists, for every constant of the one-loop window**
(`def:construction`): for a simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)`, at the
settings `P` of the construction (`ZeroCouplingSetting.wlRegime`: the numbers of `thm:minimiser` of
`P` beyond thresholds and the block size large after them, [WL] Appendix A) and for every
`C_W ≥ 0` with which the coefficients at zero coupling of `P` have the one-loop window
(`thm:one-loop-window`), there is one choice of `C` with this `C_W` and the stage 0 inequalities,
of `M_c`, `O` and the numbers `Hc` of Core `prop:history-regular`(ii), and of a bound `γ_♯`, for
all small `γ` ([WL] `app:constants`, stages 0, 3 and 6).
The constants `T` of the terms are fixed before `C_W` at stage 4. For every small `γ` there are
coefficients `β^c` of the second family, run data `𝔇` of the tubes and an RG construction of [WL]
with these data (`RGConstruction.IsWLConstruction`,
`ZeroCouplingSetting.ExistsWLConstruction` with no further property).

It is implied by the RG leaf `exists_isWLConstruction_stoppingTermEstimates_of_window`, which
asserts the same construction with its estimates; it is kept as the first half of that statement,
the existence, whose proof is separate from that of the estimates (the leaf cannot yet be split into
the two, see `Proof/Construction.lean`, "Why there is one remaining statement and not two").

The settings are those of `wlRegime`, not of `ZeroCouplingSetting.regime`: the construction forces
the layer condition `L³ (R₂ + 1) M₁ ≤ M` on `P` (`RGConstruction.IsWLConstruction.layerCondition`),
which fails at some setting of every set of `regime`
(`ZeroCouplingSetting.frequently_not_layerCondition_regime`).  The proof is to exhibit the
construction as `FlowData.isWLConstruction_rgConstructionOfSteps`: a `FlowData` whose coefficients
are `β_{k+1} + β^c_{k+1}` ([WL] `prop:coefficients` for them: continuity on the histories and
`|β_{k+1} + β^c_{k+1} - b_{k+1}| ≤ δ'`), run data of the construction
(`PreCouplingConstants.eventually_exists_isWLRun`, for every small `γ` and the constants chosen
before it by `ZeroCouplingSetting.eventually_exists_fitsStepConstants`, which have to satisfy
`0 < p₀` and `Mmin b ≤ L ^ m` as well; their numbers `M_c` and `Q.O` on all the tube settings,
chosen before `γ`, are those of `ExistsWLConstruction`, with the rate of `Q.O` at most the rate `δ₂`
of `thm:background-field`, which is chosen after the numbers of `thm:minimiser` of `P`
(`ZeroCouplingSetting.exists_eventually_of_orbitRegime_exists_mem`); the numbers `Hc`
of `prop:history-regular`(ii) are chosen after them, `P` being in `wlRegime` and `M_c` large, and
the run data have the hypotheses of the part (ii) for small `γ`,
`PreCouplingConstants.eventually_hasPlaquetteHistories`), and step coefficients with which the
ratios of the words of the runs factorise ([WL] `thm:flat-part`, `prop:r-flat-part`,
`lem:coefficients`). -/
theorem exists_isWLConstruction_of_window (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L]
    (hΛ : 2 ≤ Λstar) (hOdd : Odd L) (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∃ T : TermConstants, ∀ CW : ℝ, 0 ≤ CW →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW) →
      P.ExistsWLConstruction T CW fun _ ↦ True := by
  -- The construction is to be exhibited in this form, with the run data of the construction.
  have _ := @FlowData.isWLConstruction_rgConstructionOfSteps
  have := hsimple.neZero
  have hL₂₈ : 28 ≤ L := by
    have h := (two_pow_le_blockingThreshold Λstar).trans hL
    exact_mod_cast (show (28 : ℝ) ≤ L by linarith)
  -- The rate `δ₂` of `thm:background-field` and a threshold `e₀` of the block size `M_c` are
  -- chosen after the numbers of `thm:minimiser` of `P`, as functions of them: beyond `e₀`, the
  -- numbers `Hc` of `prop:history-regular`(ii) exist for the numbers `Q` of a step whose rate is at
  -- most `δ₂` (`PreCouplingConstants.eventually_hasPlaquetteHistories`).
  obtain ⟨δe, hδe, hHc⟩ := ZeroCouplingSetting.exists_eventually_of_orbitRegime_exists_mem
    (s := Set.Ioi (0 : ℝ) ×ˢ Set.univ) (Q := fun r hr K (δe : ℝ × ℕ) ↦ ∀ eMc ≥ δe.2,
      ∃ aCirc : ℝ, 0 < aCirc ∧ ∀ Q, K.IsStepConstants hr G.lieInput_of_compactSpace eMc Q →
        Q.O.δ₂ ≤ δe.1 → ∃ Hc : HistoryPlaquetteConstants, Hc.aCirc = aCirc ∧
          ∀ C : PreCouplingConstants L, C.FitsStepConstants eMc Q →
            ∀ M₀ aStar : ℝ, 0 < aStar → aStar ≤ aCirc →
              C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
                S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Q.O →
                  𝔇.c.HasOperationNumbers M₀ aStar → S.HasPlaquetteHistories 𝔇 Hc)
    ⟨(1, 0), Set.mk_mem_prod (Set.mem_Ioi.2 one_pos) trivial⟩ fun _ hr ↦
      (PreCouplingConstants.eventually_hasPlaquetteHistories hr G.lieInput_of_compactSpace
        hL₂₈).mono fun _ ⟨δ, hδ, hK⟩ ↦
          let ⟨e, he⟩ := Filter.eventually_atTop.1 hK
          ⟨(δ, e), Set.mk_mem_prod hδ trivial, he⟩
  have _ := hHc
  -- The constants are chosen before `γ`, with `M_c ≥ e₀` and the numbers `Q` of a step below the
  -- rate `δ₂`, and the run data exist for every small `γ`.
  have _ := fun (f : (Σ r, MinimiserConstants G r L) → ℕ) f₂ f₃ ↦
    ZeroCouplingSetting.eventually_exists_fitsStepConstants G hsimple L (fun σ ↦ max (f σ) (δe σ).2)
      (fun σ ↦ (δe σ).1) (fun σ ↦ (hδe σ).1) f₂ f₃
  have _ := @PreCouplingConstants.eventually_exists_toParameterConstants
  -- The numbers of the box, those of `prop:history-regular` and the thresholds of the densities of
  -- the boxes exist beyond one function of the numbers of `thm:minimiser` of `P`, and the block
  -- size `M_c` of the first of these results is chosen beyond it.
  have _ := ZeroCouplingSetting.exists_eventually_runConstants G L
  have _ := @PreCouplingConstants.eventually_exists_isWLRun
  -- The numbers `Hc` of `prop:history-regular`(ii) are chosen after `M_c` and `O`, before `γ`, for
  -- `P.K` in the orbit regime and `M_c` large, and the run data have the hypotheses of the part
  -- (ii) with them for small `γ` (`WLConstruction.hasPlaquetteHistories`), from the choice of `δ₂`.
  -- At the pinned smallness `s = c₉ M^{-10}` of the run data of the construction, the box measures
  -- are Borel: the clause `isBoxWeightMeasurable` of the hypotheses of `lem:r-integrals`
  -- (`TubeSetting.HasRIntegralsSteps`, ledger #675).
  have _ := @RunData.HasCoreNumbers.isBoxWeightMeasurable
  -- The clause `𝒩^r_X ≠ 0` of the same hypotheses is `prop:box-denominator`, here with the density
  -- `eq:box-density` of the laws of the boxes, for the constants of the construction (ledger #818).
  have _ := @exists_box_density
  have _ := @ZeroCouplingSetting.exists_eventually_of_orbitRegime
  -- The condition `E^c_0 γ^{κ₀ - 4} ≤ E₀` of the constants of the terms holds for small `γ`.
  have _ := @TermConstants.eventually_Ec_le_E₀
  -- The coefficients are continuous on the histories (`IsWLConstruction`; `prop:coefficients`(ii),
  -- Core `prop:coupling-continuity` and `thm:small-field-step`(v)): the activities of a step are
  -- continuous in the parameter of its data, by `lem:activity-parameters`(ii), at the background
  -- and at the quadruples of the case (b), and with a mean.
  have _ := @IsActivitySetting.tendstoUniformlyOn_restrictParamTerm.{0, 0, 0, 0}
  have _ := @IsActivitySetting.continuousAt_activity_restrictParamTerm.{0, 0, 0, 0}
  have _ := @IsActivitySetting.continuousAt_activity_activityRestrict_restrictParamTerm.{0, 0, 0, 0}
  have _ := @IsActivitySetting.continuousAt_activity_paramTerm.{0, 0, 0, 0, 0, 0, 0, 0, 0}
  -- The terms with any factor of the cut-offs are, too, by the last statement of
  -- `lem:activity-term`.
  have _ := @IsActivitySetting.tendstoUniformlyOn_factorParamTerm.{0, 0, 0, 0, 0, 0, 0, 0, 0}
  -- The first summand of `FlowData.continuousOn_β` in [WL] `prop:coefficients`(ii) is defined
  -- by `eq:beta-definition`, with `eq:beta-split` as its decomposition. Stage 0 gives `1/2 < p₀`.
  filter_upwards [(ZeroCouplingSetting.eventually_continuousOn_historyStepBeta hsimple).filter_mono
    (ZeroCouplingSetting.wlRegime_le_regime G L)] with P hβ
  have _ := fun (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero) ↦
    hβ C (lt_trans (by norm_num : (1 : ℝ) / 2 < 37 / 2) hC.thirtySeven_div_two_lt_p₀)
  -- The densities `ϱ^h_n` of the histories are densities (Core `thm:inductive`, [WL]
  -- `thm:densities`), from the step (`thm:step-density`) and the `𝐑`-operation
  -- (`thm:r-operation`), both propositions on the constants of the construction, still to be
  -- proved for the Core's step (ledger #920), for run data in the setting of the
  -- construction and coefficients `β_{j+1}(h)` which are coefficients of the first families of the
  -- steps ([WL] `prop:coefficients`); the second coefficients are read off the second families.
  have _ := @ParameterConstants.TubeSetting.isDensity_historyDensity
  have _ := @ParameterConstants.TubeSetting.IsRunData.isConstructionSetting
  have _ := @ParameterConstants.RunFamily.HasTermBounds.isConstructionConstants
  have _ := @ZeroCouplingSetting.exists_hasFirstFamilyCoefficients_historyStepBeta
  have _ := @ParameterConstants.TubeSetting.HasFirstFamilyCoefficients.mono
  -- [WL] `eq:beta-definition` along the covers of a torus: a coefficient of the families of every
  -- cover is their limit and is unique; for the first family, the limit of the coefficients of the
  -- step functionals.  Bounds on every cover pass to it: with the families of the second family
  -- of the steps, the bound `|β^c_{k+1}| ≤ C₉ C_δ E^c_{k+1}` of `IsCollectedCoeff.abs_le`.
  have _ := @ParameterConstants.TubeSetting.tendsto_familyCoeff_cover
  have _ := @ParameterConstants.TubeSetting.eq_of_isRefCoeff_cover
  have _ := @ParameterConstants.TubeSetting.abs_le_of_isRefCoeff_cover_of_isPolarisationConstants
  have _ := @ParameterConstants.TubeSetting.HasFirstFamilyCoefficients.eq_of_cover
  -- The coefficients of families of the covers given by regular terms which agree on the small
  -- domains converge, and the limit is a coefficient of every cover (Core
  -- `cor:infinite-volume-coefficient`, [WL] `lem:infinite-volume`(iii); in the regime, with no
  -- condition on the block size); the totals of both families of a step are real up to constants,
  -- as it asks.
  have _ := @ZeroCouplingSetting.eventually_exists_familyCoeff_isRefCoeff_cover
  have _ := @Density.IsStepFamilies.exists_familyTotal_second_eq
  sorry

/-- **The construction of [WL] exists** (`def:construction`): for a simple group, every
`Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)`, at every setting `P` of the construction
(`ZeroCouplingSetting.wlRegime`) there are constants `T` of the terms and `PC` of the
construction, coefficients `β^c` of the second family, run data `𝔇` of the tubes and an RG
construction which is the construction of [WL] with these data.  The constant `C_W` of `PC` is
one of the one-loop window of `P` (`IsWLConstruction.oneLoopWindow`), which exists in the regime
([WL] `thm:one-loop-window`, `exists_abs_sum_zeroCouplingCoeff_sub_le`).  There are such settings
(`ZeroCouplingSetting.wlRegime_neBot`). -/
theorem exists_isWLConstruction (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L]
    (hΛ : 2 ≤ Λstar) (hOdd : Odd L) (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L,
      ∃ (T : TermConstants) (PC : ParameterConstants L) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ)
        (𝔇 : PC.RunFamily G) (rg : RGConstruction G L), rg.IsWLConstruction PC T P βc 𝔇 := by
  have := hsimple.neZero
  filter_upwards [(exists_abs_sum_zeroCouplingCoeff_sub_le hsimple).filter_mono
      (ZeroCouplingSetting.wlRegime_le_regime G L),
    exists_isWLConstruction_of_window G hsimple Λstar L hΛ hOdd hL] with P ⟨CW, hCW, hwin⟩ ⟨T, h⟩
  obtain ⟨w, -⟩ := (h CW hCW hwin).exists_wlConstruction
  exact ⟨T, w.PC, w.βc, w.runFamily, w.rg, w.isWLConstruction⟩

end WilsonLoop

end CoreLean
