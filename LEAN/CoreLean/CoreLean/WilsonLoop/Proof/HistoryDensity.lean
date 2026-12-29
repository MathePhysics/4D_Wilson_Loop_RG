module

public import CoreLean.WilsonLoop.Proof.ConstructionSystem
public import CoreLean.WilsonLoop.Proof.RunData

/-!
# The densities of a history, the numerator and its carried loops — [WL] `def:construction`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) runs the construction of the
Core for the system of parameters of a tube and a history `h = (x₀, …, x_k)` of it
(`def:construction`, `prop:construction-admissible`, "Histories which are not flows"):

`ϱ^h_0 = e^{−x₀ A}`,  `ϱ^h_{j+1} = 𝐑 F_{j+1} T ϱ^h_j`,

with the step `T` of the Core, the factor `F_{j+1}` of `eq:history-factor` with the coefficient
`c_{j+1}(h) = x_j − x_{j+1} − β_{j+1}(h) − β^c_{j+1}(h)`, and the `𝐑`-operation of the order
`j + 1`, the mean `𝔼_r` over the orientations (Core `def:r-operation`, `eq:joint-operation`).  The
numerator `N_k` of `eq:numerator-integral` is formed by the same operations from `N₀ = W_𝒞 ϱ₀`; its
form is "that of `ϱ_k` with one more factor in each term" (`sec:two-integrals`).

The run of these operations on a cube system with given data is `RunData.run`
(`Proof/RunData.lean`).  This file defines the densities of a history of a tube (`historyDensity`),
the factor which the operations carry from `W_𝒞` (`carriedLoop`) and the numerator
(`numeratorDensity`), and states their defining identity `N_{n+1} = 𝐑 F T N_n`
(`complexIntegral_numeratorDensity_succ`); that `∫ N_n = ∫ W_𝒞 ϱ₀` along a flow is
`Proof/NumeratorIntegral.lean`.

## Main definitions

* `ParameterConstants.TubeSetting.IsRunData`: the data of a run are the parameters of the tube
  ([WL] `def:tube-parameters`, `def:depth`).
* `historyCoeff`, `historyDensity`, `historyForm`, `historyMarks`, `carriedLoop`,
  `numeratorDensity`: `c_{j+1}(h)`, `ϱ^h_n`, the component forms and the marks of its terms, the
  carried loop and `N_n` for a history `h` of a tube.

## Main statements

* `ParameterConstants.TubeSetting.isRunData_runData`,
  `ParameterConstants.TubeSetting.exists_isRunData`: the parameters of the tube can be the data of
  a run, with any other data (`ParameterConstants.TubeSetting.runData`).
* `historyDensity_zero`, `historyDensity_succ`: `ϱ^h_0 = e^{−x₀ A}` and
  `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`; `fresh_historyDensity_of_isFlow`: for a flow the factor is one;
  `isPositive_historyDensity`: `ϱ^h_n` is positive.
* `stateLocal_historyForm`, `componentLocal_historyForm`: the state of the terms of `ϱ^h_n` is
  local in the forms which the run carries, on the fibres (ledger #877) and component by component.
* `exists_isConstruction_historyDensity`: the step data of the construction exist along the run.
* `mulFactor_step_numeratorDensity`, `complexIntegral_numeratorDensity_succ`: **[WL]
  `eq:carried-step` with the operation**, `N_{n+1} = 𝐑 F_{n+1} T N_n` as complex measures.

## Implementation notes

* **The coefficients.**  `β_{j+1}(h) + β^c_{j+1}(h)` enter as an argument `β : ℕ → (ℕ → ℝ) → ℝ`
  (`β j x` the sum of the coefficients of the step `j + 1` of the history `x`); the construction
  sets it to `historyStepBeta + β^c` (`Core/StepBeta.lean`), and every statement here holds for
  every `β`.
* **What is pinned and what is still free.**  The cube system, the couplings `g_j = x_j^{-1/2}` and
  `ϱ₀` are those of the tube and the history; the thresholds `ε_j`, `ϑ_j`, the radii, the softness,
  the depth `N_j`, the thresholds `δ'_j` of the operation, the constants
  `δ̄_j = 2^{7+r} L² (log ĝ_j⁻²)^{r_F} ε_j` of `prop:history-regular` (Core `lem:cascade-factor`),
  the numbers `O` (numbers of `lem:old-tests` for the constants) and `K_m ≥ 1` are pinned by
  `IsRunData`; the step data are
  chosen among those of the construction with these `O` and `K_m`
  (`Density.StepData.IsConstruction`: coupling `g_n`, supports `Label.stepSupport`,
  `ε̂ = max {ε_n, δ̄_n}`, the component forms which the run carries, `RunData.runForm`); the
  coupling `g` of the stages of the operation is that of the density.  Still free, each a debt: the
  other numbers of the constants (`thm:minimiser`, the bounds of the families), the transport rule
  `𝔱` of the constants (ledger #117), the range `r_m` of the mean ([WL] `def:construction`, Core
  `prop:inner-background`), the width and `a_⋆` of the operation, the value
  `K_m = max {1, 8 √N B₇² N_δ², 8 C_W}` (awaiting `B₇`, `δ₃`, `C_W`, ledger #1991), the
  integrals over the old fields among those of the construction
  (`Density.constructionROperationData`), and the coefficients `β`.
  `M₀` and the constant `β = 3/80` of the cascade are pinned for the run data
  of the construction, and the smallness `s = c₉ M^{-10}` of the box measures for an admissible
  `c₉`, which pins `0 < s ≤ c_max M^{-10}` only (`RunData.HasCoreNumbers`,
  `Proof/RunNumbers.lean`; ledger #675).
* **No step data.**  The run is defined for every history (`Proof/RunData.lean`); along the run of a
  history of the tube there are step data (`exists_isConstruction_historyDensity`), and every term
  has integrals over the old fields (`hasROperationData_historyDensity`,
  `Proof/OperationData.lean`).
* **The numerator.**  Its terms are those of `ϱ^h_n` times the carried loop, as in [WL]
  (`N_k = Σ χ_k(Ω_k) 𝐓_k[𝒲_k exp A_k]`).  The carried loop of the order `n + 1` is the factor
  `⟨F⟩` which the step carries (`Density.stepFactor`, the quotient of the new term of the term
  with the factor by the new term), then its mean over the old fields which the operation
  integrates out (`Density.rCoreMeanFactorOn`).  That this is `𝐑 F T N_n` is
  `complexIntegral_numeratorDensity_succ`, by `CoreTerm.StepFactorHyp.newStepIntegrandMul_eq_zero`.
  `N_n` is defined for every history; [WL]
  forms it along the flow, where `∫ N_n = ∫ W_𝒞 ϱ₀`.
* **The carried loop is not yet the dressed loop.**  That `carriedLoop` has the form
  `eq:dressed-loop` of [WL] `def:dressed-loop` (`IsDressedLoop`) is [WL] `thm:inductive-step`.

## References

* [WL] `def:construction`, `eq:history-factor`, `eq:history-coupling`, `thm:densities`,
  `prop:construction-admissible`, `sec:two-integrals`, `eq:two-integrals`, `eq:numerator-integral`,
  `def:dressed-loop`, `prop:step-identity`, `eq:carried-step`, `thm:stopping-identity`.
* Core, `thm:inductive`, `thm:step-density`, `lem:step-term`, `lem:old-tests`, `def:r-operation`,
  `eq:joint-operation`, `lem:r-integrals`.
* Supplement, `S-prop:ensemble-operation`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The densities of a history of a tube -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- **The run data are those of the tube** ([WL] `def:construction`, `def:tube-parameters`,
`def:depth`, `prop:construction-admissible`): the thresholds `ε_j = A₀ ĝ_j (log ĝ_j⁻²)^{p₀}` and
`ϑ_j = (A₁/A₀) ε_j`, the radii `α_{0,j}`, `α_{1,j}` and the softness `κ_s` of the constants are
those of the system of parameters of the tube (`parameterSystem`), the operation of the order `j`
has the depth `N_j` (`CubeSystem.depth`, [WL] `def:depth` by `depth_cubeSystem`) and the
thresholds `δ'_i = A₁ ĝ_i (log ĝ_i⁻²)^{p₁}` ([WL] `def:tube-parameters`(iii)), the constants
`δ̄_j` of `prop:history-regular` are `2^{7+r} L² (log ĝ_j⁻²)^{r_F} ε_j` (Core `lem:cascade-factor`,
`AdmissibleConstants.cascadeThreshold`, with which the Core states `prop:history-regular`), the
numbers `O` are numbers of `lem:old-tests` for the constants (Core `lem:old-tests`), and
`K_m ≥ 1` (Core `def:step-regions`(vi); its value `max {1, 8 √N B₇² N_δ², 8 C_W}` awaits `B₇`, `δ₃`,
`C_W`, ledger #1991).  The other data are free (see the module docstring); `exists_isRunData` shows
the conditions consistent. -/
structure IsRunData (𝔇 : RunData S.cubeSystem G) : Prop where
  ε_eq : ∀ j, 𝔇.c.ε j = ENNReal.ofReal (couplingThreshold PC.A₀ PC.p₀ (S.ref j))
  ϑ_eq : ∀ j, 𝔇.c.ϑ j = ENNReal.ofReal (PC.A₁ / PC.A₀ * couplingThreshold PC.A₀ PC.p₀ (S.ref j))
  κs_eq : 𝔇.c.κs = PC.κs
  α₀_eq : ∀ j, 𝔇.c.α₀ j = couplingThreshold PC.Cα₀ PC.q₀ (S.ref j)
  α₁_eq : ∀ j, 𝔇.c.α₁ j = couplingThreshold PC.Cα₁ PC.q₁ (S.ref j)
  depth_eq : ∀ j, (𝔇.op j).depth = S.cubeSystem.depth PC.admissibleConstants S.ref j
  δ'_eq : ∀ j, (𝔇.op j).δ' = PC.admissibleConstants.opThreshold S.ref
  δ_eq : ∀ j, 𝔇.δ j = PC.admissibleConstants.cascadeThreshold L S.ref j
  isOldTestsConstants : 𝔇.c.minimiser.IsOldTestsConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc 𝔇.O
  one_le_Km : 1 ≤ 𝔇.Km

/-- **Run data of a tube from constants of the densities** `c₀`, numbers `O` of `lem:old-tests`, the
factor `K_m` and `L ≥ 28`: the thresholds `ε_j`, `ϑ_j`, the radii `α_{0,j}`, `α_{1,j}` and the
softness `κ_s` of `c₀`, and the depth and the thresholds `δ'_i` of its operations, are replaced by
the parameters of the tube, and the constants `δ̄_j` are those of the tube.  The other data are
those of `c₀`, among them the width, `β`, `M₀` and `a_⋆` of the operations and the number `s` of the
box backgrounds.  The conditions `TubeSetting.IsRunData` hold if `O` are numbers of the lemma for
`c₀` and `K_m ≥ 1` (`isRunData_runData`). -/
@[simps]
def runData (c₀ : DensityConstants S.cubeSystem G) (O : OldTestsConstants) (Km : ℝ≥0∞)
    (hL : 28 ≤ L) : RunData S.cubeSystem G where
  c := { c₀ with
    ε := fun j ↦ ENNReal.ofReal (couplingThreshold PC.A₀ PC.p₀ (S.ref j))
    ϑ := fun j ↦ ENNReal.ofReal (PC.A₁ / PC.A₀ * couplingThreshold PC.A₀ PC.p₀ (S.ref j))
    κs := PC.κs
    α₀ := fun j ↦ couplingThreshold PC.Cα₀ PC.q₀ (S.ref j)
    α₁ := fun j ↦ couplingThreshold PC.Cα₁ PC.q₁ (S.ref j)
    op := fun j ↦ { c₀.op j with
      depth := S.cubeSystem.depth PC.admissibleConstants S.ref j
      one_le_depth := le_trans (Nat.le_add_left 1 _) CubeSystem.depthStart_succ_le_depth
      δ' := PC.admissibleConstants.opThreshold S.ref
      δ'_pos := fun i ↦ S.couplingThreshold_ref_pos PC.A₁_pos _ i } }
  δ := PC.admissibleConstants.cascadeThreshold L S.ref
  O := O
  Km := Km
  hL := hL

/-- The run data `runData` are run data of the tube. -/
theorem isRunData_runData (c₀ : DensityConstants S.cubeSystem G) {O : OldTestsConstants}
    (hO : c₀.minimiser.IsOldTestsConstants c₀.hr c₀.hG c₀.eMc O) {Km : ℝ≥0∞} (hKm : 1 ≤ Km)
    (hL : 28 ≤ L) : S.IsRunData (S.runData c₀ O Km hL) where
  ε_eq _ := rfl
  ϑ_eq _ := rfl
  κs_eq := rfl
  α₀_eq _ := rfl
  α₁_eq _ := rfl
  depth_eq _ := rfl
  δ'_eq _ := rfl
  δ_eq _ := rfl
  isOldTestsConstants := hO
  one_le_Km := hKm

/-- **The run data of a tube exist** (non-vacuity of `IsRunData`): any constants of the densities
with numbers `O` of `lem:old-tests` (`MinimiserConstants.IsMinimalOrbit.exists_isOldTestsConstants`)
can be modified to the parameters of the tube (`runData`), the depth `N_j ≥ 1` and the thresholds
`δ'_j > 0` being admissible data of the operation. -/
theorem exists_isRunData (c₀ : DensityConstants S.cubeSystem G) {O : OldTestsConstants}
    (hO : c₀.minimiser.IsOldTestsConstants c₀.hr c₀.hG c₀.eMc O) (hL : 28 ≤ L) :
    ∃ 𝔇 : RunData S.cubeSystem G, S.IsRunData 𝔇 :=
  ⟨_, S.isRunData_runData c₀ hO le_rfl hL⟩

/-- **The coefficient `c_{j+1}(h)` of the factor of the step `j + 1`** ([WL] `eq:history-factor`):
`x_j − x_{j+1} − β_{j+1}(h) − β^c_{j+1}(h)`, with `β j x` the sum of the coefficients of the two
families of the step `j + 1` of the history `x` (the construction takes `historyStepBeta + β^c`). -/
def historyCoeff (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  x j - x (j + 1) - β j x

/-- **The coefficient vanishes exactly at the steps of a flow** ([WL] `def:construction`:
`x_{j+1} = x_j − β_{j+1} − β^c_{j+1}`). -/
theorem historyCoeff_eq_zero_iff (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (j : ℕ) :
    historyCoeff β x j = 0 ↔ x (j + 1) = x j - β j x := by
  rw [historyCoeff]
  constructor <;> intro h <;> linarith

variable (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The densities `ϱ^h_n` of a history `h = (x₀, …, x_k)` of the tube** ([WL] `def:construction`,
"Histories which are not flows", `thm:densities`): the run of the construction (`RunData.run`) on
the cubes of the tube, from `ϱ₀ = e^{−x₀ A}` with the couplings `g_j = x_j^{-1/2}` of the system of
parameters of the history (`Density.initial`, `parameterSystem`), with the factors of the
coefficients `x_j − x_{j+1} − β_{j+1}(h) − β^c_{j+1}(h)` (`historyCoeff`), for `n ≤ k`.  For a flow
these are the densities of the construction started at `g₀ = x₀^{-1/2}`
(`fresh_historyDensity_of_isFlow`).  The component forms of its terms are `historyForm`. -/
def historyDensity (n : ℕ) (hn : n ≤ S.k) : Density S.cubeSystem G n :=
  𝔇.run (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n hn

/-- **The component forms of the terms of `ϱ^h_n`** (Core, `def:density`(iv), `def:step-operation`,
`def:r-operation`; [WL] `def:construction`), made by the operations of the construction
(`RunData.runForm`) from that of the term of `ϱ₀` (`Density.initialForm`).  The steps and the
operations of the run are formed with them. -/
def historyForm (n : ℕ) (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).ComponentForm :=
  𝔇.runForm (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n hn i

/-- **The marks of the terms of `ϱ^h_n`** (Core, `def:local-density`; `RunData.runMarks`), from
which the operations of the run read the condition (iv) of `def:treated-components`. -/
def historyMarks (n : ℕ) (hn : n ≤ S.k) : (S.historyDensity 𝔇 β x n hn).TermMarks hn :=
  𝔇.runMarks (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n hn

/-- **The components of the terms of `F_{n+1} T ϱ^h_n` on which the operation acts** (Core,
`def:treated-components`; `RunData.oldComponents`). -/
abbrev historyOldComponents (n : ℕ) (h : n + 1 ≤ S.k) :=
  𝔇.oldComponents (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
    (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n)

/-- `ϱ^h_0 = e^{−x₀ A}` with the couplings of the history. -/
@[simp]
theorem historyDensity_zero (h : 0 ≤ S.k) :
    S.historyDensity 𝔇 β x 0 h = Density.initial (S.parameterSystem x).coupling :=
  rfl

/-- **`ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`** ([WL] `def:construction`, `eq:history-factor`). -/
theorem historyDensity_succ (n : ℕ) (h : n + 1 ≤ S.k) :
    S.historyDensity 𝔇 β x (n + 1) h =
      𝔇.next (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
        (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n) :=
  rfl

/-- The component form of the term of `ϱ^h_0 = ϱ₀`. -/
theorem historyForm_zero (h : 0 ≤ S.k) :
    S.historyForm 𝔇 β x 0 h = Density.initialForm (S.parameterSystem x).coupling :=
  rfl

/-- **The component forms of the terms of `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`** are made from those of
`ϱ^h_n` by the step, the factor and the operation (`RunData.nextForm`). -/
theorem historyForm_succ (n : ℕ) (h : n + 1 ≤ S.k) :
    S.historyForm 𝔇 β x (n + 1) h =
      𝔇.nextForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
        (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n) :=
  rfl

/-- **For a flow the factor is one** ([WL], after `eq:history-factor`: "If `h` is a flow, the
factor is one at every step and `ϱ^h_j` is the density of the construction"): the fresh density
`F_{n+1} T ϱ^h_n` is `T ϱ^h_n`, so that `ϱ^h_{n+1} = 𝐑 T ϱ^h_n` (`historyDensity_succ`,
`RunData.next`). -/
theorem fresh_historyDensity_of_isFlow (n : ℕ) (h : n + 1 ≤ S.k)
    (hx : x (n + 1) = x n - β n x) :
    𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h (historyCoeff β x n) =
      (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)).stepOpt
        (𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h) := by
  rw [(historyCoeff_eq_zero_iff β x n).2 hx]
  exact 𝔇.fresh_zero _ h

/-- **The couplings of `ϱ^h_n` are `g_j = x_j^{-1/2}`** ([WL] `def:construction`). -/
@[simp]
theorem coupling_historyDensity (n : ℕ) (hn : n ≤ S.k) :
    (S.historyDensity 𝔇 β x n hn).couplings.coupling = (S.parameterSystem x).coupling :=
  congrArg DensityCouplings.coupling (RunData.couplings_run _ _ _ n hn)

/-- **The densities `ϱ^h_n` are positive** (Core, `thm:inductive`(i); [WL], the proof of
`thm:stopping-identity`: "every term of the construction is positive"): `ϱ₀` is
(`Density.isPositive_initial`), and so are the operations (`RunData.isPositive_run`). -/
theorem isPositive_historyDensity (n : ℕ) (hn : n ≤ S.k) :
    (S.historyDensity 𝔇 β x n hn).toDensityExpansion.IsPositive :=
  𝔇.isPositive_run _ _ (Density.isPositive_initial _) n hn

/-- **The terms of the densities `ϱ^h_n` have averaged data** (Core, `lem:step-term`,
`thm:r-operation`(i)): the term of `ϱ₀` has (`Density.hasAveragedData_initial`), and the steps and
the operations keep them (`RunData.hasAveragedData_run`). -/
theorem hasAveragedData_historyDensity (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).HasAveragedData 𝔇.c.cubeTest.hr :=
  𝔇.hasAveragedData_run _ _ (Density.hasAveragedData_initial _ _) n hn i

/-- **The densities of the components of the terms of `ϱ^h_n` are bounded**: those of `ϱ₀` and of
the later terms are `1` (`RunData.hasBoundedWeight_runForm`). -/
theorem hasBoundedWeight_historyForm (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) : (S.historyForm 𝔇 β x n hn i).HasBoundedWeight :=
  𝔇.hasBoundedWeight_runForm _ _ (Density.hasBoundedWeight_initialForm _) n hn i

/-- **The state of the terms of `ϱ^h_n` is local on the fibres** (Core `def:density`(iv), the proof
of `lem:step-term`, "The integrand as a function of `V_n`": off the Haar block the state reads the
fields of the components only, `DensityTerm.ComponentForm.StateLocal`; the Core takes it tacitly for
the terms of a density, ledger #877): `RunData.stateLocal_runForm`. -/
theorem stateLocal_historyForm (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) : (S.historyForm 𝔇 β x n hn i).StateLocal :=
  𝔇.stateLocal_runForm _ _ (Density.stateLocal_initialForm _) n hn i

/-- **The state of the terms of `ϱ^h_n` is local component by component** (Core `def:density`(iv),
the remark after `def:preparatory-tests`; `DensityTerm.ComponentForm.ComponentLocal`):
`RunData.componentLocal_runForm`. -/
theorem componentLocal_historyForm (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) : (S.historyForm 𝔇 β x n hn i).ComponentLocal :=
  𝔇.componentLocal_runForm _ _ (Density.componentLocal_initialForm _) n hn i

/-- **The step data of the construction exist along the run of a history** (Core,
`thm:inductive`, `lem:step-term`; [WL] `prop:construction-admissible`, `thm:densities`): for a
history of the tube, run data of the tube whose numbers satisfy the Core's hypotheses of the step
(`RunData.IsStepNumbers`), the density `ϱ^h_n`, `n < k`, has step data of the construction with
the numbers `O` and `K_m` of the run and the component forms `historyForm`
(`RunData.IsStepNumbers.exists_isConstruction`). -/
theorem exists_isConstruction_historyDensity (hR : S.IsRunData 𝔇) {n : ℕ} (hn : n < S.k)
    (hnum : 𝔇.IsStepNumbers (S.parameterSystem x).coupling n) :
    ∃ σ : (S.historyDensity 𝔇 β x n hn.le).StepData 𝔇.c hn,
      σ.O = 𝔇.O ∧ σ.Km = 𝔇.Km ∧ σ.IsConstruction 𝔇.δ (S.historyForm 𝔇 β x n hn.le) :=
  hnum.exists_isConstruction hR.isOldTestsConstants hR.one_le_Km hn
    (congrFun (S.coupling_historyDensity 𝔇 β x n hn.le) n)
    _

variable (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W)

/-- **The loop carried to the terms of `ϱ^h_n`** ([WL] `sec:two-integrals`, the factor of each
term of the numerator; the proof of `prop:step-identity`, `N_k = Σ χ_k(Ω_k) 𝐓_k[𝒲_k exp A_k]`):
the observable `W_𝒞(V₀)` on the term of `ϱ₀`, and at every later order the factor which the step
and the operation carry (`RunData.carriedFactor`).  The terms of the numerator are those of
`ϱ^h_n` times it (`numeratorDensity`).  That it has the form of a dressed loop
(`def:dressed-loop`) is [WL] `thm:inductive-step`. -/
def carriedLoop (n : ℕ) (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).Field → ℂ :=
  (𝔇.carriedFactor (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x)
    (fun i y ↦ W (((Density.initial (S.parameterSystem x).coupling).term i).toBlock y))
    (fun _ ↦ hW.comp (ExpansionTerm.measurable_toBlock _)) n hn).1 i

theorem measurable_carriedLoop (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) : Measurable (S.carriedLoop 𝔇 β x W hW n hn i) :=
  (𝔇.carriedFactor _ _ _ _ n hn).2 i

/-- **The numerator `N_n`** ([WL] `eq:numerator-integral`, `N₀ = W_𝒞 ϱ₀`; `sec:two-integrals`,
"the form of `N_k`, which is that of `ϱ_k` with one more factor in each term"): the terms of
`ϱ^h_n` with their integrands multiplied by the carried loop.  It is `𝐑 F T N_{n-1}`
(`complexIntegral_numeratorDensity_succ`), and along a flow `∫ N_n = ∫ W_𝒞 ϱ₀`
(`complexIntegral_numeratorDensity`, `Proof/NumeratorIntegral.lean`). -/
def numeratorDensity (n : ℕ) (hn : n ≤ S.k) : Density S.cubeSystem G n :=
  (S.historyDensity 𝔇 β x n hn).mulIntegrand (S.carriedLoop 𝔇 β x W hW n hn)
    (S.measurable_carriedLoop 𝔇 β x W hW n hn)

/-- The terms of `N_n` are those of `ϱ^h_n` times the carried loop (the definition). -/
@[simp]
theorem integrand_numeratorDensity (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) (y : ((S.historyDensity 𝔇 β x n hn).term i).Field) :
    ((S.numeratorDensity 𝔇 β x W hW n hn).term i).integrand y =
      ((S.historyDensity 𝔇 β x n hn).term i).integrand y * S.carriedLoop 𝔇 β x W hW n hn i y :=
  rfl

/-- **`N₀ = W_𝒞 ϱ₀`** ([WL] `eq:numerator-integral`). -/
theorem numeratorDensity_zero (h : 0 ≤ S.k) :
    S.numeratorDensity 𝔇 β x W hW 0 h =
      (Density.initial (S.parameterSystem x).coupling).mulIntegrand
        (fun i y ↦ W (((Density.initial (S.parameterSystem x).coupling).term i).toBlock y))
        (fun _ ↦ hW.comp (ExpansionTerm.measurable_toBlock _)) :=
  rfl

/-- The carried loop is the quotient of the integrands of `N_n` and `ϱ^h_n` on the support. -/
@[simp]
theorem carriedLoop_eq_div (n : ℕ) (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index)
    {y : ((S.historyDensity 𝔇 β x n hn).term i).Field}
    (hy : ((S.historyDensity 𝔇 β x n hn).term i).integrand y ≠ 0) :
    S.carriedLoop 𝔇 β x W hW n hn i y =
      ((S.numeratorDensity 𝔇 β x W hW n hn).term i).integrand y /
        ((S.historyDensity 𝔇 β x n hn).term i).integrand y := by
  rw [integrand_numeratorDensity, mul_div_cancel_left₀ _ hy]

/-- **The carried loop of the order `n + 1`** ([WL] `eq:carried-step`; Supplement
`S-prop:ensemble-operation`): on the term `(j, r, ρ)` of `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`, the
factor which the operation carries (`Density.rCoreMeanFactorOn`, a mean over the old fields) from
the factor which the step carries from the loop of the order `n` to the term `j` of `T ϱ^h_n`
(`Density.stepOptFactor`, the quotient of the new term of the term with the factor by the new term,
`Density.integrand_mul_stepFactor`). -/
theorem carriedLoop_succ (n : ℕ) (h : n + 1 ≤ S.k)
    (p : (S.historyDensity 𝔇 β x (n + 1) h).Index)
    (y : ((S.historyDensity 𝔇 β x (n + 1) h).term p).Field) :
    S.carriedLoop 𝔇 β x W hW (n + 1) h p y =
      𝔇.nextFactor (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h))
        (S.carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h)) h
        (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n) p y :=
  rfl

/-- **The density on which the operation acts to give `N_{n+1}` is `F_{n+1} T N_n`** ([WL]
`eq:numerator-integral`, `eq:carried-step`; `RunData.fresh_mulIntegrand`): the step of `N_n` made
with the step data `σ` of `ϱ^h_n` (`Density.StepData.mulIntegrand`) and the factor `F_{n+1}` are
`F_{n+1} T ϱ^h_n` with the factor which the step carries, for a bounded carried loop under the
hypotheses with which the step carries a factor (`Density.StepData.FactorHyp`). -/
theorem mulFactor_step_numeratorDensity (n : ℕ) (h : n + 1 ≤ S.k)
    {σ : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)).StepData 𝔇.c h}
    (hσ : 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h = some σ)
    (hσh : σ.FactorHyp)
    (hWb : ∀ i, ∃ B, ∀ y, ‖S.carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h) i y‖ ≤ B) (a : ℝ) :
    ((S.numeratorDensity 𝔇 β x W hW n (Nat.le_of_succ_le h)).step
        (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n _))).mulFactor a =
      (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h a).mulIntegrand
        (Density.stepOptFactor (S.carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h)) _)
        (Density.measurable_stepOptFactor _ _) :=
  𝔇.fresh_mulIntegrand hσ hσh (S.isPositive_historyDensity 𝔇 β x n _)
    (S.measurable_carriedLoop 𝔇 β x W hW n _) hWb a

/-- **`N_{n+1} = 𝐑 F_{n+1} T N_n`** ([WL] `eq:numerator-integral`, `prop:step-identity`,
`eq:carried-step`; Supplement `S-prop:ensemble-operation`): as complex measures, the numerator of
the order `n + 1` is the image of `F_{n+1} T N_n` (`mulFactor_step_numeratorDensity`) under the
operation, made with the integrals over the old fields of the terms of `F_{n+1} T ϱ^h_n`
(`RunData.nextMul`), if these are terms of a fresh density (`Density.IsIntegratedOutSetting`;
`RunData.complexIntegral_nextMul`; `ϱ^h_n` is positive, `isPositive_historyDensity`). -/
theorem complexIntegral_numeratorDensity_succ (n : ℕ) (h : n + 1 ≤ S.k)
    (hS : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
      (historyCoeff β x n)).IsIntegratedOutSetting (𝔇.op (n + 1))
        (S.historyOldComponents 𝔇 β x n h)
        (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)).couplings.coupling)
        𝔇.s 𝔇.c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : GField G (S.cubeSystem.cellNum (n + 1)) → E) :
    (S.numeratorDensity 𝔇 β x W hW (n + 1) h).complexIntegral f =
      (𝔇.nextMul (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
        (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n)
        (S.carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h))).complexIntegral f :=
  (𝔇.complexIntegral_nextMul hS (S.isPositive_historyDensity 𝔇 β x n _) _ f).symm

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
