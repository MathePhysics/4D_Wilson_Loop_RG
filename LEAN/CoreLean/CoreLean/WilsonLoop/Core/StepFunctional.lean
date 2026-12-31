module

public import CoreLean.WilsonLoop.Core.TorusFluctIntegral
public import CoreLean.WilsonLoop.Core.ZeroCouplingAnalytic

/-!
# The step functional on a torus — the logarithm of the fluctuation integral of a step

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:beta-definition`) defines
the coefficient `β_{k+1}` of the step `k + 1` as the limit along the chain `𝔗_∞` of the tori of the
polarisation coefficients (`eq:polarisation-coefficient`, Core `def:polarisation`) of the first
family `𝐄^{(k+1)}` of the step.  The coefficient of a family reads only its total
`B ↦ Σ_z 𝐄^{(k+1)}(U_{k+1}(e^{iB}), z)` at the minimal configurations of the data `e^{iB}`, and
the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:small-field-step`(iii),
`eq:step-torus-identity`) gives that total on a torus as the logarithm of the fluctuation integral
of the step in the torus setting,

`exp Σ_z 𝐄^{(n+1)}(U_{n+1}, z) = c_N ∏_c (σ₀ |det(L q_c)|)⁻¹ ∫ e^{-½⟨A, Γ A⟩} dA
  ∫ χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A)) dμ_{C^{(n)}(𝕋)}(A)`,

with `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + Σ_τ (𝐄_τ(U_n) - 𝐄_τ(U_{n+1}))` (Core `eq:localised-action`),
`𝐏^{(n)}` the remainder of the fluctuation (`eq:fluctuation-weight`) and `𝐄_τ` the old terms of
`def:old-terms`.  That logarithm, the **step functional**, is defined for every old action in
`Core/TorusFluctIntegral.lean` (`torusStepFunctional`), with its two parts: `log Z^{(n)}` ([WL]
`lem:zero-coupling-family`, `zeroCouplingFunction`) and the logarithm of the fluctuation integral
proper, the total of the family `𝐄_fl = 𝖤 / N_X` of [WL] `eq:beta-split`.  This file defines the
old action, by recursion on the steps, and the step functionals on the tori of the chain.

## Main definitions

* `CoreLean.WilsonLoop.torusOldAction`: **the old action** `Σ_τ 𝐄_τ` of the torus setting of the
  step `n + 1`, by recursion on the steps; `torusLevelFunctional`: the step functional of a level
  with the old action of the earlier levels.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.stepFunctional`: on the torus `𝕋_m` of the chain for the
  step `n + 1`, `B ↦` the step functional at `e^{iB}`; `fluctFunctional`: its fluctuation part;
  `levelStepFunctional`, `levelFluctFunctional`: the same at every level `j + 1 ≤ n + 1` of that
  torus.

## Main statements

* `ZeroCouplingSetting.stepFunctional_eq_add`: **the split of [WL] `eq:beta-split` on a torus**,
  `stepFunctional = F_m + fluctFunctional`, `F_m = chainFunction`, and at every level
  (`ZeroCouplingSetting.levelStepFunctional_eq_add`);
  `ZeroCouplingSetting.polarisationBeta_stepFunctional`: the moment of the step functional is the
  moment at zero coupling (`zeroCouplingMoment`) plus that of the fluctuation part.
* `ZeroCouplingSetting.stepFunctional_congr`: the functional of the step `n + 1` reads the couplings
  and cut-offs of the steps up to `n + 1` and the coefficients `β_1, …, β_n` only.
* `ZeroCouplingSetting.eventually_polarisationBeta_stepFunctional`
  (`Core/StepFunctionalAnalytic.lean`): in the regime, the moment of the step functional splits as
  in `eq:beta-split`, the fluctuation part being analytic at `0`
  (`ZeroCouplingSetting.eventually_analyticAt_fluctFunctional`).
* `ZeroCouplingSetting.eventually_isRealUnitAverage_posDef_stepGaussForm`: near `B = 0` the average
  of the step is real and `Γ` positive definite, so that the form of `eq:step-torus-identity`
  (`torusStepFunctional_eq_log`) holds there, the integral being convergent
  (`ZeroCouplingSetting.eventually_integrable_stepFluctIntegrand`, `Core/StepFluctIntegrable.lean`).
* `ZeroCouplingSetting.eventually_torusBackground_fieldAverage_mem_orbit`: the minimal
  configuration `U_j(M^j U_p(W))` of the averages of `U_p(W)` lies in the `𝒢_𝐁`-orbit of
  `U_p(W)` (Core `prop:comparison`(i), `thm:minimiser`(ii)), at the regular data of the chain.

## Implementation notes

* **The old terms through their totals.**  The fluctuation integral of the step `n + 1` reads the
  old families `𝐄^{(j)}`, `j ≤ n`, only through the total `Σ_τ 𝐄_τ(U)` of the old terms at the two
  configurations `U_n(A)` and `U_{n+1}` (`eq:localised-action`); on the torus (`Λ_j = 𝕋`,
  `φ_j = 1`) that total is `Σ_j (Σ_z 𝐄^{(j)}(U, z) - β_j A(U))`, `A(U)` the Wilson action.  The
  total of the family `𝐄^{(j)}` at a configuration `U` which is minimal for its averages `M^j U` is,
  by `eq:step-torus-identity` at the step `j` with the data `M^j U`, the step functional of the
  level `j` at `M^j U`, up to a constant which cancels in the differences.  `torusOldAction` takes
  this as the definition, so the recursion in the steps is closed here: the functional of the step
  `n + 1` depends on the couplings `g_0, …, g_n`, the cut-offs and the numbers `β_1, …, β_n`
  only.  It is the old action read through the averages; it agrees with `Σ_τ 𝐄_τ` at the
  configurations which are minimal for their averages, and the configurations at which the step
  reads it, `U_{n+1}` and `U_n(A)`, are such: the minimal configuration of the averages
  `M^j U_p(V)`, `j ≤ p`, lies in the gauge orbit of `U_p(V)` (Core `prop:comparison`(i) and
  `thm:minimiser`(ii), the argument of the Core in the proof of `prop:r-local-terms`(i),
  `sec:term-pieces`;
  `ZeroCouplingSetting.eventually_torusBackground_fieldAverage_mem_orbit`), and the
  totals are gauge invariant.
* **The coefficients `β_j`** are parameters: [WL] takes the infinite-volume coefficients of the
  earlier steps (`lem:infinite-volume`(i)), the same numbers on every torus, so the recursion in
  `β` runs through the limits along the chain.  The coefficient of the step `n + 1` is the limit
  of `polarisationBeta (P.stepFunctional g β χ n m)` as `m → ∞`, which reads `β_1, …, β_n` only
  (`stepFunctional_congr`), so the sequence `β` is defined by recursion on the steps
  (`Core/StepBeta.lean`, next).
* **The setting** is that of `zeroCouplingFunction`: a torus (`Scales`), the torus sequences
  `𝕋 = Ω_1 = ⋯ = Ω_p` of the block size `L^e` and the separation `R`, the mean transports, and the
  numbers `a^v_0`, `a^v_1` of `thm:minimiser`; a cube system is a torus with more structure
  (`CubeSystem.toScales`).  The chain objects take the numbers of a `ZeroCouplingSetting`.
* **Total definitions.**  Integrals are `0` where they do not converge, `Real.log 0 = 0`, the
  Gaussian measure `μ_Γ` is `0` where `e^{-Γ/2}` is not integrable, the minimisers are `1` off
  regular data, and the step functionals of the levels beyond the scales of the torus are `0`.
  The statements about the functionals are germs at `B = 0`.

## References

* [WL] `def:construction`, `eq:beta-definition`, `eq:polarisation-coefficient`, `eq:beta-split`,
  `lem:zero-coupling-family`, `lem:infinite-volume`.
* Core `def:polarisation`, `def:old-terms`, `prop:localised-action`, `def:fluctuation-remainder`,
  `eq:fluctuation-weight`, `thm:small-field-step`, `thm:fluctuation-integral`,
  `eq:data-integral`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)
  (n : ℕ) (hn : n + 1 ≤ S.k)

/-! ### The old action: the recursion in the steps -/

variable (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)

/-- **The old action of the torus setting of the step `n + 1`**, `E(U) = Σ_τ 𝐄_τ(U)` (Core,
`def:old-terms` with `Λ_j = 𝕋`, `φ_j = 1`, as in `thm:small-field-step`), for the couplings `g`,
the coefficients `β` and the cut-offs `χ` of the steps: `E_0 = 0` and

`E_{j+1}(U) = E_j(U) + F_{j+1}(M^{j+1} U) - β_{j+1} A(U)`,

`A(U)` the Wilson action and `F_{j+1}` the step functional of the step `j + 1` with the old action
`E_j` (`torusLevelFunctional`), read at the average `M^{j+1} U` of `U` on `T^{(j+1)}`.  The total
`Σ_z 𝐄^{(j+1)}(U, z)` of the family of the scale `j + 1` is `F_{j+1}(M^{j+1} U)` up to a constant
at the configurations `U` which are minimal for their averages, by `eq:step-torus-identity` at the
data `M^{j+1} U`.  So this is the old action read through the averages: it agrees with
`Σ_τ 𝐄_τ` at the configurations minimal for their averages, by the nesting theorem
(`ZeroCouplingSetting.eventually_torusBackground_fieldAverage_mem_orbit`), and those are the
configurations at which the steps read the old action.  Beyond the scales of the torus the step
functional is `0`. -/
def torusOldAction : ℕ → GField G S.size → ℝ
  | 0 => 0
  | j + 1 => fun U ↦ torusOldAction j U +
      (if h : j + 1 ≤ S.k then
        torusStepFunctional hr hG S e he R a₀v a₁v j h (g j) (χ j) (torusOldAction j)
          (fieldAverage S hr (j + 1) h U)
      else 0) - β (j + 1) * (CoreLean.action U.toConfig).re

/-- **The step functional of the level `n + 1`** of the torus: the step functional of the step
`n → n + 1` (`torusStepFunctional`) with the coupling `g_n`, the cut-off `χ_n` and the old action
of the steps `1, …, n` (`torusOldAction`). -/
def torusLevelFunctional (W : GField G (S.cellNum (n + 1))) : ℝ :=
  torusStepFunctional hr hG S e he R a₀v a₁v n hn (g n) (χ n)
    (torusOldAction hr hG S e he R a₀v a₁v g β χ n) W

@[simp]
theorem torusOldAction_zero : torusOldAction hr hG S e he R a₀v a₁v g β χ 0 = 0 :=
  rfl

/-- The recursion of the old action, at a scale of the torus. -/
theorem torusOldAction_succ {j : ℕ} (h : j + 1 ≤ S.k) (U : GField G S.size) :
    torusOldAction hr hG S e he R a₀v a₁v g β χ (j + 1) U =
      torusOldAction hr hG S e he R a₀v a₁v g β χ j U +
        torusLevelFunctional hr hG S e he R a₀v a₁v j h g β χ (fieldAverage S hr (j + 1) h U) -
        β (j + 1) * (CoreLean.action U.toConfig).re := by
  simp only [torusOldAction, h, ↓reduceDIte, torusLevelFunctional]

variable {g β χ} in
/-- **The old action of the step `j + 1` reads the couplings and cut-offs of the steps up to `j`
and the coefficients `β_1, …, β_j` only.** -/
theorem torusOldAction_congr {g' β' : ℕ → ℝ} {χ' : ℕ → ℝ → ℝ} {j : ℕ}
    (hg : ∀ i < j, g i = g' i) (hβ : ∀ i < j, β (i + 1) = β' (i + 1))
    (hχ : ∀ i < j, χ i = χ' i) :
    torusOldAction hr hG S e he R a₀v a₁v g β χ j =
      torusOldAction hr hG S e he R a₀v a₁v g' β' χ' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih (fun i hi ↦ hg i (by omega)) (fun i hi ↦ hβ i (by omega))
      (fun i hi ↦ hχ i (by omega))
    funext U
    simp only [torusOldAction, ih', hg j (by omega), hχ j (by omega), hβ j (by omega)]

variable {g β χ} in
/-- **The step functional of the level `n + 1` reads the couplings and cut-offs of the steps up to
`n + 1` and the coefficients `β_1, …, β_n` only**, not `β_0`: there is no step `0`. -/
theorem torusLevelFunctional_congr {g' β' : ℕ → ℝ} {χ' : ℕ → ℝ → ℝ}
    (hg : ∀ i ≤ n, g i = g' i) (hβ : ∀ i < n, β (i + 1) = β' (i + 1))
    (hχ : ∀ i ≤ n, χ i = χ' i) :
    torusLevelFunctional hr hG S e he R a₀v a₁v n hn g β χ =
      torusLevelFunctional hr hG S e he R a₀v a₁v n hn g' β' χ' := by
  funext W
  rw [torusLevelFunctional, torusLevelFunctional, hg n le_rfl, hχ n le_rfl,
    torusOldAction_congr hr hG S e he R a₀v a₁v (fun i hi ↦ hg i hi.le) hβ
      (fun i hi ↦ hχ i hi.le)]

end Torus

/-! ### The step functional on the tori of the chain -/

/-- The data `e^{iB}` of Core `def:polarisation` are the exponential chart of the
gauge fields centred at the trivial field. -/
theorem GField.expChart_eq_expField_one {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ} :
    GField.expChart = expField hG (1 : GField G n) := by
  funext B μ x
  simp only [GField.expChart_apply, expField_apply, Pi.one_apply, mul_one]

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)

/-- The torus `𝕋_m` of the chain for the step `n + 1` has the step `n + 1` among its scales. -/
theorem succ_le_k_chainScales (n m : ℕ) : n + 1 ≤ (P.chainScales n m).k :=
  le_rfl

/-- The fluctuation fields of the step `n + 1` on the torus `𝕋_m` of the chain. -/
abbrev StepFluct (n m : ℕ) : Type _ :=
  TorusFluct G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R n
    (P.succ_le_k_chainScales n m)

/-- **The old action of the step `n + 1`** on the torus `𝕋_m` of the chain (`torusOldAction`), at
the numbers of the setting. -/
abbrev stepOldAction (n m : ℕ) : GField G (P.chainScales n m).size → ℝ :=
  torusOldAction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v g β χ n

/-- **The form `Γ` of the step `n + 1`** on the torus `𝕋_m` of the chain at the data `e^{iB}`. -/
abbrev stepGaussForm (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    QuadraticForm ℝ (P.StepFluct n m) :=
  torusGaussForm P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) (GField.expChart B)

/-- **The integrand of the fluctuation integral of the step `n + 1`** on the torus `𝕋_m` of the
chain at the data `e^{iB}`, with the coupling `g_n`, the cut-off `χ_n` and the old action of the
earlier steps. -/
abbrev stepFluctIntegrand (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.StepFluct n m → ℝ :=
  torusFluctIntegrand P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) (g n) (χ n)
    (P.stepOldAction g β χ n m)
    (GField.expChart B)

/-- **The fluctuation integral of the step `n + 1`** on the torus `𝕋_m` of the chain at the data
`e^{iB}` (`torusFluctIntegral`). -/
abbrev stepFluctIntegral (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  torusFluctIntegral P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) (g n) (χ n)
    (P.stepOldAction g β χ n m) (GField.expChart B)

/-- **The step functional of the level `j + 1`** on the torus `𝕋_m` of the chain for the step
`n + 1` (`torusLevelFunctional` at the data `e^{iB}`): up to a constant, the total of the first
family `𝐄^{(j+1)}` of an earlier step on the tori of the step `n + 1`, for the couplings `g`, the
coefficients `β` and the cut-offs `χ` of the steps.  At the last level it is `stepFunctional`. -/
def levelStepFunctional (n m : ℕ) (j : Fin (n + 1))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ j.is_le) g β χ
    (GField.expChart B)

/-- **The fluctuation part of the step functional of the level `j + 1`** on the torus `𝕋_m` of the
chain for the step `n + 1` (`torusFluctFunctional`), the total of `𝐄^{(j+1)}_fl` up to a constant
([WL] `eq:beta-split`).  At the last level it is `fluctFunctional`. -/
def levelFluctFunctional (n m : ℕ) (j : Fin (n + 1))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  torusFluctFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ j.is_le) (g j) (χ j)
    (torusOldAction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v g β χ j) (GField.expChart B)

/-- **The fluctuation part of the step functional** of the step `n + 1` on the torus `𝕋_m` of the
chain: `B ↦ log ∫ χ^{(n)} e^{Σ_Y 𝐕} dμ_C` at the data `e^{iB}` (`torusFluctFunctional`), the last
level of `levelFluctFunctional`; its moment is that of the family `𝐄_fl` of [WL] `eq:beta-split`. -/
def fluctFunctional (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  P.levelFluctFunctional g β χ n m (Fin.last n) B

/-- **The step functional of the step `n + 1`** on the torus `𝕋_m` of the chain `𝔗_∞`, for the
couplings `g`, the coefficients `β` and the cut-offs `χ` of the steps: the function
`B ↦ Σ_z 𝐄^{(n+1)}(U_{n+1}(e^{iB}), z) + const` of the unit fields `B` of `T^{(n+1)}` ([WL]
`eq:beta-definition`, Core `eq:step-torus-identity`), the last level of
`levelStepFunctional`.  Its moment `polarisationBeta` is the moment
`β(𝐄^{(n+1)}_m)` of the first family of the step on `𝕋_m`, and its limit as `m → ∞` is the
coefficient `β_{n+1}` of [WL] `eq:beta-definition`, under these conditions: the couplings `g` are
the running couplings of the construction, the coefficients `β_1, …, β_n` are the coefficients of
the earlier steps (`stepBeta`, `Core/StepBeta.lean`), the cut-offs `χ_j` are those of the
construction, `1[g_j ‖A(b)‖ < ϑ_j]` (`stepCutoff`), and the old action, read through the averages,
is the Core's total at the configurations where the step reads it (the nesting of minimisers,
`eventually_torusBackground_fieldAverage_mem_orbit`). -/
def stepFunctional (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  P.levelStepFunctional g β χ n m (Fin.last n) B

/-- At the last level the step functional is that of the step `n + 1`. -/
@[simp]
theorem levelStepFunctional_last (n m : ℕ) :
    P.levelStepFunctional g β χ n m (Fin.last n) = P.stepFunctional g β χ n m :=
  rfl

/-- At the last level the fluctuation part is that of the step `n + 1` ([WL] `eq:beta-split`). -/
@[simp]
theorem levelFluctFunctional_last (n m : ℕ) :
    P.levelFluctFunctional g β χ n m (Fin.last n) = P.fluctFunctional g β χ n m :=
  rfl

/-- **The split of [WL] `eq:beta-split` at a level**: the step functional is
`log Z^{(j)}(U_{j+1}(e^{iB}))` (`levelFunction`) plus the fluctuation part. -/
theorem levelStepFunctional_eq_add (n m : ℕ) (j : Fin (n + 1)) :
    P.levelStepFunctional g β χ n m j =
      P.levelFunction n m j + P.levelFluctFunctional g β χ n m j := by
  funext B
  exact congrArg (fun U ↦ Real.log (P.levelNormalisation n m j j.is_le U) +
    P.levelFluctFunctional g β χ n m j B)
      (toConfig_torusBackground_expChart _ _ _ _ _ _ _ _ j (Nat.succ_le_succ j.is_le) B)

/-- **The split of [WL] `eq:beta-split` on a torus of the chain**: the step functional is
`F_m(B) = log Z^{(n)}(U_{n+1}(e^{iB}))` (`chainFunction`, whose moment is that of the family of
order zero by [WL] `lem:zero-coupling-family`) plus the fluctuation part; the last level of
`levelStepFunctional_eq_add`. -/
theorem stepFunctional_eq_add (n m : ℕ) :
    P.stepFunctional g β χ n m = P.chainFunction n m + P.fluctFunctional g β χ n m :=
  P.levelStepFunctional_eq_add g β χ n m (Fin.last n)

/-- **The moment of the step functional** is the moment at zero coupling plus the moment of the
fluctuation part ([WL] `eq:beta-split` on a torus: `β(𝐄_m) = β(𝐄_{0,m}) + β(𝐄_{fl,m})`), when both
parts are of class `C²` at `0` (`polarisationBeta_add`). -/
theorem polarisationBeta_stepFunctional {n m : ℕ}
    (hZ : ContDiffAt ℝ 2 (P.chainFunction n m) 0)
    (hfl : ContDiffAt ℝ 2 (P.fluctFunctional g β χ n m) 0) :
    polarisationBeta (d := 2) (P.stepFunctional g β χ n m) =
      zeroCouplingMoment P n m + polarisationBeta (d := 2) (P.fluctFunctional g β χ n m) := by
  rw [stepFunctional_eq_add, polarisationBeta_add hZ hfl, zeroCouplingMoment]

variable {g β χ} in
/-- **The step functional of the step `n + 1` reads the couplings and cut-offs of the steps up to
`n + 1` and the coefficients `β_1, …, β_n` only** (`torusLevelFunctional_congr`): the recursion of
[WL] `eq:beta-definition`, which defines `β_{n+1}` from it, is well founded. -/
theorem stepFunctional_congr {g' β' : ℕ → ℝ} {χ' : ℕ → ℝ → ℝ} {n : ℕ}
    (hg : ∀ i ≤ n, g i = g' i) (hβ : ∀ i < n, β (i + 1) = β' (i + 1))
    (hχ : ∀ i ≤ n, χ i = χ' i) (m : ℕ) :
    P.stepFunctional g β χ n m = P.stepFunctional g' β' χ' n m := by
  funext B
  exact congrFun (torusLevelFunctional_congr _ _ _ _ _ _ _ _ _ _ hg hβ hχ) (GField.expChart B)

/-! ### The results of the Core about the step functional -/

/-- **At the data `e^{iB}`, for `B` near `0`, the setting of the step is real and `Γ` is positive
definite**, in the regime, on every torus of the chain: the last level of
`eventually_isRealUnitAverage_posDef_levelMinimiser` (Core `prop:unit-linearising`(iv),
`thm:unit-lattice`(i)), read at the background `U_{n+1}(e^{iB})` of the step. -/
theorem eventually_isRealUnitAverage_posDef_stepGaussForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ᶠ B in 𝓝 0,
        IsRealUnitAverage G P.r (P.chainScales n m).L
          (torusUnitData G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.r n (P.succ_le_k_chainScales n m)
            (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (n + 1) (P.succ_le_k_chainScales n m)
              (GField.expChart B)).toConfig).config
          (torusStepSets (P.chainScales n m) P.e Scales.le_mT_torusChain P.R n
            (P.succ_le_k_chainScales n m)).coarse ∧
        (P.stepGaussForm n m B).PosDef := by
  filter_upwards [eventually_isRealUnitAverage_posDef_levelMinimiser] with P h n m
  filter_upwards [h n m n le_rfl] with B hB
  rw [stepGaussForm, torusGaussForm, toConfig_torusBackground_expChart]
  exact hB

/-- **The nesting of the minimal configurations of the torus** (Core, `prop:comparison`(i) and
`thm:minimiser`(ii); the argument of the Core in the proof of `prop:r-local-terms`(i),
`sec:term-pieces`: "`U_n` is minimal for its averages on the layers of the new sequence"): in the
regime there is a constant `ε > 0` such that on every torus of the chain, for every order
`p ≤ n + 1`, every scale `1 ≤ j ≤ p` and every field `W` of the scale
`p` whose data are regular with the constant `ε`, the minimal configuration `U_j(M^j U_p(W))` of the
averages of `U_p(W)` lies in the orbit of `U_p(W)` under the gauge transformations `𝒢_𝐁` of the
sequence of the order `j`. `U_p(W)` is critical for the sequence of the order `p`, so by
`prop:comparison`(i) it is a minimal configuration of the sequence of the order `j` for its
averages, and the minimal configurations form one orbit (`thm:minimiser`(ii), `MinimalOrbit`):
`restrict_torusBackground_fieldAverage_mem_orbit`, with `ε = a^v_1 / (2 B₃)`, the sequences of the
torus fitting the numbers of `thm:minimiser` (`fitsBlock_chainScales`).  The statement holds at
every setting, not only in the regime, and for every compact group; it is stated in the regime
for uniformity with the other statements about the steps.  This is what makes the old action read
through the averages (`torusOldAction`) the total of the old terms, which are gauge invariant, at
the configurations `U_{n+1}` and `U_n(A)`. -/
theorem eventually_torusBackground_fieldAverage_mem_orbit_blockRegime :
    ∀ᶠ P in ZeroCouplingSetting.blockRegime G L, ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      ∀ (p : ℕ) (hp : p ≤ n + 1) (j : ℕ) (hj : j ≤ p), 1 ≤ j →
        ∀ W : GField G ((P.chainScales n m).cellNum p),
          IsRegularData P.isLogRadius (DomainSeq.torus (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R p (hp.trans (P.succ_le_k_chainScales n m)))
            Finset.univ (Data.ofLayer p W) ε →
          SupportField.restrict Finset.univ
              (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
                P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j
                ((hj.trans hp).trans (P.succ_le_k_chainScales n m))
                (fieldAverage (P.chainScales n m) P.isLogRadius j
                  ((hj.trans hp).trans (P.succ_le_k_chainScales n m))
                  (torusBackground P.isLogRadius G.lieInput_of_compactSpace
                    (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v p
                    (hp.trans (P.succ_le_k_chainScales n m)) W))) ∈
            MulAction.orbit ((DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain
                P.R j ((hj.trans hp).trans (P.succ_le_k_chainScales n m))).detGauges G)
              (SupportField.restrict Finset.univ
                (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
                  P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v p
                  (hp.trans (P.succ_le_k_chainScales n m)) W)) := by
  refine .of_forall fun P ↦ ?_
  have hB₃ := P.K.one_le_B₃
  have ha₁ := P.K.a₁v_pos
  have ha₀ : 2 * P.K.B₃ * P.K.a₁v ≤ regAvgSmallConst G P.r L :=
    P.K.two_mul_B₃_mul_a₁v_le.trans P.K.a₀v_le_regAvgSmallConst
  -- `ε = a^v_1 / (2 B₃)`: `2 B₃ ε = a^v_1` and `B₃ ε = a^v_1 / 2 ≤ c₂`
  have h2 : 2 * (P.K.B₃ * (P.K.a₁v / (2 * P.K.B₃))) = P.K.a₁v := by field_simp
  refine ⟨P.K.a₁v / (2 * P.K.B₃), by positivity, fun n m p hp j hj hj1 W hW ↦ ?_⟩
  have hK (q : ℕ) (hq : q ≤ (P.chainScales n m).k) :=
    P.isMinimalOrbit.minimalOrbit_univ (P.fitsBlock_chainScales
      (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R q hq))
  have hRM : P.K.Fits (P.chainTorus n m) := P.fitsBlock_chainScales _
  exact restrict_torusBackground_fieldAverage_mem_orbit hRM.two_mul_L_le _ hj
    hj1 (hK _ _) (hK _ _) (by positivity) (by positivity) (div_le_self ha₁.le (by linarith))
    h2.le (by change _ ≤ regAvgSmallConst G P.r L; nlinarith) hW

/-- Restrict the block estimate for Core `prop:comparison` to `regime`. -/
theorem eventually_torusBackground_fieldAverage_mem_orbit :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      ∀ (p : ℕ) (hp : p ≤ n + 1) (j : ℕ) (hj : j ≤ p), 1 ≤ j →
        ∀ W : GField G ((P.chainScales n m).cellNum p),
          IsRegularData P.isLogRadius (DomainSeq.torus (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R p (hp.trans (P.succ_le_k_chainScales n m)))
            Finset.univ (Data.ofLayer p W) ε →
          SupportField.restrict Finset.univ
              (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
                P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j
                ((hj.trans hp).trans (P.succ_le_k_chainScales n m))
                (fieldAverage (P.chainScales n m) P.isLogRadius j
                  ((hj.trans hp).trans (P.succ_le_k_chainScales n m))
                  (torusBackground P.isLogRadius G.lieInput_of_compactSpace
                    (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v p
                    (hp.trans (P.succ_le_k_chainScales n m)) W))) ∈
            MulAction.orbit ((DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain
                P.R j ((hj.trans hp).trans (P.succ_le_k_chainScales n m))).detGauges G)
              (SupportField.restrict Finset.univ
                (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
                  P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v p
                  (hp.trans (P.succ_le_k_chainScales n m)) W)) :=
  eventually_torusBackground_fieldAverage_mem_orbit_blockRegime.filter_mono
    (regime_le_blockRegime G L)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
