module

public import CoreLean.WilsonLoop.Core.ChainOldActionAnalytic
public import CoreLean.WilsonLoop.Core.StepRemainderAnalytic

/-!
# The fluctuation part of the step functional is analytic at `B = 0`

The coefficient `β_{n+1}` of [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`,
`eq:beta-definition`) is read off the second derivatives at `B = 0` of the step functional
`B ↦ F_m(B) + log ∫ χ^{(n)}(A) e^{Σ_Y 𝐕(Y; A)} dμ_{C^{(n)}}(A)` on the tori of the chain, split as
in `eq:beta-split` (`ZeroCouplingSetting.stepFunctional_eq_add`).  The first part is analytic at
`0` (`analyticAt_zeroCouplingFunction`); this file proves that the second, the fluctuation part
`ZeroCouplingSetting.fluctFunctional`, is analytic at `0` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:small-field-step`(i): the family `𝐄^{(n+1)}` is a
family of regular terms, analytic in the pairs, `def:regular-terms`; the fluctuation integral is
analytic in the background, `thm:fluctuation-integral`(ii)), from the joint analyticity of the
exponent of the integral in the data and the fluctuation.

The fluctuation integral at the data `e^{iB}` is the integral against the Gaussian measure of the
form `Γ_B` of the cut-off `χ^{(n)}(A)`, which vanishes off the compact set `g ‖A(b)‖ ≤ t`
(`isCompact_fluctDomain`), times `e^{X(B, A)}`, `X` the exponent `Σ_Y 𝐕(Y; A)`.  The form is
analytic in `B` and positive definite at `0` (`analyticAt_stepGaussForm`,
`eventually_isRealUnitAverage_posDef_stepGaussForm`), so the integral is analytic in `B` as soon
as `X` is jointly analytic at the points `(0, A)` of the compact set
(`analyticAt_fluctIntegral`); it is positive at `0`
(`eventually_pos_stepFluctIntegral`), and its logarithm is analytic.

## Main statements

* `ZeroCouplingSetting.eventually_analyticAt_stepExponent`: the exponent `Σ_Y 𝐕(Y; A)` is jointly
  analytic in `(B, A)` at the points `(0, A)` of the support of the cut-off, from its two parts:
  - `ZeroCouplingSetting.eventually_analyticAt_stepRemainder`: the remainder `𝐏^{(n)}(g; A)`
    (Core `eq:fluctuation-weight`, `def:fluctuation-remainder`, `thm:fluctuation-coordinates`,
    `thm:background-field`(iii), `lem:jacobian-factor`);
  - `ZeroCouplingSetting.eventually_analyticAt_stepOldActionSub`: the old terms
    `Σ_τ (𝐄_τ(U_n(A)) - 𝐄_τ(U_{n+1}))` of `eq:localised-action` (Core `thm:small-field-step`(i)
    at the earlier steps, `def:regular-terms`), from the analyticity of the old action along the
    chain of the regular configurations (`IsOldActionAnalyticChain.analyticAt_torusOldAction`,
    `eventually_isOldActionAnalyticChain_chainRegularData`).
* `ZeroCouplingSetting.eventually_analyticAt_fluctFunctional`: **the fluctuation part of the step
  functional is analytic at `0`**; `eventually_polarisationBeta_stepFunctional`: so the moment of
  the step functional splits as in `eq:beta-split`.

## Implementation notes

* **The two parts.**  The remainder reads the step only (the minimiser of the moved field,
  the Jacobian of the coordinates, the gauge-fixing function and the Wilson action); the old terms
  read the step functionals of the earlier levels through the old action `torusOldAction`, so their
  analyticity at the moved minimisers is an induction on the levels
  (`IsOldActionAnalyticChain`, `Core/TorusOldActionAnalytic.lean`), along the regular
  configurations of the levels and their averages (`Core/ChainOldActionAnalytic.lean`), of which
  the old terms here are the case of the data near `0` at the last level.
* **Real analyticity.**  The Core calls the functions holomorphic, in complex `B`; the statements
  here are real analyticity, which the complex statements imply.  The integrals are integrated as
  real power series (`analyticAt_integral_smul_of_isCompact`): no complexification of the
  fluctuation integral is needed.

## References

* [WL] `eq:beta-definition`, `eq:beta-split`, `lem:zero-coupling-family`.
* Core `thm:small-field-step`(i), (iii), `thm:fluctuation-integral`(ii), `def:regular-terms`,
  `eq:localised-action`, `eq:fluctuation-weight`, `def:fluctuation-remainder`,
  `thm:unit-lattice`(iii).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Function
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The old terms of the exponent are jointly analytic in the data and the fluctuation** (Core,
`eq:localised-action`: the part `Σ_τ (𝐄_τ(U_n(A)) - 𝐄_τ(U_{n+1}))` of `Σ_Y 𝐕(Y; A)`; the old
families are families of regular terms, analytic in the pairs, `def:regular-terms`, by
`thm:small-field-step`(i) at the earlier steps, and the moved minimisers `U_n(A)` have their pairs
in the spaces of pairs, `lem:minimal-sums`(ii), `prop:space-stability`(ii)), in the regime: there is
a threshold `ε > 0` such that for all couplings `g_j > 0`, all coefficients `β_j` and all cut-offs
`χ_j` of thresholds `t_j ≤ ε`, on every torus of the chain, the
difference `E(U_n(A)) - E(U_{n+1})` of the old action (`torusOldAction`) at the moved minimiser of
the fluctuation `A` and at the background, at the data `e^{iB}`, is analytic in `(B, A)` at
`(0, A)` for every fluctuation `A` with `g_n ‖A(b)‖ ≤ t_n`.

The regular configurations of the levels and their averages form a chain for the analyticity of
the old action (`eventually_isOldActionAnalyticChain_chainRegularData`), along which the old action
of the level `n` is analytic (`IsOldActionAnalyticChain.analyticAt_torusOldAction`); the moved
minimiser and the background are analytic families at `(0, A)`
(`eventually_analyticFamilyAt_stepMovedMinimiser`, `analyticFamilyAt_stepBackground`) whose values
there lie in the chain, the data `e^{i0}` being those of the regular configuration
`U_{n+1}(e^{i0})` (`eventually_mem_chainRegularLevel_expChart`). -/
theorem eventually_analyticAt_stepOldActionSub [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ,
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace (g n) (t n),
          AnalyticAt ℝ (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
              LieSpace G.lieInput_of_compactSpace) × P.StepFluct n m ↦
            P.stepOldAction g β χ n m (P.stepMovedMinimiser (g n) n m p.1 p.2) -
              P.stepOldAction g β χ n m
                (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
                  P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (n + 1)
                  (P.succ_le_k_chainScales n m) (GField.expChart p.1))) (0, A) := by
  filter_upwards [eventually_isOldActionAnalyticChain_chainRegularData.{0},
    eventually_analyticFamilyAt_stepMovedMinimiser, analyticFamilyAt_stepBackground]
    with P ⟨α, hα, hch⟩ ⟨ε₁, hε₁, hU⟩ hB
  obtain ⟨ε₂, hε₂, hch⟩ := hch α hα le_rfl
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun g β χ t hg hχ n m A hA ↦ ?_⟩
  have hC := hch g t hg (fun j ↦ (hχ j).2.trans (min_le_right _ _)) n m
  -- the old action of the level `n` is analytic along the families through the chain, the data
  -- `e^{i0}` being the average of the regular configuration `U_{n+1}(e^{i0})`
  obtain ⟨hreg, hav⟩ :=
    (P.eventually_mem_chainRegularLevel_expChart (n := n) m le_rfl hα).self_of_nhds
  have h1 : GField.expChart 0 ∈ P.chainRegularData n m α (n + 1) := ⟨_, _, hreg, hav⟩
  -- the old action at the moved minimiser, an analytic family at `(0, A)`, and at the background,
  -- analytic at `B = 0`
  exact (hC.analyticAt_torusOldAction (fun j _ ↦ hg j) (fun j _ ↦ (hχ j).1) n (Nat.le_succ n)
    (hU n m (g n) (t n) (hg n) ((hχ n).2.trans (min_le_left _ _)) A hA)
    (hC.movedMinimiser_mem le_rfl h1 hA)).sub
    (hC.analyticAt_torusOldAction (fun j _ ↦ hg j) (fun j _ ↦ (hχ j).1) n (Nat.le_succ n)
      ((hB n m).comp_fst A) (hC.torusBackground_mem le_rfl h1))

/-- **The exponent of the fluctuation integral is jointly analytic in the data and the
fluctuation** (Core, `eq:localised-action`, `thm:small-field-step`(i)), in the regime, with a
threshold `ε > 0`, on every torus of the chain, at the points `(0, A)` with
`g_n ‖A(b)‖ ≤ t_n`: the exponent `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + (E(U_n(A)) - E(U_{n+1}))` is the
sum of the remainder (`eventually_analyticAt_stepRemainder`) and of the old terms
(`eventually_analyticAt_stepOldActionSub`). -/
theorem eventually_analyticAt_stepExponent [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ,
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace (g n) (t n),
          AnalyticAt ℝ (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
              LieSpace G.lieInput_of_compactSpace) × P.StepFluct n m ↦
            torusExponent P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) (g n)
              (P.stepOldAction g β χ n m) (GField.expChart p.1) p.2) (0, A) := by
  filter_upwards [eventually_analyticAt_stepRemainder, eventually_analyticAt_stepOldActionSub]
    with P ⟨ε₁, hε₁, hP⟩ ⟨ε₂, hε₂, hE⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun g β χ t hg hχ n m A hA ↦ ?_⟩
  have hχ₂ (j : ℕ) : IsStepCutoff (χ j) (t j) ∧ t j ≤ ε₂ :=
    ⟨(hχ j).1, (hχ j).2.trans (min_le_right _ _)⟩
  refine ((hP n m (g n) (t n) (hg n) ((hχ n).2.trans (min_le_left _ _)) A hA).add
    (hE g β χ t hg hχ₂ n m A hA)).congr (.of_forall fun p ↦ ?_)
  simp only [Pi.add_apply, torusExponent_eq, add_sub_assoc]

/-- **The fluctuation part of the step functional is analytic at `0`** (Core,
`thm:small-field-step`(i): the family `𝐄^{(n+1)}` is a family of regular terms, whose terms are
analytic in the pairs, `def:regular-terms`; the fluctuation integral is analytic in the background,
`thm:fluctuation-integral`(ii)): in the regime, with the threshold and the hypotheses of
`eventually_integrable_stepFluctIntegrand`, on every torus of the chain.
The fluctuation integral is the integral against `μ_{Γ_B}` of the cut-off, supported in the compact
set `g ‖A(b)‖ ≤ t`, times `e^{X(B, A)}`, with `Γ_B` analytic in `B` and positive definite at `0`
(`analyticAt_stepGaussForm`) and the exponent `X` jointly analytic on that set
(`eventually_analyticAt_stepExponent`), so it is analytic in `B`
(`analyticAt_fluctIntegral`); it is positive at `0`
(`eventually_pos_stepFluctIntegral`). -/
theorem eventually_analyticAt_fluctFunctional [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ,
        AnalyticAt ℝ (P.fluctFunctional g β χ n m) 0 := by
  filter_upwards [eventually_analyticAt_stepExponent, eventually_pos_stepFluctIntegral,
    analyticAt_stepGaussForm, eventually_isRealUnitAverage_posDef_stepGaussForm]
    with P ⟨ε₁, hε₁, hX⟩ ⟨ε₂, hε₂, hpos⟩ hΓ hpd
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun g β χ t hg hχ n m ↦ ?_⟩
  have hχ₁ (j : ℕ) : IsStepCutoff (χ j) (t j) ∧ t j ≤ ε₁ :=
    ⟨(hχ j).1, (hχ j).2.trans (min_le_left _ _)⟩
  have hχ₂ (j : ℕ) : IsStepCutoff (χ j) (t j) ∧ t j ≤ ε₂ :=
    ⟨(hχ j).1, (hχ j).2.trans (min_le_right _ _)⟩
  set hG := G.lieInput_of_compactSpace
  -- the fluctuation integral is analytic in the data
  have hI : AnalyticAt ℝ (P.stepFluctIntegral g β χ n m) 0 :=
    analyticAt_fluctIntegral (hχ n).1 (hg n) (hΓ n m) (hpd n m).self_of_nhds.2
      (hX g β χ t hg hχ₁ n m)
  exact (analyticAt_log (hpos g β χ t hg hχ₂ n m).self_of_nhds).comp hI

/-- **The moment of the step functional splits** ([WL] `eq:beta-split` on the tori of the chain):
in the regime, with the threshold of `eventually_analyticAt_fluctFunctional`,
`β(𝐄_m) = β(𝐄_{0,m}) + β(𝐄_{fl,m})`, the moment at zero coupling being `zeroCouplingMoment`
(`polarisationBeta_stepFunctional`, `contDiffAt_zeroCouplingFunction`). -/
theorem eventually_polarisationBeta_stepFunctional [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ,
        polarisationBeta (d := 2) (P.stepFunctional g β χ n m) =
          zeroCouplingMoment P n m + polarisationBeta (d := 2) (P.fluctFunctional g β χ n m) := by
  filter_upwards [contDiffAt_zeroCouplingFunction, eventually_analyticAt_fluctFunctional]
    with P hZ ⟨ε, hε, hfl⟩
  exact ⟨ε, hε, fun g β χ t hg hχ n m ↦ P.polarisationBeta_stepFunctional g β χ (hZ n m)
    (hfl g β χ t hg hχ n m).contDiffAt⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
