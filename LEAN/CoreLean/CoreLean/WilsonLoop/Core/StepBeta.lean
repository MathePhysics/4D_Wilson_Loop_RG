module

public import CoreLean.WilsonLoop.Core.FluctuationFamilyChain

/-!
# The coefficients `β_{k+1}` of the first family — `eq:beta-definition`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:beta-definition`)
defines the coefficient of the first family of the step `k + 1` by induction on the step,

`β_{k+1} = lim_{m → ∞} β(𝐄^{(k+1)}_m)`,

the limit along the chain `𝔗_∞` of the moments (`eq:polarisation-coefficient`) of the first
family of the step `k + 1` on the torus `𝕋_m`, formed with the couplings `g_0, …, g_k` and the
coefficients `β_1, …, β_k` of the earlier steps.  The moment of the family on `𝕋_m` is the
moment of the step functional (`ZeroCouplingSetting.stepFunctional`, `Core/StepFunctional.lean`),
whose total is the family's up to a constant.  This file defines the coefficients; the moments, the
cut-offs of the construction and the conditions on a small step are in `Core/StepMoment.lean`.

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.stepBeta P ϑ g`: **the coefficients `β_1, β_2, …`** of
  the couplings `g` and the thresholds `ϑ`, by strong recursion on the step:
  `β_{n+1} = limUnder atTop (m ↦ stepMoment ϑ g β n m)`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.historyStepBeta`: the coefficient as a function of the
  history `(x_0, …, x_k)` of the inverse squares, the form in which the flow (`flow`) takes it.

## Main statements

* `stepBeta_succ`: **the recursion** `β_{n+1} = lim_m β(𝐄^{(n+1)}_m)`, with the coefficients
  `β_1, …, β_n` of the recursion in the moment; `tendsto_stepMoment_stepBeta`: when the moments
  converge, they converge to `β_{n+1}`.
* `stepMoment_congr`: the moment of the step `n + 1` reads the couplings, thresholds and
  coefficients of the earlier steps only.
* `stepBeta_congr`, `historyStepBeta_congr`: `β_{n+1}` reads the couplings and thresholds of the
  steps `0, …, n` only ([WL] `lem:infinite-volume`(iv)).
* `eventually_tendsto_stepMoment_of_tendsto_fluctMoment`: if the moments of the fluctuation part
  converge to `f`, those of the step converge to `b_{n+1} + f`.
* `eventually_exists_tendsto_moments`: in the regime, for small couplings and thresholds, the
  moments of the fluctuation part converge to some `f` and those of the step to `b_{n+1} + f`
  ([WL] `lem:infinite-volume`(iii)).
* `stepBeta_succ_eq_add_of_tendsto`, `eventually_stepBeta_succ_eq_add`: **[WL] `eq:beta-split`**,
  `β_{n+1} = b_{n+1} + β^∞(𝐄^{(n+1)}_{fl})`, `b_{n+1} = zeroCouplingCoeff P n`.
* `eventually_tendsto_stepMoment`: in the regime, for small couplings and thresholds, the moments
  converge to `β_{n+1}` ([WL] `lem:infinite-volume`(iii)).
* `eventually_hasLimitCoefficients_stepBeta`: so `stepBeta` satisfies the condition on the
  coefficients of the families of the levels.
* `eventually_exists_tendsto_fluctMoment`: the moments of the family of the fluctuation integral
  converge ([WL] `lem:infinite-volume`(iii); Core `cor:infinite-volume-coefficient`), by induction
  on the step, from the agreement of the families of two tori on their small domains
  (`exists_regularTerms_fluctFunctional_chain`, `Core/FluctuationFamilyChain.lean`) and, through
  the moments of the earlier steps, from the families of order zero
  (`exists_localRegularTerms_normalisationFamily_chain`), two projections of
  `exists_regularTerms_level_chain` (`Core/LevelFamilyChain.lean`).

## Implementation notes

* **The couplings and the flow decouple.** The running couplings are defined from the coefficients
  (`def:construction`: `x_{k+1} = x_k - β_{k+1} - β^c_{k+1}`), and `β_{k+1}` reads the couplings
  `g_0, …, g_k` only (`stepBeta_congr`). The first family does not read the second: its potentials
  are those of Core `prop:localised-action` "for the families `𝐄^{(j)}` and the numbers `β_j`" (Core
  `thm:collected-step`, which forms the potentials of the second family separately), so the old
  action of the first family (`torusOldAction`) involves no `β^c_j`. So `stepBeta` is defined for
  every sequence of couplings, and the flow is the recursion `flow` of `Proof/CouplingFlow.lean`
  with the coefficient `historyStepBeta` (plus `β^c`) of the history, whose value at the step `k`
  reads the history up to `k` only (`historyStepBeta_congr`), as the flow requires.
* **The cut-offs** in the moments are those of the construction (`stepCutoff`), so the coefficients
  are functions of the couplings and of the thresholds `ϑ_j` (the implementation notes of
  `Core/StepMoment.lean`).
* **Totality.**  `limUnder` makes the coefficient total; what it is when the limit exists is
  `tendsto_stepMoment_stepBeta`.  `β_0 = 0`: there is no step `0`.  The recursion is well-founded
  recursion on the step (`termination_by`); its equation is `stepBeta_succ`.

## References

* [WL] `def:construction` and the paragraph after it, `def:tube-parameters`,
  `eq:beta-definition`, `eq:polarisation-coefficient`, `eq:beta-split`, `lem:infinite-volume`.
* Core `thm:small-field-step`, `def:polarisation`, `cor:infinite-volume-coefficient`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace ZeroCouplingSetting

/-! ### The coefficients -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (ϑ g : ℕ → ℝ)

variable {P ϑ g} in
/-- **The moment of the step `n + 1` reads the couplings and thresholds of the steps `0, …, n` and
the coefficients `β_1, …, β_n` only** ([WL] `eq:polarisation-coefficient`): the step functional
does (`stepFunctional_congr`). -/
theorem stepMoment_congr {ϑ' g' β β' : ℕ → ℝ} {n : ℕ} (hg : ∀ i ≤ n, g i = g' i)
    (hβ : ∀ i < n, β (i + 1) = β' (i + 1)) (hϑ : ∀ i ≤ n, ϑ i = ϑ' i) (m : ℕ) :
    P.stepMoment ϑ g β n m = P.stepMoment ϑ' g' β' n m :=
  congrArg (polarisationBeta (d := 2)) (P.stepFunctional_congr hg hβ
    (fun i hi ↦ by simp only [stepCutoff, hϑ i hi]) m)

/-- **The coefficients `β_1, β_2, …` of the first family** ([WL] `eq:beta-definition`), for the
couplings `g` and the thresholds `ϑ` of the steps: `β_0 = 0` and, by strong recursion,

`β_{n+1} = limUnder atTop (m ↦ β(𝐄^{(n+1)}_m))`,

the moment `stepMoment` formed with the coefficients `β_1, …, β_n` already defined.  The limit
exists for small couplings and thresholds (`eventually_tendsto_stepMoment`, [WL]
`lem:infinite-volume`(iii)); `limUnder` makes the definition total.  `β_{n+1}` reads `g_0, …, g_n`
and `ϑ_0, …, ϑ_n` only (`stepBeta_congr`).

This departs from [WL] `lem:infinite-volume`(iv) ("the limits depend on the couplings and on the
constants of the construction only") in that the coefficient depends on the thresholds `ϑ_j` of
the cut-offs of the fluctuation fields, which the construction takes from the tube
(`def:tube-parameters`(ii)); the source's own definition (the cut-offs of `def:construction`)
makes them depend on these numbers.  The coefficients `β^c_j` of the second family do not enter:
the first family is formed with the families `𝐄^{(j)}` and the numbers `β_j` only (Core
`thm:collected-step`). -/
def stepBeta : ℕ → ℝ
  | 0 => 0
  | n + 1 => limUnder atTop fun m ↦
      P.stepMoment ϑ g (fun i ↦ if _ : i ≤ n then stepBeta i else 0) n m
termination_by n => n

@[simp]
theorem stepBeta_zero : P.stepBeta ϑ g 0 = 0 := by
  rw [stepBeta]

/-- **The recursion of the coefficients** ([WL] `eq:beta-definition`): `β_{n+1}` is the limit of
the moments of the step `n + 1` formed with the coefficients `β_1, …, β_n`
(`stepFunctional_congr`: the moment reads no other coefficient). -/
theorem stepBeta_succ (n : ℕ) :
    P.stepBeta ϑ g (n + 1) = limUnder atTop (P.stepMoment ϑ g (P.stepBeta ϑ g) n) := by
  rw [stepBeta]
  exact congrArg (limUnder atTop) (funext <| stepMoment_congr (fun _ _ ↦ rfl)
    (fun i hi ↦ by simp [show i + 1 ≤ n from hi]) (fun _ _ ↦ rfl))

/-- **When the moments converge, they converge to `β_{n+1}`.** -/
theorem tendsto_stepMoment_stepBeta {n : ℕ}
    (h : ∃ b, Tendsto (P.stepMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 b)) :
    Tendsto (P.stepMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 (P.stepBeta ϑ g (n + 1))) := by
  rw [stepBeta_succ]
  exact tendsto_nhds_limUnder h

variable {P ϑ g} in
/-- **`β_{j}`, `j ≤ n + 1`, reads the couplings and thresholds of the steps `0, …, n` only**
([WL] `lem:infinite-volume`(iv)): the moment of the step `j` reads the couplings, cut-offs and
coefficients of the steps up to `j` (`stepFunctional_congr`), by strong induction. -/
theorem stepBeta_congr {ϑ' g' : ℕ → ℝ} {n : ℕ} (hg : ∀ i ≤ n, g i = g' i)
    (hϑ : ∀ i ≤ n, ϑ i = ϑ' i) : ∀ j ≤ n + 1, P.stepBeta ϑ g j = P.stepBeta ϑ' g' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases j with _ | k
    · simp
    · rw [stepBeta_succ, stepBeta_succ]
      exact congrArg (limUnder atTop) (funext <| stepMoment_congr (fun i hi ↦ hg i (by omega))
        (fun i hi ↦ ih (i + 1) (by omega) (by omega)) (fun i hi ↦ hϑ i (by omega)))

/-- **The coefficient `β_{k+1}` of a history** `(x_0, …, x_k)` of inverse squares, the form in
which the flow `x_{k+1} = x_k - β_{k+1} - β^c_{k+1}` of [WL] `def:construction` takes it
(`flow`): `stepBeta` at the couplings `g_j = x_j^{-1/2}`. -/
def historyStepBeta (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  P.stepBeta ϑ (fun j ↦ (√(x j))⁻¹) (k + 1)

variable {P ϑ} in
/-- **The coefficient of the step `k + 1` reads the history `x_0, …, x_k` only**, so that it is a
coefficient of the flow (`flow`, whose state at the step `k` agrees with the flow up to `k`). -/
theorem historyStepBeta_congr {k : ℕ} {x x' : ℕ → ℝ} (h : ∀ j ≤ k, x j = x' j) :
    P.historyStepBeta ϑ k x = P.historyStepBeta ϑ k x' :=
  stepBeta_congr (fun j hj ↦ by rw [h j hj]) (fun _ _ ↦ rfl) (k + 1) le_rfl

/-! ### The split at zero coupling -/

/-- **[WL] `eq:beta-split`**: if the moments at zero coupling converge to `b_{n+1}`
(`zeroCouplingCoeff`), the moments of the fluctuation part converge to `f`, and eventually the
moment of the step is the sum of the two, then `β_{n+1} = b_{n+1} + f`. -/
theorem stepBeta_succ_eq_add_of_tendsto {n : ℕ} {f : ℝ}
    (hZ : Tendsto (zeroCouplingMoment P n) atTop (𝓝 (zeroCouplingCoeff P n)))
    (hfl : Tendsto (P.fluctMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 f))
    (hsplit : ∀ᶠ m in atTop, P.stepMoment ϑ g (P.stepBeta ϑ g) n m =
      zeroCouplingMoment P n m + P.fluctMoment ϑ g (P.stepBeta ϑ g) n m) :
    P.stepBeta ϑ g (n + 1) = zeroCouplingCoeff P n + f := by
  rw [stepBeta_succ]
  exact ((hZ.add hfl).congr' (hsplit.mono fun _ h ↦ h.symm)).limUnder_eq

/-! ### The infinite volume -/

/-- **If the moments of the fluctuation part converge, so do those of the step** ([WL]
`eq:beta-split`, `lem:infinite-volume`(iii)): for a simple group, in the regime, for couplings and
thresholds of a small step and any coefficients `β`, if the moments `β(𝐄^{(n+1)}_{fl,m})` converge
to `f`, the moments of the step converge to `b_{n+1} + f`: the moments at zero coupling converge to
`b_{n+1}` (`tendsto_zeroCouplingMoment`), and the moment of the step is the sum of the two on every
torus of the chain (`eventually_polarisationBeta_stepFunctional`, at the thresholds
`ϑ_j ≤ γ`). -/
theorem eventually_tendsto_stepMoment_of_tendsto_fluctMoment [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ γ > (0 : ℝ), ∀ (C : ℝ) (ϑ g β : ℕ → ℝ),
      IsStepRegime γ C ϑ g → ∀ (n : ℕ) (f : ℝ), Tendsto (P.fluctMoment ϑ g β n) atTop (𝓝 f) →
        Tendsto (P.stepMoment ϑ g β n) atTop (𝓝 (zeroCouplingCoeff P n + f)) := by
  filter_upwards [tendsto_zeroCouplingMoment hsimple, eventually_polarisationBeta_stepFunctional]
    with P hZ ⟨ε, hε, hsplit⟩
  refine ⟨ε, hε, fun C ϑ g β h n f hf ↦ ((hZ n).add hf).congr' ?_⟩
  refine .of_forall fun m ↦ ?_
  exact (hsplit g β (stepCutoff ϑ) ϑ h.g_pos (fun j ↦ ⟨h.isStepCutoff j, h.ϑ_le j⟩) n m).symm

/-- **The moments of the family of the fluctuation integral converge** along the chain ([WL]
`lem:infinite-volume`(iii): "and so do the limits of the moments of the families `𝐄^{(n)}_{0,m}`
and `𝐄^{(n)}_{fl,m}`"; Core `cor:infinite-volume-coefficient`, by the agreement of the families of
two tori on their small domains, [WL] `lem:infinite-volume`(ii)): for a simple group, in the
regime, for couplings and thresholds of a small step (`IsStepRegime`), with the coefficients of
the earlier steps given by the recursion (`stepBeta`).

The proof is the induction on the step of [WL] `lem:infinite-volume`: at the steps `i + 1 ≤ n` the
moments of the fluctuation part converge, hence those of the step
(`eventually_tendsto_stepMoment_of_tendsto_fluctMoment`), and their limit is `β_{i+1}`
(`tendsto_stepMoment_stepBeta`); so the coefficients satisfy the hypothesis of the step `n + 1`
(`eventually_exists_tendsto_fluctMoment_of_tendsto_stepMoment`).

It rests on the families of the fluctuation integral (`exists_regularTerms_fluctFunctional_chain`)
and, through the limit `b_{i+1}` of the moments at zero coupling (`tendsto_zeroCouplingMoment`) at
the earlier steps, on the families of order zero
(`exists_localRegularTerms_normalisationFamily_chain`): two projections of
`exists_regularTerms_level_chain`. -/
theorem eventually_exists_tendsto_fluctMoment [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g : ℕ → ℝ,
      IsStepRegime γ C ϑ g → ∀ n : ℕ,
        ∃ f, Tendsto (P.fluctMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 f) := by
  filter_upwards [eventually_exists_tendsto_fluctMoment_of_tendsto_stepMoment hsimple,
    eventually_tendsto_stepMoment_of_tendsto_fluctMoment hsimple]
    with P ⟨γ, hγ, C, hC, hfl⟩ ⟨γ', hγ', hstep⟩
  refine ⟨min γ γ', lt_min hγ hγ', C, hC, fun ϑ g h n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine hfl ϑ g _ (h.mono (min_le_left _ _)) n fun i hi ↦ ?_
    obtain ⟨f, hf⟩ := ih i hi
    exact P.tendsto_stepMoment_stepBeta ϑ g
      ⟨_, hstep C ϑ g _ (h.mono (min_le_right _ _)) i f hf⟩

/-- **The moments of the step and of its fluctuation part converge** ([WL]
`lem:infinite-volume`(iii), with `eq:beta-split`): for a simple group, in the regime, for
couplings and thresholds of a small step, the moments of the fluctuation part converge to some `f`
(`eventually_exists_tendsto_fluctMoment`) and the moments of the step to `b_{n+1} + f`
(`eventually_tendsto_stepMoment_of_tendsto_fluctMoment`). -/
theorem eventually_exists_tendsto_moments [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g : ℕ → ℝ,
      IsStepRegime γ C ϑ g → ∀ n : ℕ, ∃ f,
        Tendsto (P.fluctMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 f) ∧
        Tendsto (P.stepMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 (zeroCouplingCoeff P n + f)) := by
  filter_upwards [eventually_exists_tendsto_fluctMoment hsimple,
    eventually_tendsto_stepMoment_of_tendsto_fluctMoment hsimple]
    with P ⟨γ, hγ, C, hC, hfl⟩ ⟨γ', hγ', hstep⟩
  refine ⟨min γ γ', lt_min hγ hγ', C, hC, fun ϑ g h n ↦ ?_⟩
  obtain ⟨f, hf⟩ := hfl ϑ g (h.mono (min_le_left _ _)) n
  exact ⟨f, hf, hstep C ϑ g _ (h.mono (min_le_right _ _)) n f hf⟩

/-- **[WL] `eq:beta-split` in the regime**: for a simple group, for couplings and thresholds of a
small step, `β_{n+1} = b_{n+1} + β^∞(𝐄^{(n+1)}_{fl})`, the limit of the moments of the fluctuation
part added to the coefficient at zero coupling (`eventually_exists_tendsto_moments`,
`stepBeta_succ`). -/
theorem eventually_stepBeta_succ_eq_add [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g : ℕ → ℝ,
      IsStepRegime γ C ϑ g → ∀ n : ℕ,
        P.stepBeta ϑ g (n + 1) =
          zeroCouplingCoeff P n + limUnder atTop (P.fluctMoment ϑ g (P.stepBeta ϑ g) n) := by
  filter_upwards [eventually_exists_tendsto_moments hsimple] with P ⟨γ, hγ, C, hC, h⟩
  refine ⟨γ, hγ, C, hC, fun ϑ g hs n ↦ ?_⟩
  obtain ⟨f, hf, hstep⟩ := h ϑ g hs n
  rw [stepBeta_succ, hstep.limUnder_eq, hf.limUnder_eq]

/-- **The moments of the step converge to `β_{n+1}`** ([WL] `lem:infinite-volume`(iii)): for a
simple group, in the regime, for couplings and thresholds of a small step, the moments of the
step `n + 1` on the tori of the chain converge (`eventually_exists_tendsto_moments`), hence to
`β_{n+1}` (`tendsto_stepMoment_stepBeta`). -/
theorem eventually_tendsto_stepMoment [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g : ℕ → ℝ,
      IsStepRegime γ C ϑ g → ∀ n : ℕ,
        Tendsto (P.stepMoment ϑ g (P.stepBeta ϑ g) n) atTop (𝓝 (P.stepBeta ϑ g (n + 1))) := by
  filter_upwards [eventually_exists_tendsto_moments hsimple] with P ⟨γ, hγ, C, hC, h⟩
  refine ⟨γ, hγ, C, hC, fun ϑ g hs n ↦ ?_⟩
  obtain ⟨f, -, hstep⟩ := h ϑ g hs n
  exact P.tendsto_stepMoment_stepBeta ϑ g ⟨_, hstep⟩

/-- **The coefficients of the recursion are the limits of the moments** ([WL] `eq:beta-definition`):
for a simple group, in the regime, for couplings and thresholds of a small step, `stepBeta`
satisfies the condition `HasLimitCoefficients` under which the families of the levels exist
(`exists_regularTerms_level_chain`), at every step (`eventually_tendsto_stepMoment`). -/
theorem eventually_hasLimitCoefficients_stepBeta [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g : ℕ → ℝ,
      IsStepRegime γ C ϑ g → ∀ n : ℕ, P.HasLimitCoefficients ϑ g (P.stepBeta ϑ g) n :=
  (eventually_tendsto_stepMoment hsimple).mono fun _ ⟨γ, hγ, C, hC, h⟩ ↦
    ⟨γ, hγ, C, hC, fun ϑ g hs _ i _ ↦ h ϑ g hs i⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
