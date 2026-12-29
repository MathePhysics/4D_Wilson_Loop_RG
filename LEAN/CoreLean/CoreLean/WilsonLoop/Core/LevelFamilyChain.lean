module

public import CoreLean.WilsonLoop.Core.LevelFamilyAssembly
public import CoreLean.WilsonLoop.Core.RegularTermsAdd

/-!
# The families of the levels along the chain — `lem:infinite-volume`(ii)

The first family of the step `j + 1` is `𝐄^{(j+1)} = 𝐄^{(j+1)}_0 + 𝐄^{(j+1)}_fl` ([WL]
`eq:beta-split`, Core `eq:step-family`), with the family of order zero `𝐄_0 = (𝖤^d + 𝖹)/N_X`, whose
total at the minimal configurations is `log Z^{(j)}` ([WL] `lem:zero-coupling-family`), and the
family `𝐄_fl = 𝖤/N_X` of the fluctuation integral, whose total is the logarithm of that integral
(Core `thm:fluctuation-integral`, `eq:step-torus-identity`).  Core `thm:small-field-step` says that
these are families of regular terms with constants which depend on neither the step nor the torus,
and [WL] `lem:infinite-volume`(ii) that the families of two tori of the chain `𝔗_∞` agree on the
domains which are small in the smaller torus, because the earlier steps are made on both tori with
the same couplings and the same coefficients `β_1, β_2, …`.

This file states both together (`ZeroCouplingSetting.exists_regularTerms_level_chain`), for all the
levels `j + 1 ≤ n + 1` of the tori of the chain for a step `n + 1`, with one choice of the numbers
of the families before the regime and one of their constants in it. It is proved by induction on the
level from the step of the induction
(`ZeroCouplingSetting.exists_regularTerms_regularLevelSets_step`). The statements for the two parts
are its projections: `exists_localRegularTerms_normalisationFamily_chain`
(`Core/LevelOrderZeroFamily.lean`) for `𝐄_0`, and `exists_regularTerms_fluctFunctional_chain`
(`Core/FluctuationFamilyChain.lean`) for `𝐄_fl` at the last level.

## Main statements

* `ZeroCouplingSetting.exists_regularTerms_regularLevelSets_step`: the families of order
  zero give the normalisations on the regular minimal configurations of every level; and if the
  step functionals of the levels below are given on the regular minimal configurations by families
  which are continuous in a parameter of the couplings, so is the step functional of the level, with
  the same constants.
* `ZeroCouplingSetting.exists_hasStepFamilyChainOver`: the same without the hypothesis on the levels
  below, by strong induction on the level.
* `ZeroCouplingSetting.exists_regularTerms_regularLevelSets`: hence families for the two parts, the
  one of the fluctuation integral being the difference `𝐄_fl = 𝐄 - 𝐄_0`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_regularTerms_level_chain`: hence, along the chain
  and at every level, the families of order zero and the families of the fluctuation integral are
  regular with common constants, give the two parts of the step functional, and agree on the small
  domains.
* `ZeroCouplingSetting.HasNormalisationFamilyChain.hasFamilyChain_levelStepFunctional`: families of
  the two parts of a level along the chain, with the same numbers, give families of its whole step
  functional, the sums of the two ([WL] `eq:beta-split`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_regularTerms_levelStepFunctional_chain`: hence the
  same for the whole first families and the step functionals of the levels.

## Implementation notes

* **The induction is on the whole family, with one bound.**  The potentials of the step `j + 1`
  contain the whole families `𝐄^{(i)}` of the earlier levels (Core `def:old-terms`), and Core
  `thm:small-field-step` has one bound `E_0` for them, in the hypothesis and in the conclusion: the
  three parts of the new family are at most `E_0/3` each.  With a hypothesis on the parts `𝐄_0` and
  `𝐄_fl`, each with the bound `E₀`, the old families would have the bound `2 E₀`, for which the
  theorem is not stated.  So the step is stated for the whole family.  The part `𝐄_fl` is the
  difference `𝐄 - 𝐄_0` afterwards, with the sum of the two bounds, as in [WL] `prop:coefficients`.
* **The parameter.**  Core `thm:small-field-step`(v): if the couplings, the coefficients and the old
  families are continuous in a parameter `h` of a metric space, at the real pairs, so is the new
  family.  The families of the induction are therefore functions of `h`
  (`HasStepFamilyChainOver`); without a parameter it is a point.  The parameter space is a
  metric space in any universe.  Upstream's `StepTheorem.cont` is stated for the metric spaces in
  `Type`; this is enough, since the continuity is a matter of sequences.
* **All the levels of one chain.**  Families of regular terms are not transported between the units
  of two steps (`def:regular-terms` is stated in the units of a sequence of domains), so the old
  families are needed on the tori of the one chain of the step `n + 1`: hence every level `j`, as
  the family of order zero has it.  The Core states `thm:small-field-step` in this way, at every
  `n < k` for the spacings `a_0, …, a_k` of a torus.
* **What it says beyond its two projections**: the numbers `K` and the constants `α` are the same
  for both parts, and the families are given at every level and not at the last one only.  Both
  are in Core `thm:small-field-step`, whose numbers `κ` and `M ≥ M''(κ, B_r)` are any large ones and
  whose constants `(ᾱ₀, ᾱ₁, E₀)` depend on `κ`, `M`, `B_r`, `L` and `G` only.
* **The order of the choices** is that of the Core: `K` (with `κ`) before the regime, that is,
  before `M = L^e`; then `α`, then the regular constant `ρ` of the sets, and after it the bounds
  `γ`, `C` of the couplings and thresholds, all of them before the step `n`, the torus `𝕋_m`, the
  level `j` and `ϑ`, `g`, `β`.
* **The coefficients** are a sequence `β` of which the statement assumes, at the level `j + 1`, that
  `β_{i+1}` is the limit of the moments of the step `i + 1` for `i < j` (`HasLimitCoefficients`). At
  `j = 0` nothing is assumed: the first step has no old terms (`torusOldAction_zero`) and reads no
  coefficient.
* **What the induction carries.**  The moments read the functional of a level near `B = 0` only, on
  a neighbourhood which may depend on the torus (`HasFamilyChain`).  The step reads the old
  functionals at the averages of `U_j(A)` for all the fluctuations `A` with `g_j ‖A(b)‖ < ϑ_j`
  (`torusOldAction`, `torusExponent`), so the induction carries the identity
  `eq:step-torus-identity` on a set which does not shrink with the torus or the level, as the Core
  states it (`thm:small-field-step`(iii), at regular data).  The set is that of the regular minimal
  configurations of the level, `chainRegularLevel n m ρ (j + 1)`, with one constant `ρ` for all the
  levels (`regularLevelSets`).
* **Why the set closes under the induction** (our addition to the argument of the Core, where the
  old terms are families on the pair spaces and no such relation is stated). For `U` in the set of
  the level `j + 1`, the moved minimiser `U_j(A)` is regular at the level `j` with the constant
  `ρ/L² + C_U ϑ_j`, where the constant `C_U` of the moved minimiser does not depend on the level;
  this is at most `ρ` for small thresholds (`eventually_mapsTo_chainRegularLevel`), which is a
  condition on `γ` after `ρ`. The minimal configurations of its averages at the levels `1 ≤ i ≤ j`
  are regular with the same `ρ` (`exists_chainAverageMinimiser_mem_chainRegularLevel`). `C_U` is not
  the `C` of `IsStepRegime γ C`. A bound of the data `e^{iB}` of the level does not close in this
  way: the data of the level below are `e^{iB'}` up to a gauge transformation, with
  `‖B'‖_∞ ≤ C₁ ϑ_j + C₂ ‖B‖_∞`, and nothing makes `C₂` less than `1`.

## The proof of the step

The families are those of upstream's `thm:small-field-step` on the tori of the chain, all with the
same numbers and potentials (`exists_levelStep`), formed at data with `ε₁ = 0`, with the old
families of `exists_isOldFamilyChain` and the coefficients `β_1, …, β_j` of the statement.  The
clauses are read from the conclusions of the theorem in `Core/LevelFamilyAssembly.lean`; the
identity is the comparison of the fluctuation integral of a step with that of its level
(`eventually_levelFluctuationStep`).  Here we choose the constants: `α`, then `ρ` for which the
regular minimal configurations are configurations of data of a step
(`eventually_exists_stepData_of_mem_chainRegularLevel`), then `γ`.

## References

* [WL] `lem:infinite-volume`(ii), `lem:zero-coupling-family`, `eq:zero-coupling-family`,
  `eq:beta-split`, `eq:beta-definition`.
* Supplement `S-lem:zero-order-family`.
* Core `def:regular-terms`, `def:old-terms`, `lem:pair-terms`(ii), (iii),
  `prop:localised-action`, `thm:fluctuation-integral`, `prop:coupling-continuity`,
  `thm:small-field-step`, `def:reference-coefficient`, `eq:small-domain-agreement`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge Cover

universe u

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **The whole first families of a level along the chain, from their two parts** ([WL]
`eq:beta-split`, Core `eq:step-family`): if families along the chain give the normalisations
`Z^{(j)}` of the level `j + 1` at the minimal configurations, with the numbers `K` and the constants
`α` (`HasNormalisationFamilyChain`, the families `𝐄_0` of order zero), and families along the chain
with the same numbers and constants `α'` give the logarithms of the fluctuation integrals of the
level (`HasFamilyChain`, the families `𝐄_fl`), then the sums `𝐄 = 𝐄_0 + 𝐄_fl` are families along
the chain which give the step functionals of the level (`levelStepFunctional`), with the numbers `K`
and the constants `α.add α'`. -/
theorem HasNormalisationFamilyChain.hasFamilyChain_levelStepFunctional [ConnectedSpace G.carrier]
    {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L} {α α' : RegularFamilyConstants}
    {n : ℕ} {j : Fin (n + 1)} {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ}
    (h₀ : P.HasNormalisationFamilyChain K α j)
    (hfl : P.HasFamilyChain K α' j fun m ↦ P.levelFluctFunctional g β χ n m j) :
    P.HasFamilyChain K (α.add α') j fun m ↦ P.levelStepFunctional g β χ n m j := by
  simp only [levelStepFunctional_eq_add]
  exact h₀.hasFamilyChain_levelFunction.add hfl

/-- **The step of the induction on the levels** (Core `thm:small-field-step`(i)–(iii) with
`lem:pair-terms`; [WL] `lem:infinite-volume`(ii), `lem:zero-coupling-family` with Supplement
`S-lem:zero-order-family`): for `L` odd and at least `49` and `𝔤` simple there are numbers `K` of
families of terms, chosen before the regime, such that in the regime there are constants `α` and a
regular constant `ρ > 0` with the following two properties.

* **The families of order zero.** At every level `j + 1 ≤ n + 1` of every step there are families
  along the chain which give the normalisation `Z^{(j)}` on the regular minimal configurations of
  the level with the constant `ρ` (`regularLevelSets`, `HasNormalisationFamilyChainOn`).
* **The whole families.**  There are `γ > 0` and `C > 0` such that the following holds for
  thresholds `ϑ`, a metric space of parameters `h`, and couplings `g(h)` and coefficients `β(h)`,
  where `ϑ`, `g(h)` are those of a small step for every `h` (`IsStepRegime γ C`).  Let
  `j + 1 ≤ n + 1` be a level of a step at which the `β_i(h)`, `1 ≤ i ≤ j`, are the limits of the
  moments (`HasLimitCoefficients`) and, with the `g_i(h)`, `i ≤ j`, continuous in `h`.  If the step
  functionals of all the levels `i + 1 < j + 1` are given on the regular minimal configurations by
  families along the chain which are continuous in `h` at the real pairs, with the numbers `K` and
  the constants `α` (`HasStepFamilyChainOver`), then so is the step functional of the level `j + 1`.

None of the choices depends on `n`, `m`, `j`, `ϑ`, `g`, `β` or the space of the parameters, and the
constants `α` and `ρ` of the conclusion are those of the hypothesis: as in the Core, one bound `E₀`
for the whole family (`thm:small-field-step`(i), where `E_0 = max{1, 3C_det, 66d(M+1)⁴e^{15κ}}`
leaves a third of it to each of the three parts of the new family).  The step functional is given
through its exponential and with one constant for each torus, as in Core `eq:step-torus-identity`:
the set may be disconnected, so that a logarithm could be off by a multiple of `2πi`.  This is
enough for the hypothesis of the next step, which reads exponentials of differences of the old
action (`torusExponent_eq`).

That the moves of the fluctuations stay in the set, by the relation `ρ/L² + C_U ϑ_j ≤ ρ`, is our
addition to the argument of the Core; see the module documentation. -/
theorem exists_regularTerms_regularLevelSets_step [ConnectedSpace G.carrier] (hL : Odd L)
    (h49 : 49 ≤ L) (hsimple : G.IsSimple) :
    ∃ K : RegularFamilyNumbers G L, ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
      ∃ α : RegularFamilyConstants, ∃ ρ > (0 : ℝ),
        (∀ (n : ℕ) (j : Fin (n + 1)),
          P.HasNormalisationFamilyChainOn K α j (P.regularLevelSets ρ j)) ∧
        ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ϑ : ℕ → ℝ) {Pm : Type u} [MetricSpace Pm]
          (g β : Pm → ℕ → ℝ), (∀ h, IsStepRegime γ C ϑ (g h)) →
          ∀ (n : ℕ) (j : Fin (n + 1)), (∀ h, P.HasLimitCoefficients ϑ (g h) (β h) j) →
            (∀ i ≤ (j : ℕ), Continuous fun h ↦ g h i) →
            (∀ i ≤ (j : ℕ), 1 ≤ i → Continuous fun h ↦ β h i) →
            (∀ i < j,
              P.HasStepFamilyChainOver K α g β (stepCutoff ϑ) i (P.regularLevelSets ρ i)) →
              P.HasStepFamilyChainOver K α g β (stepCutoff ϑ) j (P.regularLevelSets ρ j) := by
  have := hsimple.nontrivial_lieSpace G.lieInput_of_compactSpace
  obtain ⟨𝔰, -, H⟩ := exists_levelStep hL h49 hsimple le_rfl
  obtain ⟨c, hc, hold⟩ := exists_isOldFamilyChain.{u} hL (by omega : 28 ≤ L) 𝔰.K
  refine ⟨𝔰.K, ?_⟩
  filter_upwards [H c hc, eventually_exists_stepData_one 𝔰.stepDataExist,
    eventually_exists_stepData_of_mem_chainRegularLevel 𝔰.stepDataExist 𝔰.one_le_B₃,
    eventually_hasStepFamilyChainOver_of_hasLevelSteps.{u} hL h49 𝔰]
    with P ⟨hM, α, cloc, γ, C, hα, hcloc, hγ, hC, H⟩ hD₀ ⟨c₁, hc₁, hD⟩ hstep
  obtain ⟨ρ₁, hρ₁, hzero⟩ := P.exists_hasNormalisationFamilyChainOn_of_hasLevelSteps hsimple
  obtain ⟨ρ₂, hρ₂, hstep⟩ := hstep hM α
  have hB₃ : 0 < 𝔰.B₃ := zero_lt_one.trans_le 𝔰.one_le_B₃
  let ρ := min (min ρ₁ ρ₂) (min c₁ (cloc / 𝔰.B₃) / 2)
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) (half_pos (lt_min hc₁ (div_pos hcloc hB₃)))
  have h2ρ : 2 * ρ ≤ min c₁ (cloc / 𝔰.B₃) := by
    linarith [min_le_right (min ρ₁ ρ₂) (min c₁ (cloc / 𝔰.B₃) / 2)]
  have hdata (n : ℕ) (j : Fin (n + 1)) : P.HasLevelData 𝔰 cloc ρ j := by
    refine ⟨fun m ↦ (hD₀ n m j j.is_le).imp fun _ h ↦ h.2, fun m U hU ↦ ?_⟩
    obtain ⟨D, -, hDε, hDU⟩ :=
      hD ρ (2 * ρ) hρ.le le_rfl (h2ρ.trans (min_le_left _ _)) n m j j.is_le U hU
    refine ⟨D, ?_, hDU⟩
    rw [hDε, ← le_div_iff₀' hB₃]
    exact h2ρ.trans (min_le_right _ _)
  obtain ⟨ε, hε, hstep⟩ := hstep ρ hρ ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨α, ρ, hρ, fun n j ↦ ?_, min γ ε, lt_min hγ hε, C, hC, ?_⟩
  · obtain ⟨ϑ, g, hg⟩ := exists_isStepRegime hγ hC
    obtain ⟨𝔫, 𝒱, -, -, hX⟩ := H j.is_le (hg.ϑ_pos j) (hg.ϑ_le j)
    exact hzero ρ hρ ((min_le_left _ _).trans (min_le_left _ _)) hX hg hcloc (hdata n j)
  · intro ϑ Pm _ g β hg n j hβ hgc hβc hlev
    obtain _ | ⟨⟨h₀⟩⟩ := isEmpty_or_nonempty Pm
    · exact hasStepFamilyChainOver_iff.2 isEmptyElim
    obtain ⟨𝔫, 𝒱, hεf, hrM, hX⟩ :=
      H j.is_le ((hg h₀).ϑ_pos j) (((hg h₀).ϑ_le j).trans (min_le_left _ _))
    have hX' : P.HasLevelSteps 𝔰 hM α cloc (min γ ε) C ϑ j.is_le 𝔫 𝒱 := fun m D hD 𝒞 _ hg hgj ↦
      hX m D hD 𝒞 (hg.mono (min_le_left _ _)) hgj
    exact hstep hX' hεf hrM (min_le_right _ _) hcloc (hdata n j) hg hβ (hgc j le_rfl) hβc
      (hold P α hα hlev hM)

/-- **The whole families of the levels on the regular minimal configurations** (Core
`thm:small-field-step`(i)–(iii), (v), `eq:step-torus-identity`, and the induction of
`prop:coupling-continuity` for given continuous coefficients; [WL] `lem:infinite-volume`(ii)): the
statement of `exists_regularTerms_regularLevelSets_step` without the hypothesis on the levels below,
by strong induction on the level. -/
theorem exists_hasStepFamilyChainOver [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L)
    (hsimple : G.IsSimple) :
    ∃ K : RegularFamilyNumbers G L, ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
      ∃ α : RegularFamilyConstants, ∃ ρ > (0 : ℝ),
        (∀ (n : ℕ) (j : Fin (n + 1)),
          P.HasNormalisationFamilyChainOn K α j (P.regularLevelSets ρ j)) ∧
        ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (ϑ : ℕ → ℝ) {Pm : Type u} [MetricSpace Pm]
          (g β : Pm → ℕ → ℝ), (∀ h, IsStepRegime γ C ϑ (g h)) →
          ∀ (n : ℕ) (j : Fin (n + 1)), (∀ h, P.HasLimitCoefficients ϑ (g h) (β h) j) →
            (∀ i ≤ (j : ℕ), Continuous fun h ↦ g h i) →
            (∀ i ≤ (j : ℕ), 1 ≤ i → Continuous fun h ↦ β h i) →
              P.HasStepFamilyChainOver K α g β (stepCutoff ϑ) j (P.regularLevelSets ρ j) := by
  obtain ⟨K, hK⟩ := exists_regularTerms_regularLevelSets_step.{u} (G := G) hL h49 hsimple
  refine ⟨K, hK.mono fun P ⟨α, ρ, hρ, h₀, γ, hγ, C, hC, hstep⟩ ↦
    ⟨α, ρ, hρ, h₀, γ, hγ, C, hC, fun ϑ Pm _ g β h n j ↦ ?_⟩⟩
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    refine fun hβ hgc hβc ↦ hstep ϑ g β h n j hβ hgc hβc fun i hi ↦ ?_
    have hij : (i : ℕ) ≤ j := Fin.le_def.1 hi.le
    exact ih i hi (fun x ↦ (hβ x).mono hij) (fun k hk ↦ hgc k (hk.trans hij))
      fun k hk ↦ hβc k (hk.trans hij)

/-- **The families of the two parts of the levels on the regular minimal configurations** (Core
`thm:small-field-step`(i)–(iii), `eq:step-torus-identity`; [WL] `lem:infinite-volume`(ii),
`eq:beta-split`): along the chain and at every level there are families which give the
normalisation, and families which give the fluctuation integral, on the regular minimal
configurations.  The latter are the differences `𝐄_fl = 𝐄 - 𝐄_0` of the whole families
(`exists_hasStepFamilyChainOver`) and the families of order zero, with the sum of the two bounds
([WL] `prop:coefficients`). -/
theorem exists_regularTerms_regularLevelSets [ConnectedSpace G.carrier] (hL : Odd L)
    (h49 : 49 ≤ L) (hsimple : G.IsSimple) :
    ∃ K : RegularFamilyNumbers G L, ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
      ∃ α : RegularFamilyConstants, ∃ ρ > (0 : ℝ),
        (∀ (n : ℕ) (j : Fin (n + 1)),
          P.HasNormalisationFamilyChainOn K α j (P.regularLevelSets ρ j)) ∧
        ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g β : ℕ → ℝ, IsStepRegime γ C ϑ g →
          ∀ (n : ℕ) (j : Fin (n + 1)), P.HasLimitCoefficients ϑ g β j →
            P.HasFluctFamilyChainOn K α g β (stepCutoff ϑ) j (P.regularLevelSets ρ j) := by
  obtain ⟨K, hK⟩ := exists_hasStepFamilyChainOver.{0} (G := G) hL h49 hsimple
  refine ⟨K, ?_⟩
  filter_upwards [hK, eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel hL
    K.isAdmissible] with P ⟨α, ρ, hρ, h₀, γ, hγ, C, hC, hwhole⟩ hpair
  refine ⟨α.add α, ρ, hρ, fun n j ↦ HasLocalFamilyChain.mono (h₀ n j) (min_le_left _ _)
    (min_le_left _ _) (le_add_of_nonneg_right α.E₀_pos.le), γ, hγ, C, hC,
    fun ϑ g β h n j hβ hM ↦ ?_⟩
  obtain ⟨ρ₀, hρ₀, hpair⟩ := hpair hM _ α.α₀_pos
  -- the whole families, for the space of parameters with one point
  have hE := (hwhole ϑ (fun _ : Unit ↦ g) (fun _ ↦ β) (fun _ ↦ h) n j (fun _ ↦ hβ)
    (fun _ _ ↦ continuous_const) fun _ _ _ ↦ continuous_const).at_point ()
  exact hE.hasFluctFamilyChainOn hL hρ hρ₀
    (fun _ m U hU X _ ↦ hpair n m j j.is_le U hU α.α₁ α.α₁_pos X) (h₀ n j) hM

/-- **The families of the levels along the chain** ([WL] `lem:infinite-volume`(ii) for the two parts
of the first family, `eq:beta-split`; Core `thm:small-field-step`(i)–(iii), with
`lem:pair-terms`(iii); [WL] `lem:zero-coupling-family` with Supplement `S-lem:zero-order-family`):
for `L` odd and at least `49` and `𝔤` simple there are good derived constants `P₀`, admissible
numbers `A` of a pair setting for them and a rate `κ` (`RegularFamilyNumbers`), such that in the
regime there are constants `α₀, α₁, E₀ > 0` (`RegularFamilyConstants`) with the following two
properties.

* **The families of order zero.**  When the block size `L^e` is above the threshold of the numbers,
  for every torus `𝕋_m` of the chain and every level `j + 1 ≤ n + 1`
  there are on the tori `𝕋_m, 𝕋_{m+1}, …` families with the properties of `def:regular-terms` other
  than the covariance of the sum (`LocalRegularTerms`), which give the normalisations `Z^{(j)}` at
  the minimal configurations (`IsNormalisationFamily`) and agree on the small domains
  (`HasNormalisationFamilyChain`).  This is `exists_localRegularTerms_normalisationFamily_chain`,
  whose docstring has the details.
* **The families of the fluctuation integral.**  There are `γ > 0` and `C > 0` such that, for
  couplings `g` and thresholds `ϑ` of a small step (`IsStepRegime γ C`), for every step `n + 1` and
  every level `j + 1 ≤ n + 1`, if `β_{i+1}` is the limit of the moments of the first family of the
  step `i + 1` for `i < j`, then the functions `B ↦ log ∫ χ^{(j)}(A) e^{Σ_Y 𝐕(Y; A)} dμ_C(A)` of the
  level on the tori of the chain for the step `n + 1` (`levelFluctFunctional`) are given by families
  of regular terms, with the same numbers and constants, which agree on the small domains
  (`HasFamilyChain`).  At `j = n` this is `exists_regularTerms_fluctFunctional_chain`.

The numbers are chosen before the regime, the constants `α` in it and before `γ` and `C`, and none
of them depends on `n`, `m`, `j`, `ϑ`, `g` or `β`: Core `thm:small-field-step` has `κ ≥ κ₃` and
`B_r` first, then the power `M ≥ M''(κ, B_r)` of `L`, then `(ᾱ₀, ᾱ₁, E₀)`, which are functions of
these, and then the bound of `ε^f`.  The one `E₀` bounds both parts; it may be larger than the
Core's, which bounds the whole family.

The potentials of the step contain the counterterms `β_i A(U)` of the earlier steps, `i ≤ j`.  They
are local with bounds uniform in the torus only when `β_i` removes the marginal part of `𝐄^{(i)}`:
Core `thm:small-field-step` asks that `β_i` be a coefficient of `𝐄^{(i)}` with a reference length
(`def:reference-coefficient`), and in infinite volume these are the limits of the moments ([WL]
`lem:infinite-volume`(i)).  The limits are taken along the chains of the steps `i + 1`, and are
those along the chain of the step `n + 1` (`tendsto_levelStepMoment`).

It follows from the families on the regular minimal configurations of the levels
(`exists_regularTerms_regularLevelSets`), which contain the moved minimisers `U_{j+1}(e^{iB})` for
`B` near `0`: for the order zero by gauge invariance, at a regular constant for which the pairs of
the configurations lie in the pair spaces
(`HasNormalisationFamilyChainOn.hasNormalisationFamilyChain`), and for the fluctuation integral by
taking the logarithm (`HasFluctFamilyChainOn.hasFamilyChain`). -/
theorem exists_regularTerms_level_chain [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L)
    (hsimple : G.IsSimple) :
    ∃ K : RegularFamilyNumbers G L, ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
      ∃ α : RegularFamilyConstants,
        (∀ (n : ℕ) (j : Fin (n + 1)), P.HasNormalisationFamilyChain K α j) ∧
        ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g β : ℕ → ℝ, IsStepRegime γ C ϑ g →
          ∀ (n : ℕ) (j : Fin (n + 1)),
            P.HasLimitCoefficients ϑ g β j →
              P.HasFamilyChain K α j fun m ↦ P.levelFluctFunctional g β (stepCutoff ϑ) n m j := by
  obtain ⟨K, hK⟩ := exists_regularTerms_regularLevelSets (G := G) hL h49 hsimple
  refine ⟨K, ?_⟩
  filter_upwards [hK, eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel hL
    K.isAdmissible] with P ⟨α, ρ, hρ, h₀, γ, hγ, C, hC, hfl⟩ hpair
  refine ⟨α, fun n j hM ↦ ?_, γ, hγ, C, hC, fun ϑ g β h n j hβ ↦ (hfl ϑ g β h n j hβ).hasFamilyChain
    hL hρ⟩
  -- the pairs lie in the spaces at a constant `ρ₀`, and the identity holds at `min{ρ, ρ₀}`
  obtain ⟨ρ₀, hρ₀, hpair⟩ := hpair hM _ α.α₀_pos
  refine HasNormalisationFamilyChainOn.hasNormalisationFamilyChain hL (lt_min hρ hρ₀)
    (fun _ m U hU X _ ↦ hpair n m j j.is_le U
      (regularLevelSets_mono (min_le_right ρ ρ₀) j m hU) α.α₁ α.α₁_pos X)
    ((h₀ n j).mono (regularLevelSets_mono (min_le_left ρ ρ₀) j)) hM

/-- **Along the chain, the whole first families of the levels are regular, give the step functionals
and agree on the small domains** ([WL] `lem:infinite-volume`(ii) for `𝐄^{(j+1)}`; Core
`thm:small-field-step`(i)–(iii)): with the hypotheses, the order of the choices and the coefficients
of `exists_regularTerms_level_chain`, the step functionals
`B ↦ log Z^{(j)}(U_{j+1}(e^{iB})) + log ∫ χ^{(j)}(A) e^{Σ_Y 𝐕(Y; A)} dμ_C(A)` of every level
`j + 1 ≤ n + 1` on the tori of the chain for the step `n + 1` (`levelStepFunctional`), whose moments
define the coefficients `β_{j+1}`, are given by families of regular terms which agree on the small
domains (`HasFamilyChain`).  The families are the sums `𝐄 = 𝐄_0 + 𝐄_fl` of the two parts ([WL]
`eq:beta-split`, `HasNormalisationFamilyChain.hasFamilyChain_levelStepFunctional`), so the bound is
twice that of the parts. -/
theorem exists_regularTerms_levelStepFunctional_chain [ConnectedSpace G.carrier] (hL : Odd L)
    (h49 : 49 ≤ L) (hsimple : G.IsSimple) :
    ∃ K : RegularFamilyNumbers G L, ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
      ∃ α : RegularFamilyConstants, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ϑ g β : ℕ → ℝ,
        IsStepRegime γ C ϑ g → ∀ (n : ℕ) (j : Fin (n + 1)),
          P.HasLimitCoefficients ϑ g β j →
            P.HasFamilyChain K α j fun m ↦ P.levelStepFunctional g β (stepCutoff ϑ) n m j := by
  obtain ⟨K, hB⟩ := exists_regularTerms_level_chain (G := G) hL h49 hsimple
  exact ⟨K, hB.mono fun P ⟨α, h₀, γ, hγ, C, hC, hfl⟩ ↦ ⟨α.add α, γ, hγ, C, hC,
    fun ϑ g β h n j hβ ↦ (h₀ n j).hasFamilyChain_levelStepFunctional (hfl ϑ g β h n j hβ)⟩⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
