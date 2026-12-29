module

public import CoreLean.WilsonLoop.Core.StepFunctional
public import CoreLean.WilsonLoop.Core.TrivialBackgroundField
public import CoreLean.WilsonLoop.Core.UnitFluctIntegralBound

/-!
# The old action of a torus at the minimal configurations of its averages

The fluctuation integral of the step `n → n + 1` on a torus (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:small-field-step`(iii), `eq:step-torus-identity`)
reads the old action `E = Σ_τ 𝐄_τ` at the moved minimisers `U_n(A)` of the fluctuations, through
the exponent `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})` (`eq:localised-action`).  The
Core bounds the old action there because the old families are families of regular terms, bounded
on the spaces of pairs (`def:regular-terms`, `def:pair-space`), and the moved minimisers have their
pairs in these spaces at every scale (at the top level by `lem:minimal-sums`(ii), at the levels
below by `lem:restriction` and `prop:space-stability`(ii)).  The old action of the Lean,
`torusOldAction`, reads the old families through the step functionals of the earlier levels at the
averages of the configuration, so the bound is an induction on the levels.  This file proves that
induction, along a chain of sets of configurations which the moves of the fluctuations map into
each other.

The induction rests on a cancellation.  At a configuration `U` which is the minimal configuration
of its own averages, `U = U_{j+1}(M^{j+1} U)`, the old action of the level `j + 1` is

`E_{j+1}(U) = E_j(U) + log Z^{(j)}(U) + log ∫ χ e^{𝐏 + E_j(U_j(A)) - E_j(U)} dμ_Γ - β_{j+1} A(U)
  = log Z^{(j)}(U) + log ∫ χ e^{𝐏 + E_j(U_j(A))} dμ_Γ - β_{j+1} A(U)`,

so that the old action of the earlier levels at `U` itself drops out.  In the closed form
`Z^{(j)}(U) = z^{(j)}(U) ∫ e^{-⟨A, Γ A⟩/2} dA` the Gaussian integral cancels the normalisation of
`μ_Γ`, and its density the term `⟨A, Γ A⟩/2` of the remainder, so that the old action of the
level `j + 1` at `U` is bounded above by the bounds of the factor `z^{(j)}` of the central bonds,
of `𝐏 - ⟨A, Γ A⟩/2` and of the old action of the level `j` at the moved minimisers `U_j(A)` of
the fluctuations of the step `j → j + 1`.

## Main definitions

* `torusMovedUnitFluctData` removes the old action from the background constant.
* `torusMovedExponent`: `𝐏^{(n)}(g; A) + E(U_n(A))`, the exponent `Σ_Y 𝐕(Y; A)` of the fluctuation
  integral without its constant `-E(U_{n+1})`; `torusMovedIntegral`: its integral
  `∫ χ^{(n)}(A) e^{𝐏^{(n)}(g; A) + E(U_n(A))} dμ_Γ(A)`.
* `IsOldActionChain`: **a chain of configurations for the old action**, sets `𝒰_j` of
  configurations, `j ≤ n`, which are the minimal configurations of their averages, which the moves
  of the fluctuations of the step `j → j + 1` map from `𝒰_{j+1}` into `𝒰_j`, and at which the form
  `Γ` is positive definite, the average real, the exponent Borel, and `𝐏 - ⟨A, Γ A⟩/2` and the
  factor `z^{(j)}` of the central bonds bounded above.

## Main statements

* `torusFluctIntegral_eq_exp_mul`: the fluctuation integral is `e^{-E(U_{n+1})}` times the moved
  integral; `gaussianNormalisation_mul_torusMovedIntegral_le`: `Z^{(n)}` times the moved integral is
  at most `z e^C |𝒜|`, `C` a bound of the moved exponent less `⟨A, Γ A⟩/2` on the set
  `𝒜 = {g ‖A(b)‖ ≤ t}`.
* `torusOldAction_succ_eq_log`: **the cancellation** above, at a configuration which is the minimal
  configuration of its averages and at which the fluctuation integral is positive.
* `IsOldActionChain.bddAbove_image_torusOldAction`: **along a chain the old action of every level
  is bounded above** on the configurations of the level.
* `IsOldActionChain.torusFluctIntegral_pos`: along a chain the fluctuation integral of every level
  is positive.

## Implementation notes

* **The chain** lists the properties which the induction reads of the configurations whose pairs
  lie in the spaces of pairs (`def:pair-space`), the sets which the Core carries through the steps:
  its sets are sets of configurations, not of data.  Its existence
  near the trivial data, on the tori of the chain, is the open part
  (`ZeroCouplingSetting.eventually_exists_isOldActionChain`, `Core/StepFluctIntegrable.lean`).
* **The action** `A(U)` of a gauge field is bounded on the compact space of the gauge fields, so the
  terms `-β_j A(U)` need no sign of the coefficients `β_j`.

## References

* Core `thm:small-field-step`(iii), `eq:step-torus-identity`, `eq:localised-action`,
  `def:old-terms`, `def:regular-terms`, `def:pair-space`, `lem:minimal-sums`(ii),
  `prop:space-stability`(ii), `lem:restriction`.
* [WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-- **The action of the gauge fields is bounded above**: `U ↦ Re A(U)` is continuous on the compact
space of the gauge fields. -/
theorem bddAbove_range_re_action [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] (m : ℕ)
    [NeZero m] :
    BddAbove (Set.range fun U : GField G m ↦ (CoreLean.action U.toConfig).re) :=
  (isCompact_range (Complex.continuous_re.comp
    (CoreLean.continuous_action.comp GField.continuous_toConfig))).bddAbove

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)
  (n : ℕ) (hn : n + 1 ≤ S.k)

/-! ### The moved integral -/

/-- **The form `Γ` is bounded on the set `g ‖A(b)‖ ≤ t`**, a compact set for `g > 0`
(`isCompact_fluctDomain`), `Γ` being continuous. -/
theorem bddAbove_torusGaussForm_image {g : ℝ} (hg : 0 < g) (t : ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    BddAbove (torusGaussForm hr hG S e he R a₀v a₁v n hn W '' fluctDomain hG g t) :=
  (isCompact_fluctDomain hg t).bddAbove_image
    (QuadraticMap.continuous_of_finiteDimensional _).continuousOn

/-- **Unit data for the moved integral** (Core, `eq:localised-action`). The old action enters
the function of the moved field and is absent from the background constant. -/
def torusMovedUnitFluctData (g : ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) : UnitFluctData G S.L (S.cellNum (n + 1)) :=
  { torusUnitFluctData hr hG S e he R a₀v a₁v n hn g E W with
    c := torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g 0 W }

omit [NeZero N] [NeZero R] in
/-- The contribution of the old action to the subtracted constant in Core
`eq:localised-action` is its value at the background. -/
theorem torusBackgroundExponent_eq_add (g : ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g E W =
      torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g 0 W +
        E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W) := by
  simp only [torusBackgroundExponent, Pi.zero_apply, add_zero]

/-- **The moved exponent** `𝐏^{(n)}(g; A) + E(U_n(A))` (`torusMovedExponent_eq`): the exponent
`Σ_Y 𝐕(Y; A)` of the fluctuation integral (`torusExponent`, Core `eq:localised-action`) without its
constant `-E(U_{n+1})`. -/
def torusMovedExponent (g : ℝ) (E : GField G S.size → ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) : ℝ :=
  (torusMovedUnitFluctData hr hG S e he R a₀v a₁v n hn g E W).exponent hG A

/-- The exponent of the fluctuation integral is the moved exponent less the old action at the
background `U_{n+1}`. -/
theorem torusExponent_eq_sub (g : ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) (A : TorusFluct hG S e he R n hn) :
    torusExponent hr hG S e he R a₀v a₁v n hn g E W A =
      torusMovedExponent hr hG S e he R a₀v a₁v n hn g E W A -
        E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W) := by
  rw [torusExponent, torusMovedExponent]
  exact (torusUnitFluctData hr hG S e he R a₀v a₁v n hn g E W).exponent_eq_sub hG
    (torusBackgroundExponent_eq_add hr hG S e he R a₀v a₁v n hn g E W) A

/-- **The moved exponent through the remainder**: `𝐏^{(n)}(g; A) + E(U_n(A))`. -/
theorem torusMovedExponent_eq (g : ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) (A : TorusFluct hG S e he R n hn) :
    torusMovedExponent hr hG S e he R a₀v a₁v n hn g E W A =
      torusRemainder hr hG S e he R a₀v a₁v n hn g W A +
        E (torusBackground hr hG S e he R a₀v a₁v n (by omega)
          (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)) :=
  sub_left_injective ((torusExponent_eq_sub hr hG S e he R a₀v a₁v n hn g E W A).symm.trans
    (torusExponent_eq hr hG S e he R a₀v a₁v n hn g E W A))

/-- **The moved integral** `∫ χ^{(n)}(A) e^{𝐏^{(n)}(g; A) + E(U_n(A))} dμ_Γ(A)`
(`torusMovedIntegral_eq_integral`): the fluctuation integral of the step (`torusFluctIntegral`)
without the constant factor `e^{-E(U_{n+1})}` (`torusFluctIntegral_eq_exp_mul`), the integral
`fluctIntegral` with the exponent `torusMovedExponent`. -/
def torusMovedIntegral (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) : ℝ :=
  (torusMovedUnitFluctData hr hG S e he R a₀v a₁v n hn g E W).integral hG χ

/-- The moved integral is the integral of `χ^{(n)}(A) e^{𝐏^{(n)}(g; A) + E(U_n(A))}` against the
Gaussian measure of `Γ`. -/
theorem torusMovedIntegral_eq_integral (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    torusMovedIntegral hr hG S e he R a₀v a₁v n hn g χ E W =
      ∫ A, torusCutoff hG S e he R n hn χ g A *
          Real.exp (torusMovedExponent hr hG S e he R a₀v a₁v n hn g E W A)
        ∂gaussianOfForm (torusGaussForm hr hG S e he R a₀v a₁v n hn W) :=
  rfl

/-- **The fluctuation integral is `e^{-E(U_{n+1})}` times the moved integral**: the old action at
the background is a constant of the integral over `A` (`UnitFluctData.integral_eq_exp_mul`). -/
theorem torusFluctIntegral_eq_exp_mul (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W =
      Real.exp (-E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W)) *
        torusMovedIntegral hr hG S e he R a₀v a₁v n hn g χ E W := by
  rw [torusFluctIntegral_eq_unitFluctData]
  exact (torusUnitFluctData hr hG S e he R a₀v a₁v n hn g E W).integral_eq_exp_mul hG χ
    (torusBackgroundExponent_eq_add hr hG S e he R a₀v a₁v n hn g E W)

/-- **The normalisation times the moved integral is at most `z e^C |𝒜|`** (Core,
`thm:small-field-step`(iii), [WL] `lem:zero-coupling-family`): in a real setting, with
`Z^{(n)} = z ∫ e^{-⟨A, Γ A⟩/2} dA` (`gaussianNormalisation_eq`, `z` the factor of the central
bonds), the density `e^{-⟨A, Γ A⟩/2}` of the Gaussian measure cancels its normalisation and the
term `⟨A, Γ A⟩/2` of the remainder (`def:fluctuation-remainder`), so that
`Z^{(n)} ∫ χ e^{𝐏 + E(U_n(A))} dμ_Γ = z ∫ χ e^{𝐏 - ⟨A, Γ A⟩/2 + E(U_n(A))} dA`, and the
integrand is at most `e^C` on the set `𝒜 = {g ‖A(b)‖ ≤ t}` which carries the cut-off, `C` a bound
of `𝐏 - ⟨A, Γ A⟩/2 + E(U_n(A))` there, and vanishes off it (`integral_exp_mul_fluctIntegral_le`).
The set `𝒜` is compact for `g > 0`. -/
theorem gaussianNormalisation_mul_torusMovedIntegral_le {χ : ℝ → ℝ} {t g : ℝ}
    (hχ : IsStepCutoff χ t) (hg : 0 < g) {E : GField G S.size → ℝ}
    {W : GField G (S.cellNum (n + 1))} {C : ℝ}
    (hV : IsRealUnitAverage G r S.L (torusUnitData hG S e he R r n hn
        (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).config
      (torusStepSets S e he R n hn).coarse)
    (hC : ∀ A ∈ fluctDomain hG g t, torusMovedExponent hr hG S e he R a₀v a₁v n hn g E W A -
      torusGaussForm hr hG S e he R a₀v a₁v n hn W A / 2 ≤ C) :
    gaussianNormalisation hG S e he R r n hn
        (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig *
      torusMovedIntegral hr hG S e he R a₀v a₁v n hn g χ E W ≤
    centralFactor hG r S.L (torusUnitData hG S e he R r n hn
        (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).config
      (torusStepSets S e he R n hn).coarse *
      (Real.exp C *
        volume.real (fluctDomain hG (β := (torusStepSets S e he R n hn).starBonds) g t)) := by
  refine UnitFluctData.unitGaussianNormalisation_mul_integral_le hG
    (torusMovedUnitFluctData hr hG S e he R a₀v a₁v n hn g E W) S.odd_L
    (S.three_le_cellNum_succ hn) hV hχ hg ?_
  simpa only [torusMovedUnitFluctData, torusUnitFluctData_d] using! hC

/-- **The step functional with the old action at the background added is the logarithm of the
moved integral**, `E(U_{n+1}) + log Z^{(n)}(U_{n+1}) + log ∫ χ e^{Σ_Y 𝐕} dμ_Γ
= log Z^{(n)}(U_{n+1}) + log ∫ χ e^{𝐏 + E(U_n(A))} dμ_Γ`, where the fluctuation integral is
positive. -/
theorem add_torusStepFunctional_eq_log_add_log {g : ℝ} {χ : ℝ → ℝ} {E : GField G S.size → ℝ}
    {W : GField G (S.cellNum (n + 1))}
    (hI : 0 < torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W) :
    E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W) +
        torusStepFunctional hr hG S e he R a₀v a₁v n hn g χ E W =
      Real.log (gaussianNormalisation hG S e he R r n hn
          (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig) +
        Real.log (torusMovedIntegral hr hG S e he R a₀v a₁v n hn g χ E W) := by
  rw [torusFluctIntegral_eq_exp_mul] at hI
  have hJ := pos_of_mul_pos_right hI (Real.exp_pos _).le
  rw [torusStepFunctional, torusFluctFunctional, torusFluctIntegral_eq_exp_mul,
    Real.log_mul (Real.exp_pos _).ne' hJ.ne', Real.log_exp]
  ring

/-! ### The old action at the minimal configurations of their averages -/

variable (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)

/-- **The cancellation of the old action** (Core, `eq:step-torus-identity` with
`eq:localised-action`): at a configuration `U` which is the minimal configuration of its averages,
`U = U_{j+1}(M^{j+1} U)`, and at which the fluctuation integral of the step `j → j + 1` is
positive, the old action of the level `j + 1` is

`E_{j+1}(U) = log Z^{(j)}(U) + log ∫ χ_j e^{𝐏 + E_j(U_j(A))} dμ_Γ - β_{j+1} A(U)`:

the old action `E_j(U)` of the earlier levels at `U` cancels against the constant `-E_j(U_{j+1})`
of the exponent of the fluctuation integral. -/
theorem torusOldAction_succ_eq_log {j : ℕ} (hj : j + 1 ≤ S.k) {U : GField G S.size}
    (hU : torusBackground hr hG S e he R a₀v a₁v (j + 1) hj (fieldAverage S hr (j + 1) hj U) = U)
    (hI : 0 < torusFluctIntegral hr hG S e he R a₀v a₁v j hj (g j) (χ j)
      (torusOldAction hr hG S e he R a₀v a₁v g β χ j) (fieldAverage S hr (j + 1) hj U)) :
    torusOldAction hr hG S e he R a₀v a₁v g β χ (j + 1) U =
      Real.log (gaussianNormalisation hG S e he R r j hj U.toConfig) +
        Real.log (torusMovedIntegral hr hG S e he R a₀v a₁v j hj (g j) (χ j)
          (torusOldAction hr hG S e he R a₀v a₁v g β χ j) (fieldAverage S hr (j + 1) hj U)) -
        β (j + 1) * (CoreLean.action U.toConfig).re := by
  have h := add_torusStepFunctional_eq_log_add_log hr hG S e he R a₀v a₁v j hj hI
  rw [hU] at h
  rw [torusOldAction_succ hr hG S e he R a₀v a₁v g β χ hj, torusLevelFunctional, h]

/-! ### Chains of configurations -/

variable (t : ℕ → ℝ)

/-- **A chain of configurations for the old action** up to the level `n` of a torus: sets `𝒰_j` of
configurations, `j ≤ n`, with the properties which the induction on the levels reads
(`IsOldActionChain.bddAbove_image_torusOldAction`).  It lists the properties of the
configurations whose pairs lie in the spaces `𝔘^c_j(·; ᾱ_0, ᾱ_1)` of Core `def:pair-space`, the
sets of the Core's induction, not that regularity itself (which is
`torusRegularLevel`, `Core/TorusRegularLevel.lean`): for every step `j → j + 1` with `j + 1 ≤ n`
and every configuration `U` of `𝒰_{j+1}`, with the data `W = M^{j+1} U`,

* `U` is the minimal configuration of its averages, `U_{j+1}(W) = U`;
* the moved minimisers `U_j(A)` of the fluctuations with `g_j ‖A(b)‖ ≤ t_j` lie in `𝒰_j`;
* the form `Γ` of the step at `W` is positive definite, and the average of the step at `U` is real
  and invertible;
* the moved exponent `𝐏 + E_j(U_j(A))` is Borel on the set `g_j ‖A(b)‖ ≤ t_j`;

and the remainder less the Gaussian term, `𝐏 - ⟨A, Γ A⟩/2`, and the factor `z^{(j)}(U)` of the
central bonds are bounded above, uniformly on `𝒰_{j+1}` and the fluctuations. -/
structure IsOldActionChain (hnk : n ≤ S.k) (𝒰 : ℕ → Set (GField G S.size)) : Prop where
  /-- The configurations are the minimal configurations of their averages. -/
  torusBackground_fieldAverage {j : ℕ} (hj : j + 1 ≤ n) {U : GField G S.size} (hU : U ∈ 𝒰 (j + 1)) :
    torusBackground hr hG S e he R a₀v a₁v (j + 1) (hj.trans hnk)
      (fieldAverage S hr (j + 1) (hj.trans hnk) U) = U
  /-- The moves of the fluctuations of the step `j → j + 1` map `𝒰_{j+1}` into `𝒰_j`. -/
  mapsTo {j : ℕ} (hj : j + 1 ≤ n) {U : GField G S.size} (hU : U ∈ 𝒰 (j + 1))
    {A : TorusFluct hG S e he R j (hj.trans hnk)} (hA : A ∈ fluctDomain hG (g j) (t j)) :
    torusBackground hr hG S e he R a₀v a₁v j ((Nat.le_succ j).trans (hj.trans hnk))
      (torusMovedField hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j)
        (fieldAverage S hr (j + 1) (hj.trans hnk) U) A) ∈ 𝒰 j
  /-- The form `Γ` of the step is positive definite. -/
  posDef {j : ℕ} (hj : j + 1 ≤ n) {U : GField G S.size} (hU : U ∈ 𝒰 (j + 1)) :
    (torusGaussForm hr hG S e he R a₀v a₁v j (hj.trans hnk)
      (fieldAverage S hr (j + 1) (hj.trans hnk) U)).PosDef
  /-- The average of the step is real and invertible. -/
  isRealUnitAverage {j : ℕ} (hj : j + 1 ≤ n) {U : GField G S.size} (hU : U ∈ 𝒰 (j + 1)) :
    IsRealUnitAverage G r S.L (torusUnitData hG S e he R r j (hj.trans hnk) U.toConfig).config
      (torusStepSets S e he R j (hj.trans hnk)).coarse
  /-- The moved exponent is Borel on the set `g_j ‖A(b)‖ ≤ t_j`. -/
  measurable {j : ℕ} (hj : j + 1 ≤ n) {U : GField G S.size} (hU : U ∈ 𝒰 (j + 1)) :
    Measurable ((fluctDomain hG (g j) (t j)).domRestrict
      (torusMovedExponent hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j)
        (torusOldAction hr hG S e he R a₀v a₁v g β χ j)
        (fieldAverage S hr (j + 1) (hj.trans hnk) U)))
  /-- The remainder less the Gaussian term is bounded above on `𝒰_{j+1}` and the fluctuations. -/
  bddAbove_remainder_sub_half_gaussForm {j : ℕ} (hj : j + 1 ≤ n) :
    BddAbove (Set.image2 (fun U A ↦
      torusRemainder hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j)
          (fieldAverage S hr (j + 1) (hj.trans hnk) U) A -
        torusGaussForm hr hG S e he R a₀v a₁v j (hj.trans hnk)
          (fieldAverage S hr (j + 1) (hj.trans hnk) U) A / 2)
      (𝒰 (j + 1)) (fluctDomain hG (g j) (t j)))
  /-- The factor `z^{(j)}` of the central bonds is bounded above on `𝒰_{j+1}`. -/
  bddAbove_centralFactor {j : ℕ} (hj : j + 1 ≤ n) :
    BddAbove ((fun U : GField G S.size ↦ centralFactor hG r S.L
      (torusUnitData hG S e he R r j (hj.trans hnk) U.toConfig).config
      (torusStepSets S e he R j (hj.trans hnk)).coarse) '' 𝒰 (j + 1))

variable {hr hG S e he R a₀v a₁v n g β χ t}

/-- **Along a chain, the fluctuation integral of a level is positive** at the averages of the
configurations of the level, if the old action of the level below is bounded above on the
configurations of that level (Core, `thm:small-field-step`(iii), `eq:step-torus-identity`): the
exponent is bounded above by the bounds of the remainder, of `Γ` on a compact set and of the old
action at the moved minimisers, so the integral converges (`integrable_fluctIntegrand_of_bddAbove`),
and it is positive (`torusFluctIntegral_pos`).  The bound of the old action holds along the chain,
`IsOldActionChain.torusFluctIntegral_pos`. -/
theorem IsOldActionChain.torusFluctIntegral_pos_of_bddAbove {hnk : n ≤ S.k}
    {𝒰 : ℕ → Set (GField G S.size)}
    (h𝒰 : IsOldActionChain hr hG S e he R a₀v a₁v n g β χ t hnk 𝒰) {j : ℕ} (hj : j + 1 ≤ n)
    (hχ : IsStepCutoff (χ j) (t j)) (hg : 0 < g j)
    (hE : BddAbove (torusOldAction hr hG S e he R a₀v a₁v g β χ j '' 𝒰 j)) {U : GField G S.size}
    (hU : U ∈ 𝒰 (j + 1)) :
    0 < torusFluctIntegral hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j) (χ j)
      (torusOldAction hr hG S e he R a₀v a₁v g β χ j)
      (fieldAverage S hr (j + 1) (hj.trans hnk) U) := by
  obtain ⟨Cj, hCj⟩ := hE
  obtain ⟨CP, hCP⟩ := h𝒰.bddAbove_remainder_sub_half_gaussForm hj
  have hjk : j + 1 ≤ S.k := hj.trans hnk
  set D := fluctDomain hG (β := (torusStepSets S e he R j hjk).starBonds) (g j) (t j)
  set W := fieldAverage S hr (j + 1) hjk U
  set E := torusOldAction hr hG S e he R a₀v a₁v g β χ j
  -- `Γ` is bounded on the set `g ‖A(b)‖ ≤ t`
  obtain ⟨CΓ, hCΓ⟩ := bddAbove_torusGaussForm_image hr hG S e he R a₀v a₁v j hjk hg (t j) W
  have hE₁ : Measurable (D.domRestrict
      (torusMovedExponent hr hG S e he R a₀v a₁v j hjk (g j) E W)) := h𝒰.measurable hj hU
  have hE' : Measurable (D.domRestrict
      (torusExponent hr hG S e he R a₀v a₁v j hjk (g j) E W)) := by
    rw [funext (torusExponent_eq_sub hr hG S e he R a₀v a₁v j hjk (g j) E W)]
    exact hE₁.sub_const _
  have hint := integrable_fluctIntegrand_of_bddAbove hχ hg.le
    (μ := gaussianOfForm (torusGaussForm hr hG S e he R a₀v a₁v j hjk W)) hE'
    ⟨CP + Cj + CΓ / 2 - E (torusBackground hr hG S e he R a₀v a₁v (j + 1) hjk W),
      Set.forall_mem_image.2 fun A hA ↦ by
        have h₁ := hCP (Set.mem_image2_of_mem hU hA)
        have h₂ := hCj (Set.mem_image_of_mem _ (h𝒰.mapsTo hj hU hA))
        have h₃ := hCΓ (Set.mem_image_of_mem _ hA)
        rw [torusExponent_eq_sub, torusMovedExponent_eq]
        linarith⟩
  exact torusFluctIntegral_pos (h𝒰.posDef hj hU) hχ hg.le hint

/-- **Along a chain, the old action of every level is bounded above on the configurations of the
level** (Core, `thm:small-field-step`(iii) at the earlier steps, with the bounds of the old
families on the spaces of pairs, `def:regular-terms`), for cut-offs `χ_j` of the thresholds `t_j`
and couplings `g_j > 0`: by induction on the levels, through the cancellation
(`torusOldAction_succ_eq_log`).  At a configuration `U` of `𝒰_{j+1}` the moved exponent is bounded
by the bounds of the remainder, of `Γ` on a compact set and of `E_j` on `𝒰_j`, so the fluctuation
integral converges and is positive (`IsOldActionChain.torusFluctIntegral_pos_of_bddAbove`);
`Z^{(j)}` times the moved integral is at most `z e^C |𝒜|`
(`gaussianNormalisation_mul_torusMovedIntegral_le`), `C` the sum of the bounds of `𝐏 - ⟨A, Γ A⟩/2`
and of `E_j`; and the term `-β_{j+1} A(U)` is bounded, the action being bounded
(`bddAbove_range_re_action`). -/
theorem IsOldActionChain.bddAbove_image_torusOldAction {hnk : n ≤ S.k}
    {𝒰 : ℕ → Set (GField G S.size)}
    (h𝒰 : IsOldActionChain hr hG S e he R a₀v a₁v n g β χ t hnk 𝒰)
    (hχ : ∀ j < n, IsStepCutoff (χ j) (t j)) (hg : ∀ j < n, 0 < g j) :
    ∀ j ≤ n, BddAbove (torusOldAction hr hG S e he R a₀v a₁v g β χ j '' 𝒰 j) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, Set.forall_mem_image.2 fun U _ ↦ ?_⟩
    simp
  | succ j ih =>
    intro hj
    obtain ⟨Cj, hCj⟩ := ih (by omega)
    have hχj := hχ j (by omega)
    have hgj := hg j (by omega)
    obtain ⟨CP, hCP⟩ := h𝒰.bddAbove_remainder_sub_half_gaussForm hj
    obtain ⟨Cz, hCz⟩ := h𝒰.bddAbove_centralFactor hj
    obtain ⟨CA, hCA⟩ := bddAbove_range_re_action (G := G) S.size
    have hjk : j + 1 ≤ S.k := hj.trans hnk
    set D := fluctDomain hG (β := (torusStepSets S e he R j hjk).starBonds) (g j) (t j)
    refine ⟨Real.log (Cz * (Real.exp (CP + Cj) * volume.real D)) + |β (j + 1)| * CA,
      Set.forall_mem_image.2 fun U hU ↦ ?_⟩
    set W := fieldAverage S hr (j + 1) hjk U
    set E := torusOldAction hr hG S e he R a₀v a₁v g β χ j
    have hbg : torusBackground hr hG S e he R a₀v a₁v (j + 1) hjk W = U :=
      h𝒰.torusBackground_fieldAverage hj hU
    -- the moved exponent less the Gaussian term is at most `C_P + C_j` on the set `𝒜`
    have hM : ∀ A ∈ D, torusMovedExponent hr hG S e he R a₀v a₁v j hjk (g j) E W A -
        torusGaussForm hr hG S e he R a₀v a₁v j hjk W A / 2 ≤ CP + Cj := fun A hA ↦ by
      have h₁ := hCP (Set.mem_image2_of_mem hU hA)
      have h₂ := hCj (Set.mem_image_of_mem _ (h𝒰.mapsTo hj hU hA))
      rw [torusMovedExponent_eq]
      linarith
    have hI : 0 < torusFluctIntegral hr hG S e he R a₀v a₁v j hjk (g j) (χ j) E W :=
      h𝒰.torusFluctIntegral_pos_of_bddAbove hj hχj hgj ⟨Cj, hCj⟩ hU
    have hJ : 0 < torusMovedIntegral hr hG S e he R a₀v a₁v j hjk (g j) (χ j) E W := by
      rw [torusFluctIntegral_eq_exp_mul] at hI
      exact pos_of_mul_pos_right hI (Real.exp_pos _).le
    -- `Z^{(j)}` times the moved integral
    have hV := h𝒰.isRealUnitAverage hj hU
    rw [← hbg] at hV
    have hZ : 0 < gaussianNormalisation hG S e he R r j hjk
        (torusBackground hr hG S e he R a₀v a₁v (j + 1) hjk W).toConfig :=
      gaussianNormalisation_pos_of_posDef hV (h𝒰.posDef hj hU)
    have hZJ := (gaussianNormalisation_mul_torusMovedIntegral_le hr hG S e he R a₀v a₁v j hjk hχj
      hgj hV hM).trans (mul_le_mul_of_nonneg_right
        (hCz (Set.mem_image_of_mem _ (show torusBackground hr hG S e he R a₀v a₁v (j + 1) hjk W ∈
          𝒰 (j + 1) by rwa [hbg])))
        (mul_nonneg (Real.exp_pos _).le measureReal_nonneg))
    rw [hbg] at hZ hZJ
    have hlog := Real.log_le_log (mul_pos hZ hJ) hZJ
    rw [Real.log_mul hZ.ne' hJ.ne'] at hlog
    have hact := re_action_nonneg (GField.isGaugeField_toConfig U)
    have hβ : -(β (j + 1) * (CoreLean.action U.toConfig).re) ≤ |β (j + 1)| * CA :=
      (neg_le_abs _).trans (by
        rw [abs_mul, abs_of_nonneg hact]
        exact mul_le_mul_of_nonneg_left (hCA ⟨U, rfl⟩) (abs_nonneg _))
    rw [torusOldAction_succ_eq_log hr hG S e he R a₀v a₁v g β χ hjk hbg hI]
    linarith

/-- **Along a chain, the fluctuation integral of every level is positive** at the averages of the
configurations of the level (Core, `thm:small-field-step`(iii), `eq:step-torus-identity`), for
cut-offs `χ_j` of the thresholds `t_j` and couplings `g_j > 0`. -/
theorem IsOldActionChain.torusFluctIntegral_pos {hnk : n ≤ S.k} {𝒰 : ℕ → Set (GField G S.size)}
    (h𝒰 : IsOldActionChain hr hG S e he R a₀v a₁v n g β χ t hnk 𝒰)
    (hχ : ∀ j < n, IsStepCutoff (χ j) (t j)) (hg : ∀ j < n, 0 < g j) {j : ℕ} (hj : j + 1 ≤ n)
    {U : GField G S.size} (hU : U ∈ 𝒰 (j + 1)) :
    0 < torusFluctIntegral hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j) (χ j)
      (torusOldAction hr hG S e he R a₀v a₁v g β χ j)
      (fieldAverage S hr (j + 1) (hj.trans hnk) U) :=
  h𝒰.torusFluctIntegral_pos_of_bddAbove hj (hχ j hj) (hg j hj)
    (h𝒰.bddAbove_image_torusOldAction hχ hg j (Nat.le_of_succ_le hj)) hU

end Torus

end CoreLean.WilsonLoop
