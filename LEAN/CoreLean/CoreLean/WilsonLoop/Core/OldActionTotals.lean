module

public import CoreLean.WilsonLoop.Core.ChainRegularPairs
public import CoreLean.WilsonLoop.Core.OldFamilyChain
public import CoreLean.WilsonLoop.Core.StepFluctIntegrable

/-!
# The old action through the totals of the old families

The exponent of the fluctuation integral of the step `j → j + 1` is
`𝐏(A) + E_j(U_j(A)) - E_j(U_{j+1})` (`torusExponent_eq`, Core `eq:localised-action`), with the old
action `E_j` of the levels `1, …, j`.  The old action of the Lean (`torusOldAction`) reads the step
functionals of these levels at the averages of the configuration; the Core reads the old terms, the
families `𝐄^{(i)}` of regular terms and the marginal terms `-β_i A`, `1 ≤ i ≤ j`, at the
configuration itself (`def:old-terms`).  This file proves that the exponentials of the differences
are the same,

`exp(E_j(U) - E_j(U')) = exp(Σ_{i ≤ j} (𝐄^{(i)}(U) - 𝐄^{(i)}(U') - β_i (A(U) - A(U'))))`,

for the old families of a step on one torus (`IsOldFamiliesOn`; those of `IsOldFamilyChain` on each
torus of the chain) and two regular configurations `U`, `U'` of levels `≥ j`, among them the moved
minimisers `U_j(A)` and the background `U_{j+1}`, and derives the exponent and the fluctuation
integral through the old families.

## Main definitions

* `ZeroCouplingSetting.levelOldTotal`: the total `Σ_{i ≤ j} (Σ_z 𝐄^{(i)}(U, z) - β_i A(U))` of the
  old terms.
* `ZeroCouplingSetting.chainOldAction`: the old action of the level `j` on a torus of the chain;
  `chainFieldAverage`, `chainGaussForm`, `chainRemainder`, `chainExponent`,
  `chainLevelFunctional`: the averages, the form `Γ`, the remainder `𝐏`, the exponent of the
  fluctuation integral and the step functional there (abbreviations).
* `ZeroCouplingSetting.IsOldFamiliesOn`: old families of a step on one torus, with what the old
  action reads of them (the step functional on the regular minimal configurations of their levels,
  and the gauge invariance of their totals there); no pair setting.

## Main statements

* `torusOldAction_eq_sum`: the old action is the sum over the levels.
* `ZeroCouplingSetting.eventually_levelFluctIntegral_pos`: the fluctuation integrals of the levels
  are positive at the averages of the regular configurations.
* `ZeroCouplingSetting.eventually_chainAverageMinimiser_eq_gauge`: the minimal configuration of the
  averages of a regular configuration at a lower level is a gauge transform of it;
  `ZeroCouplingSetting.eventually_eq_chainAverageMinimiser_of_gauge`: so a gauge invariant function
  has the same value at both.
* `ZeroCouplingSetting.eventually_levelTotal_gauge`: the total of a family of regular terms is
  gauge invariant at the regular minimal configurations; so the families of `IsOldFamilyChain` are
  old families on each torus (`eventually_isOldFamiliesOn_of_isOldFamilyChain`).
* `ZeroCouplingSetting.eventually_levelTotal_chainAverageMinimiser_of_isOldFamiliesOn`,
  `eventually_levelTotal_chainAverageMinimiser`: so an old family has the same total at both.
* `ZeroCouplingSetting.eventually_exp_levelOldTotal_sub_of_isOldFamiliesOn`: **the identity
  above**; `eventually_exp_levelOldTotal_sub` for the families of `IsOldFamilyChain`.
* `ZeroCouplingSetting.eventually_exp_torusExponent_eq_of_isOldFamiliesOn`,
  `ZeroCouplingSetting.eventually_ofReal_levelFluctIntegral_eq_of_isOldFamiliesOn`: the exponent
  and the fluctuation integral of a step through the old families; `eventually_exp_torusExponent_eq`
  and `eventually_ofReal_levelFluctIntegral_eq` for those of `IsOldFamilyChain`
  (`eventually_forall_isOldFamilyChain_of_forall_isOldFamiliesOn`).

## Implementation notes

* **The route.**  The family of the order `i` gives the step functional of the level `i` at the
  minimal configurations of the level `i` only.  A regular configuration `U` of a level `p ≥ i` is
  replaced by the minimal configuration `U_i(M^i U)` of its averages: it is a gauge transform of `U`
  (Core `prop:comparison`(i), `thm:minimiser`(ii)), at which the total is the same by the gauge
  invariance `def:regular-terms`(ii), and has the same averages, at which the step functional is
  read.  The constant of the identity of a family cancels in the difference
  (`IsStepFamilyOn.exp_levelTotal_sub`).
* **For which fluctuations.**  The identities hold for all the real fluctuations with
  `g_j ‖A(b)‖ ≤ t_j`, the whole ball of the cut-off, and not only near `A = 0`: the moved minimisers
  of all of them are regular configurations of the level `j`
  (`eventually_mapsTo_chainRegularLevel`).  Nothing is said at complex fluctuations.
* **Why exponentials.**  The totals of the families are complex numbers which are logarithms of real
  numbers on a set of configurations which may be disconnected, so that the differences are known
  up to multiples of `2πi` only (`IsStepFamilyOn`).

## References

* Core `def:old-terms`, `eq:localised-action`, `eq:step-torus-identity`,
  `thm:small-field-step`(iii), `def:regular-terms`(ii), `prop:comparison`(i),
  `thm:minimiser`(ii), `lem:restriction`.
* [WL] `eq:beta-split`.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The old action is the sum over the levels** (Core `def:old-terms`) of the step functionals at
the averages and the counterterms: `E_j(U) = Σ_{i < j} (F_{i+1}(M^{i+1} U) - β_{i+1} A(U))`. -/
theorem torusOldAction_eq_sum {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (S : Scales) (e : ℕ)
    (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) {j : ℕ}
    (hj : j ≤ S.k) (U : GField G S.size) :
    torusOldAction hr hG S e he R a₀v a₁v g β χ j U =
      ∑ i : Fin j, (torusLevelFunctional hr hG S e he R a₀v a₁v i (i.is_lt.trans_le hj) g β χ
          (fieldAverage S hr (i + 1) (i.is_lt.trans_le hj) U) -
        β (i + 1) * (CoreLean.action U.toConfig).re) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [torusOldAction_succ hr hG S e he R a₀v a₁v g β χ hj, ih (Nat.le_of_succ_le hj),
      Fin.sum_univ_castSucc, add_sub_assoc]
    rfl

variable {L : ℕ}

namespace ZeroCouplingSetting

/-- **The old action of the level `j`** on the torus `𝕋_m` of the chain for the step `n + 1`
(`torusOldAction`). -/
abbrev chainOldAction (P : ZeroCouplingSetting G L) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (n m j : ℕ) :
    GField G (P.chainScales n m).size → ℝ :=
  torusOldAction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v g β χ j

/-- **The averages of the order `j`** of a configuration of the torus `𝕋_m` of the chain for the
step `n + 1` (`fieldAverage`). -/
abbrev chainFieldAverage (P : ZeroCouplingSetting G L) (n m j : ℕ)
    (hj : j ≤ (P.chainScales n m).k) (U : GField G (P.chainScales n m).size) :
    GField G ((P.chainScales n m).cellNum j) :=
  fieldAverage (P.chainScales n m) P.isLogRadius j hj U

/-- **The quadratic form `Γ` of the step `j → j + 1`** on the torus `𝕋_m` of the chain, at the
averages `W` (`torusGaussForm`). -/
abbrev chainGaussForm (P : ZeroCouplingSetting G L) (n m j : ℕ)
    (hj : j + 1 ≤ (P.chainScales n m).k) (W : GField G ((P.chainScales n m).cellNum (j + 1))) :=
  torusGaussForm P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj W

/-- **The remainder `𝐏^{(j)}(g; A)` of the step `j → j + 1`** on the torus `𝕋_m` of the chain, at
the averages `W` (`torusRemainder`). -/
abbrev chainRemainder (P : ZeroCouplingSetting G L) (n m j : ℕ)
    (hj : j + 1 ≤ (P.chainScales n m).k) (g : ℝ)
    (W : GField G ((P.chainScales n m).cellNum (j + 1)))
    (A : TorusFluct G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R
      j hj) : ℝ :=
  torusRemainder P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g W A

/-- **The exponent of the fluctuation integral of the step `j → j + 1`** on the torus `𝕋_m` of the
chain, with the coupling `g` and the old action `E`, at the averages `W` (`torusExponent`). -/
abbrev chainExponent (P : ZeroCouplingSetting G L) (n m j : ℕ)
    (hj : j + 1 ≤ (P.chainScales n m).k) (g : ℝ) (E : GField G (P.chainScales n m).size → ℝ)
    (W : GField G ((P.chainScales n m).cellNum (j + 1)))
    (A : TorusFluct G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R
      j hj) : ℝ :=
  torusExponent P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g E W A

/-- **The step functional of the level `j + 1`** on the torus `𝕋_m` of the chain
(`torusLevelFunctional`). -/
abbrev chainLevelFunctional (P : ZeroCouplingSetting G L) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
    (n m j : ℕ) (hj : j + 1 ≤ (P.chainScales n m).k)
    (W : GField G ((P.chainScales n m).cellNum (j + 1))) : ℝ :=
  torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g β χ W

/-- **The total of the old terms of the step `j → j + 1`** at a configuration `U` of a torus of the
chain (Core `def:old-terms`): `Σ_{i < j} (Σ_z 𝐄_i(U, z) - β_{i+1} A(U))`, for families `𝐄_i` of
terms of the orders `i + 1`, the sum over the points `z` of `T^{(i+1)}` (`levelTotal`). -/
def levelOldTotal (P : ZeroCouplingSetting G L) (β : ℕ → ℝ) {n m j : ℕ} (hj : j ≤ n)
    (E : Fin j → TermFamily (N := N) (P.levelSeqDom n m j hj))
    (U : Config N (P.chainScales n m).size) : ℂ :=
  ∑ i : Fin j, (P.levelTotal n m i (i.is_lt.le.trans hj) (E i) U -
    β (i + 1) * CoreLean.action U)

/-- **The fluctuation integrals of the levels are positive at the averages of the regular
configurations** (Core `thm:small-field-step`(iii), `eq:step-torus-identity`), in `blockRegime`, for
regular constants `0 < ρ ≤ ρ₀` and cut-offs of small thresholds: the regular configurations form a
chain for the old action (`eventually_isOldActionChain_chainRegularLevel_blockRegime`), along
which the integrals are positive (`IsOldActionChain.torusFluctIntegral_pos`). -/
theorem eventually_levelFluctIntegral_pos_blockRegime [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
      (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → ∀ (n m j : ℕ) (hj : j ≤ n),
        ∀ U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj),
          0 < P.levelFluctIntegral g β χ n m j hj
            (P.chainFieldAverage n m (j + 1) (Nat.succ_le_succ hj) U) := by
  filter_upwards [eventually_isOldActionChain_chainRegularLevel_blockRegime] with P ⟨ρ₀, hρ₀, h⟩
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρρ₀ ↦ ?_⟩
  obtain ⟨ε, hε, h⟩ := h ρ hρ hρρ₀
  refine ⟨ε, hε, fun g β χ t hg hχ n m j hj U hU ↦ ?_⟩
  exact (h g β χ t hg hχ n m).torusFluctIntegral_pos
    (fun i _ ↦ (hχ i).1) (fun i _ ↦ hg i) (Nat.succ_le_succ hj) (mem_iUnion.2 ⟨_, hU⟩)

/-- Restrict the block estimate for Core `eq:step-torus-identity` to `regime`. -/
theorem eventually_levelFluctIntegral_pos [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
      (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → ∀ (n m j : ℕ) (hj : j ≤ n),
        ∀ U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj),
          0 < P.levelFluctIntegral g β χ n m j hj
            (P.chainFieldAverage n m (j + 1) (Nat.succ_le_succ hj) U) :=
  eventually_levelFluctIntegral_pos_blockRegime.filter_mono (regime_le_blockRegime G L)

/-- **The minimal configuration of the averages of a regular configuration is a gauge transform of
it** (Core `prop:comparison`(i), `thm:minimiser`(ii)). In `blockRegime`, for a regular configuration
`U` of a level `p` with a small constant and every level `1 ≤ i ≤ p`, `U_i(M^i U) = U^w` for a gauge
transformation `w` with values in `G`.  `U` is the minimal configuration of its averages of the
order `p`, which are regular data
(`eventually_torusBackground_fieldAverage_mem_orbit_blockRegime`). -/
theorem eventually_chainAverageMinimiser_eq_gauge_blockRegime :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ ρ₀ > (0 : ℝ), ∀ (n m p : ℕ)
      (hp : p ≤ (P.chainScales n m).k) (i : ℕ) (hip : i ≤ p), 1 ≤ i →
      ∀ U ∈ P.chainRegularLevel n m ρ₀ p hp,
        ∃ w : Site (P.chainScales n m).size → G.carrier,
          P.chainAverageMinimiser n m i (hip.trans hp) U = U.gauge w := by
  filter_upwards [eventually_torusBackground_fieldAverage_mem_orbit_blockRegime]
    with P ⟨εo, hεo, horbit⟩
  have hc₁ : 0 < regAvgSmallConst G P.r L :=
    regAvgSmallConst_pos G P.isLogRadius.pos (by have := P.three_le_L; omega)
  have hρ₀ : 0 < min (regAvgSmallConst G P.r L) (εo / 2) := lt_min hc₁ (half_pos hεo)
  refine ⟨_, hρ₀, fun n m p hp i hip hi U hU ↦ ?_⟩
  have hdata := DomainSeq.isRegularData_torus_ofLayer_fieldAverage (hr := P.isLogRadius) hp hρ₀.le
    (min_le_left _ _) hU.2
  have ho := horbit n m p hp i hip hi _
    (hdata.mono (by linarith [min_le_right (regAvgSmallConst G P.r L) (εo / 2)]))
  simp only [hU.1] at ho
  obtain ⟨w, -, hw⟩ := DomainSeq.restrict_univ_mem_orbit_detGauges_iff.1 ho
  exact ⟨w, hw⟩

/-- Restrict the block estimate for Core `prop:comparison` to `regime`. -/
theorem eventually_chainAverageMinimiser_eq_gauge :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∃ ρ₀ > (0 : ℝ), ∀ (n m p : ℕ)
      (hp : p ≤ (P.chainScales n m).k) (i : ℕ) (hip : i ≤ p), 1 ≤ i →
      ∀ U ∈ P.chainRegularLevel n m ρ₀ p hp,
        ∃ w : Site (P.chainScales n m).size → G.carrier,
          P.chainAverageMinimiser n m i (hip.trans hp) U = U.gauge w :=
  eventually_chainAverageMinimiser_eq_gauge_blockRegime.filter_mono (regime_le_blockRegime G L)

/-- **A gauge invariant function has the same value at a regular configuration and at the minimal
configuration of its averages** (Core `prop:comparison`(i), `def:regular-terms`(ii)), in
`blockRegime` there is `ρ₀ > 0` such that for `0 ≤ ρ ≤ ρ₀`, a function `F` invariant under the gauge
transformations at the regular minimal configurations of a level `i + 1` with the constant `ρ`, and
a regular configuration `U` of a level `p ≥ i + 1` with the constant `ρ`,
`F(U_{i+1}(M^{i+1} U)) = F(U)`: `U` is a gauge transform of `U_{i+1}(M^{i+1} U)`
(`eventually_chainAverageMinimiser_eq_gauge_blockRegime`), which is a regular minimal configuration
(`exists_chainAverageMinimiser_mem_chainRegularLevel`). -/
theorem eventually_eq_chainAverageMinimiser_of_gauge :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ →
      ∀ {n m i p : ℕ} (hp : p ≤ (P.chainScales n m).k) (hip : i + 1 ≤ p) {α : Type*}
        (F : GField G (P.chainScales n m).size → α),
        (∀ V ∈ P.chainRegularLevel n m ρ (i + 1) (hip.trans hp),
          ∀ w : Site (P.chainScales n m).size → G.carrier, F (V.gauge w) = F V) →
        ∀ U ∈ P.chainRegularLevel n m ρ p hp,
          F (P.chainAverageMinimiser n m (i + 1) (hip.trans hp) U) = F U := by
  filter_upwards [eventually_chainAverageMinimiser_eq_gauge_blockRegime] with P ⟨ρ₁, hρ₁, hgauge⟩
  obtain ⟨ρ₂, hρ₂, hmem⟩ := P.exists_chainAverageMinimiser_mem_chainRegularLevel
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ hρ₀ n m i p hp hip α F hF U hU ↦ ?_⟩
  obtain ⟨w, hw⟩ := hgauge n m p hp (i + 1) hip (Nat.succ_pos i) U
    (torusRegularLevel_mono (hρ₀.trans (min_le_left _ _)) hp hU)
  have hV := (hmem ρ hρ (hρ₀.trans (min_le_right _ _)) n m p hp (i + 1) hip (Nat.succ_pos i) U
    hU).1
  have hU' : U = (P.chainAverageMinimiser n m (i + 1) (hip.trans hp) U).gauge w⁻¹ := by
    rw [hw, GField.gauge_gauge, inv_mul_cancel, GField.gauge_one]
  conv_rhs => rw [hU']
  exact (hF _ hV w⁻¹).symm

/-! ### Old families on one torus -/

/-- **The old families of a step on one torus** (Core `def:old-terms`): families `T i` of terms of
the orders `i + 1 ≤ j` on the torus `𝕋_m` of the chain for the step `n + 1`, with what the old
action reads of them.  On the regular minimal configurations of the level `i + 1` with the constant
`ρ`, the total of `T i` gives the step functional of that level up to a constant
(`IsStepFamilyOn`), and it is invariant under the gauge transformations there (Core
`def:regular-terms`(ii)).  No pair setting and no other torus enters: `IsOldFamilyChain` gives it
on each torus of the chain (`eventually_isOldFamiliesOn_of_isOldFamilyChain`). -/
structure IsOldFamiliesOn (P : ZeroCouplingSetting G L) (ρ : ℝ) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
    {n m : ℕ} {j : Fin (n + 1)} (T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j j.is_le)) :
    Prop where
  /-- The total of the family gives the step functional of the level `i + 1`. -/
  isStepFamilyOn : ∀ i : Fin j, ∃ c, P.IsStepFamilyOn g β χ (j := i)
    (hj := i.is_lt.le.trans j.is_le) (P.regularLevelSets ρ (i.castLE j.isLt.le) m) (T i) c
  /-- The total of the family is gauge invariant at the regular minimal configurations of the
  level `i + 1`. -/
  gauge : ∀ (i : Fin j), ∀ V ∈ P.regularLevelSets ρ (i.castLE j.isLt.le) m,
    ∀ w : Site (P.chainScales n m).size → G.carrier,
      P.levelTotal n m i (i.is_lt.le.trans j.is_le) (T i) (V.gauge w).toConfig =
        P.levelTotal n m i (i.is_lt.le.trans j.is_le) (T i) V.toConfig

/-- **The total of a family of regular terms is gauge invariant at the regular minimal
configurations** (Core `def:regular-terms`(ii)), in `blockRegime`: for the numbers `K` and radii
`α₀, α₁ > 0` there is `ρ₀ > 0` such that for every family `T` of regular terms of the order `i + 1`
in the pair setting of a level `j + 1` with these radii, and every regular minimal configuration
`V` of the level `i + 1` with the constant `ρ₀`, `Σ_z 𝐄(V^w, z) = Σ_z 𝐄(V, z)`.

The pairs of `V` lie in the pair spaces of the level `i + 1`
(`eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel_blockRegime`) and at small
radii in those of the level `j + 1` (`exists_pairSpace₂_levelPairSetting_eq`). -/
theorem eventually_levelTotal_gauge [ConnectedSpace G.carrier] (hL : Odd L) (h28 : 28 ≤ L)
    (K : RegularFamilyNumbers G L) :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∀ (hM : K.A.blockThreshold ≤ L ^ P.e)
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∃ ρ₀ > (0 : ℝ), ∀ {n m i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
        {E₀ : ℝ} (T : RegularTerms (P.levelPairSetting K.A hM n m j hj) (i + 1) α₀ α₁ E₀ K.κ),
        ∀ V ∈ P.chainRegularLevel n m ρ₀ (i + 1) (Nat.succ_le_succ hi),
        ∀ w : Site (P.chainScales n m).size → G.carrier,
          P.levelTotal n m i hi T.E (V.gauge w).toConfig =
            P.levelTotal n m i hi T.E V.toConfig := by
  obtain ⟨s, hs, hspace⟩ := exists_pairSpace₂_levelPairSetting_eq (G := G) K hL h28
  filter_upwards [
    eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel_blockRegime hL K.isAdmissible]
    with P hpair hM α₀ α₁ hα₀ hα₁
  -- radii at which the pair spaces of the two levels are equal
  have hLe : (0 : ℝ) < (L : ℝ) ^ P.e := pow_pos (Nat.cast_pos.2 hL.pos) _
  obtain ⟨r, hr, hr'⟩ : ∃ r > (0 : ℝ), (L : ℝ) ^ P.e * (r + r) ≤ s :=
    ⟨s / (2 * (L : ℝ) ^ P.e), by positivity, by field_simp; norm_num⟩
  have h₀ : 0 < min α₀ r := lt_min hα₀ hr
  have h₁ : 0 < min α₁ r := lt_min hα₁ hr
  have hsmall : (L : ℝ) ^ P.e * (min α₀ r + min α₁ r) ≤ s :=
    (mul_le_mul_of_nonneg_left (add_le_add (min_le_right _ _) (min_le_right _ _)) hLe.le).trans hr'
  obtain ⟨ρ₀, hρ₀, hpair⟩ := hpair hM _ h₀
  refine ⟨ρ₀, hρ₀, fun {n m i j} hi hj E₀ T V hV w ↦ ?_⟩
  -- the family in the setting of the level `i + 1`
  obtain ⟨T', hT'⟩ := DomainSeq.exists_regularTerms_of_pairSpace₂_eq
    (D := P.levelTorus n m j hj) (D' := P.levelTorus n m i hi)
    (fun X ↦ (hspace P hM _ _ h₀ h₁ hsmall n m i j hi hj X).symm)
    (T.mono (min_le_left α₀ r) (min_le_left α₁ r))
  have hE : T'.E = T.E := hT'
  have h := levelTotal_gauge (hj := hi) T'.toLocalRegularTerms
    (fun X _ ↦ hpair n m i hi V hV _ h₁ X) (w := fun x ↦ (w x : G.carrier)) fun x ↦ (w x).2
  rw [← hE]
  exact (congrArg (P.levelTotal n m i hi T'.E) (GField.toConfig_smul_eq_gauge w V)).trans h

/-- **The old families of a step along the chain are old families on each of its tori**, in
`blockRegime`. For `K` and radii `α₀, α₁ > 0` there is `ρ₀ > 0` such that for `ρ ≤ ρ₀` the
families of `IsOldFamilyChain` with the constant `ρ` are, on every torus `𝕋_{m+l}`, old families
with the constant `ρ` (`IsOldFamiliesOn`): their totals are gauge invariant at the regular minimal
configurations (`eventually_levelTotal_gauge`). -/
theorem eventually_isOldFamiliesOn_of_isOldFamilyChain [ConnectedSpace G.carrier] (hL : Odd L)
    (h28 : 28 ≤ L) (K : RegularFamilyNumbers G L) :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∀ (hM : K.A.blockThreshold ≤ L ^ P.e)
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∃ ρ₀ > (0 : ℝ), ∀ ρ ≤ ρ₀, ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
        {n m : ℕ} {j : Fin (n + 1)} {E₀ : ℝ}
        {T : ∀ (i : Fin j) (l : ℕ),
          RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α₀ α₁ E₀ K.κ},
        IsOldFamilyChain ρ g β χ T → ∀ l,
          P.IsOldFamiliesOn (m := m + l) (j := j) ρ g β χ fun i ↦ (T i l).E := by
  filter_upwards [eventually_levelTotal_gauge hL h28 K] with P h hM α₀ α₁ hα₀ hα₁
  obtain ⟨ρ₀, hρ₀, h⟩ := h hM hα₀ hα₁
  refine ⟨ρ₀, hρ₀, fun ρ hρ g β χ n m j E₀ T hT l ↦ ⟨fun i ↦ ?_, fun i V hV w ↦ ?_⟩⟩
  · exact hT.isStepFamilyOn i l
  · have hV' := regularLevelSets_mono hρ (i.castLE j.isLt.le) (m + l) hV
    exact h _ j.is_le (T i l) V hV' w

/-- **An old family has the same total at a regular configuration and at the minimal configuration
of its averages** (Core `def:old-terms`, `def:regular-terms`(ii), `prop:comparison`(i)), in
`blockRegime`: there is `ρ₀ > 0` such that for old families on a torus with a constant `ρ ≤ ρ₀`
(`IsOldFamiliesOn`) and every regular configuration `U` of a level `p ≥ i + 1` with the constant
`ρ`, `Σ_z 𝐄_i(U, z) = Σ_z 𝐄_i(U_{i+1}(M^{i+1} U), z)`: `U` is a gauge transform of the regular
minimal configuration `U_{i+1}(M^{i+1} U)` (`eventually_chainAverageMinimiser_eq_gauge_blockRegime`,
`exists_chainAverageMinimiser_mem_chainRegularLevel`). -/
theorem eventually_levelTotal_chainAverageMinimiser_of_isOldFamiliesOn :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ →
      ∀ {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {n m : ℕ} {j : Fin (n + 1)}
        {T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j j.is_le)},
        P.IsOldFamiliesOn ρ g β χ T → ∀ (i : Fin j) {p : ℕ}
        (hp : p ≤ (P.chainScales n m).k) (hip : (i : ℕ) + 1 ≤ p),
        ∀ U ∈ P.chainRegularLevel n m ρ p hp,
          P.levelTotal n m i (i.is_lt.le.trans j.is_le) (T i)
              (P.chainAverageMinimiser n m (i + 1) (hip.trans hp) U).toConfig =
            P.levelTotal n m i (i.is_lt.le.trans j.is_le) (T i) U.toConfig := by
  filter_upwards [eventually_eq_chainAverageMinimiser_of_gauge] with P ⟨ρ₀, hρ₀, h⟩
  exact ⟨ρ₀, hρ₀, fun ρ hρ hρρ₀ g β χ n m j T hT i p hp hip ↦
    h ρ hρ hρρ₀ hp hip (fun V ↦ P.levelTotal n m i (i.is_lt.le.trans j.is_le) (T i) V.toConfig)
      (hT.gauge i)⟩

/-- **An old family has the same total at a regular configuration and at the minimal configuration
of its averages** (Core `def:old-terms`, `def:regular-terms`(ii), `prop:comparison`(i)), in the
regime: for the numbers `K` and radii `α₀, α₁ > 0` there is `ρ₀ > 0` such that, for every family `T`
of regular terms of the order `i + 1` in the pair setting of a level `j + 1` with these radii, and
every regular configuration `U` of a level `p ≥ i + 1` with the constant `ρ₀`,
`Σ_z 𝐄(U, z) = Σ_z 𝐄(U_{i+1}(M^{i+1} U), z)`: `U` is a gauge transform of the regular minimal
configuration `U_{i+1}(M^{i+1} U)`, at which the total is gauge invariant
(`eventually_levelTotal_gauge`). -/
theorem eventually_levelTotal_chainAverageMinimiser [ConnectedSpace G.carrier] (hL : Odd L)
    (h28 : 28 ≤ L) (K : RegularFamilyNumbers G L) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ (hM : K.A.blockThreshold ≤ L ^ P.e)
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∃ ρ₀ > (0 : ℝ), ∀ {n m i j p : ℕ} (hi : i ≤ n) (hj : j ≤ n)
        (hp : p ≤ (P.chainScales n m).k) (hip : i + 1 ≤ p) {E₀ : ℝ}
        (T : RegularTerms (P.levelPairSetting K.A hM n m j hj) (i + 1) α₀ α₁ E₀ K.κ),
        ∀ U ∈ P.chainRegularLevel n m ρ₀ p hp,
          P.levelTotal n m i hi T.E
              (P.chainAverageMinimiser n m (i + 1) (hip.trans hp) U).toConfig =
            P.levelTotal n m i hi T.E U.toConfig := by
  apply Filter.Eventually.filter_mono (regime_le_blockRegime G L)
  filter_upwards [eventually_levelTotal_gauge hL h28 K,
    eventually_eq_chainAverageMinimiser_of_gauge]
    with P htotal ⟨ρ₁, hρ₁, h⟩ hM α₀ α₁ hα₀ hα₁
  obtain ⟨ρ₂, hρ₂, htotal⟩ := htotal hM hα₀ hα₁
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun {n m i j p} hi hj hp hip E₀ T ↦ ?_⟩
  exact h _ (lt_min hρ₁ hρ₂).le (min_le_left _ _) hp hip
    (fun V ↦ P.levelTotal n m i hi T.E V.toConfig) fun V hV w ↦
    htotal hi hj T V (torusRegularLevel_mono (min_le_right _ _) _ hV) w

/-- **From old families on one torus to the old families along the chain**: a statement in
`blockRegime` for old families on one torus (`IsOldFamiliesOn`), with the regular constant and the
threshold of the cut-offs chosen in this order, holds for the families of `IsOldFamilyChain` on
each torus `𝕋_{m+l}` (`eventually_isOldFamiliesOn_of_isOldFamilyChain`), with the same order of the
choices after the numbers `K` and the radii `α₀`, `α₁`. -/
theorem eventually_forall_isOldFamilyChain_of_forall_isOldFamiliesOn [ConnectedSpace G.carrier]
    (hL : Odd L) (h28 : 28 ≤ L) (K : RegularFamilyNumbers G L)
    {Q : ∀ P : ZeroCouplingSetting G L, ℝ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ → ℝ) → (ℕ → ℝ) →
      ∀ (n m : ℕ) (j : Fin (n + 1)), (Fin j → TermFamily (N := N) (P.levelSeqDom n m j j.is_le)) →
        Prop}
    (h : ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
      (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → ∀ {n m : ℕ} {j : Fin (n + 1)}
        {T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j j.is_le)},
        P.IsOldFamiliesOn ρ g β χ T → Q P ρ g β χ t n m j T) :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∀ (hM : K.A.blockThreshold ≤ L ^ P.e)
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
      (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → ∀ {n m : ℕ} {j : Fin (n + 1)} {E₀ : ℝ}
        {T : ∀ (i : Fin j) (l : ℕ),
          RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α₀ α₁ E₀ K.κ},
        IsOldFamilyChain ρ g β χ T → ∀ l : ℕ, Q P ρ g β χ t n (m + l) j fun i ↦ (T i l).E := by
  filter_upwards [h, eventually_isOldFamiliesOn_of_isOldFamilyChain hL h28 K]
    with P ⟨ρ₁, hρ₁, h⟩ hon hM α₀ α₁ hα₀ hα₁
  obtain ⟨ρ₂, hρ₂, hon⟩ := hon hM hα₀ hα₁
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ hρ₀ ↦ ?_⟩
  obtain ⟨ε, hε, h⟩ := h ρ hρ (hρ₀.trans (min_le_left _ _))
  exact ⟨ε, hε, fun g β χ t hg hχ n m j E₀ T hT l ↦
    h g β χ t hg hχ (hon ρ (hρ₀.trans (min_le_right _ _)) g β χ hT l)⟩

/-- **The old action through the old families** (Core `def:old-terms`, `eq:localised-action`), in
`blockRegime`: there is `ρ₀ > 0` such that for every regular
constant `0 < ρ ≤ ρ₀` there is a threshold `ε > 0` for which, for couplings `g_i > 0`, cut-offs of
thresholds `t_i ≤ ε`, and the old families `T_i` of the step `j → j + 1` with the identities on the
regular configurations with the constant `ρ` on one torus (`IsOldFamiliesOn`),

`exp(𝐒(U) - 𝐒(U')) = exp(E_j(U) - E_j(U'))`, `𝐒(V) = Σ_{i < j} (𝐄_i(V) - β_{i+1} A(V))`,

for regular configurations `U`, `U'` of any levels `p, q ≥ j` with the constant `ρ`, for example a
moved minimiser of the level `j` and the background of the level `j + 1`.  `𝐄_i(U)` is the total of
the family (`levelOldTotal`) and `E_j` the old action (`torusOldAction`).

Each family is moved to the minimal configurations of the averages of its own order
(`eventually_levelTotal_chainAverageMinimiser_of_isOldFamiliesOn`), where it gives the step
functional (`IsStepFamilyOn.exp_levelTotal_sub`), the fluctuation integrals being positive
(`eventually_levelFluctIntegral_pos_blockRegime`). -/
theorem eventually_exp_levelOldTotal_sub_of_isOldFamiliesOn [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
      (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → ∀ {n m : ℕ} {j : Fin (n + 1)}
        {T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j j.is_le)},
        P.IsOldFamiliesOn ρ g β χ T → ∀ {p q : ℕ}
        (hp : p ≤ (P.chainScales n m).k) (hq : q ≤ (P.chainScales n m).k),
        (j : ℕ) ≤ p → (j : ℕ) ≤ q →
        ∀ U ∈ P.chainRegularLevel n m ρ p hp, ∀ U' ∈ P.chainRegularLevel n m ρ q hq,
          Complex.exp (P.levelOldTotal β j.is_le T U.toConfig -
              P.levelOldTotal β j.is_le T U'.toConfig) =
            Real.exp (P.chainOldAction g β χ n m j U -
              P.chainOldAction g β χ n m j U') := by
  filter_upwards [eventually_levelTotal_chainAverageMinimiser_of_isOldFamiliesOn,
    eventually_levelFluctIntegral_pos_blockRegime] with P ⟨ρ₁, hρ₁, htotal⟩ ⟨ρ₂, hρ₂, hpos⟩
  obtain ⟨ρ₃, hρ₃, hmem⟩ := P.exists_chainAverageMinimiser_mem_chainRegularLevel
  refine ⟨min ρ₁ (min ρ₂ ρ₃), lt_min hρ₁ (lt_min hρ₂ hρ₃), fun ρ hρ hρρ₀ ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ : ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ := by simpa only [le_min_iff] using hρρ₀
  obtain ⟨ε, hε, hpos⟩ := hpos ρ hρ h2
  refine ⟨ε, hε, fun g β χ t hg hχ {n m j T} hT {p q} hp hq hjp hjq U hU U' hU' ↦ ?_⟩
  -- the difference of one family
  have key (i : Fin j) :
      Complex.exp (P.levelTotal n m i (i.is_lt.le.trans j.is_le) (T i) U.toConfig -
          P.levelTotal n m i (i.is_lt.le.trans j.is_le) (T i) U'.toConfig) =
        Real.exp
          (P.chainLevelFunctional g β χ n m i (Nat.succ_le_succ (i.is_lt.le.trans j.is_le))
              (P.chainFieldAverage n m (i + 1) (Nat.succ_le_succ (i.is_lt.le.trans j.is_le))
                U) -
            P.chainLevelFunctional g β χ n m i (Nat.succ_le_succ (i.is_lt.le.trans j.is_le))
              (P.chainFieldAverage n m (i + 1) (Nat.succ_le_succ (i.is_lt.le.trans j.is_le))
                U')) := by
    have hi : (i : ℕ) ≤ n := i.is_lt.le.trans j.is_le
    have hip : (i : ℕ) + 1 ≤ p := i.is_lt.trans_le hjp
    have hiq : (i : ℕ) + 1 ≤ q := i.is_lt.trans_le hjq
    obtain ⟨hV, hVa⟩ := hmem ρ hρ.le h3 n m p hp
      (i + 1) hip (Nat.succ_pos i) U hU
    obtain ⟨hV', hVa'⟩ := hmem ρ hρ.le h3 n m q hq
      (i + 1) hiq (Nat.succ_pos i) U' hU'
    obtain ⟨c, hc⟩ := hT.isStepFamilyOn i
    have h := hc.exp_levelTotal_sub hV hV' (hpos g β χ t hg hχ n m i hi _ hV)
      (hpos g β χ t hg hχ n m i hi _ hV')
    rw [hVa, hVa', htotal ρ hρ.le h1 hT i hp hip U hU,
      htotal ρ hρ.le h1 hT i hq hiq U' hU'] at h
    exact h
  -- the action of a gauge field is real
  have hre (V : GField G (P.chainScales n m).size) :
      CoreLean.action V.toConfig = ((CoreLean.action V.toConfig).re : ℂ) :=
    (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (by
      rw [← weightedAction_one]
      exact im_weightedAction_eq_zero _ V.isGaugeField_toConfig))).symm
  have hjk : (j : ℕ) ≤ (P.chainScales n m).k := hjp.trans hp
  rw [chainOldAction, torusOldAction_eq_sum _ _ _ _ _ _ _ _ _ _ _ hjk,
    torusOldAction_eq_sum _ _ _ _ _ _ _ _ _ _ _ hjk, levelOldTotal, levelOldTotal,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Complex.exp_sum, Real.exp_sum,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sub_sub_sub_comm, Complex.exp_sub, key i, sub_sub_sub_comm, Real.exp_sub, Complex.ofReal_div,
    hre U, hre U']
  push_cast
  simp only [Complex.ofReal_re, ← Complex.exp_sub]

/-- **The old action through the old families of `IsOldFamilyChain`** (Core `def:old-terms`,
`eq:localised-action`): `eventually_exp_levelOldTotal_sub_of_isOldFamiliesOn` on each torus
`𝕋_{m+l}` (`eventually_isOldFamiliesOn_of_isOldFamilyChain`). -/
theorem eventually_exp_levelOldTotal_sub [ConnectedSpace G.carrier] (hL : Odd L) (h28 : 28 ≤ L)
    (K : RegularFamilyNumbers G L) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ (hM : K.A.blockThreshold ≤ L ^ P.e)
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
      (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → ∀ {n m : ℕ} {j : Fin (n + 1)} {E₀ : ℝ}
        {T : ∀ (i : Fin j) (l : ℕ),
          RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α₀ α₁ E₀ K.κ},
        IsOldFamilyChain ρ g β χ T → ∀ (l : ℕ) {p q : ℕ}
        (hp : p ≤ (P.chainScales n (m + l)).k) (hq : q ≤ (P.chainScales n (m + l)).k),
        (j : ℕ) ≤ p → (j : ℕ) ≤ q →
        ∀ U ∈ P.chainRegularLevel n (m + l) ρ p hp, ∀ U' ∈ P.chainRegularLevel n (m + l) ρ q hq,
          Complex.exp (P.levelOldTotal β j.is_le (fun i ↦ (T i l).E) U.toConfig -
              P.levelOldTotal β j.is_le (fun i ↦ (T i l).E) U'.toConfig) =
            Real.exp (P.chainOldAction g β χ n (m + l) j U -
              P.chainOldAction g β χ n (m + l) j U') := by
  apply Filter.Eventually.filter_mono (regime_le_blockRegime G L)
  exact eventually_forall_isOldFamilyChain_of_forall_isOldFamiliesOn hL h28 K
    eventually_exp_levelOldTotal_sub_of_isOldFamiliesOn

/-- **The exponent of the fluctuation integral through the old families** (Core
`eq:localised-action`, `def:old-terms`), in `blockRegime` and with the constants of
`eventually_exp_levelOldTotal_sub_of_isOldFamiliesOn`: for a regular configuration `U` of the level
`j + 1`,

`exp(𝐏^{(j)}(g_j; A) + 𝐒(U_j(A)) - 𝐒(U))`, `𝐒(V) = Σ_{i < j} (𝐄_i(V) - β_{i+1} A(V))`
(`levelOldTotal`),

is the exponential of the exponent of the fluctuation integral of the step `j → j + 1`
(`torusExponent`) at the averages of `U`.

It holds for **every real fluctuation `A` with `g_j ‖A(b)‖ ≤ t_j`**, the whole ball of the cut-off
and not only a neighbourhood of `A = 0`, since all the moved minimisers `U_j(A)` are then regular
configurations of the level `j` (`eventually_mapsTo_chainRegularLevel_blockRegime`). -/
theorem eventually_exp_torusExponent_eq_of_isOldFamiliesOn [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
      (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → ∀ {n m : ℕ} {j : Fin (n + 1)}
        {T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j j.is_le)},
        P.IsOldFamiliesOn ρ g β χ T → ∀ U ∈ P.regularLevelSets ρ j m,
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace (g j) (t j),
          Complex.exp
              (P.chainRemainder n m j (Nat.succ_le_succ j.is_le) (g j)
                  (P.chainFieldAverage n m (j + 1) (Nat.succ_le_succ j.is_le) U) A +
                (P.levelOldTotal β j.is_le T
                    (P.chainMovedMinimiser n m j (Nat.succ_le_succ j.is_le) (g j) U
                      A).toConfig -
                  P.levelOldTotal β j.is_le T U.toConfig)) =
            Real.exp (P.chainExponent n m j (Nat.succ_le_succ j.is_le) (g j)
              (P.chainOldAction g β χ n m j)
              (P.chainFieldAverage n m (j + 1) (Nat.succ_le_succ j.is_le) U) A) := by
  filter_upwards [eventually_exp_levelOldTotal_sub_of_isOldFamiliesOn,
    eventually_mapsTo_chainRegularLevel_blockRegime] with P ⟨ρ₁, hρ₁, hold⟩ ⟨ρ₂, hρ₂, hmaps⟩
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ hρρ₀ ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hold⟩ := hold ρ hρ (hρρ₀.trans (min_le_left _ _))
  obtain ⟨ε₂, hε₂, hmaps⟩ := hmaps ρ hρ (hρρ₀.trans (min_le_right _ _))
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun g β χ t hg hχ {n m j T} hT U hU A hA ↦ ?_⟩
  have hV := hmaps n m j (Nat.succ_le_succ j.is_le)
    (g j) (t j) (hg j).le ((hχ j).2.trans (min_le_right _ _)) U hU A hA
  have h := hold g β χ t hg (fun i ↦ ⟨(hχ i).1, (hχ i).2.trans (min_le_left _ _)⟩) hT
    (Nat.le_of_succ_le (Nat.succ_le_succ j.is_le)) (Nat.succ_le_succ j.is_le) le_rfl
    (Nat.le_succ j) _ hV U hU
  -- the background of the averages of `U` is `U`
  have hbg : torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (j + 1) (Nat.succ_le_succ j.is_le)
      (P.chainFieldAverage n m (j + 1) (Nat.succ_le_succ j.is_le) U) = U := hU.1
  have hexp := torusExponent_eq P.isLogRadius G.lieInput_of_compactSpace
    (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j
    (Nat.succ_le_succ j.is_le) (g j) (P.chainOldAction g β χ n m j)
    (P.chainFieldAverage n m (j + 1) (Nat.succ_le_succ j.is_le) U) A
  rw [hbg, add_sub_assoc] at hexp
  rw [Complex.exp_add, h, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
  exact congrArg (fun x : ℝ ↦ (Real.exp x : ℂ)) hexp.symm

/-- **The exponent of the fluctuation integral through the old families of `IsOldFamilyChain`**
(Core `eq:localised-action`, `def:old-terms`): `eventually_exp_torusExponent_eq_of_isOldFamiliesOn`
on each torus `𝕋_{m+l}` (`eventually_isOldFamiliesOn_of_isOldFamilyChain`). -/
theorem eventually_exp_torusExponent_eq [ConnectedSpace G.carrier] (hL : Odd L) (h28 : 28 ≤ L)
    (K : RegularFamilyNumbers G L) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ (hM : K.A.blockThreshold ≤ L ^ P.e)
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
      (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → ∀ {n m : ℕ} {j : Fin (n + 1)} {E₀ : ℝ}
        {T : ∀ (i : Fin j) (l : ℕ),
          RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α₀ α₁ E₀ K.κ},
        IsOldFamilyChain ρ g β χ T → ∀ (l : ℕ), ∀ U ∈ P.regularLevelSets ρ j (m + l),
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace (g j) (t j),
          Complex.exp
              (P.chainRemainder n (m + l) j (Nat.succ_le_succ j.is_le) (g j)
                  (P.chainFieldAverage n (m + l) (j + 1) (Nat.succ_le_succ j.is_le) U) A +
                (P.levelOldTotal β j.is_le (fun i ↦ (T i l).E)
                    (P.chainMovedMinimiser n (m + l) j (Nat.succ_le_succ j.is_le) (g j) U
                      A).toConfig -
                  P.levelOldTotal β j.is_le (fun i ↦ (T i l).E) U.toConfig)) =
            Real.exp (P.chainExponent n (m + l) j (Nat.succ_le_succ j.is_le) (g j)
              (P.chainOldAction g β χ n (m + l) j)
              (P.chainFieldAverage n (m + l) (j + 1) (Nat.succ_le_succ j.is_le) U) A) := by
  apply Filter.Eventually.filter_mono (regime_le_blockRegime G L)
  exact eventually_forall_isOldFamilyChain_of_forall_isOldFamiliesOn hL h28 K
    eventually_exp_torusExponent_eq_of_isOldFamiliesOn

/-- **The fluctuation integral of a level through the old families** (Core `eq:step-torus-identity`,
`eq:localised-action`, `def:old-terms`), in `blockRegime` and with the constants of
`eventually_exp_levelOldTotal_sub_of_isOldFamiliesOn`: at the averages of a regular configuration
`U` of the level `j + 1` it is

`∫ χ^{(j)}(A) exp(𝐏^{(j)}(g_j; A) + 𝐒(U_j(A)) - 𝐒(U)) dμ_Γ(A)`,
`𝐒(V) = Σ_{i < j} (𝐄_i(V) - β_{i+1} A(V))` (`levelOldTotal`).

The exponents agree on the ball `g_j ‖A(b)‖ ≤ t_j`
(`eventually_exp_torusExponent_eq_of_isOldFamiliesOn`), and the
cut-off vanishes off it. -/
theorem eventually_ofReal_levelFluctIntegral_eq_of_isOldFamiliesOn [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
      (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → ∀ {n m : ℕ} {j : Fin (n + 1)}
        {T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j j.is_le)},
        P.IsOldFamiliesOn ρ g β χ T → ∀ U ∈ P.regularLevelSets ρ j m,
          (P.levelFluctIntegral g β χ n m j j.is_le
              (P.chainFieldAverage n m (j + 1) (Nat.succ_le_succ j.is_le) U) : ℂ) =
            ∫ A, (fluctCutoff G.lieInput_of_compactSpace (χ j) (g j) A : ℂ) * Complex.exp
              (P.chainRemainder n m j (Nat.succ_le_succ j.is_le) (g j)
                  (P.chainFieldAverage n m (j + 1) (Nat.succ_le_succ j.is_le) U) A +
                (P.levelOldTotal β j.is_le T
                    (P.chainMovedMinimiser n m j (Nat.succ_le_succ j.is_le) (g j) U
                      A).toConfig -
                  P.levelOldTotal β j.is_le T U.toConfig))
              ∂gaussianOfForm (P.chainGaussForm n m j (Nat.succ_le_succ j.is_le)
                (P.chainFieldAverage n m (j + 1) (Nat.succ_le_succ j.is_le) U)) := by
  filter_upwards [eventually_exp_torusExponent_eq_of_isOldFamiliesOn] with P ⟨ρ₀, hρ₀, h⟩
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρρ₀ ↦ ?_⟩
  obtain ⟨ε, hε, h⟩ := h ρ hρ hρρ₀
  refine ⟨ε, hε, fun g β χ t hg hχ {n m j T} hT U hU ↦ ?_⟩
  refine integral_complex_ofReal.symm.trans (integral_congr_ae (.of_forall fun A ↦ ?_))
  by_cases hA : A ∈ fluctDomain G.lieInput_of_compactSpace (g j) (t j)
  · refine (Complex.ofReal_mul _ _).trans ?_
    exact congrArg (_ * ·) (h g β χ t hg hχ hT U hU A hA).symm
  · have hzero : fluctCutoff G.lieInput_of_compactSpace (χ j) (g j) A = 0 :=
      Function.notMem_support.1 (mt (support_fluctCutoff_subset (hχ j).1 ·) hA)
    refine (Complex.ofReal_mul _ _).trans ?_
    simp only [hzero, Complex.ofReal_zero, zero_mul]

/-- **The fluctuation integral of a level through the old families of `IsOldFamilyChain`** (Core
`eq:step-torus-identity`, `eq:localised-action`, `def:old-terms`):
`eventually_ofReal_levelFluctIntegral_eq_of_isOldFamiliesOn` on each torus `𝕋_{m+l}`
(`eventually_isOldFamiliesOn_of_isOldFamilyChain`). -/
theorem eventually_ofReal_levelFluctIntegral_eq [ConnectedSpace G.carrier] (hL : Odd L)
    (h28 : 28 ≤ L) (K : RegularFamilyNumbers G L) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ (hM : K.A.blockThreshold ≤ L ^ P.e)
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
      (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → ∀ {n m : ℕ} {j : Fin (n + 1)} {E₀ : ℝ}
        {T : ∀ (i : Fin j) (l : ℕ),
          RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α₀ α₁ E₀ K.κ},
        IsOldFamilyChain ρ g β χ T → ∀ (l : ℕ), ∀ U ∈ P.regularLevelSets ρ j (m + l),
          (P.levelFluctIntegral g β χ n (m + l) j j.is_le
              (P.chainFieldAverage n (m + l) (j + 1) (Nat.succ_le_succ j.is_le) U) : ℂ) =
            ∫ A, (fluctCutoff G.lieInput_of_compactSpace (χ j) (g j) A : ℂ) * Complex.exp
              (P.chainRemainder n (m + l) j (Nat.succ_le_succ j.is_le) (g j)
                  (P.chainFieldAverage n (m + l) (j + 1) (Nat.succ_le_succ j.is_le) U) A +
                (P.levelOldTotal β j.is_le (fun i ↦ (T i l).E)
                    (P.chainMovedMinimiser n (m + l) j (Nat.succ_le_succ j.is_le) (g j) U
                      A).toConfig -
                  P.levelOldTotal β j.is_le (fun i ↦ (T i l).E) U.toConfig))
              ∂gaussianOfForm (P.chainGaussForm n (m + l) j (Nat.succ_le_succ j.is_le)
                (P.chainFieldAverage n (m + l) (j + 1) (Nat.succ_le_succ j.is_le) U)) := by
  apply Filter.Eventually.filter_mono (regime_le_blockRegime G L)
  exact eventually_forall_isOldFamilyChain_of_forall_isOldFamiliesOn hL h28 K
    eventually_ofReal_levelFluctIntegral_eq_of_isOldFamiliesOn

end ZeroCouplingSetting

end CoreLean.WilsonLoop
