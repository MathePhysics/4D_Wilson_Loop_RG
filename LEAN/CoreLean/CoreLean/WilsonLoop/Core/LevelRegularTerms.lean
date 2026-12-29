module

public import CoreLean.WilsonLoop.Core.ChainPairSetting
public import CoreLean.WilsonLoop.Core.LevelOrderZeroFamily
public import CoreLean.WilsonLoop.Core.RegularTermsChain
public import CoreLean.WilsonLoop.Core.ZeroCoupling

/-!
# The functionals of the levels are given by regular terms

The functional `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` of the level `j + 1` on a torus of the
chain (`ZeroCouplingSetting.levelFunction`) is, up to a constant, the sum `Σ_z 𝐄^{(j+1)}_0(U, z)`
of the family of order zero of the step `j + 1` at `U = U_{j+1}(e^{iB})` ([WL]
`lem:zero-coupling-family`, `eq:zero-coupling-family`), and that family is a family of regular
terms at the scale `j + 1` with the constants of Core `thm:small-field-step` (Supplement
`S-lem:zero-order-family`).  The families of two tori of the chain agree on the domains which are
small in the smaller torus ([WL] `lem:infinite-volume`(ii)).  In upstream's language: the
functionals of the levels are given by regular terms (`RegularTermsPresentation`), and along the
chain they form a chain of covers with families agreeing on the small domains
(`RegularTermsChain`, `Core/RegularTermsChain.lean`), the hypotheses of upstream's
`Cover.infinite_volume_coefficient`.  Both are derived here, as two separate theorems, from the
families of order zero
(`Core/LevelOrderZeroFamily.lean`, which rests on the common statement
`exists_regularTerms_level_chain` of `Core/LevelFamilyChain.lean`): the first gives Core
`prop:polarisation`(i), (iii), (iv) for the levels (`Core/RegularTermsPolarisation.lean`,
`Core/LevelPolarisation.lean`), the second is for the rate of the coefficients at zero coupling
(`Core/ZeroCouplingLimit.lean`).

## Main statements

* `RegularFamilyNumbers.eventually_exists_regularTermsChain`: functions of the unit fields of a
  level which are given by families of regular terms along the chain
  (`ZeroCouplingSetting.HasFamilyChain`) form a chain of functions given by regular terms.
* `ZeroCouplingSetting.exists_regularTermsPresentation_levelFunction`: for `L` odd and
  at least `49` and `𝔤` simple, there are a sequence of domains `R₀` with blocking factor `L` and
  good derived constants `P₀`
  such that, in the regime, the functional of every level of every torus of the chain is
  given by regular terms with one set of constants `α₀`, `α₁`, `E₀`,
  `κ ≥ polarisationKappa`.
* `ZeroCouplingSetting.exists_regularTermsChain_levelFunction`: the same along the chain
  `𝕋_m, 𝕋_{m+1}, …`, with the agreement of the families on the small domains.

## Implementation notes

* **What the two theorems assert beyond the cited labels.**  The natural language speaks of the
  minimiser of the step and of the families of the Core; the statements speak of our
  `levelFunction` and of upstream's `polPhi`, `PairSetting`, `ZoneChart`.  So they also assert:
  - that our minimiser of the level (`levelMinimiser`, through `levelFunction`) agrees near `0`
    with upstream's chart `zoneE` at the trivial pair (Core `thm:background-field`(iii)), on the
    fields identified by `zoneField`.  This part is proved, up to a gauge transformation with
    values in `G`, for every pair setting of `prop_polarisation` at `P₀` on the sequence of the
    level and every chart at its trivial pair:
    `ZeroCouplingSetting.eventually_levelMinimiser_eq_gauge_zoneE` (`Core/ZoneChartMinimiser.lean`).
  - that the hypotheses of upstream's `PairSetting` and `prop_polarisation` hold together on the
    tori of the chain, at one `P₀` fixed before the regime: `SameNumbers P₀`, `ϱ ≤ ϱ_b`, the block
    size `2(27 + L)L^{m_c} ≤ L^e`, `β_d ≤ β_b`.  This part is proved for the pair settings of
    numbers fixed before the regime (`ZeroCouplingSetting.levelPairSetting`), with a chart at the
    trivial pair (`ZeroCouplingSetting.familyPairSettingPresentation`); such numbers exist with
    `m_c` as large as wanted (`ZeroCouplingSetting.exists_good_eventually_pairSetting_zoneChart`).
* `R₀` and `P₀` are chosen before the setting of the chain, as in the source (the constants of
  Core `thm:minimiser` and `def:derived-minimiser` depend on `L` and `G` only): upstream's rate `δ`
  depends on `(G, R₀, P₀)` only, so it is uniform in the settings.  The constants `α₀, α₁, E₀` of
  the family are chosen after the setting; they are those of Core `thm:small-field-step` for the
  step, and only their existence, uniform over the tori and the levels, is used downstream.  The
  family of order zero gives `κ` before the setting (`exists_regularTerms_levelFunction`); the
  bridges only need it after.
* `κ ≥ polarisationKappa` is the hypothesis of Core `lem:polarisation-covering` and
  `cor:infinite-volume-coefficient`; the family has `κ ≥ 2¹⁵` by Core `thm:small-field-step`.

## References

* [WL] `lem:zero-coupling-family`, `eq:zero-coupling-family`, `lem:infinite-volume`(ii).
* Supplement `S-lem:zero-order-family`.
* Core `def:regular-terms`, `thm:small-field-step`, `thm:background-field`(iii),
  `prop:polarisation`, `lem:polarisation-covering`, `eq:small-domain-agreement`,
  `cor:infinite-volume-coefficient`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The settings carry `L` odd and `L ≥ 49`**: a property holds in the regime if it holds there
for `L` odd and at least `49`.  Otherwise there is no setting (`ZeroCouplingSetting.odd_L`,
`ZeroCouplingSetting.fortyNine_le_L`), and every property holds in the regime. -/
theorem ZeroCouplingSetting.eventually_regime_of_odd {p : ZeroCouplingSetting G L → Prop}
    (h : Odd L → 49 ≤ L → ∀ᶠ P in ZeroCouplingSetting.regime G L, p P) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, p P := by
  by_cases hL : Odd L ∧ 49 ≤ L
  · exact h hL.1 hL.2
  · exact Filter.Eventually.of_forall fun P ↦ absurd ⟨P.odd_L, P.fortyNine_le_L⟩ hL

/-- **Families along the chain which agree on the small domains give a chain of functions given by
regular terms** (Core `prop:polarisation`, `eq:small-domain-agreement`): for numbers `K` chosen
before the regime, in the regime there are for all constants `α` constants `α'` such that functions
`f_m` of the unit fields of a level which are given by families of regular terms along the chain
with the numbers `K` and the constants `α` (`ZeroCouplingSetting.HasFamilyChain`) make
`f_m, f_{m+1}, …`, for every torus `𝕋_m`, a chain of functions given by
regular terms (`RegularTermsChain`) with the constants `α'`.  These are `min{α₀, a}`, `min{α₁, a}`,
`E₀`, for the radius `a` at which the pairs of the charts lie in the pair spaces near `0`
(`exists_eventually_currentPair_levelPairSetting_mem`). -/
theorem RegularFamilyNumbers.eventually_exists_regularTermsChain [ConnectedSpace G.carrier]
    (hL : Odd L) (K : RegularFamilyNumbers G L) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ α : RegularFamilyConstants,
      ∃ α' : RegularFamilyConstants, ∀ {n : ℕ} {j : Fin (n + 1)}
        {f : ∀ m : ℕ, (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
          GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ},
        P.HasFamilyChain K α j f → ∀ m,
          Nonempty (RegularTermsChain G.lieInput_of_compactSpace (refSeqDom L hL K.A.three_le_L)
            K.P₀ P.e α'.α₀ α'.α₁ α'.E₀ K.κ (j + 1) fun i ↦ f (m + i)) := by
  obtain ⟨a, ha, hc⟩ :=
    ZeroCouplingSetting.exists_eventually_currentPair_levelPairSetting_mem hL K.isAdmissible
  filter_upwards [ZeroCouplingSetting.eventually_blockThreshold_le K.A] with P hM α
  refine ⟨α.shrink ha, fun {n j f} hf m ↦ ?_⟩
  obtain ⟨T, const, hT⟩ := hf hM m
  exact ⟨{
    rep := fun i ↦ P.familyPairSettingPresentation hL K.isAdmissible hM
      (hc P hM α.α₀_pos α.α₁_pos) (T i) (const i) (hT.isFamilyOf i)
    isCover := fun i ↦ P.isCover_levelSeqDom n (m + i) j j.is_le
    thirtyTwo_le := P.thirtyTwo_mul_pow_mul_sp_le_ellT m j.is_le
    agree := fun i ↦ (hT.agree i).mono (min_le_left _ _) (min_le_left _ _) }⟩

/-- **Along the chain, the functionals of the levels are given by regular terms** ([WL]
`lem:zero-coupling-family` with Supplement `S-lem:zero-order-family`, and [WL]
`lem:infinite-volume`(ii) for the agreement): for `𝔤` simple there are a sequence of domains `R₀`
with blocking factor `L` and good derived constants `P₀` such that in the regime there are
constants `α₀, α₁, E₀ > 0`, `κ ≥ polarisationKappa`, for which, on every torus
`𝕋_m` of the chain and at every level `j + 1 ≤ n + 1`, the functionals of the level on
`𝕋_m, 𝕋_{m+1}, …` form a chain of functions given by regular terms at the scale `j + 1` with these
constants, in settings of `prop_polarisation` with the numbers `P₀` and the block size `L^e`
(`RegularTermsChain`).  Beyond the cited labels it asserts that our minimiser of the level agrees
near `0`, up to a `G`-valued gauge (absorbed by the gauge invariance of the terms,
`def:regular-terms`(ii)), with upstream's chart `zoneE` at the trivial pair (Core
`thm:background-field`(iii); proved: `eventually_levelMinimiser_eq_gauge_zoneE`), and that
upstream's `PairSetting` hypotheses hold together on the tori of the chain at the one `P₀` (see
the module documentation; proved: `exists_good_eventually_pairSetting_zoneChart`).  It is the
input of the rate of the coefficients at zero coupling, through upstream's
`Cover.infinite_volume_coefficient`.  It is derived from the families of order zero along the
chain, in the pair settings of numbers fixed before the regime
(`exists_regularTerms_levelFunction_chain`), read in upstream's language by
`RegularFamilyNumbers.eventually_exists_regularTermsChain`.
The hypotheses `L` odd and `L ≥ 49` are the assumptions of the Core on the blocking factor:
`L` odd and `L ≥ 3` (`def:lattices`), which upstream's sequences of domains carry (`SeqDom.L_odd`,
`SeqDom.three_le_L`; without them there is no sequence `R₀` with blocking factor `L`), and
`L ≥ 49` from `sec:cluster-expansion` on (`lem:activity-sum`), under which the Core states
`lem:pair-terms`.  They cost nothing downstream, where the settings of the regime
carry them (`ZeroCouplingSetting.eventually_regime_of_odd`).  The simplicity of `𝔤` is the standing
assumption of Core `thm:small-field-step` and `prop:localised-action`, from which the family of
order zero is taken. -/
theorem ZeroCouplingSetting.exists_regularTermsChain_levelFunction [ConnectedSpace G.carrier]
    (hL : Odd L) (h49 : 49 ≤ L) (hsimple : G.IsSimple) :
    ∃ (R₀ : SeqDom) (P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L), R₀.L = L ∧ P₀.Good ∧
      ∀ᶠ P in ZeroCouplingSetting.regime G L,
        ∃ α₀ α₁ E₀ κ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < E₀ ∧
          polarisationKappa ≤ κ ∧
          ∀ n m : ℕ, ∀ j : Fin (n + 1),
            Nonempty (RegularTermsChain G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ (j + 1)
              fun i ↦ P.levelFunction n (m + i) j) := by
  obtain ⟨K, hB⟩ :=
    ZeroCouplingSetting.exists_regularTerms_levelFunction_chain (G := G) hL h49 hsimple
  refine ⟨refSeqDom L hL K.A.three_le_L, K.P₀, rfl, K.isAdmissible.good, ?_⟩
  filter_upwards [hB, K.eventually_exists_regularTermsChain hL] with P ⟨α, hP⟩ hchain
  obtain ⟨α', hchain⟩ := hchain α
  exact ⟨α'.α₀, α'.α₁, α'.E₀, K.κ, α'.α₀_pos, α'.α₁_pos, α'.E₀_pos, K.le_κ,
    fun n m j ↦ hchain (hP j) m⟩

/-- **The functionals of the levels are given by regular terms** ([WL]
`lem:zero-coupling-family` with Supplement `S-lem:zero-order-family`): for `𝔤` simple there are a
sequence of domains `R₀` with blocking factor `L` and good derived constants `P₀` such that in the
regime there are constants `α₀, α₁, E₀ > 0`, `κ ≥ polarisationKappa`, for which,
on every torus of the chain, the functional of every level
`j + 1 ≤ n + 1` is, near `0` and up to a constant, upstream's `Φ` of a family of regular terms at
the scale `j + 1` with these constants, in a setting of `prop_polarisation` with the numbers `P₀`
and the block size `L^e` (`RegularTermsPresentation`).  Beyond the cited labels it asserts that
our minimiser of the level agrees near `0`, up to a `G`-valued gauge (absorbed by the gauge
invariance of the terms, `def:regular-terms`(ii)), with upstream's chart `zoneE` at the trivial
pair (Core `thm:background-field`(iii); proved: `eventually_levelMinimiser_eq_gauge_zoneE`), and
that upstream's `PairSetting` hypotheses hold on the torus at the one `P₀` (see the module
documentation; proved: `exists_good_eventually_pairSetting_zoneChart`).  It is the first term of
the chain of `exists_regularTermsChain_levelFunction` (`RegularTermsChain.rep`), stated separately
so that Core `prop:polarisation` for the levels does not need the agreement of the families
along the chain in its statement.  It is derived from the family of order zero, in the pair setting
of numbers fixed before the regime (`exists_regularTerms_levelFunction`), read in upstream's
language by `familyPairSettingPresentation`.
The hypotheses `L` odd and `L ≥ 49` are the assumptions of the Core on the blocking factor:
`L` odd and `L ≥ 3` (`def:lattices`), which upstream's sequences of domains carry (`SeqDom.L_odd`,
`SeqDom.three_le_L`; without them there is no sequence `R₀` with blocking factor `L`), and
`L ≥ 49` from `sec:cluster-expansion` on (`lem:activity-sum`), under which the Core states
`lem:pair-terms`.  They cost nothing downstream, where the settings of the regime
carry them (`ZeroCouplingSetting.eventually_regime_of_odd`).  The simplicity of `𝔤` is the standing
assumption of Core `thm:small-field-step` and `prop:localised-action`, from which the family of
order zero is taken. -/
theorem ZeroCouplingSetting.exists_regularTermsPresentation_levelFunction
    [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L) (hsimple : G.IsSimple) :
    ∃ (R₀ : SeqDom) (P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L), R₀.L = L ∧ P₀.Good ∧
      ∀ᶠ P in ZeroCouplingSetting.regime G L,
        ∃ α₀ α₁ E₀ κ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < E₀ ∧
          polarisationKappa ≤ κ ∧
          ∀ n m : ℕ, ∀ j : Fin (n + 1),
            Nonempty (RegularTermsPresentation G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ
              (j + 1) (P.levelFunction n m j)) := by
  obtain ⟨K, hB⟩ :=
    ZeroCouplingSetting.exists_regularTerms_levelFunction (G := G) hL h49 hsimple
  obtain ⟨a, ha, hc⟩ :=
    ZeroCouplingSetting.exists_eventually_currentPair_levelPairSetting_mem hL K.isAdmissible
  refine ⟨refSeqDom L hL K.A.three_le_L, K.P₀, rfl, K.isAdmissible.good, ?_⟩
  filter_upwards [hB, ZeroCouplingSetting.eventually_blockThreshold_le K.A] with P ⟨α, hP⟩ hM
  refine ⟨min α.α₀ a, min α.α₁ a, α.E₀, K.κ, lt_min α.α₀_pos ha, lt_min α.α₁_pos ha, α.E₀_pos,
    K.le_κ, fun n m j ↦ ?_⟩
  obtain ⟨T, const, hT⟩ := hP hM n m j
  exact ⟨P.familyPairSettingPresentation hL K.isAdmissible hM (hc P hM α.α₀_pos α.α₁_pos) T const
    hT⟩

end CoreLean.WilsonLoop
