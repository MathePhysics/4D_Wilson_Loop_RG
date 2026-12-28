module

public import CoreLean.CoverInfinite
public import CoreLean.WilsonLoop.Core.ChainPairSetting
public import CoreLean.WilsonLoop.Core.RegularTermsPolarisation
public import CoreLean.WilsonLoop.Core.SeqDomLevelSide
public import CoreLean.WilsonLoop.Core.ZeroCoupling
public import CoreLean.WilsonLoop.Core.LevelOrderZeroFamily

@[expose] public section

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
(`RegularTermsChain`), the hypotheses of upstream's `Cover.infinite_volume_coefficient`.  Both are
derived here, as two separate theorems, from the families of order zero
(`Core/LevelOrderZeroFamily.lean`, which rests on one sorried statement): the first gives Core
`prop:polarisation`(i), (iii), (iv) for the levels (`Core/RegularTermsPolarisation.lean`,
`Core/LevelPolarisation.lean`), the second is for the rate of the coefficients at zero coupling
(`Core/ZeroCouplingLimit.lean`).

## Main definitions

* `RegularTermsChain`: a sequence of functions given by regular terms on a chain of tori, each
  covering the previous one `L` times per side (`Cover.IsCover … 1`: the exponent `m_T` of the side
  goes up by one), the first of side at least `32 M a_j`, with families agreeing on the small
  domains.

## Main statements

* `RegularTermsChain.exists_abs_polarisationBeta_sub_le`: Core `cor:infinite-volume-coefficient`
  for our coefficient `β(f_i)` along a chain, at a rate `¼ min{δ, M⁻¹}` with `δ` independent of the
  block size `M`, from upstream's `Cover.infinite_volume_coefficient`.
* `ZeroCouplingSetting.exists_regularTermsPresentation_levelFunction`: for `L` odd and
  at least `49` and `𝔤` simple, there are a sequence of domains `R₀` with blocking factor `L` and
  good derived constants `P₀`
  such that, in the regime, the functional of every level of every torus which admits the step is
  given by regular terms with one set of constants `α₀`, `α₁`, `E₀`, `κ ≥ κ₁ + 2⁷`.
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
    trivial pair (`ZeroCouplingSetting.levelPairSettingPresentation`); such numbers exist with
    `m_c` as large as wanted (`ZeroCouplingSetting.exists_good_eventually_pairSetting_zoneChart`).
* `R₀` and `P₀` are chosen before the setting of the chain, as in the source (the constants of
  Core `thm:minimiser` and `def:derived-minimiser` depend on `L` and `G` only): upstream's rate `δ`
  depends on `(G, R₀, P₀)` only, so it is uniform in the settings.  The constants `α₀, α₁, E₀` of
  the family are chosen after the setting; they are those of Core `thm:small-field-step` for the
  step, and only their existence, uniform over the tori and the levels, is used downstream.  The
  family of order zero gives `κ` before the setting (`exists_regularTerms_levelFunction`); the
  bridges only need it after.
* Upstream's coefficient `polBeta` is the moment in the directions `1, 2 : Fin 4` and is complex;
  ours is the moment in the directions `0, 1` of our kernel, `N` times the real part of upstream's
  (`abs_polarisationBeta_sub_le`), so the limit is `N Re β^∞`.
* `κ ≥ κ₁ + 2⁷` is the hypothesis of Core `lem:polarisation-covering` and
  `cor:infinite-volume-coefficient`; the family has `κ ≥ 2¹⁵` by Core `thm:small-field-step`.

## References

* [WL] `lem:zero-coupling-family`, `eq:zero-coupling-family`, `lem:infinite-volume`(ii).
* Supplement `S-lem:zero-order-family`.
* Core `def:regular-terms`, `thm:small-field-step`, `thm:background-field`(iii),
  `prop:polarisation`, `lem:polarisation-covering`, `cor:infinite-volume-coefficient`.
-/

open Set

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (hG : G.LieInput) in
open Classical in
/-- **A chain of functions given by regular terms** (the hypotheses of upstream's
`Cover.infinite_volume_coefficient`, Core `cor:infinite-volume-coefficient`): functions `f i` given
by regular terms at the scale `j` (`RegularTermsPresentation`) on tori `𝕋_i`, each covering the
previous one `L` times per side (`IsCover … 1`), with `32 M a_j ≤ ℓ_{𝕋_0}`, and with families which
agree on the domains `X'` of
`𝕋_{i+1}` small in `𝕋_i`: `𝐄_{i+1}(X', q', z') = 𝐄_i(πX', q, πz')` for the covering map `π` and the
pair `q'` pulled back from `q` ([WL] `lem:infinite-volume`(ii)). -/
structure RegularTermsChain (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (m₀ : ℕ)
    (α₀ α₁ E₀ κ : ℝ) (j : ℕ) {c : ℕ → ℕ}
    (f : ∀ i, (Fin 4 × Site (c i) → GaugeGroup.LieSpace hG) → ℝ) where
  /-- The function `f i` is given by regular terms. -/
  rep : ∀ i, RegularTermsPresentation hG R₀ P₀ m₀ α₀ α₁ E₀ κ j (f i)
  /-- Each torus covers the previous one `L` times per side. -/
  isCover : ∀ i, IsCover (rep i).S (rep (i + 1)).S 1
  /-- The first torus has the side at least `32 M a_j`. -/
  thirtyTwo_le : 32 * ((rep 0).S.L : ℝ) ^ (rep 0).S.mM * sp (rep 0).S.L (rep 0).S.k j ≤
    ellT (rep 0).S.L (rep 0).S.mT
  /-- The families agree on the small domains. -/
  agree : ∀ i, ∀ X' : Set (Tor (ellT (rep (i + 1)).S.L (rep (i + 1)).S.mT)),
    IsLocDomain (rep (i + 1)).S j X' →
    SmallIn (ellT (rep (i + 1)).S.L (rep (i + 1)).S.mT) (ellT (rep i).S.L (rep i).S.mT) X' →
    IsLocDomain (rep i).S j (torCovT (coverMul (isCover i)) '' X') ∧
    ∀ z' ∈ (rep (i + 1)).S.TL j ∩ X',
    ∀ q ∈ pairSpace₂ (rep i).Q j (torCovT (coverMul (isCover i)) '' X') α₀ α₁,
      pullPair (isCover i) X' q ∈ pairSpace₂ (rep (i + 1)).Q j X' α₀ α₁ →
      (rep (i + 1)).terms.E X' (pullPair (isCover i) X' q) z' =
        (rep i).terms.E (torCovT (coverMul (isCover i)) '' X') q
          (torCovT (coverMul (isCover i)) z')

/-- **Core `cor:infinite-volume-coefficient` for our coefficient, along a chain of functions given
by regular terms**: for the sequence of domains `R₀` and the good derived constants `P₀` there is a
number `δ > 0` such that for every block size `L^{m₀}` and all constants `α₀, α₁, E₀ > 0`,
`κ ≥ κ₁ + 2⁷` there is a number `C ≥ 0` for which the coefficients `β(f_i)` (`polarisationBeta`) of
every chain of functions `f_i` given by regular terms with these numbers (`RegularTermsChain`)
approach a real number `b` at the rate `|β(f_i) - b| ≤ C e^{-δ₄ c_i/4}`, `δ₄ = ¼ min{δ, L^{-m₀}}`,
with `c_i` the number of sites per side of the level of the `i`-th torus (`ℓ_i / a_j`).

The number `b` is `N Re β^∞` for upstream's limit `β^∞` (`Cover.infinite_volume_coefficient`), at
the rate `2 C_* M⁶ C₉E₀ e^{-δ₄ ℓ_i/(4 a_j)}`; our coefficient is `N Re β(𝐄_i)` up to
`6N e`, `e = polarisationMomentConst ⋯ · e^{-δ₄ c_i/4}` (`abs_polarisationBeta_sub_le`, the
directions `0, 1` against upstream's `1, 2`).  The rate `δ` depends on `R₀`, `P₀` only, not on the
block size: for `L^{m₀} ≥ δ⁻¹` the rate is `δ₄ = (4L^{m₀})⁻¹`, the Core's. -/
theorem RegularTermsChain.exists_abs_polarisationBeta_sub_le (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hsimple : G.IsSimple) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m₀ : ℕ) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {j : ℕ} {c : ℕ → ℕ} [∀ i, NeZero (c i)]
        {f : ∀ i, (Fin 4 × Site (c i) → GaugeGroup.LieSpace hG) → ℝ},
        RegularTermsChain hG R₀ P₀ m₀ α₀ α₁ E₀ κ j f → ∃ b : ℝ, ∀ i,
          |polarisationBeta (d := 2) (f i) - b| ≤
            C * Real.exp (-(min δ ((R₀.L : ℝ) ^ m₀)⁻¹ / 4) * c i / 4) := by
  obtain ⟨a₆, C₂₀, δ, Ct, Cs, -, -, hδ, hCt, hCs, hpol, -, hinf⟩ :=
    infinite_volume_coefficient G hG hGc hconn R₀ P₀ hP₀ (hsimple.simpleLie hG)
  refine ⟨δ, hδ, fun m₀ α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ ↦ ?_⟩
  set M : ℝ := (R₀.L : ℝ) ^ m₀ with hM_def
  have hκ' : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ := by linarith
  set K₁ := polarisationMomentConst a₆ C₂₀ δ Ct α₀ α₁ E₀ M
  set K₂ := polC9 a₆ C₂₀ δ Ct α₀ α₁ E₀ M
  have hK₁ : 0 ≤ K₁ := polarisationMomentConst_nonneg hδ.le (by positivity) hCt.le hE₀.le
  have hK₂ : 0 ≤ K₂ := polC9_nonneg hCt.le hE₀.le
  refine ⟨N * (6 * K₁ + 2 * Cs * M ^ 6 * K₂), by positivity, fun {j c} _ {f} r ↦ ?_⟩
  -- the polarisations of the families
  choose Pc hPc using fun i ↦ hpol (r.rep i).S (r.rep i).Q (r.rep i).L_eq (r.rep i).sameNumbers
    (r.rep i).ϱ_le (r.rep i).blockSize_le (r.rep i).βd_le (r.rep i).one_le (r.rep i).le_k
    (r.rep i).chart hα₀ hα₁ hE₀ hκ' (r.rep i).terms.toOldFamily
  -- upstream's limit `β^∞` of the moments, at the rate `2 C_* M⁶ C₉E₀ e^{-δ₄ ℓ_i/(4 a_j)}`
  obtain ⟨βinf, -, hrate, -⟩ := hinf (fun i ↦ (r.rep i).S) (fun i ↦ (r.rep i).Q)
    (fun i ↦ (r.rep i).L_eq) (fun i ↦ (r.rep i).sameNumbers) (fun i ↦ (r.rep i).ϱ_le)
    (fun i ↦ (r.rep i).blockSize_le) (fun i ↦ (r.rep i).βd_le) r.isCover (r.rep 0).one_le
    (fun i ↦ (r.rep i).le_k) (fun i ↦ (r.rep i).chart) hα₀ hα₁ hE₀ hκ (fun i ↦ (r.rep i).terms.toOldFamily)
    r.thirtyTwo_le r.agree Pc fun i ↦ (hPc i).1
  refine ⟨N * βinf.re, fun i ↦ ?_⟩
  set X := Real.exp (-(min δ M⁻¹ / 4) * c i / 4)
  -- our coefficient against upstream's moment of the `i`-th torus
  have h₁ := (r.rep i).abs_polarisationBeta_sub_le hpol hsimple
    ((r.rep i).contDiffAt_polPhi hGc hconn hP₀ hα₀ hα₁) hα₀ hα₁ hE₀ hκ' (Pc i) (hPc i).1
  -- upstream's moment against `β^∞`, with `ℓ_i = c_i a_j` (`SeqDom.natCast_nn_mul_sp`)
  have h₂ := hrate i
  have hsp := Lattices.sp_pos (k := (r.rep i).S.k) (r.rep i).S.Lpos j
  rw [← SeqDom.natCast_nn_mul_sp _ (r.rep i).le_k, (r.rep i).nn_eq, mul_div_mul_right _ _ hsp.ne',
    (r.rep i).L_eq, (r.rep i).mM_eq, ← hM_def, ← mul_div_assoc] at h₂
  set b := polBeta (r.rep i).S (r.rep i).Q (r.rep i).le_k (Pc i)
  have h₃ : |(N : ℝ) * b.re - N * βinf.re| ≤ N * ‖βinf - b‖ := by
    rw [← mul_sub, abs_mul, Nat.abs_cast, ← Complex.sub_re, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg N)
  calc |polarisationBeta (d := 2) (f i) - N * βinf.re|
      ≤ |polarisationBeta (d := 2) (f i) - N * b.re| + |(N : ℝ) * b.re - N * βinf.re| :=
        abs_sub_le _ _ _
    _ ≤ N * (6 * (K₁ * X)) + N * (2 * Cs * M ^ 6 * K₂ * X) :=
        add_le_add h₁ (h₃.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg N)))
    _ = _ := by ring

variable [CompactSpace G.carrier] {L : ℕ}

/-- **The settings carry `L` odd and `L ≥ 49`**: a property holds in the regime if it holds there
for `L` odd and at least `49`.  Otherwise there is no setting (`ZeroCouplingSetting.odd_L`,
`ZeroCouplingSetting.fortyNine_le_L`), and every property holds in the regime. -/
theorem ZeroCouplingSetting.eventually_regime_of_odd {p : ZeroCouplingSetting G L → Prop}
    (h : Odd L → 49 ≤ L → ∀ᶠ P in ZeroCouplingSetting.regime G L, p P) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, p P := by
  by_cases hL : Odd L ∧ 49 ≤ L
  · exact h hL.1 hL.2
  · exact Filter.Eventually.of_forall fun P ↦ absurd ⟨P.odd_L, P.fortyNine_le_L⟩ hL

/-- **Along the chain, the functionals of the levels are given by regular terms** ([WL]
`lem:zero-coupling-family` with Supplement `S-lem:zero-order-family`, and [WL]
`lem:infinite-volume`(ii) for the agreement): for `𝔤` simple there are a sequence of domains `R₀`
with blocking factor `L` and good derived constants `P₀` such that in the regime there are
constants `α₀, α₁, E₀ > 0`, `κ ≥ κ₁ + 2⁷`, `κ₁ = 2⁹(6 log 2 + 1) + 2`, for which, on every torus
`𝕋_m` of the chain which admits the step `n + 1` and at every level `j + 1 ≤ n + 1`, the
functionals of the level on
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
`levelPairSettingPresentation`.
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
          2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ ∧
          ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
            Nonempty (RegularTermsChain G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ (j + 1)
              fun i ↦ P.levelFunction n (m + i) j) := by
  have h3 : 3 ≤ L := by omega
  obtain ⟨P₀, A, κ, hP₀, hϱ, hβd, hκ, hB⟩ :=
    ZeroCouplingSetting.exists_regularTerms_levelFunction_chain (G := G) hL h49 hsimple
  obtain ⟨a, ha, hc⟩ := exists_eventually_currentPair_zoneE_mem G _ G.isClosed_mats
    G.isConnected_carrier (refSeqDom L hL h3) P₀ hP₀
  refine ⟨refSeqDom L hL h3, P₀, rfl, hP₀, ?_⟩
  filter_upwards [hB, ZeroCouplingSetting.eventually_blockThreshold_le A] with P hP hM
  obtain ⟨α₀, α₁, E₀, h₀, h₁, hE, hP⟩ := hP
  refine ⟨min α₀ a, min α₁ a, E₀, κ, lt_min h₀ ha, lt_min h₁ ha, hE, hκ, fun n m hm j ↦ ?_⟩
  obtain ⟨T, const, hT, hagree⟩ := hP hM n m hm j
  have h0 : min α₀ a ≤ α₀ := min_le_left _ _
  have h1 : min α₁ a ≤ α₁ := min_le_left _ _
  exact ⟨{
    rep := fun i ↦ P.levelPairSettingPresentation hL h3 hP₀ hϱ hβd hM
      (hm.torusChain_mono (Nat.le_add_right m i))
      (fun c ↦ hc (P.levelSeqDom n (m + i) j j.is_le) (P.levelPairSetting A hM n (m + i) j j.is_le)
        rfl (.refl _) hϱ (A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n (m + i) j j.is_le) hM) c
        (lt_min h₀ ha) (lt_min h₁ ha) (min_le_right _ _) (min_le_right _ _))
      ((T i).mono h0 h1) (const i) ((hT i).mono h0 h1)
    isCover := fun i ↦ P.isCover_levelSeqDom n (m + i) j j.is_le
    thirtyTwo_le := P.thirtyTwo_mul_pow_mul_sp_le_ellT j.is_le hm
    agree := fun i X' hX' hsm ↦ ⟨(hagree i X' hX' hsm).1, fun z' hz' q hq hq' ↦
      (hagree i X' hX' hsm).2 z' hz' q (RetainedSmallField.pairSpace_mono h0 h1 hq)
        (RetainedSmallField.pairSpace_mono h0 h1 hq')⟩ }⟩

/-- **The functionals of the levels are given by regular terms** ([WL]
`lem:zero-coupling-family` with Supplement `S-lem:zero-order-family`): for `𝔤` simple there are a
sequence of domains `R₀` with blocking factor `L` and good derived constants `P₀` such that in the
regime there are constants `α₀, α₁, E₀ > 0`, `κ ≥ κ₁ + 2⁷`, `κ₁ = 2⁹(6 log 2 + 1) + 2`, for which,
on every torus of the chain which admits the step `n + 1`, the functional of every level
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
language by `levelPairSettingPresentation`.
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
          2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ ∧
          ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
            Nonempty (RegularTermsPresentation G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ
              (j + 1) (P.levelFunction n m j)) := by
  have h3 : 3 ≤ L := by omega
  obtain ⟨P₀, A, κ, hP₀, hϱ, hβd, hκ, hB⟩ :=
    ZeroCouplingSetting.exists_regularTerms_levelFunction (G := G) hL h49 hsimple
  obtain ⟨a, ha, hc⟩ := exists_eventually_currentPair_zoneE_mem G _ G.isClosed_mats
    G.isConnected_carrier (refSeqDom L hL h3) P₀ hP₀
  refine ⟨refSeqDom L hL h3, P₀, rfl, hP₀, ?_⟩
  filter_upwards [hB, ZeroCouplingSetting.eventually_blockThreshold_le A] with P hP hM
  obtain ⟨α₀, α₁, E₀, h₀, h₁, hE, hP⟩ := hP
  refine ⟨min α₀ a, min α₁ a, E₀, κ, lt_min h₀ ha, lt_min h₁ ha, hE, hκ, fun n m hm j ↦ ?_⟩
  obtain ⟨T, const, hT⟩ := hP hM n m hm j
  exact ⟨P.levelPairSettingPresentation hL h3 hP₀ hϱ hβd hM hm
    (fun c ↦ hc (P.levelSeqDom n m j j.is_le) (P.levelPairSetting A hM n m j j.is_le) rfl
      (.refl _) hϱ (A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j j.is_le) hM) c (lt_min h₀ ha)
      (lt_min h₁ ha) (min_le_right _ _) (min_le_right _ _))
    (T.mono (min_le_left _ _) (min_le_left _ _)) const (hT.mono _ _)⟩

end CoreLean.WilsonLoop
