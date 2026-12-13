import CoreLean.CoverTerms
import CoreLean.DD2
import CoreLean.WilsonLoop.Core.ZoneChartMinimiser

/-!
# The family of order zero of a level — `lem:zero-coupling-family`

[WL] `lem:zero-coupling-family` says that the functional `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))`
of the level `j + 1` is, up to a constant, the sum `Σ_z 𝐄^{(j+1)}_0(U_{j+1}(e^{iB}), z)` of the
family of order zero of the step `j + 1` (`eq:zero-coupling-family`), and Supplement
`S-lem:zero-order-family` that this family is a family of regular terms at the scale `j + 1`.  This
file states the two together on upstream's objects, as one sorried theorem
(`ZeroCouplingSetting.exists_regularTerms_levelFunction`), and the same along the chain of tori with
the agreement of the families on the small domains ([WL] `lem:infinite-volume`(ii),
`ZeroCouplingSetting.exists_regularTerms_levelFunction_chain`).  It then reads them in upstream's
language of `prop_polarisation` (`ZeroCouplingSetting.levelPresentation`), which proves the
bridges of `Core/LevelRegularTerms.lean`: with the chart of
`thm:background-field`(iii) at the trivial pair, our minimiser of the level is a gauge transform of
upstream's `e^{ia₀ℋ(ιB)}` (`eventually_levelMinimiser_eq_gauge_zoneE`), whose pairs lie in the pair
spaces near `0` (`exists_eventually_currentPair_zoneE_mem`), and the gauge transformation is
absorbed by the gauge invariance of the terms (`def:regular-terms`(ii),
`RegularTerms.regularSumAt_gauge`), so that the sum at the minimiser is upstream's `Φ(ιB)`
(`IsLevelFamily.eventually_eq_polPhi`).

## Main definitions

* `CoreLean.WilsonLoop.refSeqDom`: a reference sequence of domains with blocking factor `L`, for
  the constants which depend on `L` only.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsLevelFamily`: a family of regular terms of a level
  gives its functional (`eq:zero-coupling-family`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelPresentation`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.levelPairSettingPresentation`: the presentation of the
  functional of a level by regular terms (`RegularTermsPresentation`), from a family which gives
  it, in a pair setting of `prop_polarisation` with a chart at the trivial pair, or in the pair
  setting of numbers fixed before the regime.

## Main statements

* `CoreLean.RetainedSmallField.RegularTerms.regularSumAt_gauge`: the sum of regular terms at a point
  of `T^{(j)}` is invariant under the gauge transformations with values in `G` at a configuration
  whose pairs lie in the pair spaces (`def:regular-terms`(ii)).
* `CoreLean.RetainedSmallField.exists_eventually_currentPair_zoneE_mem`: the pairs of the
  configuration `e^{ia₀ℋ(ιB)}` of a chart lie in the pair spaces for `B` near `0`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_regularTerms_levelFunction` (sorried): [WL]
  `lem:zero-coupling-family` with Supplement `S-lem:zero-order-family`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_regularTerms_levelFunction_chain` (sorried): the
  same along the chain `𝕋_m, 𝕋_{m+1}, …`, with the agreement of the families on the small domains.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsLevelFamily.eventually_eq_polPhi`: a family which
  gives the functional of a level gives it as upstream's `Φ ∘ ι + const` near `0`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.isCover_levelSeqDom`,
  `thirtyTwo_mul_pow_mul_sp_le_ellT`: the tori of the chain cover each other `L` times per side,
  and a torus which admits the step has the side at least `32 M a_{j+1}`.

## Implementation notes

* The numbers of the pair setting (`PairSettingNumbers`) and `κ` are chosen before the regime, the
  constants `α₀`, `α₁`, `E₀` in the regime.  The Core's block size `M_c` is the least power of `L`
  for numbers that it takes from its own existential theorems (`def:block-size`), so the family is
  asserted for some numbers, not for all; upstream's pair spaces depend on the numbers through
  `m_c`.  The bound `κ ≥ κ₁ + 2⁷` is the hypothesis of `prop_polarisation`; the Core's family has
  `κ ≥ κ₃ = max{10κ₂, 2¹⁵}` (`thm:small-field-step`), above it.
* The functional is compared with the sum at the minimiser itself, as in `eq:zero-coupling-family`,
  with no condition on its pairs.  The presentation in upstream's language evaluates the terms,
  which `def:regular-terms`(i)–(iii) control on the pair spaces, at the configuration
  `e^{ia₀ℋ(ιB)}` of a chart; its pairs lie in the pair spaces near `0` for `α₀, α₁` below a radius
  from upstream's `field_pair_mem` (`exists_eventually_currentPair_zoneE_mem`), and the bridges of
  `Core/LevelRegularTerms.lean` shrink `α₀, α₁` below it (`RegularTerms.mono`,
  `IsLevelFamily.mono`).
* `𝔤` is simple, the standing assumption of Core `thm:small-field-step` and
  `prop:localised-action`, from which Supplement `S-lem:zero-order-family` takes the family.

## References

* [WL] `lem:zero-coupling-family`, `eq:zero-coupling-family`, `lem:infinite-volume`(ii).
* Supplement `S-lem:zero-order-family`.
* Core `def:regular-terms`, `thm:small-field-step`, `prop:localised-action`,
  `thm:background-field`(iii), `prop:near-derivatives`, `prop:polarisation`, `def:block-size`,
  `lem:pair-terms`(iii).
-/

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}

/-- **The sum of regular terms is gauge invariant** (Core `def:regular-terms`(ii)): at a point `z`
of `T^{(j)}`, the sum `𝐄(U, z)` of the terms over the domains containing `z` is invariant under the
gauge transformations with values in `G`, at a configuration `U` whose pairs `(U|_X, J(U)|_X)` lie
in the pair spaces `𝔘^c_j(X; α₀, α₁)`. -/
theorem RegularTerms.regularSumAt_gauge (T : RegularTerms Q j α₀ α₁ E₀ κ) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ X, IsLocDomain S j X → currentPair S hG X U ∈ pairSpace₂ Q j X α₀ α₁)
    {w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j) :
    regularSumAt hG j T.E (U.gauge w) z = regularSumAt hG j T.E U z := by
  refine finsum_congr fun X ↦ finsum_congr fun hX ↦ ?_
  rw [← currentPair_gauge S hG X U w fun x ↦ AverageHolo.carrier_le_complexified G hGc hconn (hw x)]
  exact T.gauge_inv X hX.1 z ⟨hz, hX.2⟩ _ (hU X hX.1) w hw

/-- **The pairs of a chart lie in the pair spaces near `0`** (Core `prop:near-derivatives`, the
function of the field): for good derived constants `P₀` there is a radius `a > 0` such that, in
every pair setting `Q` of `prop_polarisation` at `P₀` and for every chart `c` of
`thm:background-field`, the pairs `(U|_X, J(U)|_X)` of the configuration `U = e^{ia₀ℋ(ιB)}` of the
chart lie in the pair spaces `𝔘^c_j(X; α₀, α₁)`, `α₀, α₁ ≤ a`, of every set `X`, for the data `B`
near `0`.  Upstream proves it inside `cover_small_terms` and `zone_sum_iso`, from
`field_pair_mem`: the field `𝓗_𝔤(B)` of the chart is analytic at `0` and vanishes there. -/
theorem exists_eventually_currentPair_zoneE_mem (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a : ℝ, 0 < a ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k} (c : ZoneChart S Q Z j hj)
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      ∀ᶠ B in 𝓝 (0 : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG),
        ∀ X, currentPair S hG X (zoneE c (dataL hG _ B)) ∈ pairSpace₂ Q j X α₀ α₁ := by
  classical
  obtain ⟨a, c₁₅, ha, hc₁₅, hFPM⟩ := field_pair_mem G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a, ha, fun S Q hSL hSame hϱ hM Z j hj c α₀ α₁ hα₀ hα₁ hα₀a hα₁a ↦ ?_⟩
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  have hK0 : 0 ≤ xNormK S j := le_max_of_le_left (Lattices.sp_pos (k := S.k) S.Lpos j).le
  have hη : 0 < c₁₅ * min α₀ α₁ / (xNormK S j + 1) :=
    div_pos (mul_pos hc₁₅ (lt_min hα₀ hα₁)) (by linarith only [hK0])
  have hH := (zoneHK_analyticAt c (B := 0) (by rw [norm_zero]; exact hr)).continuousAt
  rw [ContinuousAt, zoneHK_zero c] at hH
  filter_upwards [Metric.ball_mem_nhds 0 hr, hH (Metric.ball_mem_nhds 0 hη)] with B hBr hBH X
  rw [mem_ball_zero_iff] at hBr
  rw [Set.mem_preimage, mem_ball_zero_iff] at hBH
  rw [zoneE_eq c hBr]
  refine hFPM S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀a hα₁a X (zoneHK c B)
    (fieldBounds_of_xNormF S ?_)
  refine (xNormF_le_norm S X j Q.βd_pos.le Q.βd_lt_one.le _).trans
    ((mul_le_mul_of_nonneg_left (norm_liftForm_le S hG (zoneHK c B)) hK0).trans ?_)
  calc xNormK S j * ‖zoneHK c B‖
      ≤ (xNormK S j + 1) * (c₁₅ * min α₀ α₁ / (xNormK S j + 1)) :=
        mul_le_mul (by linarith only) hBH.le (norm_nonneg _) (by linarith only [hK0])
    _ = c₁₅ * min α₀ α₁ := mul_div_cancel₀ _ (by linarith only [hK0])

end RetainedSmallField

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedGauge Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A reference sequence of domains with blocking factor `L`**, for `L` odd and at least `3`
(Core `def:lattices`): the torus sequence of the smallest torus of the chain.  It serves as the
reference sequence `R₀` of the constants of Core `thm:minimiser` and `def:derived-minimiser`, which
depend on `L` only. -/
def refSeqDom (L : ℕ) (hL : Odd L) (h3 : 3 ≤ L) : SeqDom :=
  (DomainSeq.torus (Scales.torusChain L hL h3 0 0 0) 0 (Nat.zero_le _) 1 0 (Nat.zero_le _)).toSeqDom

@[simp]
theorem refSeqDom_L (hL : Odd L) (h3 : 3 ≤ L) : (refSeqDom L hL h3).L = L :=
  rfl

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The tori of the chain -/

/-- **Each torus of the chain covers the previous one `L` times per side** (`IsCover … 1`): the
sequences of the level `j + 1` on `𝕋_m` and `𝕋_{m+1}` differ only in the exponent `m_𝕋` of the
side, which goes up by one. -/
theorem isCover_levelSeqDom (n m j : ℕ) (hj : j ≤ n) :
    IsCover (P.levelSeqDom n m j hj) (P.levelSeqDom n (m + 1) j hj) 1 where
  hL := rfl
  hk := rfl
  hmM := rfl
  hmT := by simp only [levelSeqDom_mT]; omega

/-- **A torus which admits the step has the side at least `32 M a_{j+1}`** (`M = L^e`, [WL]
Section 4.1): `32 L^e a_{j+1} ≤ ℓ_𝕋` for the sequence of every level `j + 1 ≤ n + 1`. -/
theorem thirtyTwo_mul_pow_mul_sp_le_ellT {n m j : ℕ} (hj : j ≤ n)
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) :
    32 * ((P.levelSeqDom n m j hj).L : ℝ) ^ (P.levelSeqDom n m j hj).mM *
        sp (P.levelSeqDom n m j hj).L (P.levelSeqDom n m j hj).k (j + 1) ≤
      ellT (P.levelSeqDom n m j hj).L (P.levelSeqDom n m j hj).mT := by
  have h := (hm.of_le (Nat.succ_le_succ hj)).thirtyTwo_mul_le (e := P.e)
  have hL : (0 : ℝ) < L := by exact_mod_cast (P.chainScales n m).L_pos
  have h' : 32 * (L : ℝ) ^ P.e * (L : ℝ) ^ (j + 1) ≤
      (L : ℝ) ^ (P.e + m + 1) * (L : ℝ) ^ (n + 1) := by
    have h₁ : (32 : ℝ) * (L : ℝ) ^ P.e ≤ (L : ℝ) ^ (P.e + m + 1 + (n + 1) - (j + 1)) := by
      exact_mod_cast h
    calc _ ≤ (L : ℝ) ^ (P.e + m + 1 + (n + 1) - (j + 1)) * (L : ℝ) ^ (j + 1) := by gcongr
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  simp only [levelSeqDom_L, levelSeqDom_k, levelSeqDom_mM, levelSeqDom_mT, sp, eta, ellT]
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith [pow_pos hL (P.e + m + 1), pow_pos hL (n + 1)]

/-! ### The family of order zero -/

variable {n m : ℕ} {j : Fin (n + 1)}
  {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le)} {α₀ α₁ E₀ κ : ℝ}

variable {P} in
/-- **A family of regular terms of a level gives its functional** ([WL] `eq:zero-coupling-family`):
for the real fields `B` of `T^{(j+1)}` near `0`, the functional of the level is
`f_{j+1}(B) = Σ_y 𝐄(U, y) + const` at the moved minimiser `U = U_{j+1}(e^{iB})`
(`levelMinimiser`), the sum over the points `y` of `T^{(j+1)}` of the sums `𝐄(U, y)` of the terms
over the domains containing `y` (`regularSumAt`, Core `eq:regular-sum`). -/
def IsLevelFamily (T : RegularTerms Q (j + 1) α₀ α₁ E₀ κ) (const : ℂ) : Prop :=
  ∀ᶠ B in 𝓝 (0 : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      GaugeGroup.LieSpace G.lieInput_of_compactSpace),
    (P.levelFunction n m j B : ℂ) =
      ∑ y : Site (nn (hS (P.levelSeqDom n m j j.is_le))
          (P.levelSeqDom n m j j.is_le).mT (P.levelSeqDom n m j j.is_le).k (j + 1)),
        regularSumAt G.lieInput_of_compactSpace (j + 1) T.E
          ((P.levelMinimiser n m j j.is_le B).cast (P.size_eq_N0_levelSeqDom j.is_le))
          (levelPoint _ (j + 1) y) + const

variable {P} in
/-- A family which gives the functional of a level gives it with smaller constants `α₀, α₁`
(`RegularTerms.mono`, the same terms). -/
theorem IsLevelFamily.mono {T : RegularTerms Q (j + 1) α₀ α₁ E₀ κ} {const : ℂ}
    (hT : IsLevelFamily T const) {α₀' α₁' : ℝ} (h0 : α₀' ≤ α₀) (h1 : α₁' ≤ α₁) :
    IsLevelFamily (T.mono h0 h1) const :=
  hT

/-- **The functionals of the levels are sums of regular terms** ([WL] `lem:zero-coupling-family`,
`eq:zero-coupling-family`, with Supplement `S-lem:zero-order-family`): for `L` odd and at least `3`
and `𝔤` simple there are good derived constants `P₀`, numbers `A` of a pair setting for them with
`ϱ ≤ ϱ_b` and `β_d ≤ β_b`, and `κ ≥ κ₁ + 2⁷`, `κ₁ = 2⁹(6 log 2 + 1) + 2`, such that in the regime
there are constants `α₀, α₁, E₀ > 0` for which, when the block size `L^e` is above the threshold
of the numbers, on every torus `𝕋_m` of the chain which admits the step `n + 1` and at every level
`j + 1 ≤ n + 1`, there are a family `𝐄` of regular terms at the scale `j + 1` with these constants
in the pair setting of the numbers (`levelPairSetting`), and a constant, such that
`f_{j+1}(B) = Σ_y 𝐄(U_{j+1}(e^{iB}), y) + const` for the real fields `B` near `0`, the sum over the
points of `T^{(j+1)}` (`IsLevelFamily`).

The family is the family of order zero `𝐄^{(j+1)}_0 = (𝖤^d + 𝖹)/N_X` of the step, and the constant
is `3dN_c log L + (N/2) log(2π/γ_r)` (`eq:zero-coupling-family`, in the source's normalisation of
the measure `dA`).  The numbers and `κ` are chosen before the regime (see the module
documentation); `κ ≥ κ₃ = max{10κ₂, 2¹⁵}` of Core `thm:small-field-step` is above the bound.  The
simplicity of `𝔤` is the standing assumption of Core `thm:small-field-step` and
`prop:localised-action`, from which Supplement `S-lem:zero-order-family` takes the family. -/
theorem exists_regularTerms_levelFunction [ConnectedSpace G.carrier] (hL : Odd L) (h3 : 3 ≤ L)
    (hsimple : G.IsSimple) :
    ∃ (P₀ : DerivedConstants G.lieInput_of_compactSpace L) (A : PairSettingNumbers P₀) (κ : ℝ),
      P₀.Good ∧ P₀.ϱ ≤ A.layer.ϱb ∧ A.βd ≤ P₀.βb ∧
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ ∧
      ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
        ∃ α₀ α₁ E₀ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < E₀ ∧
          ∀ (hM : A.blockThreshold ≤ L ^ P.e) (n m : ℕ),
            (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
            ∃ (T : RegularTerms (P.levelPairSetting A hM n m j j.is_le) (j + 1) α₀ α₁ E₀ κ)
              (const : ℂ), IsLevelFamily T const := by
  -- the input for choosing the numbers `A` with `m_c` large: pair settings of every size `m_c`
  -- with a chart at the trivial pair on the tori of the chain
  have _ := @exists_good_eventually_pairSetting_zoneChart
  sorry

/-- **Along the chain the functionals of the levels are sums of regular terms which agree on the
small domains** ([WL] `lem:zero-coupling-family`, `eq:zero-coupling-family` and
`lem:infinite-volume`(ii), with Supplement `S-lem:zero-order-family` and Core
`lem:pair-terms`(iii)): as `exists_regularTerms_levelFunction`, with one family `𝐄_i` and one
constant on each torus `𝕋_{m+i}` of the chain from a torus `𝕋_m` which admits the step `n + 1`,
such that the families of
two consecutive tori agree on the domains `X'` of `𝕋_{m+i+1}` small in `𝕋_{m+i}`: `πX'` is a
domain, and `𝐄_{i+1}(X', q', z') = 𝐄_i(πX', q, πz')` for the covering map `π`
(`isCover_levelSeqDom`) and the pair `q'` pulled back from `q`, when both pairs lie in the pair
spaces.  The families of order zero agree there because they are formed from the walks and the
averages of the step, which on a small domain are those of the smaller torus (Core
`lem:pair-terms`(iii)). -/
theorem exists_regularTerms_levelFunction_chain [ConnectedSpace G.carrier] (hL : Odd L)
    (h3 : 3 ≤ L) (hsimple : G.IsSimple) :
    ∃ (P₀ : DerivedConstants G.lieInput_of_compactSpace L) (A : PairSettingNumbers P₀) (κ : ℝ),
      P₀.Good ∧ P₀.ϱ ≤ A.layer.ϱb ∧ A.βd ≤ P₀.βb ∧
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ ∧
      ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
        ∃ α₀ α₁ E₀ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < E₀ ∧
          ∀ (hM : A.blockThreshold ≤ L ^ P.e) (n m : ℕ),
            (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
            ∃ (T : ∀ i : ℕ,
                RegularTerms (P.levelPairSetting A hM n (m + i) j j.is_le) (j + 1) α₀ α₁ E₀ κ)
              (const : ℕ → ℂ), (∀ i, IsLevelFamily (T i) (const i)) ∧
              ∀ (i : ℕ) (X' : Set (Tor (ellT (P.levelSeqDom n (m + (i + 1)) j j.is_le).L
                  (P.levelSeqDom n (m + (i + 1)) j j.is_le).mT))),
                IsLocDomain (P.levelSeqDom n (m + (i + 1)) j j.is_le) (j + 1) X' →
                SmallIn (ellT (P.levelSeqDom n (m + (i + 1)) j j.is_le).L
                    (P.levelSeqDom n (m + (i + 1)) j j.is_le).mT)
                  (ellT (P.levelSeqDom n (m + i) j j.is_le).L
                    (P.levelSeqDom n (m + i) j j.is_le).mT) X' →
                IsLocDomain (P.levelSeqDom n (m + i) j j.is_le) (j + 1)
                    (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) '' X') ∧
                  ∀ z' ∈ (P.levelSeqDom n (m + (i + 1)) j j.is_le).TL (j + 1) ∩ X',
                  ∀ q ∈ pairSpace₂ (P.levelPairSetting A hM n (m + i) j j.is_le) (j + 1)
                    (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) '' X') α₀ α₁,
                  pullPair (P.isCover_levelSeqDom n (m + i) j j.is_le) X' q ∈
                      pairSpace₂ (P.levelPairSetting A hM n (m + (i + 1)) j j.is_le) (j + 1) X'
                        α₀ α₁ →
                    (T (i + 1)).E X' (pullPair (P.isCover_levelSeqDom n (m + i) j j.is_le) X' q)
                        z' =
                      (T i).E (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) '' X')
                        q (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) z') := by
  -- the input for choosing the numbers `A` with `m_c` large: pair settings of every size `m_c`
  -- with a chart at the trivial pair on the tori of the chain
  have _ := @exists_good_eventually_pairSetting_zoneChart
  sorry

/-! ### Upstream's presentation of the functional of a level -/

variable {R₀ : SeqDom} {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L}

variable {P} in
/-- **A family which gives the functional of a level gives it as upstream's `Φ ∘ ι + const`**
(Core `def:polarisation`): for a pair setting `Q` of `prop_polarisation` at good constants `P₀` on
the sequence of the level and a chart `c` at its trivial pair whose pairs lie in the pair spaces
near `0` (`exists_eventually_currentPair_zoneE_mem`), `f_{j+1} = Φ ∘ ι + const` near `0`.  The
minimiser is a gauge transform of the configuration `e^{ia₀ℋ(ιB)}` of the chart
(`eventually_levelMinimiser_eq_gauge_zoneE`), and the gauge transformation is absorbed by the
gauge invariance of the terms (`RegularTerms.regularSumAt_gauge`). -/
theorem IsLevelFamily.eventually_eq_polPhi [ConnectedSpace G.carrier]
    {T : RegularTerms Q (j + 1) α₀ α₁ E₀ κ} {const : ℂ}
    (hT : IsLevelFamily T const) (hR₀ : R₀.L = L) (hP₀ : P₀.Good)
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e)
    (c : ZoneChart (P.levelSeqDom n m j j.is_le) Q univ (j + 1) (Nat.succ_le_succ j.is_le))
    (hc : ∀ᶠ B in 𝓝 0, ∀ X, IsLocDomain (P.levelSeqDom n m j j.is_le) (j + 1) X →
      currentPair _ G.lieInput_of_compactSpace X
        (zoneE c (dataL G.lieInput_of_compactSpace _ B)) ∈ pairSpace₂ Q (j + 1) X α₀ α₁) :
    ∀ᶠ B in 𝓝 0, (P.levelFunction n m j B : ℂ) =
      polPhi _ c T.E (zoneField _ Q (Nat.succ_le_succ j.is_le) (P.nn_levelSeqDom j.is_le) B) +
        const := by
  have hι := (zoneField _ Q (Nat.succ_le_succ j.is_le) (P.nn_levelSeqDom j.is_le)).continuous
  have hc' := (hι.tendsto' 0 0 (map_zero _)).eventually hc
  filter_upwards [P.eventually_levelMinimiser_eq_gauge_zoneE R₀ hR₀ P₀ hP₀ hm j.is_le Q hSame hϱ
    hM c, hT, hc'] with B hU hf hB
  obtain ⟨w, hw, hU⟩ := hU
  rw [hf]
  refine congrArg (· + const) (Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [hU]
  exact T.regularSumAt_gauge G.isClosed_mats G.isConnected_carrier hB hw
    (levelPoint_mem_lattice _ (Nat.succ_le_succ j.is_le) y)

/-- **The functional of a level given by regular terms, in upstream's language** (Core
`prop:polarisation`, `def:polarisation`): a family `T` of regular terms at the scale `j + 1` in a
pair setting `Q` of `prop_polarisation` at good constants `P₀` on the sequence of the level, which
gives the functional (`IsLevelFamily`), presents it as `Φ ∘ ι + const` near `0`
(`IsLevelFamily.eventually_eq_polPhi`), with every chart `c` at the trivial pair whose pairs lie in
the pair spaces near `0` (one exists: upstream's `zone_chart_univ`, with
`exists_eventually_currentPair_zoneE_mem`). -/
def levelPresentation [ConnectedSpace G.carrier] (hR₀ : R₀.L = L) (hP₀ : P₀.Good)
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) (hβd : Q.βd ≤ Q.P.βb)
    (c : ZoneChart (P.levelSeqDom n m j j.is_le) Q univ (j + 1) (Nat.succ_le_succ j.is_le))
    (hc : ∀ᶠ B in 𝓝 0, ∀ X, IsLocDomain (P.levelSeqDom n m j j.is_le) (j + 1) X →
      currentPair _ G.lieInput_of_compactSpace X
        (zoneE c (dataL G.lieInput_of_compactSpace _ B)) ∈ pairSpace₂ Q (j + 1) X α₀ α₁)
    (T : RegularTerms Q (j + 1) α₀ α₁ E₀ κ) (const : ℂ) (hT : IsLevelFamily T const) :
    RegularTermsPresentation G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ (j + 1)
      (P.levelFunction n m j) where
  S := P.levelSeqDom n m j j.is_le
  Q := Q
  L_eq := hR₀.symm
  mM_eq := rfl
  sameNumbers := hSame
  ϱ_le := hϱ
  blockSize_le := hM
  βd_le := hβd
  one_le := Nat.succ_pos j
  le_k := Nat.succ_le_succ j.is_le
  nn_eq := P.nn_levelSeqDom j.is_le
  chart := c
  terms := T
  const := const
  eventuallyEq := hT.eventually_eq_polPhi hR₀ hP₀ hm hSame hϱ hM c hc

/-- **The functional of a level in the pair setting of the numbers `A`, in upstream's language**:
`levelPresentation` for the setting of the numbers (`levelPairSetting`), at the reference sequence
`refSeqDom` and with a chart at the trivial pair (upstream's `zone_chart_univ`), for a family of
regular terms in it which gives the functional, when the pairs of every chart at the trivial pair
lie in the pair spaces near `0` (`exists_eventually_currentPair_zoneE_mem`). -/
def levelPairSettingPresentation [ConnectedSpace G.carrier] (hL : Odd L) (h3 : 3 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {A : PairSettingNumbers P₀}
    (hϱ : P₀.ϱ ≤ A.layer.ϱb) (hβd : A.βd ≤ P₀.βb) (hM : A.blockThreshold ≤ L ^ P.e)
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (hc : ∀ c : ZoneChart (P.levelSeqDom n m j j.is_le) (P.levelPairSetting A hM n m j j.is_le) univ
        (j + 1) (Nat.succ_le_succ j.is_le),
      ∀ᶠ B in 𝓝 0, ∀ X, currentPair _ G.lieInput_of_compactSpace X
        (zoneE c (dataL G.lieInput_of_compactSpace _ B)) ∈
          pairSpace₂ (P.levelPairSetting A hM n m j j.is_le) (j + 1) X α₀ α₁)
    (T : RegularTerms (P.levelPairSetting A hM n m j j.is_le) (j + 1) α₀ α₁ E₀ κ) (const : ℂ)
    (hT : IsLevelFamily T const) :
    RegularTermsPresentation G.lieInput_of_compactSpace (refSeqDom L hL h3) P₀ P.e α₀ α₁ E₀ κ
      (j + 1) (P.levelFunction n m j) :=
  have hMc : 2 * (27 + L) * L ^ (P.levelPairSetting A hM n m j j.is_le).mc ≤ L ^ P.e :=
    A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j j.is_le) hM
  let c := (zone_chart_univ _ G.isClosed_mats (refSeqDom L hL h3) P₀ hP₀
    (P.levelSeqDom n m j j.is_le) (P.levelPairSetting A hM n m j j.is_le) rfl (.refl _) hϱ hMc
    (Nat.succ_pos j) (Nat.succ_le_succ j.is_le)).some
  P.levelPresentation (Q := P.levelPairSetting A hM n m j j.is_le) rfl hP₀ hm (.refl _) hϱ hMc hβd
    c ((hc c).mono fun _ hB X _ ↦ hB X) T const hT

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
