module

public import CoreLean.CoverTerms
public import CoreLean.DD2
public import CoreLean.WilsonLoop.Core.ChainPairSetting
public import CoreLean.WilsonLoop.Core.LocalRegularTerms
public import CoreLean.WilsonLoop.Core.SmallDomainAgreement
public import CoreLean.WilsonLoop.Core.ZoneChartMinimiser

/-!
# Families of regular terms which give the functional of a level

[WL] `lem:zero-coupling-family` says that the functional `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))`
of the level `j + 1` is, up to a constant, the sum `Σ_z 𝐄^{(j+1)}_0(U_{j+1}(e^{iB}), z)` of the
family of order zero of the step `j + 1` (`eq:zero-coupling-family`), and Supplement
`S-lem:zero-order-family` that this family is a family of regular terms at the scale `j + 1`.  The
functionals of the other families of a step are given in the same way by theirs, for instance that
of the fluctuation integral ([WL] `eq:beta-split`).  This file says what it means for a family of
regular terms of a level to give a function `f` of the unit fields of the level
(`ZeroCouplingSetting.IsFamilyOf`), and the functional of the level
(`ZeroCouplingSetting.IsLevelFamily`, the case `f = f_{j+1}`); the families of order zero which do
are in `Core/LevelOrderZeroFamily.lean`.  It then reads such a family in upstream's language of
`prop_polarisation` (`ZeroCouplingSetting.familyPresentation`), which proves the bridges of
`Core/LevelRegularTerms.lean`: with the chart of
`thm:background-field`(iii) at the trivial pair, our minimiser of the level is a gauge transform of
upstream's `e^{ia₀ℋ(ιB)}` (`eventually_levelMinimiser_eq_gauge_zoneE`), whose pairs lie in the pair
spaces near `0` (`exists_eventually_currentPair_zoneE_mem`), and the gauge transformation is
absorbed by the gauge invariance of the terms (`def:regular-terms`(ii),
`RegularTerms.regularSumAt_gauge`), so that the sum at the minimiser is upstream's `Φ(ιB)`
(`IsFamilyOf.eventually_eq_polPhi`).

## Main definitions

* `CoreLean.WilsonLoop.refSeqDom`: a reference sequence of domains with blocking factor `L`, for
  the constants which depend on `L` only.
* `CoreLean.WilsonLoop.RegularFamilyNumbers`, `CoreLean.WilsonLoop.RegularFamilyConstants`: the
  numbers of families of regular terms along the chain which are chosen before the regime (good
  constants `P₀`, admissible numbers `A` of a pair setting for them, `κ`), and the constants
  `α₀, α₁, E₀` which are chosen in it.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelTotal`: the sum `Σ_z 𝐄(U, z)` of a family of terms
  of a level over the points `z` of the lattice of the level, at a configuration of a torus of the
  chain; `levelTotal_gauge`: it is gauge invariant.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsFamilyOf`: a family of terms of a level gives a
  function `f` of the unit fields of the level; `ZeroCouplingSetting.IsLevelFamily`: it gives the
  functional of the level (`eq:zero-coupling-family`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsFamilyChain`: families of regular terms on the tori
  `𝕋_m, 𝕋_{m+1}, …` give functions `f_0, f_1, …` and agree on the small domains;
  `ZeroCouplingSetting.HasFamilyChain`: functions `f_m` of the unit fields of a level on the tori
  `𝕋_m` have such families, with given numbers and constants, starting at every torus.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.familyPresentation`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.familyPairSettingPresentation`: the presentation of `f`
  by regular terms (`RegularTermsPresentation`), from a family which gives it, in a pair setting of
  `prop_polarisation` with a chart at the trivial pair, or in the pair setting of numbers fixed
  before the regime.

## Main statements

* `CoreLean.WilsonLoop.LocalRegularTerms.regularSumAt_gauge`,
  `CoreLean.RetainedSmallField.RegularTerms.regularSumAt_gauge`: the sum of the terms at a point of
  `T^{(j)}` is invariant under the gauge transformations with values in `G` at a configuration
  whose pairs lie in the pair spaces (`def:regular-terms`(ii)).
* `CoreLean.RetainedSmallField.exists_eventually_currentPair_zoneE_mem`: the pairs of the
  configuration `e^{ia₀ℋ(ιB)}` of a chart lie in the pair spaces for `B` near `0`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsFamilyOf.eventually_eq_polPhi`: a family which gives
  `f` gives it as upstream's `Φ ∘ ι + const` near `0`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.continuousAt_levelTotal_levelMinimiser`: the sum of
  regular terms at the moved minimiser `U_{j+1}(e^{iB})` is continuous at `B = 0`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.isCover_levelSeqDom`,
  `thirtyTwo_mul_pow_mul_sp_le_ellT`: the tori of the chain cover each other `L` times per side,
  and every torus of the chain has the side at least `32 M a_{j+1}`.

## Implementation notes

* The numbers of the pair setting (`PairSettingNumbers`) and `κ` are chosen before the regime, the
  constants `α₀`, `α₁`, `E₀` in the regime.  The Core's block size `M_c` is the least power of `L`
  for numbers that it takes from its own existential theorems (`def:block-size`), so the family is
  asserted for some numbers, not for all; upstream's pair spaces depend on the numbers through
  `m_c`.  The bound of `κ` is the hypothesis of upstream's `Cover.infinite_volume_coefficient`
  (`polarisationKappa`).
* **One common statement for the families of a step.**  The families of order zero and those of the
  fluctuation integral ([WL] `eq:beta-split`) are asserted by one theorem of the form "there are
  numbers `K` (`RegularFamilyNumbers`) such that in the regime there are constants `α`
  (`RegularFamilyConstants`) with …", for all levels and with both conclusions
  (`exists_regularTerms_level_chain`, `Core/LevelFamilyChain.lean`), of which the statements for the
  two parts are projections.  The step is an induction whose potentials contain the whole old
  families `𝐄^{(j)} = 𝐄^{(j)}_0 + 𝐄^{(j)}_fl` at every level, in one pair setting and with one
  choice of the constants, and two theorems which each choose their own `K` and `α` cannot be
  combined.
* The function is compared with the sum at the minimiser itself, as in `eq:zero-coupling-family`,
  with no condition on its pairs.  The presentation in upstream's language evaluates the terms,
  which `def:regular-terms`(i)–(iii) control on the pair spaces, at the configuration
  `e^{ia₀ℋ(ιB)}` of a chart; its pairs lie in the pair spaces near `0` for `α₀, α₁` below a radius
  from upstream's `field_pair_mem` (`exists_eventually_currentPair_zoneE_mem`), and the bridges of
  `Core/LevelRegularTerms.lean` shrink `α₀, α₁` below it (`RegularTerms.mono`, which keeps the
  terms).
* `𝔤` is simple, the standing assumption of Core `thm:small-field-step` and
  `prop:localised-action`, from which Supplement `S-lem:zero-order-family` takes the family.

## References

* [WL] `lem:zero-coupling-family`, `eq:zero-coupling-family`, `lem:infinite-volume`(ii).
* Supplement `S-lem:zero-order-family`.
* Core `def:regular-terms`, `thm:small-field-step`, `prop:localised-action`,
  `thm:background-field`(iii), `prop:near-derivatives`, `prop:polarisation`, `def:block-size`,
  `lem:pair-terms`(iii), `lem:polarisation-covering`, `eq:small-domain-agreement`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}

/-- **The sum of the terms is gauge invariant** (Core `def:regular-terms`(ii)): for a family with
the clauses of `def:regular-terms` which concern one term at a time, at a point `z` of `T^{(j)}`,
the sum `𝐄(U, z)` of the terms over the domains containing `z` is invariant under the gauge
transformations with values in `G`, at a configuration `U` whose pairs `(U|_X, J(U)|_X)` lie in the
pair spaces `𝔘^c_j(X; α₀, α₁)`. -/
theorem _root_.CoreLean.WilsonLoop.LocalRegularTerms.regularSumAt_gauge
    (T : WilsonLoop.LocalRegularTerms Q j α₀ α₁ E₀ κ) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ X, IsLocDomain S j X → currentPair S hG X U ∈ pairSpace₂ Q j X α₀ α₁)
    {w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j) :
    regularSumAt hG j T.E (U.gauge w) z = regularSumAt hG j T.E U z := by
  refine finsum_congr fun X ↦ finsum_congr fun hX ↦ ?_
  rw [← currentPair_gauge S hG X U w fun x ↦ AverageHolo.carrier_le_complexified G hGc hconn (hw x)]
  exact T.gauge_inv X hX.1 z ⟨hz, hX.2⟩ _ (hU X hX.1) w hw

/-- The sum of regular terms is gauge invariant (`LocalRegularTerms.regularSumAt_gauge`). -/
theorem RegularTerms.regularSumAt_gauge (T : RegularTerms Q j α₀ α₁ E₀ κ) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ X, IsLocDomain S j X → currentPair S hG X U ∈ pairSpace₂ Q j X α₀ α₁)
    {w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j) :
    regularSumAt hG j T.E (U.gauge w) z = regularSumAt hG j T.E U z :=
  T.toLocalRegularTerms.regularSumAt_gauge hGc hconn hU hw hz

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
  have hr := C_d_mul_cubeEps_pos Q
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

variable (G L) in
/-- **The numbers of families of regular terms along the chain which are chosen before the regime**
(Core `def:regular-terms`, `prop:polarisation`, `cor:infinite-volume-coefficient`): derived
constants `P₀`, numbers `A` of a pair setting for them, admissible (`P₀` good, `ϱ ≤ ϱ_b`,
`β_d ≤ β_b`), and a decay rate `κ` above the threshold of Core `cor:infinite-volume-coefficient`.
They depend on `L` and `G` only. -/
structure RegularFamilyNumbers where
  /-- The derived constants. -/
  P₀ : DerivedConstants G.lieInput_of_compactSpace L
  /-- The numbers of the pair setting. -/
  A : PairSettingNumbers P₀
  /-- The numbers are admissible. -/
  isAdmissible : A.IsAdmissible
  /-- The decay rate of the terms. -/
  κ : ℝ
  /-- The decay rate is above the threshold. -/
  le_κ : polarisationKappa ≤ κ

/-- **The constants `α₀, α₁, E₀ > 0` of families of regular terms** (Core `def:regular-terms`),
which are chosen in the regime, uniformly in the torus and the step. -/
structure RegularFamilyConstants where
  /-- The radius of the first entries of the pairs. -/
  α₀ : ℝ
  /-- The radius of the second entries of the pairs. -/
  α₁ : ℝ
  /-- The bound of the terms. -/
  E₀ : ℝ
  α₀_pos : 0 < α₀
  α₁_pos : 0 < α₁
  E₀_pos : 0 < E₀

/-- The constants with the radii `min{α₀, a}`, `min{α₁, a}`. -/
def RegularFamilyConstants.shrink (α : RegularFamilyConstants) {a : ℝ} (ha : 0 < a) :
    RegularFamilyConstants :=
  ⟨min α.α₀ a, min α.α₁ a, α.E₀, lt_min α.α₀_pos ha, lt_min α.α₁_pos ha, α.E₀_pos⟩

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

/-- **Every torus of the chain has the side at least `32 M a_{j+1}`** (`M = L^e`, [WL]
Section 4.1): `32 L^e a_{j+1} ≤ ℓ_𝕋` for the sequence of every level `j + 1 ≤ n + 1`. -/
theorem thirtyTwo_mul_pow_mul_sp_le_ellT {n j : ℕ} (m : ℕ) (hj : j ≤ n) :
    32 * ((P.levelSeqDom n m j hj).L : ℝ) ^ (P.levelSeqDom n m j hj).mM *
        sp (P.levelSeqDom n m j hj).L (P.levelSeqDom n m j hj).k (j + 1) ≤
      ellT (P.levelSeqDom n m j hj).L (P.levelSeqDom n m j hj).mT := by
  have h := ((P.admitsStep_chainScales n m).of_le (Nat.succ_le_succ hj)).thirtyTwo_mul_le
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

/-! ### Families which give a function of the unit fields of a level -/

/-- **The sum `Σ_z 𝐄(U, z)` of a family of terms of the level `j + 1`** over the points `z` of
`T^{(j+1)}` (Core `eq:regular-sum`), at a configuration `U` of the torus `𝕋_m` of the chain, read on
the sequence of domains of the level. -/
def levelTotal (n m j : ℕ) (hj : j ≤ n)
    (E : TermFamily (N := N) (P.levelSeqDom n m j hj)) (U : Config N (P.chainScales n m).size) :
    ℂ :=
  ∑ᶠ (z : Tor (ellT (P.levelSeqDom n m j hj).L (P.levelSeqDom n m j hj).mT))
    (_ : z ∈ (P.levelSeqDom n m j hj).TL (j + 1)),
    regularSumAt G.lieInput_of_compactSpace (j + 1) E (U.cast (P.size_eq_N0_levelSeqDom hj)) z

variable {P} in
/-- **The sum of a family over the points of the level is gauge invariant** (Core
`def:regular-terms`(ii), `LocalRegularTerms.regularSumAt_gauge` at every point), under the gauge
transformations with values in `G`, at a configuration `U` whose pairs `(U|_X, J(U)|_X)` lie in the
pair spaces for the domains `X` of the level. -/
theorem levelTotal_gauge [ConnectedSpace G.carrier] {n m j : ℕ} {hj : j ≤ n}
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)} {α₀ α₁ E₀ κ : ℝ}
    (T : LocalRegularTerms Q (j + 1) α₀ α₁ E₀ κ) {U : Config N (P.chainScales n m).size}
    (hU : ∀ X, IsLocDomain (P.levelSeqDom n m j hj) (j + 1) X →
      currentPair (P.levelSeqDom n m j hj) G.lieInput_of_compactSpace X
        (U.cast (P.size_eq_N0_levelSeqDom hj)) ∈ pairSpace₂ Q (j + 1) X α₀ α₁)
    {w : Site (P.chainScales n m).size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : ∀ x, w x ∈ G.carrier) :
    P.levelTotal n m j hj T.E (U.gauge w) = P.levelTotal n m j hj T.E U := by
  refine finsum_congr fun z ↦ finsum_congr fun hz ↦ ?_
  rw [Config.cast_gauge]
  exact T.regularSumAt_gauge G.isClosed_mats G.isConnected_carrier hU (fun _ ↦ hw _) hz

variable {n m : ℕ} {j : Fin (n + 1)}
  {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le)} {α₀ α₁ E₀ κ : ℝ}

variable {P} in
/-- **A family of terms of a level gives the function `f`** of the unit fields of the level: for the
real fields `B` of `T^{(j+1)}` near `0`, `f(B) = Σ_y 𝐄(U, y) + const` at the moved minimiser
`U = U_{j+1}(e^{iB})` (`levelMinimiser`), the sum over the points `y` of `T^{(j+1)}` of the sums
`𝐄(U, y)` of the terms over the domains containing `y` (`regularSumAt`, Core `eq:regular-sum`).  So
`f` is, up to a constant, the function whose second derivatives at `0` are the polarisation of the
family (Core `def:polarisation`, [WL] `eq:polarisation-coefficient`). -/
def IsFamilyOf (f : (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ)
    (E : TermFamily (N := N) (P.levelSeqDom n m j j.is_le)) (const : ℂ) : Prop :=
  ∀ᶠ B in 𝓝 0, (f B : ℂ) =
      ∑ y : Site (nn (hS (P.levelSeqDom n m j j.is_le))
          (P.levelSeqDom n m j j.is_le).mT (P.levelSeqDom n m j j.is_le).k (j + 1)),
        regularSumAt G.lieInput_of_compactSpace (j + 1) E
          ((P.levelMinimiser n m j j.is_le B).cast (P.size_eq_N0_levelSeqDom j.is_le))
          (levelPoint _ (j + 1) y) + const

variable {P} in
/-- **A family of regular terms of a level gives its functional** ([WL] `eq:zero-coupling-family`):
for the real fields `B` of `T^{(j+1)}` near `0`, the functional of the level is
`f_{j+1}(B) = Σ_y 𝐄(U, y) + const` at the moved minimiser `U = U_{j+1}(e^{iB})`, the case
`f = f_{j+1}` of `IsFamilyOf`. -/
def IsLevelFamily (T : RegularTerms Q (j + 1) α₀ α₁ E₀ κ) (const : ℂ) : Prop :=
  IsFamilyOf (P.levelFunction n m j) T.E const

variable {P} in
/-- **Families along the chain which give the functions `f_i` and agree on the small domains**
([WL] `lem:infinite-volume`(ii)): on the tori `𝕋_m, 𝕋_{m+1}, …`, families of regular terms `𝐄_i` of
the level `j + 1` in the pair settings of the numbers `A` (`levelPairSetting`), with one set of
constants, and constants such that `𝐄_i` gives the function `f_i` of the unit fields of `𝕋_{m+i}`
(`IsFamilyOf`) and the families of two consecutive tori agree on the small domains
(`Cover.AgreeOnSmallDomains`). -/
structure IsFamilyChain {P₀ : DerivedConstants G.lieInput_of_compactSpace L}
    {A : PairSettingNumbers P₀} {hM : A.blockThreshold ≤ L ^ P.e}
    (f : ∀ i : ℕ, (Fin 4 × Site ((P.chainScales n (m + i)).cellNum (j + 1)) →
      GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ)
    (T : ∀ i : ℕ, RegularTerms (P.levelPairSetting A hM n (m + i) j j.is_le) (j + 1) α₀ α₁ E₀ κ)
    (const : ℕ → ℂ) : Prop where
  /-- The family `𝐄_i` gives the function `f_i`. -/
  isFamilyOf : ∀ i, IsFamilyOf (f i) (T i).E (const i)
  /-- The families of consecutive tori agree on the small domains. -/
  agree : ∀ i, AgreeOnSmallDomains (P.isCover_levelSeqDom n (m + i) j j.is_le)
    (P.levelPairSetting A hM n (m + i) j j.is_le)
    (P.levelPairSetting A hM n (m + (i + 1)) j j.is_le) (j + 1) α₀ α₁ (T i).E (T (i + 1)).E

/-- **Functions `f_m` of the unit fields of the level `j + 1` on the tori `𝕋_m` of the chain for the
step `n + 1` are given by families of regular terms along the chain** ([WL]
`lem:infinite-volume`(ii)), with the numbers `K` and the constants `α`: when the block size `L^e` is
above the threshold of the numbers, for every torus `𝕋_m` there are families
of regular terms on the tori `𝕋_m, 𝕋_{m+1}, …`, at the scale `j + 1` in the pair settings of the
numbers (`levelPairSetting`), which give `f_m, f_{m+1}, …` up to constants and agree on the small
domains of consecutive tori (`IsFamilyChain`). -/
def HasFamilyChain (K : RegularFamilyNumbers G L) (α : RegularFamilyConstants) {n : ℕ}
    (j : Fin (n + 1)) (f : ∀ m : ℕ, (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ) : Prop :=
  ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (m : ℕ),
    ∃ (T : ∀ i : ℕ, RegularTerms (P.levelPairSetting K.A hM n (m + i) j j.is_le) (j + 1)
        α.α₀ α.α₁ α.E₀ K.κ) (const : ℕ → ℂ), IsFamilyChain (fun i ↦ f (m + i)) T const

/-! ### Upstream's presentation of a function given by a family -/

variable {R₀ : SeqDom} {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L}

variable {f : (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
  GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ}

variable {P} in
/-- The sum over the sites `y` of the level, as it stands in `IsFamilyOf`, is `levelTotal`. -/
theorem sum_regularSumAt_levelPoint_eq_levelTotal
    (E : TermFamily (N := N) (P.levelSeqDom n m j j.is_le))
    (U : Config N (P.chainScales n m).size) :
    ∑ y : Site (nn (hS (P.levelSeqDom n m j j.is_le))
        (P.levelSeqDom n m j j.is_le).mT (P.levelSeqDom n m j j.is_le).k (j + 1)),
      regularSumAt G.lieInput_of_compactSpace (j + 1) E
        (U.cast (P.size_eq_N0_levelSeqDom j.is_le)) (levelPoint _ (j + 1) y) =
      P.levelTotal n m j j.is_le E U :=
  sum_levelPoint _ (Nat.succ_le_succ j.is_le) _

variable {P} in
/-- **The sum of the terms at the moved minimiser is upstream's `Φ ∘ ι`** (Core `def:polarisation`):
for a pair setting `Q` of `prop_polarisation` at good constants `P₀` on the sequence of the level
and a chart `c` at its trivial pair whose pairs lie in the pair spaces near `0`
(`exists_eventually_currentPair_zoneE_mem`), `Σ_z 𝐄(U_{j+1}(e^{iB}), z) = Φ(ιB)` for `B` near `0`.
The minimiser is a gauge transform of the configuration `e^{ia₀ℋ(ιB)}` of the chart
(`eventually_levelMinimiser_eq_gauge_zoneE`), and the gauge transformation is absorbed by the gauge
invariance of the terms (`LocalRegularTerms.regularSumAt_gauge`). -/
theorem eventually_levelTotal_levelMinimiser_eq_polPhi [ConnectedSpace G.carrier]
    (T : LocalRegularTerms Q (j + 1) α₀ α₁ E₀ κ) (hR₀ : R₀.L = L) (hP₀ : P₀.Good)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e)
    (c : ZoneChart (P.levelSeqDom n m j j.is_le) Q univ (j + 1) (Nat.succ_le_succ j.is_le))
    (hc : ∀ᶠ B in 𝓝 0, ∀ X, IsLocDomain (P.levelSeqDom n m j j.is_le) (j + 1) X →
      currentPair _ G.lieInput_of_compactSpace X
        (zoneE c (dataL G.lieInput_of_compactSpace _ B)) ∈ pairSpace₂ Q (j + 1) X α₀ α₁) :
    ∀ᶠ B in 𝓝 0, P.levelTotal n m j j.is_le T.E (P.levelMinimiser n m j j.is_le B) =
      polPhi _ c T.E (zoneField _ Q (Nat.succ_le_succ j.is_le) (P.nn_levelSeqDom j.is_le) B) := by
  have hc' := (tendsto_zoneField Q _ (P.nn_levelSeqDom j.is_le)).eventually hc
  filter_upwards [P.eventually_levelMinimiser_eq_gauge_zoneE R₀ hR₀ P₀ hP₀ j.is_le Q hSame
    hϱ hM c, hc'] with B hU hB
  obtain ⟨w, hw, hU⟩ := hU
  rw [← sum_regularSumAt_levelPoint_eq_levelTotal]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hU]
  exact T.regularSumAt_gauge G.isClosed_mats G.isConnected_carrier hB hw
    (levelPoint_mem_lattice _ (Nat.succ_le_succ j.is_le) y)

variable {P} in
/-- **A family which gives a function `f` of the unit fields of a level gives it as upstream's
`Φ ∘ ι + const`** (Core `def:polarisation`): for a pair setting `Q` of `prop_polarisation` at good
constants `P₀` on the sequence of the level and a chart `c` at its trivial pair whose pairs lie in
the pair spaces near `0` (`exists_eventually_currentPair_zoneE_mem`), `f = Φ ∘ ι + const` near `0`
(`eventually_levelTotal_levelMinimiser_eq_polPhi`). -/
theorem IsFamilyOf.eventually_eq_polPhi [ConnectedSpace G.carrier]
    {T : RegularTerms Q (j + 1) α₀ α₁ E₀ κ} {const : ℂ}
    (hT : IsFamilyOf f T.E const) (hR₀ : R₀.L = L) (hP₀ : P₀.Good)
    (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e)
    (c : ZoneChart (P.levelSeqDom n m j j.is_le) Q univ (j + 1) (Nat.succ_le_succ j.is_le))
    (hc : ∀ᶠ B in 𝓝 0, ∀ X, IsLocDomain (P.levelSeqDom n m j j.is_le) (j + 1) X →
      currentPair _ G.lieInput_of_compactSpace X
        (zoneE c (dataL G.lieInput_of_compactSpace _ B)) ∈ pairSpace₂ Q (j + 1) X α₀ α₁) :
    ∀ᶠ B in 𝓝 0, (f B : ℂ) =
      polPhi _ c T.E (zoneField _ Q (Nat.succ_le_succ j.is_le) (P.nn_levelSeqDom j.is_le) B) +
        const := by
  filter_upwards [eventually_levelTotal_levelMinimiser_eq_polPhi T.toLocalRegularTerms hR₀ hP₀
    hSame hϱ hM c hc, hT] with B hU hf
  rw [hf, sum_regularSumAt_levelPoint_eq_levelTotal]
  exact congrArg (· + const) hU

/-- **A function of the unit fields of a level given by regular terms, in upstream's language**
(Core `prop:polarisation`, `def:polarisation`): a family `T` of regular terms at the scale `j + 1`
in a pair setting `Q` of `prop_polarisation` at good constants `P₀` on the sequence of the level,
which gives `f` (`IsFamilyOf`), presents it as `Φ ∘ ι + const` near `0`
(`IsFamilyOf.eventually_eq_polPhi`), with every chart `c` at the trivial pair whose pairs lie in the
pair spaces near `0` (one exists: upstream's `zone_chart_univ`, with
`exists_eventually_currentPair_zoneE_mem`). -/
def familyPresentation [ConnectedSpace G.carrier] (hR₀ : R₀.L = L) (hP₀ : P₀.Good)
    (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) (hβd : Q.βd ≤ Q.P.βb)
    (c : ZoneChart (P.levelSeqDom n m j j.is_le) Q univ (j + 1) (Nat.succ_le_succ j.is_le))
    (hc : ∀ᶠ B in 𝓝 0, ∀ X, IsLocDomain (P.levelSeqDom n m j j.is_le) (j + 1) X →
      currentPair _ G.lieInput_of_compactSpace X
        (zoneE c (dataL G.lieInput_of_compactSpace _ B)) ∈ pairSpace₂ Q (j + 1) X α₀ α₁)
    (T : RegularTerms Q (j + 1) α₀ α₁ E₀ κ) (const : ℂ) (hT : IsFamilyOf f T.E const) :
    RegularTermsPresentation G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ (j + 1) f where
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
  eventuallyEq := hT.eventually_eq_polPhi hR₀ hP₀ hSame hϱ hM c hc

/-- **The pairs of the charts of the levels lie in the pair spaces near `0`** below a radius: for
admissible numbers `A` of a pair setting there is `a > 0` such that, at every level of every torus
of the chain and in the pair setting of the numbers (`levelPairSetting`), the pairs of the
configurations `e^{ia₀ℋ(ιB)}` of every chart at the trivial pair lie in the pair spaces with the
constants `min{α₀, a}`, `min{α₁, a}`, for the data near `0`
(`exists_eventually_currentPair_zoneE_mem`, whose radius depends on `P₀` and `L` only). -/
theorem exists_eventually_currentPair_levelPairSetting_mem [ConnectedSpace G.carrier] (hL : Odd L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} {A : PairSettingNumbers P₀}
    (hA : A.IsAdmissible) :
    ∃ a : ℝ, 0 < a ∧ ∀ (P : ZeroCouplingSetting G L) (hM : A.blockThreshold ≤ L ^ P.e)
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∀ {n m : ℕ} {j : Fin (n + 1)}
        (c : ZoneChart (P.levelSeqDom n m j j.is_le) (P.levelPairSetting A hM n m j j.is_le) univ
          (j + 1) (Nat.succ_le_succ j.is_le)),
        ∀ᶠ B in 𝓝 0, ∀ X, currentPair _ G.lieInput_of_compactSpace X
          (zoneE c (dataL G.lieInput_of_compactSpace _ B)) ∈
            pairSpace₂ (P.levelPairSetting A hM n m j j.is_le) (j + 1) X (min α₀ a) (min α₁ a) := by
  obtain ⟨a, ha, hc⟩ := exists_eventually_currentPair_zoneE_mem G _ G.isClosed_mats
    G.isConnected_carrier (refSeqDom L hL A.three_le_L) P₀ hA.good
  exact ⟨a, ha, fun P hM α₀ α₁ h₀ h₁ n m j c ↦ hc (P.levelSeqDom n m j j.is_le)
    (P.levelPairSetting A hM n m j j.is_le) rfl (.refl _) hA.ϱ_le
    (A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j j.is_le) hM) c (lt_min h₀ ha) (lt_min h₁ ha)
    (min_le_right _ _) (min_le_right _ _)⟩

variable {P} in
/-- **The sum of regular terms at the moved minimiser is continuous at `B = 0`**: for a family of
regular terms of the level `j + 1` in the pair setting of admissible numbers (`levelPairSetting`),
`B ↦ Σ_z 𝐄(U_{j+1}(e^{iB}), z)` is continuous at `0`.  Near `0` it is `Φ(ιB)`
(`eventually_levelTotal_levelMinimiser_eq_polPhi`, at the radii `min{α₀, a}`, `min{α₁, a}` of
`exists_eventually_currentPair_levelPairSetting_mem`, which keep the terms), and `Φ` is holomorphic
at `0` (`RegularTerms.contDiffAt_polPhi`). -/
theorem continuousAt_levelTotal_levelMinimiser [ConnectedSpace G.carrier] (hL : Odd L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} {A : PairSettingNumbers P₀}
    (hA : A.IsAdmissible) (hM : A.blockThreshold ≤ L ^ P.e) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (T : RegularTerms (P.levelPairSetting A hM n m j j.is_le) (j + 1) α₀ α₁ E₀ κ) :
    ContinuousAt (fun B ↦ P.levelTotal n m j j.is_le T.E (P.levelMinimiser n m j j.is_le B)) 0 := by
  obtain ⟨a, ha, hc⟩ := exists_eventually_currentPair_levelPairSetting_mem hL hA
  have hMc : 2 * (27 + L) * L ^ (P.levelPairSetting A hM n m j j.is_le).mc ≤ L ^ P.e :=
    A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j j.is_le) hM
  let c := (zone_chart_univ _ G.isClosed_mats (refSeqDom L hL A.three_le_L) P₀ hA.good
    (P.levelSeqDom n m j j.is_le) (P.levelPairSetting A hM n m j j.is_le) rfl (.refl _) hA.ϱ_le hMc
    (Nat.succ_pos j) (Nat.succ_le_succ j.is_le)).some
  -- at the radii `min{α_i, a}` the pairs of the chart lie in the spaces, with the same terms
  have h := eventually_levelTotal_levelMinimiser_eq_polPhi (R₀ := refSeqDom L hL A.three_le_L)
    (T.mono (min_le_left α₀ a) (min_le_left α₁ a)).toLocalRegularTerms rfl hA.good (.refl _)
    hA.ϱ_le hMc c ((hc P hM hα₀ hα₁ c).mono fun _ hB X _ ↦ hB X)
  refine ContinuousAt.congr ?_ (h.mono fun _ ↦ Eq.symm)
  have hΦ := (T.contDiffAt_polPhi (R₀ := refSeqDom L hL A.three_le_L) c G.isClosed_mats
    G.isConnected_carrier hA.good rfl (.refl _) hA.ϱ_le hMc hA.βd_le (Nat.succ_pos j) hα₀
    hα₁).continuousAt
  exact ContinuousAt.comp' (g := polPhi _ c T.E) (by rwa [map_zero])
    (ContinuousLinearMap.continuous _).continuousAt

/-- **A function of the unit fields of a level in the pair setting of admissible numbers `A`, in
upstream's language**: `familyPresentation` for the setting of the numbers (`levelPairSetting`), at
the reference sequence `refSeqDom` and with a chart at the trivial pair (upstream's
`zone_chart_univ`), for a family of regular terms in it which gives `f`.  The constants `α₀`, `α₁`
are shrunk to `min{α₀, a}`, `min{α₁, a}` (`RegularTerms.mono`, which keeps the terms), at which the
pairs of every chart at the trivial pair lie in the pair spaces near `0`
(`exists_eventually_currentPair_levelPairSetting_mem`). -/
def familyPairSettingPresentation [ConnectedSpace G.carrier] (hL : Odd L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} {A : PairSettingNumbers P₀}
    (hA : A.IsAdmissible) (hM : A.blockThreshold ≤ L ^ P.e)
    {a : ℝ}
    (hc : ∀ c : ZoneChart (P.levelSeqDom n m j j.is_le) (P.levelPairSetting A hM n m j j.is_le) univ
        (j + 1) (Nat.succ_le_succ j.is_le),
      ∀ᶠ B in 𝓝 0, ∀ X, currentPair _ G.lieInput_of_compactSpace X
        (zoneE c (dataL G.lieInput_of_compactSpace _ B)) ∈
          pairSpace₂ (P.levelPairSetting A hM n m j j.is_le) (j + 1) X (min α₀ a) (min α₁ a))
    (T : RegularTerms (P.levelPairSetting A hM n m j j.is_le) (j + 1) α₀ α₁ E₀ κ) (const : ℂ)
    (hT : IsFamilyOf f T.E const) :
    RegularTermsPresentation G.lieInput_of_compactSpace (refSeqDom L hL A.three_le_L) P₀ P.e
      (min α₀ a) (min α₁ a) E₀ κ (j + 1) f :=
  have hMc : 2 * (27 + L) * L ^ (P.levelPairSetting A hM n m j j.is_le).mc ≤ L ^ P.e :=
    A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j j.is_le) hM
  let c := (zone_chart_univ _ G.isClosed_mats (refSeqDom L hL A.three_le_L) P₀ hA.good
    (P.levelSeqDom n m j j.is_le) (P.levelPairSetting A hM n m j j.is_le) rfl (.refl _) hA.ϱ_le hMc
    (Nat.succ_pos j) (Nat.succ_le_succ j.is_le)).some
  P.familyPresentation (Q := P.levelPairSetting A hM n m j j.is_le) rfl hA.good (.refl _) hA.ϱ_le
    hMc hA.βd_le c ((hc c).mono fun _ hB X _ ↦ hB X) (T.mono (min_le_left _ _) (min_le_left _ _))
    const hT

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
