module

public import CoreLean.WilsonLoop.Core.ExpansionFixedPoint
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground
public import CoreLean.WilsonLoop.Core.StageChangeOfVariables
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiserExists

/-!
# The numbers of the chain at the new background

`prop:chain-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) and the results which use
it take `thm:minimiser`, `thm:background-field`, `lem:critical-expansion` and
`lem:label-data-background` at the same numbers.  Each of these theorems comes with its own choice
of the numbers; here they are chosen together.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsChainNumbers`: the theorems which the chain uses hold at
  the numbers.
* `CoreLean.WilsonLoop.MinimiserConstants.IsChainCentreNumbers`: they are small enough for one
  regular centre of the links of the chain.
* `CoreLean.WilsonLoop.MinimiserConstants.IsChainDataNumbers`: the constants `ε₁`, `α₀`, `α₁` of the
  data have the bounds which the hypotheses (H1), (H3) of the chain ask.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.eventually_isChainNumbers`: the joint choice, for all
  numbers of `thm:minimiser` beyond thresholds.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_isChainNumbers`: such numbers exist, with
  `C'_d` above any given bound (`MinimiserConstants.exists_isChainNumbers_le_Cd'`).
* `CoreLean.WilsonLoop.MinimiserConstants.thirty_mul_B₃_mul_le_a₀v`: with `15 N ≤ C'_d`, a constant
  `ε` of regular data with `C'_dε ≤ a^v_1` satisfies `30 N B₃ε ≤ a^v_0`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsChainNumbers.exists_le`: the numbers chosen last can be
  so small that the links have centres of one radius `C_dε`.
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_isChainCentreNumbers`: the two together,
  for all numbers of `thm:minimiser` beyond thresholds;
  `CoreLean.WilsonLoop.MinimiserConstants.exists_isChainNumbers_centre`: such numbers exist.

The three existence theorems without "eventually" are corollaries, kept as API.  The numbers along
the runs come from the two theorems for all `K` beyond thresholds
(`ZeroCouplingSetting.exists_eventually_chainRunConstants`).

## Implementation notes

**The order of the choices** is that of the Core.  `sec:constants` chooses the numbers of these
theorems in its second stage, in the order of the text and depending on `L` and `G` only: `R₁`
(`cor:propagators`), `c₅` and `B₂` (`thm:landau-gauge`), `R₂`, `a^v_0`, `a^v_1`, `B₃`
(`thm:minimiser`), `a₅` (`thm:critical`), `C_d`, `C'_d`, `B₆` (`thm:background-field`), then `M_c`,
and `a_8` of `lem:stage-coordinates`.  Here
* the range `R₁`, the numbers of `lem:critical-expansion` with the radius `a` of its fixed point,
  and the lower bound `B₀` of `B₆` come first;
* then the numbers `K` of `thm:minimiser`, with `R₂` large depending on `R₁` and `a^v_0` small
  depending on a number `c₀`, which is to be the constant of `prop:chain-real`;
* then the number `c₁` of `lem:stage-coordinates` and `lem:label-data-background`;
* last the factor `C'_d` of `thm:background-field`, large depending on `K`, `C_d` and a bound of
  `B₆`.  The Core has a fixed `C'_d` and makes `a^v_1` smaller (`thm:background-field`, "The
  setting"); see `MinimiserConstants.eventually_hasSupportMovedMinimiser`.

None of these numbers depends on the block sizes `M_c` and `M` or on the couplings.  After them come
`M_c` and `M`, then `α₀`, `α₁` (`eq:critical-expansion-smallness`) and `a_⋆` (`eq:a-star`), and last
the couplings.

**There is no circle through `C'_d`.**  The numbers in which `C'_d` occurs are
* `ε_⋆ = a^v_1 R₂ M₁ / (40 M_c C'_d)`, an upper bound of the constant `ε₁` of the data
  (`Label.RChoice.ChainHyp.ε₁_le`) and of `a_⋆` (`eq:a-star`);
* `ϑ_f`, at most `ε_c/(2C'_d)` (`lem:minimiser-function`), and the radii
  `r_o = C_d a^v_1/(4C'_d)` (`prop:near-derivatives`) and `r_Z ≤ a^v_1/(8√N L C'_3 C'_d)`
  (`lem:box-function`);
* the radius `C_d a^v_1/C'_d` of the background field at the trivial pair
  (`BackgroundFieldNumbers.trivialRadius`).

They are upper bounds of numbers which are chosen after `C'_d`.  The number `a_⋆` is bounded from
above only; what has to be small against it are thresholds of the couplings.
The conditions of the stages (`MinimiserConstants.IsStageSetting`), with `2a_⋆ ≤ c₁`, do not contain
`C'_d`.

**The signs of the numbers** are a part of `MinimiserConstants.IsChainNumbers` and of its parent
`MinimiserConstants.IsExpansionNumbers`, as the theorems can be empty without them.  For `a₅ ≤ 0`,
`c'₄ ≤ 0` or `c₅ ≤ 0` (with `C_pf > 0`) no `α₀ > 0`, `α₁ ≥ 0` satisfy
`eq:critical-expansion-smallness`, and `HasCriticalExpansion` says nothing; these signs, with
`C_pf ≥ 1` and `B₂ ≥ 0`, are `CriticalExpansionNumbers.IsPos`.  For `c ≤ 0` the two properties of
`c` say nothing about a positive `a_⋆`.  The other numbers have their signs in their structures:
`a^v_0`, `a^v_1 > 0` and `B₃ ≥ 1` (`MinimiserConstants`), `C_d ≥ 1`, `C'_d ≥ 1 + 4C_d` and `B₆ ≥ 0`
(`BackgroundFieldNumbers`), `R₁ ≥ 21L` (`PropagatorNumbers`).

## References

* Core, `prop:chain-real`, `thm:minimiser`, `thm:background-field`, `lem:critical-expansion`,
  `eq:critical-expansion-smallness`, `lem:stage-coordinates`, `lem:label-data-background`,
  `lem:two-minimisers`, `eq:a-star`, `sec:constants`.
-/

@[expose] public section

open Filter

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

namespace MinimiserConstants

/-- **The numbers of the chain at the new background** (Core, `prop:chain-real`): at the numbers `K`
of `thm:minimiser`, `P` of `thm:propagators`, `Kd` of `thm:background-field` and `Kc` of
`lem:critical-expansion` the theorems which the chain uses hold.  Here `c₀` is a bound of
`B₃ a^v_1`, and with it of `B₃ε` for every constant `ε ≤ a^v_1` of regular data, and `c` is a
positive number for `lem:stage-coordinates` and `lem:label-data-background`.  The numbers `Kc` have
their signs, without which `lem:critical-expansion` could be empty.  That
`thm:minimiser` holds at `K` (`MinimiserConstants.IsMinimalOrbit`) is a part of the setting of the
tests (`HistoryTests.MinimiserSetting`) and not repeated.  Such numbers exist
(`MinimiserConstants.eventually_isChainNumbers`). -/
structure IsChainNumbers (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (P : PropagatorNumbers L K.R₂) (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
    (c₀ c : ℝ) : Prop extends K.IsExpansionNumbers hr hG P Kc where
  /-- `lem:support-moved-minimiser` holds, and with it `thm:background-field` on the supports
  (`IsChainNumbers.hasSupportBackgroundField`). -/
  hasSupportMovedMinimiser : HasSupportMovedMinimiser K hr hG Kd
  /-- `B₃ a^v_1 ≤ c₀`. -/
  B₃_mul_a₁v_le : K.B₃ * K.a₁v ≤ c₀
  /-- `c > 0`. -/
  c_pos : 0 < c
  /-- `c` is a number of `eq:preparatory-field`. -/
  isStageFieldConstant : K.IsStageFieldConstant hr hG c
  /-- `c` is a number for the data of the label at a real pair. -/
  isLabelPairConstant : K.IsLabelPairConstant hr hG c

/-- `thm:background-field` holds on the supports at the numbers of the chain. -/
theorem IsChainNumbers.hasSupportBackgroundField {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {P : PropagatorNumbers L K.R₂}
    {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers} {c₀ c : ℝ}
    (h : K.IsChainNumbers hr hG P Kd Kc c₀ c) : HasSupportBackgroundField K hr hG P Kd :=
  h.hasSupportMovedMinimiser.hasSupportBackgroundField P

/-- The numbers of the chain for one `c₀` are numbers for every other with `B₃ a^v_1 ≤ c₀`. -/
theorem IsChainNumbers.of_B₃_mul_a₁v_le {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {P : PropagatorNumbers L K.R₂} {Kd : BackgroundFieldNumbers}
    {Kc : CriticalExpansionNumbers} {c₀ c₀' c : ℝ} (h : K.IsChainNumbers hr hG P Kd Kc c₀ c)
    (hc : K.B₃ * K.a₁v ≤ c₀') : K.IsChainNumbers hr hG P Kd Kc c₀' c :=
  { h with B₃_mul_a₁v_le := hc }

/-- **The joint choice of the numbers of the chain** (Core, `prop:chain-real`, `sec:constants`), for
a connected `G` and `L ≥ 3`.  There are a range `R₁`, numbers `Kc` of `lem:critical-expansion`, for
which `eq:critical-expansion-smallness` can be met at all block sizes, a radius `a > 0`, and a
number `B₀`, which depend on `G`, `r` and `L` only.  For every `c₀ > 0` and the numbers `K` of
`thm:minimiser` beyond thresholds
* there are ranges `P.R₁ ≥ R₁` of `thm:propagators`, and at them the field of
  `lem:critical-expansion` is the function of a fixed point in the ball of radius `a`
  (`HasExpansionFixedPoint`), which `lem:cut-source` uses for the third field of the chain;
* there is `c₁ > 0`, and `MinimiserConstants.IsChainNumbers` holds with every positive `c ≤ c₁`, at
  all numbers `Kd` of `thm:background-field` with bounded `C_d`, with `B₀ ≤ B₆ ≤ B` and with a large
  enough `C'_d`, and at all these ranges.

See the implementation notes for the order of the choices.

That the smallness can be met follows from `MinimiserConstants.IsChainNumbers` as well
(`MinimiserConstants.IsExpansionNumbers.exists_isSmall`).  Here it is a statement on `Kc`, before
`c₀` and `K` are chosen. -/
theorem eventually_isChainNumbers [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 3 ≤ L) :
    ∃ (R₁ : ℕ) (Kc : CriticalExpansionNumbers) (a B₀ : ℝ), 0 < a ∧
      (∀ Mc M₁ : ℕ, ∃ α > 0, ∀ α₀ α₁ : ℝ, α₀ ≤ α → α₁ ≤ α → Kc.IsSmall L Mc M₁ α₀ α₁) ∧
      ∀ c₀ > 0, ∀ᶠ K in orbitRegime L hr hG,
        (∃ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁) ∧
        (∀ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁ → HasExpansionFixedPoint K hr hG P Kc a) ∧
        ∃ c₁ > 0, ∀ Cd B : ℝ, ∃ Cd' : ℝ, ∀ Kd : BackgroundFieldNumbers,
          Kd.Cd ≤ Cd → B₀ ≤ Kd.B₆ → Kd.B₆ ≤ B → Cd' ≤ Kd.Cd' →
          ∀ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁ → ∀ c, 0 < c → c ≤ c₁ →
            K.IsChainNumbers hr hG P Kd Kc c₀ c := by
  obtain ⟨T, R₁, Kc, a, ha, hpos, hc₄', hmove, hexp⟩ :=
    exists_hasCriticalExpansion_hasExpansionFixedPoint hr hG hL
  obtain ⟨B₀, hbg⟩ := eventually_hasSupportMovedMinimiser hr hG hL
  refine ⟨R₁, Kc, a, B₀, ha, hpos.exists_isSmall (by omega), fun c₀ hc₀ ↦ ?_⟩
  filter_upwards [hbg, eventually_holds T,
    eventually_holds ⟨0, 0, fun _ _ ↦ 2 * c₀, fun _ _ ↦ by positivity⟩] with K hK hT hK₀
  obtain ⟨c₁, hc₁, hstage, hlabel⟩ := K.exists_isLabelPairConstant hr hG (by omega)
  refine ⟨(hexp K hT).1, fun P hP ↦ ((hexp K hT).2 P hP).2, c₁, hc₁, fun Cd B ↦
    (hK Cd B).imp fun _ h Kd h₁ h₂ h₃ h₄ P hP c hcp hc ↦ ?_⟩
  exact {
    hasSupportMovedMinimiser := h Kd h₁ h₂ h₃ h₄
    isPos := hpos
    hasCriticalExpansion := ((hexp K hT).2 P hP).1
    c₄'_le := hc₄'
    isMoveSmall := hmove
    B₃_mul_a₁v_le := by linarith [K.two_mul_B₃_mul_a₁v_le, hK₀.a₀v_le]
    c_pos := hcp
    isStageFieldConstant := hstage.mono hc
    isLabelPairConstant := hlabel.mono hc }

/-- **The numbers of the chain exist, with a large `C'_d`** (Core, `prop:chain-real`): for a
connected `G`, `L ≥ 3`, every `c₀ > 0` and every `t` there are numbers at which `thm:minimiser` and
all the theorems of `MinimiserConstants.IsChainNumbers` hold, with the signs without which these
theorems could be empty, a radius `a > 0` with `HasExpansionFixedPoint`, and `C'_d ≥ t`.  Where the
numbers are shared with other results, use `MinimiserConstants.eventually_isChainNumbers`.

The bound `t` serves conditions such as `30 N B₃ε ≤ a^v_0` for the regular centres of the chain
(`MinimiserConstants.thirty_mul_B₃_mul_le_a₀v`, `t = 15 N`).

**What this shows.**  The conditions on the numbers can be met together.  The setting of
`thm:minimiser` for the tests then holds for every large block size `M_c`
(`MinimiserConstants.IsMinimalOrbit.minimiserSetting`), and there are constants `ε₁` and `α₀`, `α₁`
as (H1) and (H3) ask (`MinimiserConstants.εStar_pos`,
`MinimiserConstants.IsExpansionNumbers.exists_isSmall`).
That there are fields with the hypotheses of the chain (`Label.RChoice.ChainHyp`) is not shown. -/
theorem exists_isChainNumbers_le_Cd' [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 3 ≤ L) {c₀ : ℝ} (hc₀ : 0 < c₀) (t : ℝ) :
    ∃ (K : MinimiserConstants G r L) (P : PropagatorNumbers L K.R₂) (Kd : BackgroundFieldNumbers)
      (Kc : CriticalExpansionNumbers) (c a : ℝ), K.IsMinimalOrbit hr hG ∧
      K.IsChainNumbers hr hG P Kd Kc c₀ c ∧ 0 < a ∧ HasExpansionFixedPoint K hr hG P Kc a ∧
      t ≤ Kd.Cd' := by
  obtain ⟨R₁, Kc, a, B₀, ha, -, h⟩ := eventually_isChainNumbers (G := G) hr hG hL
  have := orbitRegime_neBot hr hG hL
  obtain ⟨K, ⟨⟨P, hP⟩, hfix, c, hc, hK⟩, hKo⟩ := ((h c₀ hc₀).and eventually_isMinimalOrbit).exists
  obtain ⟨Cd', hCd'⟩ := hK 1 (max B₀ 0)
  obtain ⟨Kd, h₁, h₂, -, h₃⟩ :=
    BackgroundFieldNumbers.exists_le_Cd' le_rfl (le_max_right B₀ 0) one_pos (max Cd' t)
  exact ⟨K, P, Kd, Kc, c, a, hKo, hCd' Kd h₁.le (h₂ ▸ le_max_left _ _) h₂.le
    ((le_max_left _ _).trans h₃) P hP c hc le_rfl, ha, hfix P hP, (le_max_right _ _).trans h₃⟩

/-- **The numbers of the chain exist** (Core, `prop:chain-real`): `exists_isChainNumbers_le_Cd'`
without a condition on `C'_d`. -/
theorem exists_isChainNumbers [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 3 ≤ L) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (K : MinimiserConstants G r L) (P : PropagatorNumbers L K.R₂) (Kd : BackgroundFieldNumbers)
      (Kc : CriticalExpansionNumbers) (c a : ℝ), K.IsMinimalOrbit hr hG ∧
      K.IsChainNumbers hr hG P Kd Kc c₀ c ∧ 0 < a ∧ HasExpansionFixedPoint K hr hG P Kc a := by
  obtain ⟨K, P, Kd, Kc, c, a, h₁, h₂, h₃, h₄, -⟩ := exists_isChainNumbers_le_Cd' hr hG hL hc₀ 0
  exact ⟨K, P, Kd, Kc, c, a, h₁, h₂, h₃, h₄⟩

/-- **`30 N B₃ε ≤ a^v_0` for the constants of `thm:background-field`** (Core, `sec:constants`): if
`C'_d ≥ 15 N`, it follows from `C'_dε ≤ a^v_1` and `2B₃a^v_1 ≤ a^v_0`.  It is the condition under
which the continuation of a minimal configuration by a regular field has the bounds
`eq:base-setting` (`exists_isCentreFor`). -/
theorem thirty_mul_B₃_mul_le_a₀v (K : MinimiserConstants G r L) {Kd : BackgroundFieldNumbers}
    (hCd' : 15 * N ≤ Kd.Cd') {ε : ℝ} (hε : 0 ≤ ε) (h : Kd.Cd' * ε ≤ K.a₁v) :
    30 * N * K.B₃ * ε ≤ K.a₀v := by
  have hB₃ : 0 ≤ K.B₃ := zero_le_one.trans K.one_le_B₃
  calc 30 * N * K.B₃ * ε = 2 * K.B₃ * (15 * N * ε) := by ring
    _ ≤ 2 * K.B₃ * K.a₁v := by
      gcongr
      exact (mul_le_mul_of_nonneg_right hCd' hε).trans h
    _ ≤ K.a₀v := K.two_mul_B₃_mul_a₁v_le

/-- **The numbers can be small enough for the centres of the links** (Core, `sec:constants`,
`eq:a-star`, `eq:critical-expansion-smallness`): at numbers of the chain, and for every `A > 0`,
there is a positive `c₁ ≤ c`, which is a number of the chain as well, such that for `ε₁`, `α₀`,
`α₁`, `2a_⋆` and `δ'` of at most `c₁` there is an `ε` as `exists_isCentreFor_thirdLink` asks:
`A ((B₃ + B₆C_d(1 + B₆)²)ε₁ + α₀ + B₂(C_pf α₀ + α₁) + 2B₃a_⋆ + 4δ') ≤ ε` and `C'_dε ≤ a^v_1`.  One
can take `ε = a^v_1/C'_d`.

So `C'_d` comes before `c₁`, and the five numbers after it.  The conditions `2a_⋆ ≤ c₁` and
`δ' ≤ c₁` are those of `MinimiserConstants.IsStageSetting`: `a_⋆` is bounded from above only, and
the `δ'` of a run are at most any given number for small couplings. -/
theorem IsChainNumbers.exists_le {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {P : PropagatorNumbers L K.R₂} {Kd : BackgroundFieldNumbers}
    {Kc : CriticalExpansionNumbers} {c₀ c A : ℝ} (h : K.IsChainNumbers hr hG P Kd Kc c₀ c)
    (hA : 0 < A) :
    ∃ c₁ > 0, c₁ ≤ c ∧ K.IsChainNumbers hr hG P Kd Kc c₀ c₁ ∧ ∀ {ε₁ α₀ α₁ aStar δ : ℝ},
      ε₁ ≤ c₁ → α₀ ≤ c₁ → α₁ ≤ c₁ → 2 * aStar ≤ c₁ → δ ≤ c₁ →
      ∃ ε, A * ((K.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ + Kc.B₂ * (Kc.Cpf * α₀ + α₁) +
        (K.B₃ * (2 * aStar) + 4 * δ)) ≤ ε ∧ Kd.Cd' * ε ≤ K.a₁v := by
  have hB₆ := Kd.B₆_nonneg
  have hB₃ := K.B₃_nonneg
  have hB₂ := h.isPos.B₂_nonneg
  have hCpf := h.isPos.Cpf_nonneg
  have hCd := zero_le_one.trans Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := zero_lt_one.trans_le Kd.one_le_Cd'
  have ha := K.a₁v_pos
  -- the sum of the coefficients
  obtain ⟨q, hq⟩ : ∃ q, q = K.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2 := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q + 1 + Kc.B₂ * (Kc.Cpf + 1) + (K.B₃ + 4) := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by rw [hQ]; positivity
  have hc₁ : 0 < min c (K.a₁v / Kd.Cd' / (A * Q)) := lt_min h.c_pos (by positivity)
  refine ⟨_, hc₁, min_le_left _ _, { h with
    c_pos := hc₁
    isStageFieldConstant := IsStageFieldConstant.mono h.isStageFieldConstant (min_le_left _ _)
    isLabelPairConstant := IsLabelPairConstant.mono h.isLabelPairConstant (min_le_left _ _) }, ?_⟩
  have hle := min_le_right c (K.a₁v / Kd.Cd' / (A * Q))
  generalize min c (K.a₁v / Kd.Cd' / (A * Q)) = c₁ at hle
  intro ε₁ α₀ α₁ aStar δ h₁ h₂ h₃ h₄ h₅
  refine ⟨K.a₁v / Kd.Cd', ?_, (mul_div_cancel₀ _ hCd'.ne').le⟩
  rw [le_div_iff₀ (by positivity), mul_comm] at hle
  refine le_trans ?_ hle
  rw [← hq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA.le
  calc q * ε₁ + α₀ + Kc.B₂ * (Kc.Cpf * α₀ + α₁) + (K.B₃ * (2 * aStar) + 4 * δ)
      ≤ q * c₁ + c₁ + Kc.B₂ * (Kc.Cpf * c₁ + c₁) + (K.B₃ * c₁ + 4 * c₁) := by gcongr
    _ = Q * c₁ := by rw [hQ]; ring

/-- **Numbers of the data of the chain** (Core, `prop:chain-real`, (H1), (H3)): the constant `ε₁` of
the data and the constants `α₀`, `α₁` of `U_{1,2}` and of `lem:third-link-identity` have the bounds
which the hypotheses of the chain ask, at the block size `M_c = L^{eMc}` and for a number `c` of the
stages, which stands for `2a_⋆` and `δ'_j`. -/
structure IsChainDataNumbers (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers)
    (Kc : CriticalExpansionNumbers) (eMc : ℕ) (A c ε₁ α₀ α₁ : ℝ) : Prop where
  /-- (H1) `ε₁ ≤ ε_⋆`. -/
  ε₁_le : ε₁ ≤ K.εStar Kd eMc
  /-- (H3) `eq:critical-expansion-smallness`. -/
  isSmall : Kc.IsSmall L (L ^ eMc) K.M₁ α₀ α₁
  /-- The links have centres of one radius `C_dε`: the condition on `ε` of
  `Label.RChoice.ChainHyp.exists_chainConfig_eq`. -/
  exists_ε : ∃ ε, A * ((K.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ +
    Kc.B₂ * (Kc.Cpf * α₀ + α₁) + (K.B₃ + 4) * c) ≤ ε ∧ Kd.Cd' * ε ≤ K.a₁v

/-- **The numbers of the chain, small enough for its centres** (Core, `prop:chain-real`,
`sec:constants`): those of `IsChainNumbers`, with a radius `a > 0` of the fixed point of
`lem:cut-source` (`HasExpansionFixedPoint`) and with a number `c` of the stages which is so small
that for `ε₁, α₀, α₁ ≤ c` there is an `ε` as `Label.RChoice.ChainHyp.exists_chainConfig_eq` asks,
for its constant `A`. -/
structure IsChainCentreNumbers (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (P : PropagatorNumbers L K.R₂) (Kd : BackgroundFieldNumbers)
    (Kc : CriticalExpansionNumbers) (c₀ A c a : ℝ) : Prop
    extends K.IsChainNumbers hr hG P Kd Kc c₀ c where
  /-- `a > 0`. -/
  a_pos : 0 < a
  /-- The field of `lem:critical-expansion` is the function of a fixed point. -/
  hasExpansionFixedPoint : HasExpansionFixedPoint K hr hG P Kc a
  /-- There is an `ε` for all data with constants of at most `c`. -/
  exists_ε : ∀ {ε₁ α₀ α₁ : ℝ}, ε₁ ≤ c → α₀ ≤ c → α₁ ≤ c →
    ∃ ε, A * ((K.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ + Kc.B₂ * (Kc.Cpf * α₀ + α₁) +
      (K.B₃ + 4) * c) ≤ ε ∧ Kd.Cd' * ε ≤ K.a₁v

/-- **The numbers of the data can be met** (Core, (H1), (H3), `eq:chain-constants`): at every block
size `M_c` there is `b > 0` such that `ε₁, α₀, α₁ ≤ b` have the bounds of the chain. -/
theorem IsChainCentreNumbers.exists_isChainDataNumbers {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {P : PropagatorNumbers L K.R₂}
    {Kd : BackgroundFieldNumbers} {Kc : CriticalExpansionNumbers} {c₀ A c a : ℝ}
    (h : K.IsChainCentreNumbers hr hG P Kd Kc c₀ A c a) (eMc : ℕ) :
    ∃ b > 0, ∀ {ε₁ α₀ α₁ : ℝ}, ε₁ ≤ b → α₀ ≤ b → α₁ ≤ b →
      K.IsChainDataNumbers Kd Kc eMc A c ε₁ α₀ α₁ := by
  obtain ⟨α, hα, hsmall⟩ := h.exists_isSmall (L ^ eMc) K.M₁
  refine ⟨min c (min (K.εStar Kd eMc) α), lt_min h.c_pos (lt_min (K.εStar_pos Kd eMc) hα),
    fun h₁ h₂ h₃ ↦ ?_⟩
  simp only [le_min_iff] at h₁ h₂ h₃
  exact ⟨h₁.2.1, hsmall _ _ h₂.2.2 h₃.2.2, h.exists_ε h₁.1 h₂.1 h₃.1⟩

/-- **The joint choice of the numbers of the chain, small enough for its centres** (Core,
`prop:chain-real`, `sec:constants`), for a connected `G` and `L ≥ 3`: for all `c₀ > 0`, `A > 0` and
`t`, at all numbers `K` of `thm:minimiser` beyond thresholds there are numbers with
`IsChainCentreNumbers` and with `C'_d ≥ t`.  So `K` can be shared with other results which hold
beyond thresholds, as the numbers of a run
(`ZeroCouplingSetting.exists_eventually_chainRunConstants`). -/
theorem eventually_exists_isChainCentreNumbers [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 3 ≤ L) {c₀ A : ℝ} (hc₀ : 0 < c₀) (hA : 0 < A) (t : ℝ) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ (P : PropagatorNumbers L K.R₂) (Kd : BackgroundFieldNumbers)
      (Kc : CriticalExpansionNumbers) (c a : ℝ),
      K.IsChainCentreNumbers hr hG P Kd Kc c₀ A c a ∧ t ≤ Kd.Cd' := by
  obtain ⟨R₁, Kc, a, B₀, ha, -, h⟩ := eventually_isChainNumbers (G := G) hr hG hL
  filter_upwards [h c₀ hc₀] with K ⟨⟨P, hP⟩, hfix, c, hc, hK⟩
  obtain ⟨Cd', hCd'⟩ := hK 1 (max B₀ 0)
  obtain ⟨Kd, h₁, h₂, -, h₃⟩ :=
    BackgroundFieldNumbers.exists_le_Cd' le_rfl (le_max_right B₀ 0) one_pos (max Cd' t)
  obtain ⟨c₁, -, -, hN, h⟩ := (hCd' Kd h₁.le (h₂ ▸ le_max_left _ _) h₂.le
    ((le_max_left _ _).trans h₃) P hP c hc le_rfl).exists_le hA
  refine ⟨P, Kd, Kc, c₁, a, { hN with
    a_pos := ha
    hasExpansionFixedPoint := hfix P hP
    exists_ε := fun h₁ h₂ h₃ ↦ ?_ }, (le_max_right _ _).trans h₃⟩
  obtain ⟨ε, hε, hεa⟩ := h h₁ h₂ h₃ (mul_div_cancel₀ c₁ two_ne_zero).le le_rfl
  exact ⟨ε, le_of_eq_of_le (by ring) hε, hεa⟩

/-- **The numbers of the chain, small enough for its centres** (Core, `prop:chain-real`,
`sec:constants`, `eq:a-star`), for a connected `G` and `L ≥ 3`: for all `c₀ > 0`, `A > 0` and `t`
there are numbers at which `thm:minimiser` and the theorems of the chain hold, with `C'_d ≥ t`, a
radius `a > 0` with `HasExpansionFixedPoint`, and a number `c > 0` of the stages such that for all
`ε₁, α₀, α₁ ≤ c` there is an `ε` with
`A ((B₃ + B₆C_d(1 + B₆)²)ε₁ + α₀ + B₂(C_pf α₀ + α₁) + (B₃ + 4)c) ≤ ε` and `C'_dε ≤ a^v_1`.
It is the condition on `ε` of `Label.RChoice.ChainHyp.exists_chainConfig_eq`.

For a run, in which `K` has to satisfy other conditions, use
`eventually_exists_isChainCentreNumbers`; the numbers along the run are in
`Proof/ChainRunNumbers.lean`. -/
theorem exists_isChainNumbers_centre [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 3 ≤ L) {c₀ A : ℝ} (hc₀ : 0 < c₀) (hA : 0 < A) (t : ℝ) :
    ∃ (K : MinimiserConstants G r L) (P : PropagatorNumbers L K.R₂) (Kd : BackgroundFieldNumbers)
      (Kc : CriticalExpansionNumbers) (c a : ℝ), K.IsMinimalOrbit hr hG ∧
      K.IsChainNumbers hr hG P Kd Kc c₀ c ∧ 0 < a ∧ HasExpansionFixedPoint K hr hG P Kc a ∧
      t ≤ Kd.Cd' ∧ ∀ {ε₁ α₀ α₁ : ℝ}, ε₁ ≤ c → α₀ ≤ c → α₁ ≤ c →
        ∃ ε, A * ((K.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ + Kc.B₂ * (Kc.Cpf * α₀ + α₁) +
          (K.B₃ + 4) * c) ≤ ε ∧ Kd.Cd' * ε ≤ K.a₁v := by
  have := orbitRegime_neBot (G := G) hr hG hL
  obtain ⟨K, ⟨P, Kd, Kc, c, a, h, ht⟩, hK⟩ := ((eventually_exists_isChainCentreNumbers hr hG hL
    hc₀ hA t).and eventually_isMinimalOrbit).exists
  exact ⟨K, P, Kd, Kc, c, a, hK, h.toIsChainNumbers, h.a_pos, h.hasExpansionFixedPoint, ht,
    h.exists_ε⟩

end MinimiserConstants

end CoreLean.WilsonLoop
