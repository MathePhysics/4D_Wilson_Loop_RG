module

public import CoreLean.WilsonLoop.Core.ExpansionMoveSmall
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
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageSetting`: the numbers of the operation as the chain
  uses them, a part of the hypotheses `MinimiserConstants.IsStageNumbers` of
  `lem:stage-coordinates`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.eventually_isChainNumbers`: the joint choice, for all
  numbers of `thm:minimiser` beyond thresholds.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_isChainNumbers`: such numbers exist.

## Implementation notes

**The order of the choices** is that of the Core.  `sec:constants` chooses the numbers of these
theorems in its second stage, in the order of the text and depending on `L` and `G` only: `R₁`
(`cor:propagators`), `c₅` and `B₂` (`thm:landau-gauge`), `R₂`, `a^v_0`, `a^v_1`, `B₃`
(`thm:minimiser`), `a₅` (`thm:critical`), `C_d`, `C'_d`, `B₆` (`thm:background-field`), then `M_c`,
and `a_8` of `lem:stage-coordinates`.  Here
* the range `R₁`, the numbers of `lem:critical-expansion` and the lower bound `B₀` of `B₆` come
  first;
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
  /-- `thm:background-field` holds on the supports. -/
  hasSupportBackgroundField : HasSupportBackgroundField K hr hG P Kd
  /-- `B₃ a^v_1 ≤ c₀`. -/
  B₃_mul_a₁v_le : K.B₃ * K.a₁v ≤ c₀
  /-- `c > 0`. -/
  c_pos : 0 < c
  /-- `c` is a number of `eq:preparatory-field`. -/
  isStageFieldConstant : K.IsStageFieldConstant hr hG c
  /-- `c` is a number for the data of the label at a real pair. -/
  isLabelPairConstant : K.IsLabelPairConstant hr hG c

/-- **The numbers of the operation `𝐑` of the order `n` as the chain at the new background uses
them** (Core, `lem:label-data-background`, `lem:stage-coordinates`(ii)), at all stages
`j = h + m < n`, for a number `c` (`MinimiserConstants.IsStageFieldConstant`): the setting of
`thm:minimiser` with the mean transports, `0 < κ_s ≤ 1/4`, `2 a_⋆ ≤ c`, and `δ'_j ≤ c` at the
stages.  These are the hypotheses `MinimiserConstants.IsStageNumbers` of the change of variables of
`lem:stage-coordinates` without `δ'_j ≤ a_8/(5π)` and `g_j > 0`
(`MinimiserConstants.IsStageNumbers.isStageSetting`). -/
structure IsStageSetting (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (eMc : ℕ) (c : ℝ) {C : CubeSystem} (𝔫 : StageNumbers C G) (P : ROperationParams) (n : ℕ) :
    Prop where
  /-- The setting of `thm:minimiser`. -/
  minimiserSetting : 𝔫.MinimiserSetting K hr hG eMc
  /-- The tests use the mean transports. -/
  usesMeanTransports : 𝔫.UsesMeanTransports
  /-- `κ_s > 0`. -/
  κs_pos : 0 < 𝔫.κs
  /-- `κ_s ≤ 1/4`. -/
  κs_le : 𝔫.κs ≤ 1 / 4
  /-- `2 a_⋆ ≤ c`. -/
  two_mul_aStar_le : 2 * P.aStar ≤ c
  /-- `δ'_j ≤ c` at every stage. -/
  δ'_le : ∀ {m : ℕ}, P.oldOrder n + m < n → P.δ' (P.oldOrder n + m) ≤ c

/-- The numbers of `lem:stage-coordinates` are numbers of the operation for the chain. -/
theorem IsStageNumbers.isStageSetting {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} {c : ℝ} {C : CubeSystem} {𝔫 : StageNumbers C G}
    {P : ROperationParams} {n : ℕ} (h : K.IsStageNumbers hr hG eMc c 𝔫 P n) :
    K.IsStageSetting hr hG eMc c 𝔫 P n where
  minimiserSetting := h.minimiserSetting
  usesMeanTransports := h.usesMeanTransports
  κs_pos := h.κs_pos
  κs_le := h.κs_le
  two_mul_aStar_le := h.two_mul_aStar_le
  δ'_le := h.δ'_le

/-- **The joint choice of the numbers of the chain** (Core, `prop:chain-real`, `sec:constants`), for
a connected `G` and `L ≥ 3`.  There are a range `R₁`, numbers `Kc` of `lem:critical-expansion`, for
which `eq:critical-expansion-smallness` can be met at all block sizes, and a number `B₀`, which
depend on `G`, `r` and `L` only.  For every `c₀ > 0` and the numbers `K` of `thm:minimiser` beyond
thresholds there is `c₁ > 0`, and `MinimiserConstants.IsChainNumbers` holds with every positive
`c ≤ c₁`, at all numbers `Kd` of `thm:background-field` with bounded `C_d`, with `B₀ ≤ B₆ ≤ B` and
with a large enough `C'_d`, and at all ranges `P.R₁ ≥ R₁` of `thm:propagators`; there are such
ranges.  See the implementation notes for the order of the choices.

That the smallness can be met follows from `MinimiserConstants.IsChainNumbers` as well
(`MinimiserConstants.IsExpansionNumbers.exists_isSmall`).  Here it is a statement on `Kc`, before
`c₀` and `K` are chosen. -/
theorem eventually_isChainNumbers [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 3 ≤ L) :
    ∃ (R₁ : ℕ) (Kc : CriticalExpansionNumbers) (B₀ : ℝ),
      (∀ Mc M₁ : ℕ, ∃ α > 0, ∀ α₀ α₁ : ℝ, α₀ ≤ α → α₁ ≤ α → Kc.IsSmall L Mc M₁ α₀ α₁) ∧
      ∀ c₀ > 0, ∀ᶠ K in orbitRegime L hr hG,
        (∃ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁) ∧
        ∃ c₁ > 0, ∀ Cd B : ℝ, ∃ Cd' : ℝ, ∀ Kd : BackgroundFieldNumbers,
          Kd.Cd ≤ Cd → B₀ ≤ Kd.B₆ → Kd.B₆ ≤ B → Cd' ≤ Kd.Cd' →
          ∀ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁ → ∀ c, 0 < c → c ≤ c₁ →
            K.IsChainNumbers hr hG P Kd Kc c₀ c := by
  obtain ⟨T, R₁, Kc, ha₅, hc₄', hc₄'le, hc₅, hCpf, hB₂, hmove, hexp⟩ :=
    exists_hasCriticalExpansion_isMoveSmall hr hG hL
  obtain ⟨B₀, hbg⟩ := eventually_hasSupportBackgroundField hr hG hL
  have hpos : Kc.IsPos :=
    { a₅_pos := ha₅, c₄'_pos := hc₄', c₅_pos := hc₅, one_le_Cpf := hCpf, B₂_nonneg := hB₂ }
  refine ⟨R₁, Kc, B₀, CriticalExpansionNumbers.exists_isSmall hpos (by omega), fun c₀ hc₀ ↦ ?_⟩
  filter_upwards [hbg, eventually_holds T,
    eventually_holds ⟨0, 0, fun _ _ ↦ 2 * c₀, fun _ _ ↦ by positivity⟩] with K hK hT hK₀
  obtain ⟨c₁, hc₁, hstage, hlabel⟩ := K.exists_isLabelPairConstant hr hG (by omega)
  refine ⟨(hexp K hT).1, c₁, hc₁, fun Cd B ↦ (hK Cd B).imp fun _ h Kd h₁ h₂ h₃ h₄ P hP c hcp hc ↦
    ?_⟩
  exact {
    hasSupportBackgroundField := h Kd h₁ h₂ h₃ h₄ P
    isPos := hpos
    hasCriticalExpansion := (hexp K hT).2 P hP
    c₄'_le := hc₄'le
    isMoveSmall := hmove
    B₃_mul_a₁v_le := by linarith [K.two_mul_B₃_mul_a₁v_le, hK₀.a₀v_le]
    c_pos := hcp
    isStageFieldConstant := hstage.mono hc
    isLabelPairConstant := hlabel.mono hc }

/-- **The numbers of the chain exist** (Core, `prop:chain-real`): for a connected `G`, `L ≥ 3` and
every `c₀ > 0` there are numbers at which `thm:minimiser` and all the theorems of
`MinimiserConstants.IsChainNumbers` hold, with the signs without which these theorems would be
empty.  Where the numbers are shared
with other results, use `MinimiserConstants.eventually_isChainNumbers`.

**What this shows.**  The conditions on the numbers can be met together.  The setting of
`thm:minimiser` for the tests then holds for every large block size `M_c`
(`MinimiserConstants.IsMinimalOrbit.minimiserSetting`), and there are constants `ε₁` and `α₀`, `α₁`
as (H1) and (H3) ask (`MinimiserConstants.εStar_pos`,
`MinimiserConstants.IsExpansionNumbers.exists_isSmall`).
That there are fields with the hypotheses of the chain (`Label.RChoice.ChainHyp`) is not shown. -/
theorem exists_isChainNumbers [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 3 ≤ L) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (K : MinimiserConstants G r L) (P : PropagatorNumbers L K.R₂) (Kd : BackgroundFieldNumbers)
      (Kc : CriticalExpansionNumbers) (c : ℝ), K.IsMinimalOrbit hr hG ∧
      K.IsChainNumbers hr hG P Kd Kc c₀ c := by
  obtain ⟨R₁, Kc, B₀, -, h⟩ := eventually_isChainNumbers (G := G) hr hG hL
  have := orbitRegime_neBot hr hG hL
  obtain ⟨K, ⟨⟨P, hP⟩, c, hc, hK⟩, hKo⟩ := ((h c₀ hc₀).and eventually_isMinimalOrbit).exists
  obtain ⟨Cd', hCd'⟩ := hK 1 (max B₀ 0)
  obtain ⟨Kd, h₁, h₂, -, h₃⟩ :=
    BackgroundFieldNumbers.exists_le_Cd' le_rfl (le_max_right B₀ 0) one_pos Cd'
  exact ⟨K, P, Kd, Kc, c, hKo,
    hCd' Kd h₁.le (h₂ ▸ le_max_left _ _) h₂.le h₃ P hP c hc le_rfl⟩

end MinimiserConstants

end CoreLean.WilsonLoop
