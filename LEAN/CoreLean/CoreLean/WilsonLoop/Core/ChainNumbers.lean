module

public import CoreLean.WilsonLoop.Core.ExpansionMoveSmall
public import CoreLean.WilsonLoop.Core.LabelDataAtNewBackground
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

**There is no circle through `C'_d`.**  In the later conditions of the chain `C'_d` occurs only
through `ε_⋆ = a^v_1 R₂ M₁ / (40 M_c C'_d)`, in upper bounds of the constant `ε₁` of the data
(`Label.RChoice.ChainHyp.ε₁_le`) and of `a_⋆` (`eq:a-star`), which are chosen after it.  The number
`a_⋆` is bounded from above only; what has to be small against it are thresholds of the couplings.
The conditions of the stages (`MinimiserConstants.IsStageNumbers`), with `2a_⋆ ≤ c₁`, do not contain
`C'_d`.

## References

* Core, `prop:chain-real`, `thm:minimiser`, `thm:background-field`, `lem:critical-expansion`,
  `eq:critical-expansion-smallness`, `lem:stage-coordinates`, `lem:label-data-background`,
  `lem:two-minimisers`, `eq:a-star`, `sec:constants`.
-/

@[expose] public section

open Filter

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

namespace CriticalExpansionNumbers

/-- **`eq:critical-expansion-smallness` can be met** (Core): for `a₅`, `c'₄`, `c₅ > 0` and all block
sizes `M_c` and `M₁` it holds for all `α₀` and `α₁` up to a positive number. -/
theorem exists_isSmall {K : CriticalExpansionNumbers} (ha₅ : 0 < K.a₅) (hc₄' : 0 < K.c₄')
    (hc₅ : 0 < K.c₅) (hCpf : 0 ≤ K.Cpf) (hB₂ : 0 ≤ K.B₂) (hL : 0 < L) (Mc M₁ : ℕ) :
    ∃ α > 0, ∀ α₀ α₁ : ℝ, α₀ ≤ α → α₁ ≤ α → K.IsSmall L Mc M₁ α₀ α₁ := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  refine ⟨min (min (K.a₅ / (Mc + 1)) (((L : ℝ) ^ 2)⁻¹ * K.c₄'))
    (min (K.c₅ / ((M₁ + 1) * K.Cpf + 1)) (K.a₅ / (K.B₂ * (K.Cpf + 1) + 1))), by positivity,
    fun α₀ α₁ h₀ h₁ ↦ ?_⟩
  set α := min (min (K.a₅ / (Mc + 1)) (((L : ℝ) ^ 2)⁻¹ * K.c₄'))
    (min (K.c₅ / ((M₁ + 1) * K.Cpf + 1)) (K.a₅ / (K.B₂ * (K.Cpf + 1) + 1)))
  have hα₀ : 0 < α := by positivity
  have h₂ : α ≤ K.a₅ / (Mc + 1) := (min_le_left _ _).trans (min_le_left _ _)
  have h₃ : α ≤ K.c₅ / ((M₁ + 1) * K.Cpf + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : α ≤ K.a₅ / (K.B₂ * (K.Cpf + 1) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h₂ h₃ h₄
  refine ⟨?_, h₀.trans ((min_le_left _ _).trans (min_le_right _ _)), ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ Mc + 1)]
  · linarith [mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (M₁ + 1) * K.Cpf)]
  · have := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₀ hCpf) h₁) hB₂
    linarith

end CriticalExpansionNumbers

namespace MinimiserConstants

/-- A smaller number is a number for the data of the label at a real pair as well. -/
theorem IsLabelPairConstant.mono {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {c c' : ℝ} (h : K.IsLabelPairConstant hr hG c) (hc : c' ≤ c) :
    K.IsLabelPairConstant hr hG c' where
  le_radius := hc.trans h.le_radius
  pairLabelData_eq 𝔫 hS _ _ _ _ hX hL _ hZ hreg hB :=
    h.pairLabelData_eq 𝔫 hS hX hL hZ (fun m hm ↦ (hreg m hm).mono hc)
      fun m hm ↦ (hB m hm).trans (by linarith)

/-- **The numbers of the chain at the new background** (Core, `prop:chain-real`): at the numbers `K`
of `thm:minimiser`, `P` of `thm:propagators`, `Kd` of `thm:background-field` and `Kc` of
`lem:critical-expansion` the theorems which the chain uses hold.  Here `c₀` is a bound of
`B₃ a^v_1`, and with it of `B₃ε` for every constant `ε ≤ a^v_1` of regular data, and `c` is a
number for `lem:stage-coordinates` and `lem:label-data-background`.  That `thm:minimiser` holds at
`K` (`MinimiserConstants.IsMinimalOrbit`) is a part of the setting of the tests
(`HistoryTests.MinimiserSetting`) and not repeated.  Such numbers exist
(`MinimiserConstants.eventually_isChainNumbers`). -/
structure IsChainNumbers (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (P : PropagatorNumbers L K.R₂) (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
    (c₀ c : ℝ) : Prop where
  /-- `thm:background-field` holds on the supports. -/
  hasSupportBackgroundField : HasSupportBackgroundField K hr hG P Kd
  /-- `lem:critical-expansion` holds. -/
  hasCriticalExpansion : HasCriticalExpansion K hr hG P Kc
  /-- `c'₄ ≤ c₂` (`prop:relative-average-order`). -/
  c₄'_le : Kc.c₄' ≤ regAvgSmallConst G r L
  /-- The numbers of the expansion are small enough for the gauged move. -/
  isMoveSmall : Kc.IsMoveSmall G L
  /-- `B₃ a^v_1 ≤ c₀`. -/
  B₃_mul_a₁v_le : K.B₃ * K.a₁v ≤ c₀
  /-- `c` is a number of `eq:preparatory-field`. -/
  isStageFieldConstant : K.IsStageFieldConstant hr hG c
  /-- `c` is a number for the data of the label at a real pair. -/
  isLabelPairConstant : K.IsLabelPairConstant hr hG c

/-- **The joint choice of the numbers of the chain** (Core, `prop:chain-real`, `sec:constants`), for
a connected `G` and `L ≥ 3`.  There are a range `R₁`, numbers `Kc` of `lem:critical-expansion`, for
which `eq:critical-expansion-smallness` can be met at all block sizes, and a number `B₀`, which
depend on `G`, `r` and `L` only.  For every `c₀ > 0` and the numbers `K` of `thm:minimiser` beyond
thresholds there is `c₁ > 0`, and `MinimiserConstants.IsChainNumbers` holds with every `c ≤ c₁`, at
all numbers `Kd` of `thm:background-field` with bounded `C_d`, with `B₀ ≤ B₆ ≤ B` and with a large
enough `C'_d`, and at all ranges `P.R₁ ≥ R₁` of `thm:propagators`; there are such ranges.  See the
implementation notes for the order of the choices. -/
theorem eventually_isChainNumbers [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 3 ≤ L) :
    ∃ (R₁ : ℕ) (Kc : CriticalExpansionNumbers) (B₀ : ℝ),
      (∀ Mc M₁ : ℕ, ∃ α > 0, ∀ α₀ α₁ : ℝ, α₀ ≤ α → α₁ ≤ α → Kc.IsSmall L Mc M₁ α₀ α₁) ∧
      ∀ c₀ > 0, ∀ᶠ K in orbitRegime L hr hG,
        (∃ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁) ∧
        ∃ c₁ > 0, ∀ Cd B : ℝ, ∃ Cd' : ℝ, ∀ Kd : BackgroundFieldNumbers,
          Kd.Cd ≤ Cd → B₀ ≤ Kd.B₆ → Kd.B₆ ≤ B → Cd' ≤ Kd.Cd' →
          ∀ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁ → ∀ c ≤ c₁,
            K.IsChainNumbers hr hG P Kd Kc c₀ c := by
  obtain ⟨T, R₁, Kc, ha₅, hc₄', hc₄'le, hc₅, hCpf, hB₂, hmove, hexp⟩ :=
    exists_hasCriticalExpansion_isMoveSmall hr hG hL
  obtain ⟨B₀, hbg⟩ := eventually_hasSupportBackgroundField hr hG hL
  refine ⟨R₁, Kc, B₀, CriticalExpansionNumbers.exists_isSmall ha₅ hc₄' hc₅
    (zero_le_one.trans hCpf) hB₂ (by omega), fun c₀ hc₀ ↦ ?_⟩
  filter_upwards [hbg, eventually_holds T,
    eventually_holds ⟨0, 0, fun _ _ ↦ 2 * c₀, fun _ _ ↦ by positivity⟩] with K hK hT hK₀
  obtain ⟨c₁, hc₁, hstage, hlabel⟩ := K.exists_isLabelPairConstant hr hG (by omega)
  refine ⟨(hexp K hT).1, c₁, hc₁, fun Cd B ↦ (hK Cd B).imp fun _ h Kd h₁ h₂ h₃ h₄ P hP c hc ↦ ?_⟩
  exact {
    hasSupportBackgroundField := h Kd h₁ h₂ h₃ h₄ P
    hasCriticalExpansion := (hexp K hT).2 P hP
    c₄'_le := hc₄'le
    isMoveSmall := hmove
    B₃_mul_a₁v_le := by linarith [K.two_mul_B₃_mul_a₁v_le, hK₀.a₀v_le]
    isStageFieldConstant := hstage.mono hc
    isLabelPairConstant := hlabel.mono hc }

/-- **The numbers of the chain exist** (Core, `prop:chain-real`): for a connected `G`, `L ≥ 3` and
every `c₀ > 0` there are numbers at which `thm:minimiser` and all the theorems of
`MinimiserConstants.IsChainNumbers` hold, with a positive number `c`.  Where the numbers are shared
with other results, use `MinimiserConstants.eventually_isChainNumbers`.

**What this shows.**  The conditions on the numbers can be met together.  The setting of
`thm:minimiser` for the tests then holds for every large block size `M_c`
(`MinimiserConstants.IsMinimalOrbit.minimiserSetting`), and there are constants `ε₁` and `α₀`, `α₁`
as (H1) and (H3) ask (`MinimiserConstants.εStar_pos`, `CriticalExpansionNumbers.exists_isSmall`).
That there are fields with the hypotheses of the chain (`Label.RChoice.ChainHyp`) is not shown. -/
theorem exists_isChainNumbers [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 3 ≤ L) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (K : MinimiserConstants G r L) (P : PropagatorNumbers L K.R₂) (Kd : BackgroundFieldNumbers)
      (Kc : CriticalExpansionNumbers), K.IsMinimalOrbit hr hG ∧
      ∃ c > 0, K.IsChainNumbers hr hG P Kd Kc c₀ c := by
  obtain ⟨R₁, Kc, B₀, -, h⟩ := eventually_isChainNumbers (G := G) hr hG hL
  have := orbitRegime_neBot hr hG hL
  obtain ⟨K, ⟨⟨P, hP⟩, c, hc, hK⟩, hKo⟩ := ((h c₀ hc₀).and eventually_isMinimalOrbit).exists
  obtain ⟨Cd', hCd'⟩ := hK 1 (max B₀ 0)
  obtain ⟨Kd, h₁, h₂, -, h₃⟩ :=
    BackgroundFieldNumbers.exists_le_Cd' le_rfl (le_max_right B₀ 0) one_pos Cd'
  exact ⟨K, P, Kd, Kc, hKo, c, hc,
    hCd' Kd h₁.le (h₂ ▸ le_max_left _ _) h₂.le h₃ P hP c le_rfl⟩

end MinimiserConstants

end CoreLean.WilsonLoop
