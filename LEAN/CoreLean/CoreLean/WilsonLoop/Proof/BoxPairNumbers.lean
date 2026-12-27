module

public import CoreLean.WilsonLoop.Core.BoxPairNear
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiserExists
public import CoreLean.WilsonLoop.Proof.RunNumbers

/-!
# The numbers of the box at a pair

`prop:box-pair` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`HasSupportMovedMinimiser.exists_boxPairProperty`) is about numbers `K` of `thm:minimiser`, numbers
`Kd` at which `lem:support-moved-minimiser` holds, a block size `M_c`, and numbers
of `prop:free-data` and `prop:box-general`.  Each of these hypotheses holds at some numbers.  Here
they hold at the same numbers, so the proposition holds without them.

The Core has one tuple of numbers `Kd` for the chain, `prop:box-general` and `prop:box-pair`.  So
the main theorem is about all `Kd` in a range, and all the numbers of the box.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_boxPairNumbers`: the hypotheses on `K`
  and `M_c` hold together in the regime of `thm:minimiser`, for every large block size `M_c`.
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_isBoxPairConstants`:
  **`prop:box-pair`** in this regime, for all `Kd` with a large `B₆` and then a large `C'_d`, all
  large block sizes and all numbers of the box.
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_boxPairProperty`: so there are numbers
  for which it holds.

## References

* Core, `prop:box-pair`, `lem:support-moved-minimiser`, `thm:minimiser`, `prop:free-data`,
  `prop:box-general`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {L : ℕ} {r : ℝ}

/-- **The hypotheses of `prop:box-pair` on `K` and `M_c` hold together** (Core): for the numbers `K`
of `thm:minimiser` beyond thresholds, the conclusion of that theorem holds, and for every large
block size `M_c` there are numbers of `prop:free-data` and `prop:box-general`. -/
theorem eventually_exists_boxPairNumbers (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, K.IsMinimalOrbit hr hG ∧ ∀ᶠ eMc in atTop,
      L * K.R₂ * K.M₁ ≤ L ^ eMc ∧ Nonempty (K.BoxConstants hr hG eMc) := by
  filter_upwards [eventually_isMinimalOrbit, eventually_nonempty_boxConstants hL] with K h₁ h₂
  exact ⟨h₁, (K.eventually_le_blockSize _).and h₂⟩

/-- **`prop:box-pair` in the regime of `thm:minimiser`** (Core, the box at a pair): there is a
constant `B₀` such that for the numbers `K` of `thm:minimiser` beyond thresholds and all `Kd` with
bounded `C_d` and `B₀ ≤ B₆ ≤ B` and with a large enough `C'_d`, the numbers at which
`lem:support-moved-minimiser` holds (`eventually_hasSupportMovedMinimiser`), the conclusion of
`prop:box-pair` holds for every block size `M_c ≥ L R₂ M₁` and all numbers `b` of the box, with
constants `c₁₀'`, `c₁₄` and `C₂₄`
(`HasSupportMovedMinimiser.exists_boxPairProperty`, which explains the conditions). -/
theorem eventually_exists_isBoxPairConstants (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL : 28 ≤ L) :
    ∃ B₀ : ℝ, ∀ᶠ K in orbitRegime L hr hG, ∀ Cd B : ℝ, ∃ c : ℝ,
      ∀ Kd : BackgroundFieldNumbers, Kd.Cd ≤ Cd → B₀ ≤ Kd.B₆ → Kd.B₆ ≤ B → c ≤ Kd.Cd' →
        HasSupportMovedMinimiser K hr hG Kd ∧
          ∀ eMc : ℕ, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ b : K.BoxConstants hr hG eMc,
            ∃ c₁₀' c₁₄ C₂₄ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ b.c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧
              K.IsBoxPairConstants hr hG Kd eMc b.c₉ b.B₈ c₁₀' c₁₄ C₂₄ := by
  obtain ⟨B₀, h⟩ := eventually_hasSupportMovedMinimiser (G := G) hr hG (L := L) (by omega)
  refine ⟨B₀, ?_⟩
  filter_upwards [h, eventually_exists_boxPairNumbers hr hG hL] with K h ⟨hK, _⟩ Cd B
  refine (h Cd B).imp fun c hc Kd h₁ h₂ h₃ h₄ ↦ ⟨hc Kd h₁ h₂ h₃ h₄, fun eMc hMc b ↦ ?_⟩
  exact (hc Kd h₁ h₂ h₃ h₄).exists_boxPairProperty hL hK hMc b.isFreeDataConstants
    b.isBoxGeneralConstants

/-- **There are numbers for which `prop:box-pair` holds** (Core): for the numbers `K` of
`thm:minimiser` beyond thresholds there are numbers `Kd` of `lem:support-moved-minimiser`, and for
every large block size `M_c` there are numbers `b` of the box, such that the conclusion of
`prop:box-pair` holds.  Where `Kd` is shared with other results, use
`eventually_exists_isBoxPairConstants`. -/
theorem eventually_exists_boxPairProperty (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ Kd : BackgroundFieldNumbers,
      HasSupportMovedMinimiser K hr hG Kd ∧ ∀ᶠ eMc in atTop, ∃ (b : K.BoxConstants hr hG eMc)
        (c₁₀' c₁₄ C₂₄ : ℝ), 0 < c₁₀' ∧ c₁₀' ≤ b.c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧
          K.IsBoxPairConstants hr hG Kd eMc b.c₉ b.B₈ c₁₀' c₁₄ C₂₄ := by
  obtain ⟨B₀, h⟩ := eventually_exists_isBoxPairConstants hr hG hL
  filter_upwards [h, eventually_exists_boxPairNumbers hr hG hL] with K h ⟨_, hb⟩
  obtain ⟨c, hc⟩ := h 1 (max B₀ 0)
  obtain ⟨Kd, h₁, h₂, -, h₃⟩ :=
    BackgroundFieldNumbers.exists_le_Cd' le_rfl (le_max_right B₀ 0) one_pos c
  obtain ⟨hS, hc⟩ := hc Kd h₁.le (h₂ ▸ le_max_left _ _) h₂.le h₃
  exact ⟨Kd, hS, hb.mono fun eMc ⟨hMc, ⟨b⟩⟩ ↦ ⟨b, hc eMc hMc b⟩⟩

end CoreLean.WilsonLoop.MinimiserConstants
