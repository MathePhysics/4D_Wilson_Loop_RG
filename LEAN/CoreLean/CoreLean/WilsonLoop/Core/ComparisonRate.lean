module

public import CoreLean.WilsonLoop.Core.BackgroundFieldRate
public import CoreLean.WilsonLoop.Core.ComparisonNumbers

/-!
# One constant `B₆` and one rate for the background field and the comparison —
`thm:background-field`, `prop:comparison`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) has one constant `B₆` and one rate `δ₂`: those
of `thm:background-field`(iv), with the rate "made smaller if necessary".  Its proof of
`prop:comparison` integrates the derivative bounds of `thm:background-field`(iv) along the segment
from `0` to `B`, so that the constant of `eq:comparison` is `2B₆` and its rate is that `δ₂`.  Here
`prop:comparison` is proved from upstream's comparison theorem (`Core/MinimiserComparison.lean`),
which constructs a background field of its own, with a constant and a rate of its own.  This file
ties them: the numbers `Kd` of `thm:background-field` with the constant raised to
`max(B₆, B_c)` and the rate lowered to `min(δ₂, δ_c)` are numbers of the theorem
(`IsTorusBackgroundField.withB₆δ₂`), and the proposition holds at their constant and their rate
for all numbers of `thm:minimiser` (`exists_comparesAt_B₆_δ₂_eq`, `Core/ComparisonNumbers.lean`).

## Main statements

* `CoreLean.WilsonLoop.BackgroundFieldNumbers.IsTorusBackgroundField.exists_comparesAt`,
  `CoreLean.WilsonLoop.exists_isTorusBackgroundField_comparesAt`: one constant `B₆` and one rate
  for `thm:background-field` and `prop:comparison`.

## Implementation notes

* **The constant.**  The constants of the two results bound from above, so the common constant is
  the larger of the two; the constant of upstream's comparison contains the term `48e^{4δ₂}` of the
  diagonal band of the form, which the Core counts in its `B₆` (the last remark of
  `prop:comparison`).

## References

* Core, `thm:background-field`(iv), `prop:comparison` and its proof.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open WilsonLoop (ComparisonConstants)

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hG : G.LieInput} {L : ℕ}

/-! ### One rate for the background field and the comparison -/

/-- **One constant `B₆` and one rate for `thm:background-field` and `prop:comparison`** (Core,
`thm:background-field`, "with a smaller `δ₂` if necessary", and the proof of `prop:comparison`,
whose constant `2B₆` and rate are those of `thm:background-field`(iv)): if the theorem holds on the
torus with the numbers `Kd` (`IsTorusBackgroundField`), then for a constant `B ≥ B₆` and a rate
`δ ∈ (0, δ₂]` it holds with the numbers `Kd` with the constant `B` and the rate `δ`
(`BackgroundFieldNumbers.withB₆δ₂`), and there are numbers `Q` with the constant `B` and the rate
`δ` at which the proposition holds at the block size `M₁` and the width `R₂` of all numbers `K` of
`thm:minimiser`.  The constant is `max(B₆, B_c)` and the rate `min(δ₂, δ_c)`
(`exists_comparesAt_B₆_δ₂_eq`); the theorem with the rate `δ` and the constant `B₆` holds as well
(`IsTorusBackgroundField.mono_δ₂`). -/
theorem BackgroundFieldNumbers.IsTorusBackgroundField.exists_comparesAt [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) {βb : ℝ} {Kd : BackgroundFieldNumbers} {Mc : ℕ}
    (hKd : Kd.IsTorusBackgroundField hG L βb Mc) :
    ∃ (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ), Kd.B₆ ≤ B ∧ δ ≤ Kd.δ₂ ∧
      (Kd.withB₆δ₂ B δ hB hδ).IsTorusBackgroundField hG L βb Mc ∧
      ∃ Q : ComparisonConstants, Q.B₆ = B ∧ Q.δ₂ = δ ∧
        ∀ K : MinimiserConstants G r L, Q.ComparesAt hG hr L K.eM₁ K.R₂ := by
  obtain ⟨Bc, -, δc, hδc, h⟩ := exists_comparesAt_B₆_δ₂_eq L hr hG
  have hδ : 0 < min Kd.δ₂ δc := lt_min Kd.δ₂_pos hδc
  exact ⟨max Kd.B₆ Bc, min Kd.δ₂ δc, Kd.B₆_nonneg.trans (le_max_left _ _), hδ, le_max_left _ _,
    min_le_left _ _, hKd.withB₆δ₂ (le_max_left _ _) hδ (min_le_left _ _),
    h _ _ (le_max_right _ _) hδ (min_le_right _ _)⟩

/-- **The background field and the comparison with one constant `B₆` and one rate** (Core,
`thm:background-field`(i)–(iv) and `prop:comparison`, with the Core's single constant `B₆` and
single rate `δ₂`): for a connected group, `β_d ∈ (0, 1)` and `δ_max > 0` there are numbers `Kd` of
`thm:background-field` with the rate `δ₂ ≤ δ_max` and a block size `M_c` for which the theorem
holds on the torus (`IsTorusBackgroundField`), and numbers `Q` of `prop:comparison` with the same
constant `B₆` and the same rate `δ₂` at which the proposition holds at the block size `M₁` and the
width `R₂` of all numbers `K` of `thm:minimiser`.  The proof takes the rate of `Kd` below that of
the comparison (`MinimiserConstants.exists_isBackgroundFieldOn` with the bound
`min(δ_max, δ_c)`), raises the constant of `Kd` to `max(B₆, B_c)`
(`IsTorusBackgroundField.withB₆δ₂`), and changes those of the comparison to them
(`exists_comparesAt_B₆_δ₂_eq`). -/
theorem exists_isTorusBackgroundField_comparesAt [ConnectedSpace G.carrier]
    (L : ℕ) (hr : G.IsLogRadius r) (hG : G.LieInput) {βd δMax : ℝ} (hβd : 0 < βd) (hβd' : βd < 1)
    (hδMax : 0 < δMax) :
    ∃ (Kd : BackgroundFieldNumbers) (Mc : ℕ), Kd.δ₂ ≤ δMax ∧
      Kd.IsTorusBackgroundField hG L ((1 + βd) / 2) Mc ∧
      ∃ Q : ComparisonConstants, Q.B₆ = Kd.B₆ ∧ Q.δ₂ = Kd.δ₂ ∧
        ∀ K : MinimiserConstants G r L, Q.ComparesAt hG hr L K.eM₁ K.R₂ := by
  obtain ⟨Bc, -, δc, hδc, h⟩ := exists_comparesAt_B₆_δ₂_eq L hr hG
  obtain ⟨Kd, Mc, hδ, hKd⟩ := MinimiserConstants.exists_isBackgroundFieldOn hG L hβd hβd'
    (lt_min hδMax hδc)
  exact ⟨Kd.withB₆δ₂ (max Kd.B₆ Bc) Kd.δ₂ (Kd.B₆_nonneg.trans (le_max_left _ _)) Kd.δ₂_pos, Mc,
    hδ.trans (min_le_left _ _), hKd.withB₆δ₂ (le_max_left _ _) Kd.δ₂_pos le_rfl,
    h _ _ (le_max_right _ _) Kd.δ₂_pos (hδ.trans (min_le_right _ _))⟩

end WilsonLoop

end CoreLean
