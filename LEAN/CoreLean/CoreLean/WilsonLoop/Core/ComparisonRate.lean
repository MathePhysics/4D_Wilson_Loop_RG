module

public import CoreLean.WilsonLoop.Core.BackgroundFieldRate
public import CoreLean.WilsonLoop.Core.ComparisonNumbers

/-!
# One rate for the background field and the comparison — `thm:background-field`, `prop:comparison`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) has one rate `δ₂`: that of
`thm:background-field`(iv), "made smaller if necessary".  Its proof of `prop:comparison` integrates
the derivative bounds of `thm:background-field`(iv) along the segment from `0` to `B`, so that the
rate of `eq:comparison` is that `δ₂`.  Here `prop:comparison` is proved from upstream's comparison
theorem (`Core/MinimiserComparison.lean`), which constructs a background field of its own, with a
rate of its own.  This file ties the two rates: the numbers `Kd` of `thm:background-field` with the
rate lowered to `min(δ₂, δ_c)` are numbers of the theorem (`IsTorusBackgroundField.mono_δ₂`), and
the proposition holds at their rate for all numbers of `thm:minimiser` (`exists_comparesAt_δ₂_eq`,
`Core/ComparisonNumbers.lean`).

## Main statements

* `CoreLean.WilsonLoop.BackgroundFieldNumbers.IsTorusBackgroundField.exists_comparesAt`,
  `CoreLean.WilsonLoop.exists_isTorusBackgroundField_comparesAt`: one rate for
  `thm:background-field` and `prop:comparison`.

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
  (hG : G.LieInput) {L : ℕ}

/-! ### One rate for the background field and the comparison -/

variable {hG} in
/-- **One rate for `thm:background-field` and `prop:comparison`** (Core, `thm:background-field`,
"with a smaller `δ₂` if necessary", and the proof of `prop:comparison`, whose rate is that of
`thm:background-field`(iv)): if the theorem holds on the torus with the numbers `Kd`
(`IsTorusBackgroundField`), then for a rate `δ ∈ (0, δ₂]` it holds with the numbers `Kd` with the
rate `δ` (`BackgroundFieldNumbers.withδ₂`), and there are numbers `Q` with the rate `δ` at which
the proposition holds at the block size `M₁` and the width `R₂` of all numbers `K` of
`thm:minimiser`.  The rate is `min(δ₂, δ_c)` (`exists_comparesAt_δ₂_eq`). -/
theorem BackgroundFieldNumbers.IsTorusBackgroundField.exists_comparesAt [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) {βb : ℝ} {Kd : BackgroundFieldNumbers} {Mc : ℕ}
    (hKd : Kd.IsTorusBackgroundField hG L βb Mc) :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ Kd.δ₂ ∧ (Kd.withδ₂ δ hδ).IsTorusBackgroundField hG L βb Mc ∧
      ∃ Q : ComparisonConstants, Q.δ₂ = δ ∧
        ∀ K : MinimiserConstants G r L, Q.ComparesAt hG hr L K.eM₁ K.R₂ := by
  obtain ⟨δc, hδc, h⟩ := exists_comparesAt_δ₂_eq (L := L) hG hr
  have hδ : 0 < min Kd.δ₂ δc := lt_min Kd.δ₂_pos hδc
  exact ⟨min Kd.δ₂ δc, hδ, min_le_left _ _, hKd.mono_δ₂ hδ (min_le_left _ _),
    h _ hδ (min_le_right _ _)⟩

variable (L) in
/-- **The background field and the comparison at one rate** (Core, `thm:background-field`(i)–(iv)
and `prop:comparison`, with the Core's single rate `δ₂`): for a connected group, `β_d ∈ (0, 1)`
and `δ_max > 0` there are numbers `Kd` of `thm:background-field` with the rate `δ₂ ≤ δ_max` and a
block size `M_c` for which the theorem holds on the torus (`IsTorusBackgroundField`), and numbers
`Q` of `prop:comparison` with the same rate `δ₂` at which the proposition holds at the block size
`M₁` and the width `R₂` of all numbers `K` of `thm:minimiser`.  The proof takes the rate of `Kd`
below that of the comparison (`MinimiserConstants.exists_isBackgroundFieldOn` with the bound
`min(δ_max, δ_c)`) and lowers that of the comparison to it (`exists_comparesAt_δ₂_eq`). -/
theorem exists_isTorusBackgroundField_comparesAt [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) {βd δMax : ℝ} (hβd : 0 < βd) (hβd' : βd < 1) (hδMax : 0 < δMax) :
    ∃ (Kd : BackgroundFieldNumbers) (Mc : ℕ), Kd.δ₂ ≤ δMax ∧
      Kd.IsTorusBackgroundField hG L ((1 + βd) / 2) Mc ∧
      ∃ Q : ComparisonConstants, Q.δ₂ = Kd.δ₂ ∧
        ∀ K : MinimiserConstants G r L, Q.ComparesAt hG hr L K.eM₁ K.R₂ := by
  obtain ⟨δc, hδc, h⟩ := exists_comparesAt_δ₂_eq (L := L) hG hr
  obtain ⟨Kd, Mc, hδ, hKd⟩ := MinimiserConstants.exists_isBackgroundFieldOn hG L hβd hβd'
    (lt_min hδMax hδc)
  exact ⟨Kd, Mc, hδ.trans (min_le_left _ _), hKd,
    h Kd.δ₂ Kd.δ₂_pos (hδ.trans (min_le_right _ _))⟩

end WilsonLoop

end CoreLean
