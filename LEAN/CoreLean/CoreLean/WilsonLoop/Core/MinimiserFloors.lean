module

public import CoreLean.WilsonLoop.Core.MinimiserComparisonDefs

/-!
# The lower bounds of the numbers `M₁` and `R₂` of `thm:minimiser`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) fixes the block size `M₁` and the least
separation `R₂` in `thm:minimiser`, and asserts results which use the theorem, as `prop:comparison`,
at the same numbers.  `minimiserFloors G r L` are lower bounds of the exponent of `M₁ = L^{eM₁}` and
of `R₂` beyond which these results are proved here; they are fields of `MinimiserConstants`
(`Core/Minimiser.lean`).  They depend on `G`, `r_G` and `L` only.

## Main definitions

* `CoreLean.WilsonLoop.comparisonFloors`: the floors of `prop:comparison`.
* `CoreLean.WilsonLoop.minimiserFloors`: the floors of `thm:minimiser`, the maximum of those of
  the results which use the theorem.

That `prop:comparison` holds above the floors is
`CoreLean.WilsonLoop.hasRestrictionComparison_of_minimiserFloors_le`, with the proof of the
proposition in `Core/MinimiserComparison.lean`; this file reads its statement only, so that
`Core/Minimiser.lean` does not import the proof.

## Implementation notes

* **An addition to the Core.**  Of `M₁` and `R₂` the Core's theorem asks that `M₁` be the number of
  `thm:propagators`, `R₂ ≥ R₁` and `R₂M₁ ≥ ϱ_b`.  It does not say that they are enlarged for the
  results which use the theorem, and `prop:comparison` is stated without a condition on them.  The
  floors make the requirement explicit; the theorem still gives such numbers
  (`exists_isMinimalOrbit`).
* **One maximum.**  The floors are the maximum (`⊔` of the pairs) of the floors of the single
  results; at present there is one, `comparisonFloors`.  A further result joins with a floor of its
  own in `minimiserFloors` and a lemma like `hasRestrictionComparison_of_minimiserFloors_le`.  The
  definitions are choices, and are to be used through these lemmas only.
* **The relation `R₂ ≥ R₁`** of the Core.  Upstream proves `prop:comparison`
  (`RetainedVariational.retained_minimiser_comparison_and_two_moves`) at a width `R₂` with
  `L(20 + 5R₁) + 6 ≤ R₂`, for its number `R₁`, which exists inside that theorem only.  The floors
  ask for the conclusion, the proposition at `(m₁, R₂)`, and not for the relation: the number `R₁`
  has no name to which a lemma could refer.

## References

* Core, `thm:minimiser`, `prop:comparison`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N]

section Floors

variable (G : GaugeGroup N) [CompactSpace G.carrier] (r : ℝ) (L : ℕ)

open scoped Classical in
/-- **The floors of `prop:comparison`** for `G`, `r_G`, `L`: numbers `m₁`, `R₂` at which the
proposition holds (`HasRestrictionComparison`), if there are any, and `0` otherwise.  A choice, used
through `hasRestrictionComparison_of_minimiserFloors_le` only. -/
@[irreducible]
def comparisonFloors : ℕ × ℕ :=
  if h : ∃ p : ℕ × ℕ, ∀ (hG : G.LieInput) (hr : G.IsLogRadius r),
    HasRestrictionComparison hG hr L p.1 p.2 then h.choose else 0

/-- **The lower bounds of the exponent `eM₁` of `M₁ = L^{eM₁}` and of `R₂`** in `thm:minimiser`: the
maximum of the floors of the results which use the theorem, at present `comparisonFloors`. -/
@[irreducible]
def minimiserFloors : ℕ × ℕ :=
  comparisonFloors G r L

/-- `minimiserFloors` is, at present, `comparisonFloors`. -/
theorem minimiserFloors_eq : minimiserFloors G r L = comparisonFloors G r L := by
  rw [minimiserFloors]

/-- **The floors of `prop:comparison` are numbers at which it holds**, if there are any. -/
theorem comparisonFloors_spec
    (h : ∃ p : ℕ × ℕ, ∀ (hG : G.LieInput) (hr : G.IsLogRadius r),
      HasRestrictionComparison hG hr L p.1 p.2)
    (hG : G.LieInput) (hr : G.IsLogRadius r) :
    HasRestrictionComparison hG hr L (comparisonFloors G r L).1 (comparisonFloors G r L).2 := by
  rw [comparisonFloors]
  simp only [h, ↓reduceDIte]
  exact h.choose_spec hG hr

end Floors

end WilsonLoop

end CoreLean
