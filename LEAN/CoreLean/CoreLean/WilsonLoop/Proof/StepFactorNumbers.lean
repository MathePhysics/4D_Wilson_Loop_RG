module

public import CoreLean.WilsonLoop.Core.StepFactorsConstants
public import CoreLean.WilsonLoop.Proof.OperationTestNumbers

/-!
# The numbers of `lem:step-factors-component`

`MinimiserConstants.IsOperationTestsConstants.exists_isStepFactorsConstants` proves
`lem:step-factors-component` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) at the numbers of
`lem:operation-tests`, for smaller couplings.  Here the numbers are chosen, in the order of
`sec:constants`, as for `lem:operation-tests`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_isStepFactorsConstants`.

## References

* Core, `lem:step-factors-component`, `lem:operation-tests`, `sec:constants`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {r : ℝ} {L : ℕ}

/-- **`lem:step-factors-component` in the regime of `thm:minimiser`** (Core): with the quantifiers
of `lem:operation-tests` (`eventually_exists_isOperationTestsConstants`), for the couplings of at
most some `γ₀ > 0` (`IsStepFactorsConstants`). -/
theorem eventually_exists_isStepFactorsConstants (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in atTop, Nonempty (K.BoxConstants hr hG eMc) ∧
      ∀ b : K.BoxConstants hr hG eMc, ∃ a₀ > (0 : ℝ), ∀ᶠ M in atTop, ∀ aStar : ℝ, 0 < aStar →
        aStar ≤ a₀ → ∀ a : AdmissibleConstants, 0 ≤ a.p₀ → ∀ β : ℝ, 0 < β → ∃ γ₀ > (0 : ℝ),
          K.IsStepFactorsConstants hr hG eMc b.c₉ aStar a β M γ₀ := by
  filter_upwards [eventually_exists_isOperationTestsConstants hr hG hL] with K hK
  filter_upwards [hK] with eMc ⟨hb, h⟩
  refine ⟨hb, fun b ↦ ?_⟩
  obtain ⟨a₀, ha₀, h⟩ := h b
  refine ⟨a₀, ha₀, ?_⟩
  filter_upwards [h] with M h aStar ha haa a hp₀ β hβ
  obtain ⟨γ₀, hγ₀, h⟩ := h aStar ha haa a hp₀ β hβ
  exact h.exists_isStepFactorsConstants hγ₀

end CoreLean.WilsonLoop.MinimiserConstants
