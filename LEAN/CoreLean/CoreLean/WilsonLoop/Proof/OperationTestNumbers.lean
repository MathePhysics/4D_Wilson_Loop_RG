module

public import CoreLean.WilsonLoop.Core.LastTestsExists
public import CoreLean.WilsonLoop.Core.OperationTestsConstants
public import CoreLean.WilsonLoop.Core.StageEarlierTests
public import CoreLean.WilsonLoop.Proof.BoxPairNumbers

/-!
# The numbers of `lem:operation-tests`

`HasSupportMovedMinimiser.exists_isOperationTestsConstants` proves `lem:operation-tests` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) at numbers at which `thm:minimiser`,
`lem:support-moved-minimiser`, `lem:two-minimisers`(ii), `prop:free-data`, `prop:box-general`,
`prop:preparatory-tests` and `prop:last-tests` hold.  Here they hold at the same numbers, in the
order of `sec:constants`: `K`, the block size `M_c`, the constant `a_⋆`, the constants of
`def:admissible`, the block size `M`, and last the bound of the couplings.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_isOperationTestsConstants`.

## References

* Core, `lem:operation-tests`, `prop:preparatory-tests`, `prop:last-tests`, `eq:a-star`,
  `sec:constants`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {r : ℝ} {L : ℕ}

/-- **`lem:operation-tests` in the regime of `thm:minimiser`** (Core): for a compact connected group
and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds, every large block size
`M_c = L^{eMc}` and all numbers `b` of the box, which exist, there is `a₀ > 0` such that for every
`a_⋆ ≤ a₀`, all constants `a` of `def:admissible` with `p₀ ≥ 0`, every `β > 0` and every large block
size `M` the lemma holds for the couplings of at most some `γ₀ > 0`
(`IsOperationTestsConstants`). -/
theorem eventually_exists_isOperationTestsConstants (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in atTop, Nonempty (K.BoxConstants hr hG eMc) ∧
      ∀ b : K.BoxConstants hr hG eMc, ∃ a₀ > (0 : ℝ), ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
        ∀ a : AdmissibleConstants, 0 ≤ a.p₀ → ∀ β : ℝ, 0 < β → ∀ᶠ M in atTop, ∃ γ₀ > (0 : ℝ),
          K.IsOperationTestsConstants hr hG eMc b.c₉ aStar a β M γ₀ := by
  filter_upwards [eventually_exists_boxPairNumbers hr hG hL,
    eventually_exists_boxPairProperty hr hG hL, eventually_exists_isPreparatoryConstants hr hG hL,
    eventually_exists_isLastTestsConstants hr hG hL,
    eventually_exists_twoMinimisersComparison hr hG]
    with K ⟨hK, hb⟩ ⟨Kd, hS, _⟩ ⟨δ₁, hδ₁, h₁⟩ ⟨δ₂, hδ₂, h₂⟩ ⟨_, _, hQ⟩
  filter_upwards [hb, h₁, h₂, hQ] with eMc ⟨hMc, hb⟩ ⟨a₁, ha₁, A₁, hA₁, h₁⟩ ⟨a₂, ha₂, h₂⟩
    ⟨_, _, _, _, hQ⟩
  refine ⟨hb, fun b ↦ ?_⟩
  obtain ⟨A₂, hA₂, h₂⟩ := h₂ _ _ _ _ b.isFreeDataConstants b.isBoxGeneralConstants
  obtain ⟨a₃, ha₃, h₃⟩ := hS.exists_isOperationTestsConstants hL hK hMc b.isFreeDataConstants
    b.isBoxGeneralConstants hQ
  refine ⟨min (min a₁ a₂) a₃, by positivity, fun aStar ha haa a hp₀ β hβ ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨c₁, hc₁, h₁⟩ := h₁ aStar ha haa.1.1
  obtain ⟨c₂, hc₂, h₂⟩ := h₂ aStar ha haa.1.2
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 δ₂ hδ₂).const_mul A₂).comp
    tendsto_natCast_atTop_atTop
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (ge_mem_nhds one_pos)] with M hM
  refine h₃ aStar ha haa.2 (zero_le_one.trans hA₁) hδ₁ hc₁ h₁ (zero_le_one.trans hA₂) hδ₂ hc₂ h₂ a
    hp₀ β hβ M ?_
  have e : (M : ℝ) ^ (6 : ℝ) = (M : ℝ) ^ 6 := by exact_mod_cast Real.rpow_natCast (M : ℝ) 6
  rwa [Function.comp_apply, e, neg_mul, ← mul_assoc] at hM

end CoreLean.WilsonLoop.MinimiserConstants
