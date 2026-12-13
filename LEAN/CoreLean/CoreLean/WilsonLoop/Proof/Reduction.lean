import CoreLean.WilsonLoop.Statement

/-!
# Theorem 1.5 of [WL] from the three theorems on which its proof rests

The proof of [WL] Theorem 1.5 (`thm:main`, at the end of Section 11.6, "Proof of the
Comparison") combines three results about one RG construction:

* the coupling flow, [WL] `thm:coupling-flow`: the bare coupling `g₀(K, ḡ)` with `g_K = ḡ`, and
  the window of the running couplings;
* the uniform bound, [WL] `thm:uniform-bound`: `|W_K(𝒞)| ≤ B(𝒞)` for `K ≥ K₀(𝒞) = j_q + 1`;
* the comparison of two cutoffs, [WL] `thm:cauchy`: `|W_{K+1}(𝒞) - W_K(𝒞)| ≤ a_K` with
  `∑_K a_K < ∞`.

This file states the last two for an `RGConstruction` (the first,
`CoreLean.WilsonLoop.RGConstruction.CouplingFlow`, is stated with the RG construction itself, in
`CoreLean.WilsonLoop.RGConstruction`) and proves that together the three give `BoundAndLimit`.

## Main definitions

* `CoreLean.WilsonLoop.RGConstruction.UniformBound`: [WL] `thm:uniform-bound`.
* `CoreLean.WilsonLoop.RGConstruction.CutoffComparison`: [WL] `thm:cauchy`.

## Main results

* `CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of`: the three results give `BoundAndLimit`,
  with `K₀(𝒞) = j_q + 1` ([WL] `eq:index-k-zero`), when the first coefficient of the coupling
  flow is the one-loop coefficient `c = 11 κ / (48 π²)` of `G`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace RGConstruction

variable {L : ℕ} (rg : RGConstruction G L) [NeZero L] [CompactSpace G.carrier]

/-- The uniform bound, [WL] `thm:uniform-bound`: for an ensemble `𝒞` at a level
`q ≥ q_♯(c_𝒞, ḡ)` with admissible loops, `|W_K(𝒞)| ≤ B(𝒞)` for every `K ≥ K₀(𝒞) = j_q + 1`.
The number `B(𝒞)` does not depend on `K`, and it depends on `𝒞` through the data
`Ensemble.data` only (the last sentence of [WL] `thm:uniform-bound`). -/
def UniformBound (Λstar : ℝ) : Prop :=
  ∀ (mT : ℕ) (gbar : ℝ), 0 < gbar → gbar ≤ rg.constants.γ₀ → ∀ q : ℕ, 1 ≤ mT + q →
    ∃ B : EnsembleData G → ℝ,
      ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar →
        rg.constants.qsharp E.repConst gbar ≤ q →
        ∀ K : ℕ, rg.stoppingIndex gbar q < K → ‖rg.renormExpect mT q gbar E K‖ ≤ B E.data

/-- The comparison of two cutoffs, [WL] `thm:cauchy`: for an ensemble `𝒞` at a level
`q ≥ q_♯(c_𝒞, ḡ)` with admissible loops there are numbers `a_K ≥ 0`, `K ≥ K₀(𝒞) = j_q + 1`,
with `∑_K a_K < ∞` and `|W_{K+1}(𝒞) - W_K(𝒞)| ≤ a_K`.  The sequence is indexed by
`K - K₀(𝒞)`. -/
def CutoffComparison (Λstar : ℝ) : Prop :=
  ∀ (mT : ℕ) (gbar : ℝ), 0 < gbar → gbar ≤ rg.constants.γ₀ → ∀ q : ℕ, 1 ≤ mT + q →
    ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar →
      rg.constants.qsharp E.repConst gbar ≤ q →
      ∃ a : ℕ → ℝ, Summable a ∧ ∀ K : ℕ,
        ‖rg.renormExpect mT q gbar E (rg.stoppingIndex gbar q + 1 + K + 1) -
          rg.renormExpect mT q gbar E (rg.stoppingIndex gbar q + 1 + K)‖ ≤ a K

variable {rg}

/-- The differences of a sequence which satisfies the comparison of two cutoffs are
summable. -/
theorem CutoffComparison.summable {Λstar : ℝ} (h : rg.CutoffComparison Λstar) (mT : ℕ)
    {gbar : ℝ} (hg : 0 < gbar) (hg' : gbar ≤ rg.constants.γ₀) {q : ℕ} (hq : 1 ≤ mT + q)
    (E : Ensemble (2 * L ^ (mT + q)) G) (hE : E.Admissible Λstar)
    (hlevel : rg.constants.qsharp E.repConst gbar ≤ q) :
    Summable fun K : ℕ ↦
      ‖rg.renormExpect mT q gbar E (rg.stoppingIndex gbar q + 1 + K + 1) -
        rg.renormExpect mT q gbar E (rg.stoppingIndex gbar q + 1 + K)‖ := by
  obtain ⟨a, ha, hle⟩ := h mT gbar hg hg' q hq E hE hlevel
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle ha

/-- **Proof of [WL] Theorem 1.5** from the coupling flow with the one-loop coefficient of `G`, the
uniform bound, and the comparison of two cutoffs, with `K₀(𝒞) = j_q + 1`
([WL] `eq:index-k-zero`). -/
theorem boundAndLimit_of {Λstar : ℝ} (hflow : rg.CouplingFlow G.oneLoopCoefficient)
    (hbound : rg.UniformBound Λstar) (hcomp : rg.CutoffComparison Λstar) :
    BoundAndLimit rg Λstar := by
  refine ⟨hflow.hasOneLoopRate, fun gbar hg hg' ↦ ⟨fun K _ ↦ hflow.runningCoupling_self hg hg' K,
    hflow.inWindow hg hg', fun mT q hq ↦ ?_⟩⟩
  obtain ⟨B, hB⟩ := hbound mT gbar hg hg' q hq
  refine ⟨fun _ ↦ rg.stoppingIndex gbar q + 1, B, fun E hE hlevel ↦
    ⟨Nat.lt_succ_self _, fun K hK ↦ hB E hE hlevel K hK, ?_⟩⟩
  exact hcomp.summable mT hg hg' hq E hE hlevel

end RGConstruction

end WilsonLoop

end CoreLean
