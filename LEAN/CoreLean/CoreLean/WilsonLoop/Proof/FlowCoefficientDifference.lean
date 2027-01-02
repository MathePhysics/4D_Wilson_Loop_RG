module

public import CoreLean.WilsonLoop.Proof.StoppingRun

/-!
# The backward coupling identity at adjacent targets

Run A has target `(K, g)` and run B has target `(K + 1, g)`. The order `j` of A is at the
same physical scale as order `j + 1` of B. Both inverse squared couplings end at `g⁻²`.

## Main statements

* `invSq_succ_sub_eq_sum_flowCoeff_sub` expresses the difference at order `n` as a sum of
  differences of the coefficients of the two runs.
* `abs_invSq_succ_sub_le_sum` sums a pointwise bound on these differences.
* `abs_flowCoeff_succ_sub_le_add` adds the bounds of the two families of coefficients.
* `HasSecondCoeffComparison.abs_flowCoeff_succ_sub_le` gives such a bound from the comparison of the
  two families of coefficients, the second being the predicate `HasSecondCoeffComparison`.

## Main definitions

* `HasSecondCoeffComparison` compares the coefficients `β^c` of the runs at adjacent cutoffs, as the
  second-family part of Supplement `eq:affine-two-runs` does.

## Implementation notes

`flowCoeff` takes the order *before* the step and the whole inverse-square history of its run.
Shifting the telescoping sum on `[n, K)` by one gives the physical steps in `(n, K]`.

## References

* [WL] `def:construction`, `thm:coupling-flow`, `eq:beta-definition`, `eq:coupling-differences`.
* Supplement `lem:affine-two-runs`, `eq:affine-two-runs`, `eq:coupling-backward`.
-/

public section

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting.WLConstruction

open Finset

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}
  (w : P.WLConstruction T) {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)

/-- [WL] `eq:coupling-differences`. The summand at `i` compares the combined coefficients
of step `i + 1` of run B and step `i` of run A. The common terminal target cancels. -/
theorem invSq_succ_sub_eq_sum_flowCoeff_sub {n K : ℕ} (hn : n ≤ K) :
    w.rg.invSq (K + 1) g (n + 1) - w.rg.invSq K g n =
      ∑ i ∈ Ioc n K, (w.flowCoeff hg hle (K + 1) i (w.rg.invSq (K + 1) g) -
        w.flowCoeff hg hle K (i - 1) (w.rg.invSq K g)) := by
  -- Telescope A minus B so that each forward difference is the coefficient of B minus A.
  let d (j : ℕ) := w.rg.invSq K g j - w.rg.invSq (K + 1) g (j + 1)
  have hK : d K = 0 := by
    dsimp only [d]
    rw [w.isWLConstruction.invSq_self hg (w.le_γ₀ hle),
      w.isWLConstruction.invSq_self hg (w.le_γ₀ hle), sub_self]
  have step {M j : ℕ} (hj : j < M) :
      w.rg.invSq M g (j + 1) = w.rg.invSq M g j -
        w.flowCoeff hg hle M j (w.rg.invSq M g) :=
    w.isWLConstruction.invSq_succ g hg (w.le_γ₀ hle) M j hj
  rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add']
  calc
    _ = d K - d n := by rw [hK, zero_sub, neg_sub]
    _ = ∑ j ∈ Ico n K, (d (j + 1) - d j) := (sum_Ico_sub d hn).symm
    _ = _ := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hjK := (mem_Ico.mp hj).2
      dsimp only [d]
      rw [step hjK, step (Nat.succ_lt_succ hjK), Nat.add_sub_cancel]
      abel

/-- Supplement `eq:coupling-backward` for an arbitrary majorant `C * F i`. The individual
coefficient comparison `hF` is assumed here (expected from Supplement `eq:affine-two-runs`
for the two families with combined weight `F i = E₀ * e i + u i * zpol i`). -/
theorem abs_invSq_succ_sub_le_sum {n K : ℕ} (hn : n ≤ K) {C : ℝ} {F : ℕ → ℝ}
    (hF : ∀ i ∈ Ioc n K,
      |w.flowCoeff hg hle (K + 1) i (w.rg.invSq (K + 1) g) -
        w.flowCoeff hg hle K (i - 1) (w.rg.invSq K g)| ≤ C * F i) :
    |w.rg.invSq (K + 1) g (n + 1) - w.rg.invSq K g n| ≤ C * ∑ i ∈ Ioc n K, F i := by
  rw [w.invSq_succ_sub_eq_sum_flowCoeff_sub hg hle hn, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hF)

/-- The summand at `i` of [WL] `eq:coupling-differences` is at most the sum of the bounds `a`, `b`
of the differences of the coefficients of the two families (`eq:beta-definition`). -/
theorem abs_flowCoeff_succ_sub_le_add {K i : ℕ} {a b : ℝ}
    (h₁ : |P.historyStepBeta
          (w.PC.tubeThreshold (ConstructionConstants.tube hg (w.le_γ₀ hle)) (K + 1)) i
          (w.rg.invSq (K + 1) g) -
        P.historyStepBeta (w.PC.tubeThreshold (ConstructionConstants.tube hg (w.le_γ₀ hle)) K)
          (i - 1) (w.rg.invSq K g)| ≤ a)
    (h₂ : |w.βc (K + 1) g i (w.rg.invSq (K + 1) g) - w.βc K g (i - 1) (w.rg.invSq K g)| ≤ b) :
    |w.flowCoeff hg hle (K + 1) i (w.rg.invSq (K + 1) g) -
      w.flowCoeff hg hle K (i - 1) (w.rg.invSq K g)| ≤ a + b := by
  simp only [flowCoeff, ParameterConstants.flowCoeff, ConstructionConstants.tube_gbar]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- **The comparison of the coefficients `β^c` of the second family at adjacent cutoffs**
(Supplement `eq:affine-two-runs`, for the second family; used in [WL] `eq:coupling-differences`).
At the order `i` of run A, `0 < i ≤ K`, the coefficients of the runs with targets `(K, g)` and
`(K + 1, g)`, each on its own history, differ by at most `C F_i`, where the weight `F` depends on
`K` and `g`. In the source `C = C_δ` and `F_i = u_i z_i^pol`, and one `C` serves every cutoff and
target; `C` and `F` are arguments here, so that a statement can fix them in this order.

The sum of the weights over the orders of a run is summable in the cutoff. In the source it is at
most `C w` for large `K`, with `w = Λ K^{1 - a_*}` (`lem:young-constants`,
`eq:comparison-scales`). Without this clause the bound would be empty: by
`ConstructionConstants.IsCollectedCoeff.abs_le` it holds with a multiple of `ĝ_i^{κ₀ - 4}`, whose
sums over the orders do not decrease with `K`. A rate in `K` needs the bounds of `F` itself
(`HasSecondComparisonBounds`).

No statement provides this property. The clauses of `HasDensities` are conditions at each cutoff
separately: two constructions can be alternated by the parity of the cutoff, and the result keeps
the densities (`exists_alternate`, `Proof/ComparableCoefficients.lean`). The property
`HasComparableCoefficients` of that file has the comparison for large `K` only, at the rate of the
source. -/
structure HasSecondCoeffComparison (w : P.WLConstruction T) (C : ℝ) (F : ℕ → ℝ → ℕ → ℝ) :
    Prop where
  /-- The coefficient of step `i + 1` of run B and that of step `i` of run A. -/
  abs_sub_le : ∀ (K : ℕ) (g : ℝ), 0 < g → g ≤ w.rg.constants.γ₀ → ∀ i ∈ Ioc 0 K,
    |w.βc (K + 1) g i (w.rg.invSq (K + 1) g) - w.βc K g (i - 1) (w.rg.invSq K g)| ≤ C * F K g i
  /-- The sums of the weights over the orders are summable in the cutoff. -/
  summable_sum : ∀ g : ℝ, 0 < g → g ≤ w.rg.constants.γ₀ →
    Summable fun K : ℕ ↦ ∑ i ∈ Ioc 0 K, F K g i

/-- **Supplement `eq:affine-two-runs` for the sum of the two families**: the hypothesis `hF` of
`abs_invSq_succ_sub_le_sum` with the weight `F₁ i + F K g i`. The comparison `h₁` of the
coefficients of the first family on the two histories, at the thresholds of the two runs, is assumed
here (expected from Supplement `eq:affine-two-runs` with `F₁ i = E₀ e_i`). -/
theorem HasSecondCoeffComparison.abs_flowCoeff_succ_sub_le {w : P.WLConstruction T} {C : ℝ}
    {F : ℕ → ℝ → ℕ → ℝ} (h : w.HasSecondCoeffComparison C F) {g : ℝ} (hg : 0 < g)
    (hle : g ≤ w.rg.constants.γ₀) {n K : ℕ} {F₁ : ℕ → ℝ}
    (h₁ : ∀ i ∈ Ioc n K,
      |P.historyStepBeta
          (w.PC.tubeThreshold (ConstructionConstants.tube hg (w.le_γ₀ hle)) (K + 1)) i
          (w.rg.invSq (K + 1) g) -
        P.historyStepBeta (w.PC.tubeThreshold (ConstructionConstants.tube hg (w.le_γ₀ hle)) K)
          (i - 1) (w.rg.invSq K g)| ≤ C * F₁ i) :
    ∀ i ∈ Ioc n K,
      |w.flowCoeff hg hle (K + 1) i (w.rg.invSq (K + 1) g) -
        w.flowCoeff hg hle K (i - 1) (w.rg.invSq K g)| ≤ C * (F₁ i + F K g i) := by
  intro i hi
  rw [mul_add]
  exact w.abs_flowCoeff_succ_sub_le_add hg hle (h₁ i hi)
    (h.abs_sub_le K g hg hle i (Ioc_subset_Ioc_left n.zero_le hi))

end CoreLean.WilsonLoop.ZeroCouplingSetting.WLConstruction

end
