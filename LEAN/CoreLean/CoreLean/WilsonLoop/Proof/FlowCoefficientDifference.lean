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

end CoreLean.WilsonLoop.ZeroCouplingSetting.WLConstruction

end
