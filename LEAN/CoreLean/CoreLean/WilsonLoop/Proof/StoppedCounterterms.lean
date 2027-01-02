module

public import CoreLean.WilsonLoop.Core.DensityWithCouplings
public import CoreLean.WilsonLoop.Lattice.WeightedAction
import CoreLean.WilsonLoop.Proof.InverseSquare

/-!
# Cancellation of the late action counterterms at the stopping order

## Main statements

* `weightedAction_invCouplingSq_add_sum` telescopes the position-dependent coupling
  against arbitrary action coefficients, retaining the residual at each step.
* `DensityCouplings.neg_action_sub_counterterms` gives the action identity in the proof
  of Supplement `prop:two-run-stopping` when the late defects vanish and the early cutoffs
  are one.

## Implementation notes

The index `j ∈ Ico l n` denotes the step from `j` to `j + 1`. Its cutoff and both
coefficients have index `j + 1`. Thus only orders strictly above `l` enter the sum.
The earlier counterterms stay with the centred regular terms in the estimate of
`eq:stopped-density`.

Apply the cancellation at `l, n` in run A and at `l + 1, n + 1` in run B. Taking real
parts gives the scalar multiples of the actions compared in
`ComparisonScales.eventually_abs_action_sub_le`.

## References

Supplement `prop:two-run-stopping`, `eq:stopped-density`. [WL] `eq:position-coupling`,
`eq:regular-part`. Core `eq:coupling-function`, `eq:coupling-defect`.
-/

public section

namespace CoreLean.WilsonLoop

open Finset

/-- Core `eq:coupling-defect` with the inverse squares of [WL] `eq:position-coupling`. -/
theorem DensityCouplings.couplingDefect_eq_inv_sq {N : ℕ} {C : CubeSystem}
    (D : DensityCouplings N C) (n : ℕ) :
    D.couplingDefect n = (D.coupling n ^ 2)⁻¹ - (D.coupling (n + 1) ^ 2)⁻¹ -
      D.β (n + 1) - D.βc (n + 1) := by
  rw [couplingDefect, zpow_neg_two_eq_inv_sq, zpow_neg_two_eq_inv_sq]

/-- Telescope [WL] `eq:position-coupling` against the action terms of `eq:regular-part`.
The correction at each step is minus `(g_j⁻² − g_{j+1}⁻² − b_{j+1})` times the action
weighted by the new cutoff. For `b = β + βᶜ` the residual in parentheses is the defect
`c_{j+1}` of Core `eq:coupling-defect`. -/
theorem weightedAction_invCouplingSq_add_sum {N m : ℕ} [NeZero m]
    (g b : ℕ → ℝ) (φ : ℕ → Site m → ℝ) (U : Config N m) {l n : ℕ} (hl : l ≤ n) :
    weightedAction (invCouplingSq g φ n) U +
        ∑ j ∈ Ico l n, (b (j + 1) : ℂ) * weightedAction (φ (j + 1)) U =
      weightedAction (invCouplingSq g φ l) U -
        ∑ j ∈ Ico l n, (((g j ^ 2)⁻¹ - (g (j + 1) ^ 2)⁻¹ - b (j + 1) : ℝ) : ℂ) *
          weightedAction (φ (j + 1)) U := by
  induction n, hl using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hstep : invCouplingSq g φ (n + 1) = invCouplingSq g φ n -
        ((g n ^ 2)⁻¹ - (g (n + 1) ^ 2)⁻¹) • φ (n + 1) :=
      funext (invCouplingSq_succ g φ n)
    rw [sum_Ico_succ_top hn, sum_Ico_succ_top hn, sub_add_eq_sub_sub, ← ih,
      hstep, weightedAction_sub, weightedAction_smul, Complex.ofReal_sub _ (b (n + 1))]
    ring

/-- The action identity in the proof of Supplement `prop:two-run-stopping` for
`eq:stopped-density`. Unit cutoffs through order `l` are assumed here (expected from
the full early domains in `prop:two-run-stopping`). Vanishing defects at the later
steps are assumed here (expected from the running couplings of [WL] `def:construction`).
The identity holds for every configuration, before taking real parts. -/
theorem DensityCouplings.neg_action_sub_counterterms {N : ℕ} {C : CubeSystem}
    (D : DensityCouplings N C) {l n : ℕ} (hl : l ≤ n)
    {φ : ℕ → Site C.size → ℝ} (hφ : ∀ j ∈ range l, φ (j + 1) = 1)
    (hd : ∀ j ∈ Ico l n, D.couplingDefect j = 0) (U : Config N C.size) :
    -weightedAction (invCouplingSq D.coupling φ n) U -
        ∑ j ∈ Ico l n, ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) *
          weightedAction (φ (j + 1)) U =
      -(((D.coupling l ^ 2)⁻¹ : ℝ) : ℂ) * action U := by
  have hconst : invCouplingSq D.coupling φ l = (D.coupling l ^ 2)⁻¹ • (1 : Site C.size → ℝ) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    exact invCouplingSq_of_forall_eq_one _ _ _ fun j hj ↦ congrFun (hφ j hj) x
  have hzero (j : ℕ) (hj : j ∈ Ico l n) :
      (D.coupling j ^ 2)⁻¹ - (D.coupling (j + 1) ^ 2)⁻¹ -
        (D.β (j + 1) + D.βc (j + 1)) = 0 := by
    simpa only [couplingDefect_eq_inv_sq, sub_add_eq_sub_sub] using hd j hj
  rw [← neg_add', weightedAction_invCouplingSq_add_sum D.coupling (fun j ↦ D.β j + D.βc j) φ U hl,
    sum_eq_zero fun j hj ↦ by rw [hzero j hj, Complex.ofReal_zero, zero_mul],
    sub_zero, hconst, weightedAction_smul, weightedAction_one, neg_mul]

end CoreLean.WilsonLoop
