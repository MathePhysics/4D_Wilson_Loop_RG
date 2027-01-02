module

import CoreLean.WilsonLoop.Core.BlockPreimage
import CoreLean.WilsonLoop.Core.OldRegionAction
public import CoreLean.WilsonLoop.Proof.HistoryCutoffAction
public import CoreLean.WilsonLoop.Proof.MatchedHistoryWeight
public import CoreLean.WilsonLoop.Proof.StoppedLayers

/-!
# The action of a matched term at the stopping order

The action estimate in the proof of Supplement `prop:two-run-stopping` uses the same
volume `N_q⁴ + P` for both runs. Here `P` counts the component histories of run A,
including predecessors retained through relics of the second class.

## Main statements

* `Label.LayerPlaquettesLE.norm_weightedAction_le_sum_card_layer` bounds the action
  with a weight of absolute value at most one supported in `Ω₁`.
* `Label.LayerPlaquettesLE.norm_action_le_sum_card_layer` treats either run when
  `Ω₁` is the whole torus.
* `StoppingTerms.Matching.sum_card_layer_apply_le_totalVolume` bounds the number of
  determining points of the matched term of run B by `N_q⁴ + P`.
* `StoppingTerms.Matching.norm_action_apply_le` gives the single-action bound for
  run B used in `eq:stopped-density`. The difference of the two actions on the common
  support requires a separate estimate.

## Implementation notes

The differences of the cuts of the weight to successive domains telescope. Only
positive layers enter the action estimate. Layer zero may be counted on the right,
and is empty in run B because the matched term has a trivial extra step.

## References

* Supplement `prop:two-run-stopping`, `eq:stopped-density`, `lem:matched-terms`.
* [WL] `eq:history-quantities`, `lem:shared-parameters`, `lem:matched-decomposition`,
  `eq:data-parameter`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

namespace Label

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}

/-- The positive layers in Supplement `prop:two-run-stopping` partition `Ω₁`.
For a label of order zero the sum is empty and `Ω₁ = ∅`. -/
theorem sum_indicator_Ω_sdiff (ℓ : Label C n) {E : Type*} [AddCommGroup E]
    (ψ : Site C.size → E) :
    ∑ i : Fin n, ((ℓ.Ω (i.val + 1) \ ℓ.Ω (i.val + 2) : Finset _) : Set _).indicator ψ =
      (ℓ.Ω 1 : Set _).indicator ψ := by
  let cut (j : ℕ) := (ℓ.Ω (j + 1) : Set _).indicator ψ
  calc
    _ = ∑ i : Fin n, (cut i - cut (i.val + 1)) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [coe_sdiff]
      exact Set.indicator_sdiff (coe_subset.2 (ℓ.Ω_succ_subset (i.val + 1))) ψ
    _ = cut 0 - cut n := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ cut i - cut (i + 1)), sum_range_sub']
    _ = _ := by simp [cut, ℓ.Ω_of_lt _ n.lt_succ_self, Pi.zero_def]

variable {ℓ : Label C n} {U : GField G C.size} {ε : ℝ}

/-- The action estimate of Supplement `prop:two-run-stopping` for a weight supported
in `Ω₁`. The layer plaquette bound and its smallness are assumed here (expected for the
physical field from regularity with [WL] `eq:data-parameter`). -/
theorem LayerPlaquettesLE.norm_weightedAction_le_sum_card_layer
    (hU : ℓ.LayerPlaquettesLE U fun _ ↦ ε)
    (hs : Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) ≤ 1 / 2)
    {ψ : Site C.size → ℝ} (hψ : ∀ x, |ψ x| ≤ 1) (hsupp : ∀ x, ψ x ≠ 0 → x ∈ ℓ.Ω 1) :
    ‖weightedAction ψ U.toConfig‖ ≤ 6 * (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) ^ 2 *
      ∑ i : Fin (n + 1), (#(ℓ.toDomainSeq.layer i
        ((Nat.le_of_lt_succ i.isLt).trans ℓ.ord_le)) : ℝ) := by
  have hcut : (ℓ.Ω 1 : Set _).indicator ψ = ψ :=
    Set.indicator_eq_self.2 fun x ↦ hsupp x
  rw [← (ℓ.sum_indicator_Ω_sdiff ψ).trans hcut, weightedAction_sum]
  -- Only the count includes layer zero.
  rw [Fin.sum_univ_succ, mul_add, mul_sum]
  refine (norm_sum_le _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  refine sum_le_sum fun i _ ↦ hU.norm_weightedAction_le_card_layer hs
    ((Nat.succ_le_of_lt i.isLt).trans ℓ.ord_le) (Nat.succ_pos _) (fun x ↦ ?_) (fun _ hx ↦ ?_)
  · rw [← Real.norm_eq_abs]
    exact (norm_indicator_le_norm_self ψ x).trans (by simpa only [Real.norm_eq_abs] using hψ x)
  · exact Set.mem_of_indicator_ne_zero hx

/-- The full action estimate of Supplement `prop:two-run-stopping` when `Ω₁` is the
whole torus, assuming the same plaquette and smallness bounds as for the weighted action.
This applies to young terms of run A when the birth threshold exceeds one and the order
is positive ([WL] `eq:young-old`). -/
theorem LayerPlaquettesLE.norm_action_le_sum_card_layer
    (hU : ℓ.LayerPlaquettesLE U fun _ ↦ ε)
    (hs : Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) ≤ 1 / 2) (hΩ : ℓ.Ω 1 = univ) :
    ‖action U.toConfig‖ ≤ 6 * (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) ^ 2 *
      ∑ i : Fin (n + 1), (#(ℓ.toDomainSeq.layer i
        ((Nat.le_of_lt_succ i.isLt).trans ℓ.ord_le)) : ℝ) := by
  rw [← weightedAction_one]
  exact hU.norm_weightedAction_le_sum_card_layer hs (by simp) (by simp [hΩ])

end Label

namespace StoppingTerms.Matching

variable {N n L : ℕ} [NeZero N] {G : GaugeGroup N} {W W' : ℂ}
  {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)}

/-- The count of Supplement `prop:two-run-stopping` for run B, using the histories of
run A ([WL] `eq:history-quantities`). Matching supplies the empty large-field region
at the extra step (Supplement `lem:matched-terms`). The count holds at every birth scale. -/
theorem sum_card_layer_apply_le_totalVolume (M : A.Matching B)
    (hC : A.cubeSystem.IsShift B.cubeSystem) (H : A.ComponentHistory) (k : A.expansion.Index) :
    (∑ i : Fin (n + 1 + 1), (#((B.label (M k)).toDomainSeq.layer i
      ((Nat.le_of_lt_succ i.isLt).trans (B.label (M k)).ord_le)) : ℝ)) ≤
        (A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume k := by
  have hvol := (M.label_agree k).historyVolume_blockPreimage hC (M.Z_one_eq_empty k) univ
  rw [blockPreimage_univ] at hvol
  have hcount := (B.label (M k)).sum_card_layer_le_historyVolume
  rw [hC.cellNum_succ, hvol] at hcount
  refine le_trans ?_ (add_le_add le_rfl (H.historyVolume_le_totalVolume k))
  exact_mod_cast hcount

/-- The action of the matched term of run B is at most `6 (√N L² ε)² (N_q⁴ + P)`,
with the stopping torus and component histories of run A (Supplement
`prop:two-run-stopping`, `eq:stopped-density`). The layer plaquette bound and its
smallness are assumed here (expected from regularity with [WL] `eq:data-parameter`). -/
theorem norm_action_apply_le
    (M : A.Matching B) (hC : A.cubeSystem.IsShift B.cubeSystem)
    (H : A.ComponentHistory) (k : A.expansion.Index)
    {U : GField G B.cubeSystem.size} {ε : ℝ}
    (hU : (B.label (M k)).LayerPlaquettesLE U fun _ ↦ ε)
    (hs : Real.sqrt N * ((B.cubeSystem.L : ℝ) ^ 2 * ε) ≤ 1 / 2) :
    ‖action U.toConfig‖ ≤ 6 * (Real.sqrt N * ((B.cubeSystem.L : ℝ) ^ 2 * ε)) ^ 2 *
      ((A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume k) := by
  have hΩ : (B.label (M k)).Ω 1 = univ :=
    Label.Ω_eq_univ_of_Z_eq_empty (M.Z_one_eq_empty k) le_rfl
  exact (hU.norm_action_le_sum_card_layer hs hΩ).trans
    (mul_le_mul_of_nonneg_left (M.sum_card_layer_apply_le_totalVolume hC H k) (by positivity))

end StoppingTerms.Matching

end CoreLean.WilsonLoop
