module

public import CoreLean.WilsonLoop.Proof.FlatCarriedData
public import CoreLean.WilsonLoop.Proof.ProductionSizeComparison

/-!
# Step sizes and recorded sizes on a flat successor

A form reads the size `S_W = ‖Y_W‖_{(k)} + |c_W|` of [WL] `def:dressed-loop`(vii) in two ways:
`DressedLoopForm.productionSize` takes the supremum over the space of the current step, and
`FullDressedLoopForm.madeSize` is the number recorded when the group was made. This file carries
the inequality `productionSize ≤ madeSize` (`FullDressedLoopForm.ControlsProductionSize`) from
a form and the groups made at the next step to `FullDressedLoopForm.flatCarriedData`.

## Main statements

* `FullDressedLoopForm.controlsProductionSize_flatCarriedData`: the inequality on the successor.
* `FullDressedLoopForm.ControlsProductionSize.tsum_le`: the sums of `eq:production-clause` and
  `eq:species-production` with the step size are at most those with the recorded size.

## Implementation notes

The comparison is extra data of the construction and is not a field of `IsFullyDressed`, which
bounds the recorded size from below by the supremum over the local domain `𝒟_W` of
`eq:production-space` only. The space of the step is a different set, so neither supremum is
replaced by the other here.

The results assume the following, which the construction has to supply.

* The space of the step `k + 1` lies in that of the step `k` if `k ≥ 1` (expected from
  `lem:space-inclusion`(ii)). A comparison of the radii alone gives only part (i) of that lemma,
  for the sets `𝒮_n(U)`.
* The groups made at the step `k + 1` satisfy the inequality. It holds if the larger of the two
  suprema, plus `|c_W|`, is recorded (`madeSize_bounds_of_max`). That choice, and the upper
  bound of the maximum needed for `eq:production-clause`, are not made here.
* The selected old groups satisfy the inequality at the step `k`. This is the induction
  hypothesis for `thm:inductive-step`. `IsFullyDressed` does not contain it.

All groups of the form are treated alike, whatever their species. This includes cross and
wrapping groups made by an `𝐑`-operation, for which the second assumption is a condition on the
size recorded after the operation.

## References

[WL] `def:dressed-loop`(iii), (vii), `eq:space-of-step`, `eq:production-space`,
`eq:production-clause`, `eq:species-production`, `lem:space-inclusion`, `thm:inductive-step`,
`prop:regrouping`, `sec:assembly`.
-/

@[expose] public section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.FullDressedLoopForm

variable {N k : ℕ} {G : GaugeGroup N} {C : CubeSystem}
  {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}

section Flat

variable {t : CoreTerm C G k} {u : CoreTerm C G (k + 1)}
  (F : FullDressedLoopForm t γ (d := d)) (A : FullDressedLoopForm u γ (d := d))
  (S : Set (TermGroup C γ t.label.ord_le))

/-- A carried group keeps the supremum of its insertion over every fixed set of pairs on the
torus ([WL] `prop:carried-real`(i), `def:dressed-loop`(vii)). -/
@[simp] theorem flatCarriedData_insertionSup_cast
    (D : Set (PairOn N (univ : Finset (Site C.size)) × ((j : ℕ) → Form1 N (C.cellNum j))))
    (W : TermGroup C γ t.label.ord_le) :
    (F.flatCarriedData A S).insertionSup D (W.castLE (Nat.le_succ k) _ _) =
      F.insertionSup D W := by
  simp only [DressedLoopForm.insertionSup, flatCarriedData_insertion_cast]
  rfl

/-- The size of a carried group on the space of the step does not increase if the space of the
new step lies in that of the old one. The inclusion is assumed here (expected from [WL]
`lem:space-inclusion`(ii)). -/
theorem flatCarriedData_productionSize_cast_le (hspace : A.stepSpace ⊆ F.stepSpace)
    (W : TermGroup C γ t.label.ord_le) :
    (F.flatCarriedData A S).productionSize (W.castLE (Nat.le_succ k) _ _) ≤
      F.productionSize W := by
  rw [DressedLoopForm.productionSize_eq, DressedLoopForm.productionSize_eq,
    flatCarriedData_subtracted_cast]
  gcongr
  exact ((F.flatCarriedData A S).stepNorm_mono hspace _).trans_eq
    (F.flatCarriedData_insertionSup_cast A S _ W)

/-- For a new group the supremum of the insertion norm over the space of the step agrees
with that of the template ([WL] `def:dressed-loop`(vii)). -/
@[simp] theorem flatCarriedData_stepNorm_of_mem_madeGroups
    {V : TermGroup C γ u.label.ord_le} (hV : V ∈ A.madeGroups) :
    (F.flatCarriedData A S).stepNorm V = A.stepNorm V := by
  simp only [DressedLoopForm.stepNorm, DressedLoopForm.insertionSup, flatCarriedData_stepSpace,
    F.flatCarriedData_insertion_of_mem_madeGroups A S V hV]

/-- A new group takes its size on the space of the step from the template ([WL]
`def:dressed-loop`(vii)). -/
@[simp] theorem flatCarriedData_productionSize_of_mem_madeGroups
    {V : TermGroup C γ u.label.ord_le} (hV : V ∈ A.madeGroups) :
    (F.flatCarriedData A S).productionSize V = A.productionSize V := by
  simp [DressedLoopForm.productionSize_eq, hV]

variable {F A S}

/-- **The recorded sizes of a flat successor bound its sizes on the space of the step** ([WL]
`def:dressed-loop`(vii), `sec:assembly`). Assume the bound on the selected old groups and on the
groups made at the step `k + 1`, and, for `k ≥ 1`, that the space of the step `k + 1` lies in
that of the step `k` (assumed here, expected from `lem:space-inclusion`(ii)). At `k = 0` there
are no old groups and no inclusion is needed. -/
theorem controlsProductionSize_flatCarriedData
    (hold : ∀ W ∈ S, F.productionSize W ≤ F.madeSize W)
    (hspace : 0 < k → A.stepSpace ⊆ F.stepSpace)
    (hnew : ∀ V ∈ A.madeGroups, A.productionSize V ≤ A.madeSize V) :
    (F.flatCarriedData A S).ControlsProductionSize := by
  intro V hV
  rw [flatCarriedData_groups] at hV
  rcases hV with ⟨W, hW, rfl⟩ | hV
  · rw [flatCarriedData_madeSize_cast]
    exact (F.flatCarriedData_productionSize_cast_le A S (hspace W.1.pos) W).trans (hold W hW)
  · rw [F.flatCarriedData_productionSize_of_mem_madeGroups A S hV,
      F.flatCarriedData_madeSize_of_mem_madeGroups A S V hV]
    exact hnew V hV

end Flat

/-- **The production sums with the step size are at most those with the recorded size** ([WL]
`eq:production-clause`, `eq:species-production`), over any set `P` of groups of the form and with
any further factor `w` in `[0, ∞]`. -/
theorem ControlsProductionSize.tsum_le {Λ : ℝ} {n : ℕ} {v : CoreTerm C G n}
    {H : FullDressedLoopForm v γ (d := d)} (h : H.ControlsProductionSize)
    (c : DressedLoopConstants Λ) (P : Set (TermGroup C γ v.label.ord_le)) (hP : P ⊆ H.groups)
    (w : TermGroup C γ v.label.ord_le → ℝ≥0∞) :
    (∑' V, P.indicator (fun V ↦ w V * H.productionWeight c V) V) ≤
      ∑' V, P.indicator (fun V ↦ w V * H.productionMadeWeight c V) V :=
  (H.tsum_productionWeight_le_madeWeight_le c H.madeSize P w
    fun V hV ↦ ⟨h V (hP hV), le_rfl⟩).1

end CoreLean.WilsonLoop.FullDressedLoopForm
