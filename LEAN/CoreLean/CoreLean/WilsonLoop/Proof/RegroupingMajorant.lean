module

public import CoreLean.WilsonLoop.Proof.PreGroupingRegrouping
public import CoreLean.WilsonLoop.Proof.StepGroup
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The sum over the terms is at most the exponential of the sum over the groups

[WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, the convergence in the proof of
`thm:size-bound`: the terms correspond to the sets of pairwise compatible groups of the step
(`prop:regrouping`), and the weight of a term is at most the product of the weights of its groups,
so the sum over the terms is at most the exponential of the sum over all the groups.

## Main statements

* `StepGroup.constituents_injective`, `StepGroup.tsum_indicator_range_constituents`: a sum over the
  groups of the step is a sum over their sets of constituents.
* `PreGroupingTerm.mem_range_constituents_of_mem_groupsEquiv`: the groups of a valid term whose
  members are groups of the form are groups of the step.
* `PreGroupingTerm.tsum_le_exp_tsum_groups`: **the exponential bound of the sum over the terms**.

## Implementation notes

A valid term need not have its members among the groups of the form: validity only tests
compatibility.  The sum therefore carries the indicator of the terms with members in `F.groups`.
The weight `p` is a function of the set of constituents of a group; only its values at the groups
of the step enter.

## References

* [WL] `def:groups-of-step`, `prop:regrouping`, `thm:size-bound`.
-/

public section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}

namespace StepGroup

/-- A group of the step is determined by its constituents ([WL] `def:groups-of-step`). -/
theorem constituents_injective :
    Function.Injective (constituents : StepGroup hk F P → _) :=
  fun _ _ ↦ StepGroup.ext

/-- A sum over the groups of the step is the sum over all the sets of constituents of the weight
extended by zero ([WL] `def:groups-of-step`). -/
theorem tsum_indicator_range_constituents
    (p : Finset (TermConstituent γ t.label.ord_le hk) → ℝ≥0∞) :
    ∑' s, (Set.range (constituents : StepGroup hk F P → _)).indicator p s =
      ∑' A : StepGroup hk F P, p A.constituents := by
  rw [← _root_.tsum_subtype, tsum_range p constituents_injective]

end StepGroup

namespace PreGroupingTerm

variable [DecidableEq (TermConstituent γ t.label.ord_le hk)]

/-- **The groups of a valid term are groups of the step**, when the members of the term are groups
of the form ([WL] `prop:regrouping`). -/
theorem mem_range_constituents_of_mem_groupsEquiv
    (u : {u : PreGroupingTerm γ t.label.ord_le hk //
      u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
        F.IsReferenceCluster (Cubes.IsCluster P)})
    (hu : ↑u.1.members ⊆ F.groups) {s : Finset (TermConstituent γ t.label.ord_le hk)}
    (hs : s ∈ (groupsEquiv F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
      F.IsReferenceCluster (Cubes.IsCluster P) u).1) :
    s ∈ Set.range (StepGroup.constituents : StepGroup hk F P → _) := by
  refine ⟨StepGroup.ofFamily (groupsEquiv _ _ _ _ u).2 hs fun W hW ↦ hu ?_, rfl⟩
  rw [coe_groupsEquiv_apply] at hs
  exact inl_inl_mem_toConstituents.1 (Finpartition.le _ hs hW)

variable (hk F P) in
/-- **The sum over the terms is at most the exponential of the sum over the groups of the step**
([WL], the convergence in the proof of `thm:size-bound`): if the weight `v` of every valid term
with members in the form is at most the product of the weights `p` of its groups, and the sum of
`p` over the groups of the step is finite, the sum of `v` over these terms is at most
`exp (∑_𝒢 p 𝒢)`. -/
theorem tsum_le_exp_tsum_groups
    (p : Finset (TermConstituent γ t.label.ord_le hk) → ℝ≥0∞)
    (v : PreGroupingTerm γ t.label.ord_le hk → ℝ≥0∞)
    (hp : (∑' A : StepGroup hk F P, p A.constituents) ≠ ⊤)
    (hv : ∀ u : {u : PreGroupingTerm γ t.label.ord_le hk //
      u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
        F.IsReferenceCluster (Cubes.IsCluster P)},
      (↑u.1.members ⊆ F.groups) →
      v u.1 ≤ ∏ s ∈ (groupsEquiv F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
        F.IsReferenceCluster (Cubes.IsCluster P) u).1, p s) :
    (∑' u : {u : PreGroupingTerm γ t.label.ord_le hk //
      u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
        F.IsReferenceCluster (Cubes.IsCluster P)},
      {z : PreGroupingTerm γ t.label.ord_le hk | ↑z.members ⊆ F.groups}.indicator v u.1) ≤
      ENNReal.ofReal (Real.exp (∑' A : StepGroup hk F P, p A.constituents).toReal) := by
  let e := groupsEquiv (hk' := hk) F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
    F.IsReferenceCluster (Cubes.IsCluster P)
  let q := (Set.range (StepGroup.constituents : StepGroup hk F P → _)).indicator p
  have hq : ∑' s, q s = ∑' A : StepGroup hk F P, p A.constituents :=
    StepGroup.tsum_indicator_range_constituents p
  calc
    _ ≤ ∑' u, ∏ s ∈ (e u).1, q s := by
      refine tsum_le_tsum fun u ↦ Set.indicator_apply_le' (fun hu ↦ ?_) fun _ ↦ zero_le
      refine (hv u hu).trans_eq (prod_congr rfl fun s hs ↦ ?_)
      exact (Set.indicator_of_mem (mem_range_constituents_of_mem_groupsEquiv u hu hs) p).symm
    _ ≤ ∑' 𝔉, ∏ s ∈ 𝔉, q s :=
      tsum_comp_le_tsum_of_injective (Subtype.val_injective.comp e.injective)
        fun 𝔉 ↦ ∏ s ∈ 𝔉, q s
    _ ≤ _ := by
      rw [← hq] at hp ⊢
      exact ENNReal.tsum_finsetProd_le_ofReal_exp_tsum q hp

end PreGroupingTerm

end CoreLean.WilsonLoop
