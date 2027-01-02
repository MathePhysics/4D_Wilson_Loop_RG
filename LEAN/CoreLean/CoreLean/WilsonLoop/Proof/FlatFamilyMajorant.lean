module

import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Indicator
public import CoreLean.WilsonLoop.Proof.CountableProduction
public import CoreLean.WilsonLoop.Proof.FamilySum

/-!
# A summable majorant for the families of a flat term

On a term without large-field regions, the recorded sizes `S_W` of [WL] `def:dressed-loop`(vii)
give a common bound for the family terms as the field varies. The bound applies at every field
where the insertions are bounded by their recorded sizes, in particular when the pairs used to
evaluate them belong to their respective production spaces.

## Main statements

* `FullDressedLoopForm.IsFullyDressed.tsum_productionMadeWeight_le_sum` sums the cube bounds
  of `eq:production-clause` over the production steps of all groups of the form.
* `FullDressedLoopForm.IsFullyDressed.summable_interactionSize` gives summability of
  the factors `e^{θ(W)} S_W`.
* `FullDressedLoopForm.IsFullyDressed.norm_familyTerm_le_prod_interactionSize` bounds
  each family term by the product of these factors over its members.
* `FullDressedLoopForm.IsFullyDressed.exists_summable_familyTerm_bound` gives one summable
  majorant for the family series of `eq:family-sum`, including its leading term.

## Implementation notes

The cover by production cubes can count a group several times. We sum nonnegative weights
in `ℝ≥0∞` before passing to real products over finite sets of groups. The construction requires
no enumeration of groups and uses the same production clause for groups made by the operation.

## References

* [WL] `sec:dressed-loops`, `lem:word-norm`, `def:dressed-loop`(i),(vii), `eq:production-clause`,
  `eq:family-sum`, `lem:flat-values`.
-/

public section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.FullDressedLoopForm

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ}
  {γ : κ → List (Bond C.size)} {π : ∀ i, UnitaryRep G (d i)}
  {Λ : ℝ} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
  {a : ℂ} {hG : G.LieInput} {F : FullDressedLoopForm t γ (d := d)}

omit [Fintype κ] in
/-- The interaction weight times the recorded size in [WL] `def:dressed-loop`(i),(vii),
extended by zero off the groups of the form. The size is converted by `ENNReal.toReal`,
which sends infinity to zero. On a flat term `IsFullyDressed.madeSize_ne_top` gives
finiteness for every group of the form. -/
noncomputable def interactionSize (F : FullDressedLoopForm t γ (d := d)) :
    TermGroup C γ t.label.ord_le → ℝ :=
  F.groups.indicator fun W ↦ Real.exp (F.θ W) * (F.madeSize W).toReal

omit [Fintype κ] in
/-- On a group of the form, the majorant for [WL] `eq:family-sum` weights the recorded
size by the interaction factor. -/
@[simp] theorem interactionSize_of_mem {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups) :
    F.interactionSize W = Real.exp (F.θ W) * (F.madeSize W).toReal :=
  Set.indicator_of_mem hW _

omit [Fintype κ] in
/-- Off the groups of the form the majorant for [WL] `eq:family-sum` has zero factor. -/
@[simp] theorem interactionSize_of_notMem {W : TermGroup C γ t.label.ord_le}
    (hW : W ∉ F.groups) : F.interactionSize W = 0 :=
  Set.indicator_of_notMem hW _

omit [Fintype κ] in
/-- The factors of the product majorant for [WL] `eq:family-sum` are nonnegative. -/
theorem interactionSize_nonneg (W : TermGroup C γ t.label.ord_le) : 0 ≤ F.interactionSize W :=
  Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) W

omit [Fintype κ] in
/-- In [WL] `eq:production-clause`, the size and extent cost a factor at least one, and the
domain contains at least one cube. This leaves the interaction weight of `def:dressed-loop`(i)
multiplying the recorded size. -/
theorem exp_mul_madeSize_le_productionMadeWeight (F : FullDressedLoopForm t γ (d := d))
    (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) :
    ENNReal.ofReal (Real.exp (F.θ W)) * F.madeSize W ≤ F.productionMadeWeight c W := by
  have hsize : 0 ≤ W.sizeWeight c.ν Λ :=
    add_nonneg (mul_nonneg c.ν_pos.le W.2.size_nonneg)
      (mul_nonneg c.extentRate_pos.le (W.2.extent_nonneg _ _))
  have hcard : (1 : ℝ) ≤ W.2.domain.card := by
    exact_mod_cast W.2.domain_nonempty.card_pos
  rw [productionMadeWeight_eq]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact (Real.exp_le_exp.2 (le_add_of_nonneg_right hsize)).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le hcard)

namespace IsFullyDressed

/-- On a flat term, the weights of all groups in [WL] `eq:production-clause` sum to at most
the sum over the steps of the number of cubes times the production bound at that step. -/
theorem tsum_productionMadeWeight_le_sum (h : F.IsFullyDressed π c bs a hG)
    (hflat : t.label.NoLargeFields) :
    ∑' W, F.groups.indicator (F.productionMadeWeight c) W ≤
      ∑ j : Fin k, Fintype.card (C.pi (j + 1) (j.2.trans_le t.label.ord_le)).Idx *
        ENNReal.ofReal (bs (j + 1)).productionBound := by
  let cubes (j : Fin k) := (C.pi (j + 1) (j.2.trans_le t.label.ord_le)).Idx
  let atCube (p : Σ j, cubes j) : Set (TermGroup C γ t.label.ord_le) :=
    {W | W ∈ F.groups ∧ W.IsMadeAtStep (p.1 + 1) (p.1.2.trans_le t.label.ord_le) (.inr p.2)}
  calc
    _ ≤ ∑ p : Σ j, cubes j, ∑' W, (atCube p).indicator (F.productionMadeWeight c) W := by
      refine ENNReal.tsum_indicator_le_sum_tsum_indicator fun W hW ↦ ?_
      obtain ⟨q, hq⟩ := W.exists_isMadeAtStep_inr
      exact ⟨⟨W.1, q⟩, mem_univ _, ⟨hW, hq⟩, le_rfl⟩
    _ ≤ ∑ p : Σ j, cubes j, ENNReal.ofReal (bs (p.1 + 1)).productionBound :=
      sum_le_sum fun p _ ↦ h.tsum_madeWeight_le hflat _ p.1.2 (.inr p.2)
    _ = _ := by
      simp only [Fintype.sum_sigma, sum_const, card_univ, nsmul_eq_mul, cubes]

/-- On a flat term the factors of the majorant for [WL] `eq:family-sum` are summable
by `eq:production-clause`. -/
theorem summable_interactionSize (h : F.IsFullyDressed π c bs a hG)
    (hflat : t.label.NoLargeFields) : Summable F.interactionSize := by
  refine ENNReal.summable_of_tsum_ofReal_ne_top F.interactionSize_nonneg ?_
  have hfin := ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ ↦
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    (h.tsum_productionMadeWeight_le_sum hflat)
  refine ne_top_of_le_ne_top hfin (tsum_le_tsum fun W ↦ ?_)
  by_cases hW : W ∈ F.groups
  · rw [interactionSize_of_mem hW, Set.indicator_of_mem hW,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (h.madeSize_ne_top hflat hW)]
    exact F.exp_mul_madeSize_le_productionMadeWeight c W
  · simp [hW]

/-- The sizes recorded at production on a flat term are summable even with the interaction
weights `e^{θ(W)}` of [WL] `def:dressed-loop`(i), by `eq:production-clause`. -/
theorem summable_exp_mul_madeSize (h : F.IsFullyDressed π c bs a hG)
    (hflat : t.label.NoLargeFields) :
    Summable (F.groups.indicator fun W ↦ Real.exp (F.θ W) * (F.madeSize W).toReal) :=
  h.summable_interactionSize hflat

/-- The product bound for [WL] `eq:family-sum` from `lem:word-norm` and `def:dressed-loop`(i).
It includes the empty family and sets that contribute zero. The insertion bound `‖Y_W‖ ≤ S_W`
is assumed here at the field of evaluation. For pairs in the production spaces it follows
from clause (vii) by `enorm_insertion_le_madeSize`. For sufficiently small coupling,
`PreCouplingConstants.eventually_enorm_insertionAt_le_madeSize` proves it on the support
of the term in a run. -/
theorem norm_familyTerm_le_prod_interactionSize (h : F.IsFullyDressed π c bs a hG)
    (hflat : t.label.NoLargeFields) {x : t.Field}
    (hx : ∀ W ∈ F.groups, ‖F.insertionAt a hG x W‖ₑ ≤ F.madeSize W)
    (s : Finset (TermGroup C γ t.label.ord_le)) :
    ‖F.familyTerm π a hG x s‖ ≤ ∏ W ∈ s, F.interactionSize W := by
  refine (F.toDressedLoopForm.norm_familyTerm_le (π := π)
    (fun _ hs ↦ h.isDressed.norm_interaction_le hs.1) a hG x s).trans ?_
  refine prod_le_prod₀ (fun W _ ↦ Set.indicator_nonneg
    (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) W) fun W _ ↦ ?_
  refine Set.indicator_le_indicator' fun hW ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simpa only [toReal_eNorm] using ENNReal.toReal_mono (h.madeSize_ne_top hflat hW) (hx W hW)

/-- A single summable majorant for [WL] `eq:family-sum` on a flat term works at every
field where the insertions are bounded by their recorded sizes. -/
theorem exists_summable_familyTerm_bound (h : F.IsFullyDressed π c bs a hG)
    (hflat : t.label.NoLargeFields) :
    ∃ B : Finset (TermGroup C γ t.label.ord_le) → ℝ, Summable B ∧
      ∀ x : t.Field, (∀ W ∈ F.groups, ‖F.insertionAt a hG x W‖ₑ ≤ F.madeSize W) →
        ∀ s, ‖F.familyTerm π a hG x s‖ ≤ B s :=
  ⟨_, summable_finsetProd_of_summable_nonneg F.interactionSize_nonneg
    (h.summable_interactionSize hflat),
    fun _ hx ↦ h.norm_familyTerm_le_prod_interactionSize hflat hx⟩

end IsFullyDressed

end CoreLean.WilsonLoop.FullDressedLoopForm
