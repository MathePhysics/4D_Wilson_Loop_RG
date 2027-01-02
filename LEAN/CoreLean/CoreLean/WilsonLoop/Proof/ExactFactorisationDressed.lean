module

public import CoreLean.WilsonLoop.Proof.ExactFactorisation

/-!
# Exact factorisation on the support of a labelled term with production bounds

The general statements of `Proof/ExactFactorisation.lean` take as hypotheses the summability of
the insertion norms (and, for the unsplit series, of the scalar activities). This file derives
both at the fields of the support of a labelled term with the production bounds
`DressedLoopForm.HasProductionBounds` and summable weights of the families of attached groups.
At a new step these are available before clause (i) of [WL] `def:dressed-loop` and the
absolute convergence of the family sum, which [WL] derives from `eq:exact-factorisation`
itself; the forms for the classes `IsDressedCore` and `IsDressed` are corollaries.

## Main definitions

* `DressedLoopForm.SummableAttachedFamilyWeight`: the weights of the families of attached groups
  are summable at a field ([WL] `eq:carry-product`).

## Main statements

* `DressedLoopForm.groups_indicator_le_regularWeight_add_attachedFamilyWeight`: the weighted
  insertion of a group is at most its regular weight plus the weight of the singleton family of
  attached groups `{W}`.
* `DressedLoopForm.HasProductionBounds.summable_norm_insertionAt`: the insertion norms are
  summable at every field of the support.
* `DressedLoopForm.HasProductionBounds.summable_norm_familyWord`: the deviation words converge
  absolutely there.
* `DressedLoopForm.HasRootBoundInputs.summable_norm_activity_of_subgas`: the scalar activities
  are summable when they are carried into the reference gas of a trivial term.
* `DressedLoopForm.HasProductionBounds.tsum_unsplitWord_eq_on_support`: [WL]
  `eq:exact-factorisation` at the fields of the support, with no hypothesis on the insertion
  norms; `DressedLoopForm.IsDressedCore.tsum_unsplitWord_eq_on_support` and
  `DressedLoopForm.IsDressed.tsum_unsplitWord_eq_on_support` for the classes.

## Implementation notes

A group is either regular, or attached, and then `{W}` is a family of attached groups. So the
summability of the regular weights (`eq:insertion-bound`, `eq:cross-bound`) and of the weights of
the families of attached groups gives that of all the groups: this is the source's "a family
consists of a family of regular groups and of a family of attached ones" (proof of
`lem:term-bound`) read on singletons. [WL] takes the convergence from `eq:size-bound` and the sum
of the production bounds over all groups instead.

The `_on_support` theorems take the hypothesis on the labelled term `F` whose words are
factorised, the trivial term `F₀` giving the Kotecký–Preiss bound. The `_of_subgas` theorems of
`Proof/ExactFactorisation.lean` take the hypothesis on `F₀` and assume the insertion norms of `F`
summable.

## References

[WL] `eq:multilinear-split`, `eq:exact-factorisation`, `cor:production-bound`, `eq:size-bound`,
`lem:term-bound`, `eq:insertion-bound`, `eq:cross-bound`, `eq:carry-product`,
`lem:reference-gas-term`, `lem:root-bound`.
-/

public section

open Finset PiTensorProduct
open scoped TensorProduct Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.DressedLoopForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] [Fintype κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {π : ∀ c, UnitaryRep G (d c)} {Λ : ℝ}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {x : t.Field}

omit [Fintype κ] in
variable (F) in
/-- The weights of the families of attached groups are summable at the field `x` ([WL]
`eq:carry-product`, summed over the families). The class `IsDressedCore` has it at the fields of
the support (`IsDressedCore.summable_attachedFamilyWeight`). -/
abbrev SummableAttachedFamilyWeight (a : ℂ) (hG : G.LieInput) (x : t.Field) : Prop :=
  Summable (F.attachedFamilyWeight a hG x)

omit [Fintype κ] in
/-- **A group is regular or a singleton family of attached groups**: the weighted insertion
`e^{θ(W)} ‖Y_W‖` of a group is at most its regular weight plus the weight of the family `{W}` of
attached groups ([WL] proof of `lem:term-bound`, read on singletons). -/
theorem groups_indicator_le_regularWeight_add_attachedFamilyWeight
    (W : TermGroup C γ t.label.ord_le) :
    F.groups.indicator (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W ≤
      F.regularWeight a hG x W + F.attachedFamilyWeight a hG x {W} := by
  by_cases hW : W ∈ F.groups
  · rw [Set.indicator_of_mem hW]
    by_cases hA : W ∈ F.attached
    · have hfam : ({W} : Finset _) ∈
          {𝔅 : Finset _ | (𝔅 : Set _) ⊆ F.attached ∧ F.IsFamily 𝔅} :=
        ⟨by simpa using hA, by simpa using hW, isInsertionFamily_singleton W⟩
      rw [attachedFamilyWeight, Set.indicator_of_mem hfam, prod_singleton]
      exact le_add_of_nonneg_left (regularWeight_nonneg x W)
    · rw [regularWeight, Set.indicator_of_mem (show W ∈ F.regularGroups from ⟨hW, hA⟩)]
      exact le_add_of_nonneg_right (F.attachedFamilyWeight_nonneg a hG x _)
  · rw [Set.indicator_of_notMem hW]
    exact add_nonneg (regularWeight_nonneg x W) (F.attachedFamilyWeight_nonneg a hG x _)

omit [Fintype κ] in
/-- **The weighted insertions of all the groups are summable** if those of the regular groups
and the weights of the families of attached groups are ([WL] proof of `lem:term-bound`:
"a family consists of a family of regular groups and of a family of attached ones"). -/
theorem summable_groups_indicator_of_regularWeight_of_attachedFamilyWeight
    (hr : Summable (F.regularWeight a hG x)) (ha : F.SummableAttachedFamilyWeight a hG x) :
    Summable (F.groups.indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) :=
  (hr.add (ha.comp_injective Finset.singleton_injective)).of_nonneg_of_le
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
    groups_indicator_le_regularWeight_add_attachedFamilyWeight

/-! ### Production bounds -/

namespace HasProductionBounds

omit [Fintype κ] in
/-- **The weighted insertions of all the groups are summable at every field of the support**
of a labelled term with production bounds and summable attached-family weights ([WL]
`lem:term-bound`): the regular groups by `eq:insertion-bound` and `eq:cross-bound`, the attached
ones by the hypothesis `ha` (`eq:carry-product`). -/
theorem summable_groups_indicator [Finite κ] (h : F.HasProductionBounds c b a hG)
    (hx : t.integrand x ≠ 0) (ha : F.SummableAttachedFamilyWeight a hG x) :
    Summable (F.groups.indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) :=
  let := Fintype.ofFinite κ
  summable_groups_indicator_of_regularWeight_of_attachedFamilyWeight
    (h.summable_and_tsum_regular_le_add hx).1 ha

omit [Fintype κ] in
/-- **The insertion norms are summable at every field of the support** of a labelled term with
production bounds and summable attached-family weights, since `θ ≥ 0`. This is the convergence
which [WL] takes from `eq:size-bound` for `eq:exact-factorisation`; here it comes from
`eq:insertion-bound`, `eq:cross-bound` and `eq:carry-product`. -/
theorem summable_norm_insertionAt [Finite κ] (h : F.HasProductionBounds c b a hG)
    (hx : t.integrand x ≠ 0) (ha : F.SummableAttachedFamilyWeight a hG x) :
    Summable fun W : F.groups ↦ ‖F.insertionAt a hG x W‖ := by
  refine (summable_subtype_iff_indicator.mpr (h.summable_groups_indicator hx ha)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun W ↦ ?_
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (h.θ_nonneg W W.2))

variable (π)

/-- **The deviation words converge absolutely at every field of the support** of a labelled term
with production bounds and summable attached-family weights ([WL] `eq:multilinear-split`). -/
theorem summable_norm_familyWord (h : F.HasProductionBounds c b a hG)
    (hx : t.integrand x ≠ 0) (ha : F.SummableAttachedFamilyWeight a hG x) :
    Summable fun B ↦ ‖F.familyWord π a hG x B‖ :=
  F.summable_norm_familyWord π a hG x (h.summable_norm_insertionAt hx ha)

end HasProductionBounds

omit [Fintype κ] in
/-- **The scalar activities of a labelled term are summable** if, on a set `S` of made groups
containing all those with nonzero activity, they are carried by an embedding into the reference
gas of a trivial term with the inputs of [WL] `lem:root-bound`. The embedding is assumed here
(expected from `lem:reference-gas-term`). -/
theorem HasRootBoundInputs.summable_norm_activity_of_subgas [Finite κ]
    {t₀ : CoreTerm C G k} {F₀ : DressedLoopForm t₀ γ (d := d)}
    (h₀ : F₀.HasRootBoundInputs c b) (hZ : t₀.label.NoLargeFields)
    (S : Set F.madeGroups) (hS : ∀ W, W ∉ S → F.referenceGas.activity W = 0)
    (i : S ↪ F₀.madeGroups) (hi : F.referenceGas.comap Subtype.val = F₀.referenceGas.comap i) :
    Summable fun W ↦ ‖F.referenceGas.activity W‖ := by
  have hs : Summable fun W : S ↦ ‖F.referenceGas.activity W‖ :=
    ((h₀.summable_subtracted_mul_exp hZ).comp_injective i.injective).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun W ↦ by
        have := c.ν_pos
        have := (i W).1.2.size_pos
        exact F.norm_activity_le_of_comap_eq hi W (by positivity)
  exact (Subtype.val_injective.summable_iff fun W hW ↦ by
    rw [hS W fun h ↦ hW ⟨⟨W, h⟩, rfl⟩, norm_zero]).mp hs

namespace HasProductionBounds

variable (π)

/-- **Absolute convergence before the split** in [WL] `eq:exact-factorisation` at every field of
the support of a labelled term with production bounds and summable attached-family weights. The
scalar activities are carried into a trivial term by an embedding, assumed here (expected from
`lem:reference-gas-term`). -/
theorem summable_norm_unsplitWord_of_subgas (h : F.HasProductionBounds c b a hG)
    (hx : t.integrand x ≠ 0) (ha : F.SummableAttachedFamilyWeight a hG x)
    {t₀ : CoreTerm C G k} {F₀ : DressedLoopForm t₀ γ (d := d)}
    (h₀ : F₀.HasRootBoundInputs c b) (hZ : t₀.label.NoLargeFields)
    (S : Set F.madeGroups) (hS : ∀ W, W ∉ S → F.referenceGas.activity W = 0)
    (i : S ↪ F₀.madeGroups) (hi : F.referenceGas.comap Subtype.val = F₀.referenceGas.comap i) :
    Summable fun B ↦ ‖F.unsplitWord π a hG x B‖ :=
  F.summable_norm_unsplitWord π a hG x (h₀.summable_norm_activity_of_subgas hZ S hS i hi)
    (h.summable_norm_insertionAt hx ha)

/-- **[WL] `eq:exact-factorisation` at every field of the support** of a labelled term with
production bounds and summable attached-family weights, the Kotecký–Preiss bound being carried
from a trivial term. The embedding (expected from `lem:reference-gas-term`) and the smallness
condition of `lem:root-bound` are assumed here. Unlike
`HasRootBoundInputs.tsum_unsplitWord_eq_of_subgas`, whose hypothesis is on the trivial term, the
summability of the insertion norms is not assumed. -/
theorem tsum_unsplitWord_eq_on_support (h : F.HasProductionBounds c b a hG)
    (hx : t.integrand x ≠ 0) (ha : F.SummableAttachedFamilyWeight a hG x)
    {t₀ : CoreTerm C G k} {F₀ : DressedLoopForm t₀ γ (d := d)}
    (h₀ : F₀.HasRootBoundInputs c b) (hZ : t₀.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (S : Set F.madeGroups) (hS : ∀ W, W ∉ S → F.referenceGas.activity W = 0)
    (i : S ↪ F₀.madeGroups) (hi : F.referenceGas.comap Subtype.val = F₀.referenceGas.comap i) :
    ∑' B, F.unsplitWord π a hG x B =
      F.referenceGas.partitionFunction * (t.leadingWord π γ x + F.familySum π a hG x) :=
  h₀.tsum_unsplitWord_eq_of_subgas F π a hG x hZ hρ S hS i hi (h.summable_norm_insertionAt hx ha)

end HasProductionBounds

/-! ### The classes -/

namespace IsDressedCore

/-- The insertion norms of a dressed loop are summable at every field of its support
(`HasProductionBounds.summable_norm_insertionAt`). -/
theorem summable_norm_insertionAt (h : F.IsDressedCore π c b a hG) (hx : t.integrand x ≠ 0) :
    Summable fun W : F.groups ↦ ‖F.insertionAt a hG x W‖ :=
  h.toHasProductionBounds.summable_norm_insertionAt hx (h.summable_attachedFamilyWeight x hx)

/-- The deviation words of a dressed loop converge absolutely at every field of its support
(`HasProductionBounds.summable_norm_familyWord`). -/
theorem summable_norm_familyWord (h : F.IsDressedCore π c b a hG) (hx : t.integrand x ≠ 0) :
    Summable fun B ↦ ‖F.familyWord π a hG x B‖ :=
  F.summable_norm_familyWord π a hG x (h.summable_norm_insertionAt hx)

/-- Absolute convergence before the split in [WL] `eq:exact-factorisation` at every field of the
support of a dressed loop (`HasProductionBounds.summable_norm_unsplitWord_of_subgas`). -/
theorem summable_norm_unsplitWord_of_subgas (h : F.IsDressedCore π c b a hG)
    (hx : t.integrand x ≠ 0)
    {t₀ : CoreTerm C G k} {F₀ : DressedLoopForm t₀ γ (d := d)}
    (h₀ : F₀.HasRootBoundInputs c b) (hZ : t₀.label.NoLargeFields)
    (S : Set F.madeGroups) (hS : ∀ W, W ∉ S → F.referenceGas.activity W = 0)
    (i : S ↪ F₀.madeGroups) (hi : F.referenceGas.comap Subtype.val = F₀.referenceGas.comap i) :
    Summable fun B ↦ ‖F.unsplitWord π a hG x B‖ :=
  h.toHasProductionBounds.summable_norm_unsplitWord_of_subgas π hx
    (h.summable_attachedFamilyWeight x hx) h₀ hZ S hS i hi

/-- [WL] `eq:exact-factorisation` at every field of the support of a dressed loop
(`HasProductionBounds.tsum_unsplitWord_eq_on_support`). -/
theorem tsum_unsplitWord_eq_on_support (h : F.IsDressedCore π c b a hG)
    (hx : t.integrand x ≠ 0)
    {t₀ : CoreTerm C G k} {F₀ : DressedLoopForm t₀ γ (d := d)}
    (h₀ : F₀.HasRootBoundInputs c b) (hZ : t₀.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (S : Set F.madeGroups) (hS : ∀ W, W ∉ S → F.referenceGas.activity W = 0)
    (i : S ↪ F₀.madeGroups) (hi : F.referenceGas.comap Subtype.val = F₀.referenceGas.comap i) :
    ∑' B, F.unsplitWord π a hG x B =
      F.referenceGas.partitionFunction * (t.leadingWord π γ x + F.familySum π a hG x) :=
  h.toHasProductionBounds.tsum_unsplitWord_eq_on_support π hx
    (h.summable_attachedFamilyWeight x hx) h₀ hZ hρ S hS i hi

end IsDressedCore

/-- [WL] `eq:exact-factorisation` at every field of the support, for the full class `IsDressed`
on the labelled term (`HasProductionBounds.tsum_unsplitWord_eq_on_support`). Not to be confused
with `tsum_unsplitWord_eq_of_subgas`, where the trivial term is dressed. -/
theorem IsDressed.tsum_unsplitWord_eq_on_support (h : F.IsDressed π c b a hG)
    (hx : t.integrand x ≠ 0)
    {t₀ : CoreTerm C G k} {F₀ : DressedLoopForm t₀ γ (d := d)}
    (h₀ : F₀.HasRootBoundInputs c b) (hZ : t₀.label.NoLargeFields)
    (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * b.productionBound ≤ c.ν)
    (S : Set F.madeGroups) (hS : ∀ W, W ∉ S → F.referenceGas.activity W = 0)
    (i : S ↪ F₀.madeGroups) (hi : F.referenceGas.comap Subtype.val = F₀.referenceGas.comap i) :
    ∑' B, F.unsplitWord π a hG x B =
      F.referenceGas.partitionFunction * (t.leadingWord π γ x + F.familySum π a hG x) :=
  h.toIsDressedCore.tsum_unsplitWord_eq_on_support hx h₀ hZ hρ S hS i hi

end CoreLean.WilsonLoop.DressedLoopForm
