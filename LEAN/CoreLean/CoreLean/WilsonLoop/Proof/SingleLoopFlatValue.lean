module

public import CoreLean.WilsonLoop.Proof.FullyDressed
public import CoreLean.WilsonLoop.Proof.KeepGroupValue

/-!
# The value of a single dressed loop at the reference data

## Main definitions and statements

* `DressedLoopForm.WrappingVanishesAtReference` states the vanishing of the wrapping
  insertions after flat subtraction.
* `DressedLoopForm.familySum_eq_zero_of_insertionAt_eq_zero` removes the sum over
  nonempty families in [WL] `eq:dressed-loop` at a field where every insertion vanishes.
* `FullDressedLoopForm.IsFullyDressed.value_eq_mul_exp_constant` evaluates the form at
  such a field for at most one loop, under the reference hypotheses of `lem:flat-values`.

## Implementation notes

The evaluation is pointwise. It does not require continuity of the sum or any restriction
on the activities of the reference gas. The scalar part of a one-loop insertion is subtracted
in [WL] `eq:exact-factorisation`. The strong class records the resulting vanishing for the
deviation species. For the wrapping species it is assumed here.

## References

* [WL] `def:dressed-loop`(ii)–(iv), `eq:dressed-loop`, `eq:exact-factorisation`,
  `lem:flat-values`, `eq:flat-value`.
-/

public section

open CoreLean Finset

namespace CoreLean.WilsonLoop

/-- If every group of the form has zero insertion at `x`, the nonempty families in
[WL] `eq:dressed-loop` contribute zero at `x`, for any number of loops. -/
theorem DressedLoopForm.familySum_eq_zero_of_insertionAt_eq_zero
    {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k}
    {κ : Type*} [DecidableEq κ] [Fintype κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
    (F : DressedLoopForm t γ (d := d)) (π : ∀ i, UnitaryRep G (d i))
    (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (hz : ∀ W ∈ F.groups, F.insertionAt a hG x W = 0) :
    F.familySum π a hG x = 0 := by
  rw [DressedLoopForm.familySum,
    ← F.indicator_familyTerm_eq_self π a hG x ∅ (fun W hW _ ↦ hz W hW)]
  refine (tsum_congr fun B ↦ ?_).trans tsum_zero
  rw [Set.indicator_apply_eq_zero]
  rintro ⟨W, hW⟩
  apply Set.indicator_of_notMem
  exact fun h ↦ Set.notMem_empty W (h hW)

/-- The wrapping species of [WL] `def:dressed-loop`(ii) have zero insertion at the trivial
field with zero current and outer variables. This is assumed in the single-loop evaluation
of `lem:flat-values`, where it is expected from the subtraction in `eq:exact-factorisation`.
The strong class only imposes this vanishing on the deviation species. -/
@[expose] def DressedLoopForm.WrappingVanishesAtReference
    {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k}
    {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
    (F : DressedLoopForm t γ (d := d)) : Prop :=
  ∀ W, F.IsWrappingSpecies W → F.insertion W PairOn.trivial 0 = 0

/-- The scalar evaluation of [WL] `lem:flat-values` (`eq:flat-value`) for a fully dressed
form on a term without large fields, with at most one loop and positive-dimensional
representations. We assume a trivial background and zero outer variables at `x` (expected
from `lem:flat-values`). We also assume that wrapping insertions vanish at the reference
data (expected from the subtraction in `eq:exact-factorisation`). -/
theorem FullDressedLoopForm.IsFullyDressed.value_eq_mul_exp_constant
    {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k}
    {κ : Type*} [DecidableEq κ] [Fintype κ] [Subsingleton κ]
    {γ : κ → List (Bond C.size)} {d : κ → ℕ} [∀ i, NeZero (d i)]
    {F : FullDressedLoopForm t γ (d := d)} {π : ∀ i, UnitaryRep G (d i)}
    {Λ : ℝ} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
    {a : ℂ} {hG : G.LieInput} (h : F.IsFullyDressed π c bs a hG)
    (hflat : t.label.NoLargeFields) (x : t.Field)
    (hb : t.backgroundField x = 1) (ho : t.outerVariables x = 0)
    (hw : F.WrappingVanishesAtReference) (κ₀ : ℂ) :
    F.value π a hG κ₀ x = κ₀ * Complex.exp F.constant := by
  have hz : ∀ W ∈ F.groups, F.insertionAt a hG x W = 0 := by
    intro W hW
    have ha : W ∉ F.attached := by simp [h.isDressed.attached_eq_empty hflat]
    have hc : ¬W.2.IsCross :=
      Nat.not_le_of_lt (Nat.lt_succ_of_le (card_le_one_of_subsingleton W.2.loops))
    rw [DressedLoopForm.insertionAt, CoreTerm.backgroundConfig_eq, hb, GField.toConfig_one,
      PairOn.ofCurrent_one, ho]
    exact (F.isDeviationSpecies_or_isWrappingSpecies hW ha hc).elim
      (h.insertion_trivial W) (hw W)
  have hword : t.leadingWord π γ x = 1 := by
    rw [CoreTerm.leadingWord, hb, GField.leadingWord]
    refine prod_eq_one fun i _ ↦ ?_
    have hhol : (1 : GField G C.size).hol (γ i) = 1 :=
      Subtype.ext (Config.hol_one (γ i))
    rw [← UnitaryRep.coe_apply_hol, hhol, map_one, ntrL_apply]
    exact ntr_one
  have he : F.exponent = F.constant := by
    simp [DressedLoopForm.exponent, h.isDressed.localTerm_eq_zero hflat]
  rw [DressedLoopForm.value, he, hword, F.familySum_eq_zero_of_insertionAt_eq_zero π a hG x hz,
    add_zero, mul_one]

end CoreLean.WilsonLoop
