module

public import CoreLean.WilsonLoop.Proof.HistoryRegularCost
public import CoreLean.WilsonLoop.Proof.StoppedRunAction

/-!
# Splitting the stopped exponent at the last full order

## Main definitions

* `TermAction.firstRegularPartAt` includes the first family's counterterm at one order.
* `DensityCouplings.centeredRegularAt` combines the two centred families before
  subtracting either counterterm.

## Main statements

* `TermAction.eval_eq_lateAction_add_sums` keeps the two families separate through
  order `l` and transfers both later counterterms to `DensityCouplings.lateAction`.
* `CoreTerm.exponent_eq_lateAction_add_sums` gives the resulting complex exponent
  at a field of the term, including the relic terms of the measures.

## The three sums in the comparison

Through the cut, the first family is estimated by its geometric tail. The second
family and the uncollected terms share a separate estimate per determining point.
Both early sums retain the counterterms needed for these estimates.

Above the cut, the families are compared at their actual arguments and at the
trivial configuration. Their centred values enter the third sum along with the
uncollected terms. Neither family contributes a counterterm to this sum.

## Implementation notes

The index `j : Fin n` represents order `j + 1`. Thus the last full order belongs to
the early sums. In Supplement `prop:two-run-stopping` one splits at `l` in run A and
at `l + 1` in run B before comparing real parts. The identity for a single run uses
arbitrary cutoffs and coefficients. For a density with empty large-field region at the
cut, `ParameterConstants.TubeSetting.IsHistoryCoreRun.lateAction_eq` then reduces the
first summand using the coupling flow.

## References

* Supplement `prop:two-run-stopping`, `eq:stopped-density`.
* [WL] `eq:effective-action`, `eq:position-coupling`, `eq:regular-part`.
* Core `eq:density`, `def:density`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

variable {N n l : ℕ} {C : CubeSystem} {P : Type*} {G : GaugeGroup N}
  (T : TermAction N C P) (D : DensityCouplings N C) (d : Label C n)
  (a : ℂ) (hG : G.LieInput) (U : Config N C.size)

/-- The first family of [WL] `eq:regular-part` at order `j + 1`, centred at the trivial
configuration and with its own action counterterm subtracted. -/
def TermAction.firstRegularPartAt (j : Fin n) : ℂ :=
  (∑ z ∈ (C.cells (j + 1) (d.succ_le_k j)).pointsIn (d.innerΛ (j + 1) (d.succ_le_k j)),
    ((D.E (j + 1) (d.succ_le_k j)).sumIn a hG (d.Λ (j + 1)) U z -
      (D.E (j + 1) (d.succ_le_k j)).sumIn a hG (d.Λ (j + 1)) 1 z)) -
    (D.β (j + 1) : ℂ) * weightedAction (T.cutoff (j + 1)) U

/-- The sum of the first family with its counterterms in [WL] `eq:regular-part`. -/
theorem TermAction.firstRegularPart_eq_sum :
    T.firstRegularPart D d a hG U = ∑ j, T.firstRegularPartAt D d a hG U j :=
  rfl

/-- The two centred sums of [WL] `eq:regular-part` at order `j + 1`. In Supplement
`prop:two-run-stopping` this is what remains of the regular part above the cut after
moving both counterterms to the action. -/
def DensityCouplings.centeredRegularAt (j : Fin n) : ℂ :=
  ∑ z ∈ (C.cells (j + 1) (d.succ_le_k j)).pointsIn (d.innerΛ (j + 1) (d.succ_le_k j)),
    ((D.E (j + 1) (d.succ_le_k j)).sumIn a hG (d.Λ (j + 1)) U z -
      (D.E (j + 1) (d.succ_le_k j)).sumIn a hG (d.Λ (j + 1)) 1 z +
      ((D.Ec (j + 1) (d.succ_le_k j)).sumIn a hG (d.Λ (j + 1)) U z -
        (D.Ec (j + 1) (d.succ_le_k j)).sumIn a hG (d.Λ (j + 1)) 1 z))

/-- Combining the two families at one order recovers the joint counterterm of
[WL] `eq:regular-part`. Both subtractions at the trivial configuration remain. -/
theorem TermAction.firstRegularPartAt_add_secondRegularPartAt (j : Fin n) :
    T.firstRegularPartAt D d a hG U j + T.secondRegularPartAt D d a hG U j =
      D.centeredRegularAt d a hG U j -
        ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) * weightedAction (T.cutoff (j + 1)) U := by
  rw [firstRegularPartAt, secondRegularPartAt, DensityCouplings.centeredRegularAt,
    sum_add_distrib, sub_add_sub_comm, Complex.ofReal_add, add_mul]

/-- Above order `l`, the two counterterms in [WL] `eq:regular-part` combine with
the position-dependent action of `eq:position-coupling` to give the action contribution
of Supplement `prop:two-run-stopping`. The uncollected terms stay at their orders.
The cut ranges over `0, …, n`, including the cases of all late or all early orders. -/
theorem TermAction.lateAction_add_sum_eq (l : Fin (n + 1)) :
    D.lateAction T.cutoff l n U +
        (∑ j : Fin n with l.val ≤ j.val,
          (D.centeredRegularAt d a hG U j + T.rPartAt d a hG U j)) =
      -weightedAction (invCouplingSq D.coupling T.cutoff n) U +
        ∑ j : Fin n with l.val ≤ j.val,
          (T.firstRegularPartAt D d a hG U j + T.secondRegularPartAt D d a hG U j +
            T.rPartAt d a hG U j) := by
  simp_rw [DensityCouplings.lateAction_def, firstRegularPartAt_add_secondRegularPartAt,
    sub_add_eq_add_sub]
  rw [sum_sub_distrib, ← add_sub_assoc]
  congr 1
  symm
  -- The counterterm of order `j + 1` has index `j.val` in `Ico l n`.
  refine sum_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
  · exact fun j hj ↦ mem_Ico.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩
  · intro i hi
    obtain ⟨hli, hin⟩ := mem_Ico.mp hi
    exact ⟨⟨i, hin⟩, mem_filter.mpr ⟨mem_univ _, hli⟩, rfl⟩

/-- Split [WL] `eq:effective-action` at order `l` as in Supplement `prop:two-run-stopping`.
Through `l` keep each family with its counterterm and group the uncollected terms with
the second family. Above `l` the counterterms enter `DensityCouplings.lateAction`. -/
theorem TermAction.eval_eq_lateAction_add_sums
    (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) (hl : l ≤ n) :
    T.eval D d a hG U F p h =
      D.lateAction T.cutoff l n U +
      (∑ j : Fin n with j.val < l, T.firstRegularPartAt D d a hG U j) +
      (∑ j : Fin n with j.val < l,
        (T.secondRegularPartAt D d a hG U j + T.rPartAt d a hG U j)) +
      (∑ j : Fin n with l ≤ j.val,
        (D.centeredRegularAt d a hG U j + T.rPartAt d a hG U j)) +
      T.boundaryPart d a hG U F p h - T.const := by
  -- Split all three sums together so the uncollected terms enter exactly once.
  rw [eval, regularPart_eq_firstRegularPart_add_secondRegularPart, firstRegularPart_eq_sum,
    secondRegularPart_eq_sum, rPart_eq_sum, add_assoc (-weightedAction ..),
    ← sum_add_distrib, ← sum_add_distrib,
    ← sum_filter_add_sum_filter_not _ (fun j : Fin n ↦ j.val < l)]
  simp only [not_lt]
  -- Regroup the late terms before separating the two early families.
  rw [add_left_comm (-weightedAction ..),
    ← T.lateAction_add_sum_eq D d a hG U ⟨l, Nat.lt_succ_of_le hl⟩]
  simp only [sum_add_distrib, add_assoc, add_left_comm, add_comm]

/-- The exponent of Core `eq:density` at the field `x`, split for the comparison in
Supplement `eq:stopped-density`. The relic contribution of the measures in Core
`def:density` is added to the effective action after subtracting the constant. -/
theorem CoreTerm.exponent_eq_lateAction_add_sums [CompactSpace G.carrier] [NeZero N]
    (t : CoreTerm C G n) (c : DensityConstants C G) (x : t.Field) (hl : l ≤ n) :
    t.exponent c D x =
      D.lateAction t.action.cutoff l n (t.backgroundConfig x) +
      (∑ j : Fin n with j.val < l, t.action.firstRegularPartAt D t.label (C.spacing 0)
        c.hG (t.backgroundConfig x) j) +
      (∑ j : Fin n with j.val < l,
        (t.action.secondRegularPartAt D t.label (C.spacing 0) c.hG (t.backgroundConfig x) j +
          t.action.rPartAt t.label (C.spacing 0) c.hG (t.backgroundConfig x) j)) +
      (∑ j : Fin n with l ≤ j.val,
        (D.centeredRegularAt t.label (C.spacing 0) c.hG (t.backgroundConfig x) j +
          t.action.rPartAt t.label (C.spacing 0) c.hG (t.backgroundConfig x) j)) +
      t.action.boundaryPart t.label (C.spacing 0) c.hG (t.backgroundConfig x) (t.fluct x)
        (t.pending x) (t.boundaryField x) - t.action.const +
      t.action.relicPart t.label (C.spacing 0) c.hG (t.backgroundConfig x) (t.fluct x)
        (t.pending x) (t.boundaryField x) := by
  rw [exponent, TermAction.eval_eq_lateAction_add_sums (hl := hl)]

end CoreLean.WilsonLoop
