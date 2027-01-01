module

public import CoreLean.WilsonLoop.Proof.CarriedProduction
public import CoreLean.WilsonLoop.Proof.CarriedCastLE

/-!
# Production bounds on a flat successor

## Main definition

* `FullDressedLoopForm.ProductionBoundsAt` collects the three sums with the recorded
  size at a single production scale in [WL] `def:dressed-loop`(vii).

## Main statements

* `productionBoundsAt_flatCarriedData_last_iff` identifies the last-scale bounds
  with those of the template when its newly made groups are unattached.
* `productionBoundsAt_flatCarriedData` supplies the bounds at every scale of the
  flat successor from the earlier dressed form and these last-scale bounds.

## Implementation notes

The sums at the last scale see only the newly made groups. Earlier sums compare
along the embedding of the selected groups, with the same recorded sizes.

## References

[WL] `eq:production-clause`, `eq:species-production`, `prop:regrouping`,
`prop:carried-real`, `thm:inductive-step`, `sec:assembly`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop.FullDressedLoopForm

variable {N k : ℕ} {G : GaugeGroup N} {C : CubeSystem}
  {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
  {t : CoreTerm C G k} {u : CoreTerm C G (k + 1)} {Λ : ℝ}
  {F : FullDressedLoopForm t γ (d := d)} {A : FullDressedLoopForm u γ (d := d)}
  {S : Set (TermGroup C γ t.label.ord_le)} {c : DressedLoopConstants Λ}

/-- At every traversal or cube of step `j`, the recorded production weights of the
groups made there satisfy [WL] `eq:production-clause` for all groups and
`eq:species-production` for the cross species and the wrapping species. -/
def ProductionBoundsAt {n : ℕ} {v : CoreTerm C G n}
    (H : FullDressedLoopForm v γ (d := d)) (c : DressedLoopConstants Λ)
    (b : DressedLoopBounds) (j : ℕ) (hj : j ≤ n) : Prop :=
  ∀ p : (κ × ℕ) ⊕ (C.pi j (hj.trans v.label.ord_le)).Idx,
    (∑' V, {V | V ∈ H.groups ∧ V.IsMadeAtStep j (hj.trans v.label.ord_le) p}.indicator
      (H.productionMadeWeight c) V ≤ ENNReal.ofReal b.productionBound) ∧
    (∑' V, {V | H.IsCrossSpecies V ∧ V.IsMadeAtStep j (hj.trans v.label.ord_le) p}.indicator
      (H.productionMadeWeight c) V ≤ ENNReal.ofReal b.crossProductionBound) ∧
    (∑' V, {V | H.IsWrappingSpecies V ∧ V.IsMadeAtStep j (hj.trans v.label.ord_le) p}.indicator
      (H.productionMadeWeight c) V ≤ ENNReal.ofReal b.wrapProductionBound)

section LastStep

variable (F A S c)

/-- The sums in [WL] `eq:production-clause` at a place of the last step agree for
any two tests that agree on the newly made groups. -/
private theorem tsum_productionMadeWeight_flatCarriedData
    (p : (κ × ℕ) ⊕ (C.pi (k + 1) u.label.ord_le).Idx)
    (P Q : TermGroup C γ u.label.ord_le → Prop) (hPQ : ∀ V ∈ A.madeGroups, P V ↔ Q V) :
    ∑' V, {V | (V ∈ (F.flatCarriedData A S).groups ∧ P V) ∧ V.IsMadeAt p}.indicator
        ((F.flatCarriedData A S).productionMadeWeight c) V =
      ∑' V, {V | (V ∈ A.groups ∧ Q V) ∧ V.IsMadeAt p}.indicator
        (A.productionMadeWeight c) V := by
  classical
  refine tsum_congr fun V ↦ ?_
  have hm : V ∈ (F.flatCarriedData A S).madeGroups ↔ V ∈ A.madeGroups := by
    rw [flatCarriedData_madeGroups]
  by_cases hV : V ∈ A.madeGroups
  · have hw : (F.flatCarriedData A S).productionMadeWeight c V = A.productionMadeWeight c V := by
      rw [productionMadeWeight_eq, productionMadeWeight_eq,
        F.flatCarriedData_θ_of_mem_madeGroups A S V hV,
        F.flatCarriedData_madeSize_of_mem_madeGroups A S V hV]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, (hm.mpr hV).1, hV.1, hPQ V hV, hw]
  · -- A contributing group at this place would have been made at the last step.
    refine (Set.indicator_of_notMem ?_ _).trans (Set.indicator_of_notMem ?_ _).symm
    · exact fun h ↦ hV (hm.mp ((DressedLoopForm.mem_madeGroups _).mpr ⟨h.1.1, h.2.1⟩))
    · exact fun h ↦ hV ((DressedLoopForm.mem_madeGroups _).mpr ⟨h.1.1, h.2.1⟩)

/-- The last-scale clauses [WL] `eq:production-clause` and `eq:species-production` are
unchanged by carrying any selection of old groups. The newly made groups are assumed
unattached here (expected from `prop:regrouping` on the flat term). -/
theorem productionBoundsAt_flatCarriedData_last_iff {b : DressedLoopBounds}
    (hatt : ∀ V ∈ A.madeGroups, V ∉ A.attached) :
    (F.flatCarriedData A S).ProductionBoundsAt c b (k + 1) le_rfl ↔
      A.ProductionBoundsAt c b (k + 1) le_rfl := by
  unfold ProductionBoundsAt
  refine forall_congr' fun p ↦ ?_
  have hall := F.tsum_productionMadeWeight_flatCarriedData A S c p
    (fun _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  simp only [and_true] at hall
  have hspecies (P : TermGroup C γ u.label.ord_le → Prop) :=
    F.tsum_productionMadeWeight_flatCarriedData A S c p
      (fun V ↦ V ∉ (F.flatCarriedData A S).attached ∧ P V)
      (fun V ↦ V ∉ A.attached ∧ P V) (fun V hV ↦ by simp [hatt V hV])
  simp only [TermGroup.isMadeAtStep_iff_isMadeAt, DressedLoopForm.IsCrossSpecies,
    DressedLoopForm.IsWrappingSpecies]
  rw [hall, hspecies (fun V ↦ V.2.IsCross), hspecies (fun V ↦ ¬V.2.IsCross ∧ ¬V.Embeds)]

end LastStep

variable {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  [Fintype κ] {π : ∀ i, UnitaryRep G (d i)}

/-- The three production bounds of [WL] `def:dressed-loop`(vii) at every step of
the flat successor in `thm:inductive-step`. The selection of surviving old groups
is arbitrary. Absence of attachments among the newly made groups is assumed here
(expected from `prop:regrouping` on the flat term), as are their bounds (expected from
`cor:production-bound` and `lem:cross-wrapping`(i) for the ordinary step). -/
theorem productionBoundsAt_flatCarriedData
    (hF : F.IsFullyDressed π c bs a hG) (hS : S ⊆ F.groups)
    (hℓ : t.label.NoLargeFields) (hatt : ∀ V ∈ A.madeGroups, V ∉ A.attached)
    (hA : A.ProductionBoundsAt c (bs (k + 1)) (k + 1) le_rfl) :
    ∀ j (hj : j ≤ k + 1), (F.flatCarriedData A S).ProductionBoundsAt c (bs j) j hj := by
  intro j hj
  rcases Nat.le_succ_iff.mp hj with hjk | rfl
  · have hcarry := F.flatCarriedData_carries A hS
    intro p
    exact hF.tsum_productionMadeWeight_le_of_carried (H := F.flatCarriedData A S) hℓ
      (Nat.le_succ k) (fun W hW ↦ ⟨hcarry.mem_groups W hW,
        (F.flatCarriedData_madeSize_cast A S W).le, hcarry.θ_le W hW⟩) hjk p
  · exact (F.productionBoundsAt_flatCarriedData_last_iff A S c hatt).mpr hA

end CoreLean.WilsonLoop.FullDressedLoopForm
