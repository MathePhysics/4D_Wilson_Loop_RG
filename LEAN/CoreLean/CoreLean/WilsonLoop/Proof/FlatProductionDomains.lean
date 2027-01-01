module

public import CoreLean.WilsonLoop.Proof.FlatCarriedData

/-!
# Domains, holomorphy and sizes of insertions on a flat term

## Main definition

* `FullDressedLoopForm.HasProductionData` collects the three clauses on the insertion of one
  group over the domain of its production: the inclusion of that domain in the recorded one,
  the holomorphy about each real configuration, and the bound by the recorded size.

## Main statements

* `IsFullyDressed.hasProductionData` reads the clauses off a fully dressed form.
* `HasProductionData.flatCarriedData_cast` transfers them to a carried group, and
  `HasProductionData.flatCarriedData_of_mem_madeGroups` to a group made at the new step.
* `hasProductionData_flatCarriedData` gives them for every group of the flat candidate.

## Implementation notes

The clauses concern one group and constrain the insertion only on the production space formed
from the real configurations of the form. A carried group needs the real configurations
of the template at its own production step to be among the old ones, and at no other step.

For the groups made at the new step the clauses are a hypothesis on the template. They are the
obligations of [WL] `lem:new-insertions` and of the flat subtraction. The sums over groups in
[WL] `eq:production-clause` and `eq:species-production` are not treated here.

## References

[WL] `def:dressed-loop`(iii), (vii), `eq:production-space`, `lem:new-insertions`,
`prop:regrouping`, `thm:inductive-step`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.FullDressedLoopForm

variable {N k : ℕ} {G : GaugeGroup N} {C : CubeSystem} {κ : Type*} [DecidableEq κ]
  {γ : κ → List (Bond C.size)} {d : κ → ℕ} {Λ : ℝ}

/-- The clauses of [WL] `def:dressed-loop`(iii), (vii) on the insertion of one group `V` over the
domain `𝒟_V` of its production (`eq:production-space`): the pairs of `𝒟_V` lie in the recorded
domain, the insertion is holomorphic on `𝒮_j(U)|_{X^+_V}` about every real configuration `(U, o)`
of the production step, at the same outer variables `o`, and `sup_{𝒟_V} ‖Y_V‖ + |c_V| ≤ S_V`.
These are three fields of `IsFullyDressed`, restricted to one group. -/
structure HasProductionData {n : ℕ} {v : CoreTerm C G n} (H : FullDressedLoopForm v γ (d := d))
    (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)
    (V : TermGroup C γ v.label.ord_le) : Prop where
  /-- The production space lies in the recorded domain. -/
  domain : ∀ p ∈ H.productionSpace c bs V, p.1 ∈ H.domain V
  /-- The insertion is holomorphic about each real configuration, at its outer variables. -/
  holomorphic : ∀ p ∈ H.realConf (V.1 + 1),
    PairOn.HolomorphicOn G (V.productionNbhd c bs p.1) fun q ↦ H.insertion V q p.2
  /-- The supremum and the subtracted number are bounded by the recorded size. -/
  size : H.productionSup c bs V + ‖H.subtracted V‖ₑ ≤ H.madeSize V

variable {t : CoreTerm C G k} {u : CoreTerm C G (k + 1)}
  {F : FullDressedLoopForm t γ (d := d)} {A : FullDressedLoopForm u γ (d := d)}
  {S : Set (TermGroup C γ t.label.ord_le)} {c : DressedLoopConstants Λ}
  {bs : ℕ → DressedLoopBounds}

/-- Every group of a fully dressed form satisfies the production clauses of [WL]
`def:dressed-loop`(iii), (vii). -/
theorem IsFullyDressed.hasProductionData [Fintype κ] {π : ∀ i, UnitaryRep G (d i)} {a : ℂ}
    {hG : G.LieInput} (hF : F.IsFullyDressed π c bs a hG) {W : TermGroup C γ t.label.ord_le}
    (hW : W ∈ F.groups) : F.HasProductionData c bs W where
  domain := hF.productionSpace_subset_domain W hW
  holomorphic := hF.holomorphicOn_insertion W hW
  size := hF.productionSup_add_le W hW

/-- The supremum of a carried insertion over its production space does not increase if the
template uses only old real configurations at the production step. This inclusion is assumed here
(expected from [WL] `eq:production-space`, `sec:assembly`). -/
theorem productionSup_flatCarriedData_cast_le {W : TermGroup C γ t.label.ord_le}
    (h : A.realConf (W.1 + 1) ⊆ F.realConf (W.1 + 1)) :
    (F.flatCarriedData A S).productionSup c bs (W.castLE (Nat.le_succ k) _ _) ≤
      F.productionSup c bs W := by
  refine iSup₂_le fun p hp ↦ ?_
  rw [flatCarriedData_insertion_cast]
  exact F.enorm_insertion_le_productionSup c bs
    (F.flatCarriedData_productionSpace_cast_subset A S W c bs h hp)

/-- A group made at the new step has the same supremum over its production space in the flat
candidate as in the template ([WL] `eq:production-space`). -/
theorem productionSup_flatCarriedData_of_mem_madeGroups {V : TermGroup C γ u.label.ord_le}
    (hV : V ∈ A.madeGroups) :
    (F.flatCarriedData A S).productionSup c bs V = A.productionSup c bs V := by
  unfold productionSup
  rw [flatCarriedData_insertion_of_mem_madeGroups F A S V hV]
  rfl

namespace HasProductionData

/-- The production clauses of a group of the old form hold for the carried group. Assumed here:
the real configurations of the template at the production step are real configurations of the old
form (expected from [WL] `eq:production-space`, `sec:assembly`). -/
theorem flatCarriedData_cast {W : TermGroup C γ t.label.ord_le} (hW : F.HasProductionData c bs W)
    (h : A.realConf (W.1 + 1) ⊆ F.realConf (W.1 + 1)) :
    (F.flatCarriedData A S).HasProductionData c bs (W.castLE (Nat.le_succ k) _ _) where
  domain p hp := by
    rw [flatCarriedData_domain_cast]
    exact hW.domain p (F.flatCarriedData_productionSpace_cast_subset A S W c bs h hp)
  holomorphic p hp := by
    rw [flatCarriedData_insertion_cast]
    exact hW.holomorphic p (h hp)
  size := by
    rw [flatCarriedData_subtracted_cast, flatCarriedData_madeSize_cast]
    exact (add_le_add_left (productionSup_flatCarriedData_cast_le h) _).trans hW.size

/-- The production clauses of a group made at the new step pass from the template to the flat
candidate ([WL] `def:dressed-loop`(iii), (vii)). -/
theorem flatCarriedData_of_mem_madeGroups {V : TermGroup C γ u.label.ord_le}
    (h : A.HasProductionData c bs V) (hV : V ∈ A.madeGroups) :
    (F.flatCarriedData A S).HasProductionData c bs V where
  domain p hp := by
    rw [flatCarriedData_domain_of_mem_madeGroups F A S V hV]
    exact h.domain p hp
  holomorphic p hp := by
    rw [flatCarriedData_insertion_of_mem_madeGroups F A S V hV]
    exact h.holomorphic p hp
  size := by
    rw [productionSup_flatCarriedData_of_mem_madeGroups hV,
      flatCarriedData_subtracted_of_mem_madeGroups F A S V hV,
      flatCarriedData_madeSize_of_mem_madeGroups F A S V hV]
    exact h.size

end HasProductionData

/-- **The production clauses on the flat candidate** ([WL] `def:dressed-loop`(iii), (vii), in the
step `thm:inductive-step`): every group of `F.flatCarriedData A S` has its production space in its
recorded domain, an insertion holomorphic about the real configurations of its production step, and
the size bound `sup_{𝒟_V} ‖Y_V‖ + |c_V| ≤ S_V`. The old form `F` is fully dressed and `S` consists
of its groups.

Assumed here: at the production step of each group of `S` the real configurations of the template
are among the old ones (expected from `eq:production-space`, `sec:assembly`), and the groups made at
the new step satisfy the clauses in the template (expected from `lem:new-insertions`, the flat
subtraction and the choice of the recorded sizes). -/
theorem hasProductionData_flatCarriedData [Fintype κ] {π : ∀ i, UnitaryRep G (d i)} {a : ℂ}
    {hG : G.LieInput} (hF : F.IsFullyDressed π c bs a hG) (hS : S ⊆ F.groups)
    (hreal : ∀ W ∈ S, A.realConf (W.1 + 1) ⊆ F.realConf (W.1 + 1))
    (hA : ∀ V ∈ A.madeGroups, A.HasProductionData c bs V) :
    ∀ V ∈ (F.flatCarriedData A S).groups, (F.flatCarriedData A S).HasProductionData c bs V := by
  intro V hV
  rw [flatCarriedData_groups] at hV
  rcases hV with ⟨W, hW, rfl⟩ | hV
  · exact (hF.hasProductionData (hS hW)).flatCarriedData_cast (hreal W hW)
  · exact (hA V hV).flatCarriedData_of_mem_madeGroups hV

end CoreLean.WilsonLoop.FullDressedLoopForm
