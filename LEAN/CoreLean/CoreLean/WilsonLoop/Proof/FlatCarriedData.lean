module

public import CoreLean.WilsonLoop.Proof.CarriedProduction

/-!
# Carried and newly made groups on a flat term

## Main definitions

* `FullDressedLoopForm.flatCarriedData` combines selected old groups with the groups made
  at the successor step. A template supplies the new data and the ambient fields of the form.

## Main statements

* `cast_mem_flatCarriedData_groups` and `flatCarriedData_madeGroups` recover the two parts.
* The projection lemmas for `flatCarriedData` give the insertion function, the field `domain`
  and the numerical data on each part.
* `flatCarriedData_productionSpace_cast` and `flatCarriedData_productionSpace_cast_subset`
  compare production spaces using the real configurations at the production step.
* `flatCarriedData_clusterNumber` identifies the cluster numbers of the new reference gas.
* `hasProductionTheta_flatCarriedData` transfers the choice of exponent in [WL] `sec:assembly`.

## Implementation notes

The production index determines which form to read. Its value determines the grid, so both
the dependence set and the tensor factors of a carried insertion stay definitionally equal.
The choice of `S ⊆ F.groups` corresponding to the single-member classes of [WL]
`def:groups-of-step` is separate from the construction.

The template `A` is arbitrary. To retain the history of `F` in [WL] `sec:assembly`, the
assembly must arrange agreement of the following data.

* For `1 ≤ j ≤ k`, equality of `A.realConf j` and `F.realConf j` preserves the production
  spaces of [WL] `eq:production-space`. The inclusion `A.realConf j ⊆ F.realConf j` suffices
  to transfer `productionSpace_subset_domain`, `holomorphicOn_insertion` and
  `productionSup_add_le` of `IsFullyDressed` on the selected groups with the same bounds.
* The earlier scalar data are `F.constant` and `F.localTerm j` for `j < k`. The template
  must keep the constant and agree on these terms at the corresponding cast indices.
* On casts of two carried groups, `A.Incompatible` must agree with `F.Incompatible`
  on the original groups ([WL] `def:groups-of-step`).

The estimates for the new reference gas, in particular the sum over clusters incompatible
with a carried group, remain separate from this construction.

## References

[WL] `def:dressed-loop`(i)–(iii), (vii), `def:groups-of-step`, `prop:regrouping`,
`prop:carried-real`, `eq:production-space`, `sec:reference-gas`, `sec:assembly`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.FullDressedLoopForm

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ}
  {κ : Type*} {γ : κ → List (Bond C.size)}

namespace flatCarriedData

variable (hk : k ≤ C.k) {hu : k + 1 ≤ C.k} {β : TermGroup C γ hu → Type*}
  (new : ∀ V, β V)
  (old : ∀ W : TermGroup C γ hk, β (W.castLE (Nat.le_succ k) _ _))

/-- Split a dependent group field of [WL] `def:dressed-loop` by production index.
The type of the earlier value is the fibre at its cast. -/
def byProduction (V : TermGroup C γ hu) : β V :=
  if h : V.1.val < k then old ⟨⟨V.1.val, h⟩, V.2⟩ else new V

/-- The earlier indices read from the old form ([WL] `prop:carried-real`). -/
@[simp] theorem byProduction_cast (W : TermGroup C γ hk) :
    byProduction hk new old (W.castLE (Nat.le_succ k) _ _) = old W := by
  simp [byProduction]

/-- The last index reads from the new form ([WL] `def:groups-of-step`). -/
theorem byProduction_of_last (V : TermGroup C γ hu) (h : V.1.val + 1 = k + 1) :
    byProduction hk new old V = new V := by
  simp [byProduction, (Nat.succ.inj h).ge.not_gt]

end flatCarriedData

variable [DecidableEq κ] {d : κ → ℕ} {t : CoreTerm C G k} {u : CoreTerm C G (k + 1)}
  (F : FullDressedLoopForm t γ (d := d)) (A : FullDressedLoopForm u γ (d := d))
  (S : Set (TermGroup C γ t.label.ord_le))

open flatCarriedData

/-- The flat candidate of [WL] `sec:assembly` after `prop:regrouping`. It is intended for
terms without large-field regions. Keep the ambient data of `A` and set the attached groups
and atoms to be empty. The old groups in `S` keep their insertion functions and the field
`domain`. At every earlier index the old functions give the extension outside that field. -/
def flatCarriedData : FullDressedLoopForm u γ (d := d) :=
  { A with
    groups :=
      TermGroup.castLE (Nat.le_succ k) t.label.ord_le u.label.ord_le '' S ∪ A.madeGroups
    attached := ∅
    atoms := fun _ ↦ ∅
    θ := byProduction t.label.ord_le A.θ F.θ
    perInsertionCoeff := byProduction t.label.ord_le A.perInsertionCoeff F.perInsertionCoeff
    madeSize := byProduction t.label.ord_le A.madeSize F.madeSize
    subtracted := byProduction t.label.ord_le A.subtracted F.subtracted
    insertion := byProduction t.label.ord_le A.insertion F.insertion
    domain := byProduction t.label.ord_le A.domain F.domain }

/-- The two sets of groups in [WL] `sec:assembly`, with the old index viewed at order
`k + 1`. -/
theorem flatCarriedData_groups :
    (F.flatCarriedData A S).groups =
      TermGroup.castLE (Nat.le_succ k) t.label.ord_le u.label.ord_le '' S ∪ A.madeGroups :=
  rfl

/-- The flat candidate has no attached groups ([WL] `def:dressed-loop`(ii)). -/
@[simp] theorem flatCarriedData_attached : (F.flatCarriedData A S).attached = ∅ := rfl

/-- The flat candidate has no atoms at any step ([WL] `def:dressed-loop`(ii)). -/
@[simp] theorem flatCarriedData_atoms (j : ℕ) : (F.flatCarriedData A S).atoms j = ∅ := rfl

/-- The template supplies the relation used for [WL] `def:groups-of-step`. -/
@[simp] theorem flatCarriedData_Incompatible :
    (F.flatCarriedData A S).Incompatible = A.Incompatible := rfl

/-- The real configurations at every step come from the template ([WL] `eq:production-space`). -/
@[simp] theorem flatCarriedData_realConf :
    (F.flatCarriedData A S).realConf = A.realConf := rfl

/-- The template supplies the successor step space ([WL] `def:dressed-loop`(iii)). -/
@[simp] theorem flatCarriedData_stepSpace :
    (F.flatCarriedData A S).stepSpace = A.stepSpace := rfl

/-- The candidate takes the template's scalar constant ([WL] `sec:assembly`). -/
@[simp] theorem flatCarriedData_constant :
    (F.flatCarriedData A S).constant = A.constant := rfl

/-- The template supplies the local terms at every index ([WL] `sec:assembly`). -/
@[simp] theorem flatCarriedData_localTerm :
    (F.flatCarriedData A S).localTerm = A.localTerm := rfl

/-- Exactly the selected groups survive the cast in [WL] `sec:assembly`. -/
@[simp] theorem cast_mem_flatCarriedData_groups (W : TermGroup C γ t.label.ord_le) :
    W.castLE (Nat.le_succ k) _ _ ∈ (F.flatCarriedData A S).groups ↔ W ∈ S := by
  rw [flatCarriedData_groups, Set.mem_union, (TermGroup.castLE ..).injective.mem_set_image]
  simp [W.1.isLt.ne]

/-- The candidate keeps exactly the groups made at this step in the template
([WL] `def:groups-of-step`, `sec:assembly`). -/
@[simp] theorem flatCarriedData_madeGroups :
    (F.flatCarriedData A S).madeGroups = A.madeGroups := by
  ext V
  rw [DressedLoopForm.mem_madeGroups, flatCarriedData_groups, Set.mem_union]
  constructor
  · rintro ⟨hV | hV, hstep⟩
    · have hle := (TermGroup.mem_range_castLE _).mp (Set.image_subset_range _ _ hV)
      exact ((Nat.lt_succ_of_le hle).ne hstep).elim
    · exact hV
  · exact fun hV ↦ ⟨Or.inr hV, hV.2⟩

/-! ### Groups at earlier production steps -/

section

variable (W : TermGroup C γ t.label.ord_le)

/-- A carried group keeps its interaction exponent `θ(W)` ([WL] `def:dressed-loop`(i)). -/
@[simp] theorem flatCarriedData_θ_cast :
    (F.flatCarriedData A S).θ (W.castLE (Nat.le_succ k) _ _) = F.θ W :=
  byProduction_cast t.label.ord_le A.θ F.θ W

/-- A carried group keeps its coefficient `b_W` ([WL] `eq:per-insertion`). -/
@[simp] theorem flatCarriedData_perInsertionCoeff_cast :
    (F.flatCarriedData A S).perInsertionCoeff (W.castLE (Nat.le_succ k) _ _) =
      F.perInsertionCoeff W :=
  byProduction_cast t.label.ord_le A.perInsertionCoeff F.perInsertionCoeff W

/-- A carried group keeps its recorded size `S_W` ([WL] `def:dressed-loop`(vii)). -/
@[simp] theorem flatCarriedData_madeSize_cast :
    (F.flatCarriedData A S).madeSize (W.castLE (Nat.le_succ k) _ _) = F.madeSize W :=
  byProduction_cast t.label.ord_le A.madeSize F.madeSize W

/-- A carried group keeps its subtracted scalar `c_W` ([WL] `sec:reference-gas`). -/
@[simp] theorem flatCarriedData_subtracted_cast :
    (F.flatCarriedData A S).subtracted (W.castLE (Nat.le_succ k) _ _) = F.subtracted W :=
  byProduction_cast t.label.ord_le A.subtracted F.subtracted W

/-- A carried group keeps its insertion function `Y_W` ([WL] `prop:carried-real`(i)). -/
@[simp] theorem flatCarriedData_insertion_cast :
    (F.flatCarriedData A S).insertion (W.castLE (Nat.le_succ k) _ _) = F.insertion W :=
  byProduction_cast t.label.ord_le A.insertion F.insertion W

/-- A carried group keeps its field `domain` ([WL] `def:dressed-loop`(iii)). -/
@[simp] theorem flatCarriedData_domain_cast :
    (F.flatCarriedData A S).domain (W.castLE (Nat.le_succ k) _ _) = F.domain W :=
  byProduction_cast t.label.ord_le A.domain F.domain W

variable {Λ : ℝ} (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)

/-- A carried group's production space is contained in its old one if the template uses
only old real configurations at its production step. This inclusion of configurations is
assumed here (expected from [WL] `eq:production-space`, `sec:assembly`). -/
theorem flatCarriedData_productionSpace_cast_subset
    (h : A.realConf (W.1 + 1) ⊆ F.realConf (W.1 + 1)) :
    (F.flatCarriedData A S).productionSpace c bs (W.castLE (Nat.le_succ k) _ _) ⊆
      F.productionSpace c bs W := by
  rintro p ⟨V, hV, hp⟩
  exact ⟨V, h hV, hp⟩

/-- A carried group keeps its production space when the real configurations agree at its
production step. Agreement is assumed here (expected from [WL] `eq:production-space`,
`sec:assembly`). -/
theorem flatCarriedData_productionSpace_cast
    (h : A.realConf (W.1 + 1) = F.realConf (W.1 + 1)) :
    (F.flatCarriedData A S).productionSpace c bs (W.castLE (Nat.le_succ k) _ _) =
      F.productionSpace c bs W := by
  simp only [productionSpace, flatCarriedData_realConf, ← h]
  rfl

end

/-! ### Newly made groups and the reference gas -/

section

variable (V : TermGroup C γ u.label.ord_le)

/-- A new group takes its exponent `θ(W)` from the template ([WL] `def:dressed-loop`(i)). -/
@[simp] theorem flatCarriedData_θ_of_mem_madeGroups (hV : V ∈ A.madeGroups) :
    (F.flatCarriedData A S).θ V = A.θ V :=
  byProduction_of_last t.label.ord_le A.θ F.θ V hV.2

/-- A new group takes its coefficient `b_W` from the template ([WL] `eq:per-insertion`). -/
@[simp] theorem flatCarriedData_perInsertionCoeff_of_mem_madeGroups (hV : V ∈ A.madeGroups) :
    (F.flatCarriedData A S).perInsertionCoeff V = A.perInsertionCoeff V :=
  byProduction_of_last t.label.ord_le A.perInsertionCoeff F.perInsertionCoeff V hV.2

/-- A new group takes its recorded size `S_W` from the template ([WL] `def:dressed-loop`(vii)). -/
@[simp] theorem flatCarriedData_madeSize_of_mem_madeGroups (hV : V ∈ A.madeGroups) :
    (F.flatCarriedData A S).madeSize V = A.madeSize V :=
  byProduction_of_last t.label.ord_le A.madeSize F.madeSize V hV.2

/-- A new group takes its subtracted scalar `c_W` from the template ([WL] `sec:reference-gas`). -/
@[simp] theorem flatCarriedData_subtracted_of_mem_madeGroups (hV : V ∈ A.madeGroups) :
    (F.flatCarriedData A S).subtracted V = A.subtracted V :=
  byProduction_of_last t.label.ord_le A.subtracted F.subtracted V hV.2

/-- A new group takes its insertion `Y_W` from the template ([WL] `def:dressed-loop`(iii)). -/
@[simp] theorem flatCarriedData_insertion_of_mem_madeGroups (hV : V ∈ A.madeGroups) :
    (F.flatCarriedData A S).insertion V = A.insertion V :=
  byProduction_of_last t.label.ord_le A.insertion F.insertion V hV.2

/-- A new group takes its field `domain` from the template ([WL] `def:dressed-loop`(iii)). -/
@[simp] theorem flatCarriedData_domain_of_mem_madeGroups (hV : V ∈ A.madeGroups) :
    (F.flatCarriedData A S).domain V = A.domain V :=
  byProduction_of_last t.label.ord_le A.domain F.domain V hV.2

end

/-- The cluster numbers of the candidate are those of the template for every multiset.
Only groups made at the new step contribute activities ([WL] `sec:reference-gas`). -/
@[simp] theorem flatCarriedData_clusterNumber (Γ : Multiset (TermGroup C γ u.label.ord_le)) :
    (F.flatCarriedData A S).clusterNumber Γ = A.clusterNumber Γ := by
  have h : (F.flatCarriedData A S).madeGroups.indicator (F.flatCarriedData A S).subtracted =
      A.madeGroups.indicator A.subtracted := by
    rw [flatCarriedData_madeGroups]
    exact Set.indicator_congr fun V hV ↦ F.flatCarriedData_subtracted_of_mem_madeGroups A S V hV
  unfold DressedLoopForm.clusterNumber
  rw [h]
  rfl

/-- The choice `θ(W) = ν σ(W)/16` in [WL] `sec:assembly` passes from the two parts
to the candidate. The equation is assumed here on each part (expected from the old form's
`HasProductionTheta` with `S ⊆ F.groups` and the choice of template in `sec:assembly`). -/
theorem hasProductionTheta_flatCarriedData (ν : ℝ)
    (hF : ∀ W ∈ S, F.θ W = ν * W.2.size / 16)
    (hA : ∀ V ∈ A.madeGroups, A.θ V = ν * V.2.size / 16) :
    (F.flatCarriedData A S).toDressedLoopForm.HasProductionTheta ν := by
  intro V hV
  rw [flatCarriedData_groups] at hV
  rcases hV with ⟨W, hW, rfl⟩ | hV
  · exact (F.flatCarriedData_θ_cast A S W).trans (hF W hW)
  · exact (F.flatCarriedData_θ_of_mem_madeGroups A S V hV).trans (hA V hV)

end CoreLean.WilsonLoop.FullDressedLoopForm
