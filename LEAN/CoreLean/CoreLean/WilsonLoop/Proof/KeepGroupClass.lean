module

public import CoreLean.WilsonLoop.Proof.KeepGroupValue
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.IndicatorComparison
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Real
import CoreLean.WilsonLoop.Proof.DressedLoopTail

/-!
# The class of dressed loops under deletion of groups — [WL] `def:dressed-loop`

Deleting groups from a dressed loop (`FullDressedLoopForm.keepGroups`) keeps it in the class of
[WL] `def:dressed-loop` and in the strong class, with the same constants and bounds, if the deleted
groups made at the current step have zero activity `c_W`.

## Main statements

* `FullDressedLoopForm.isDressed_keepGroups`: the clauses of `def:dressed-loop` at the current
  step (`DressedLoopForm.IsDressed`).
* `FullDressedLoopForm.isFullyDressed_keepGroups`: the strong class
  (`FullDressedLoopForm.IsFullyDressed`).
* `FullDressedLoopForm.isFullyDressedAtEndpoint_keepGroups`: the strong class with the exponents
  `θ(W) = ν σ(W)/16` of `sec:assembly`.
* `FullDressedLoopForm.regularPartIn_keepGroups`: the regular groups which are kept are regular
  groups of the original form, with the same data.

## Implementation notes

* The activities enter the clauses only through the cluster numbers `φ_k(Γ)` of the reference gas
  of the step, which the deletion does not change (`FullDressedLoopForm.clusterNumber_keepGroups`).
  This is the only use of the hypothesis on the activities. No clause needs the deleted insertions
  to vanish, and the label of the term is arbitrary.
* Every sum of the class is a sum of nonnegative summands over a set of groups, or of families of
  groups, which the deletion makes smaller, with the same summands. For the tail clause
  `eq:tail-clause` the sign is that of the coefficients `b_W` of the deviation species.

## References

* [WL] `def:dressed-loop`, `eq:insertion-bound`, `eq:per-insertion`, `eq:tail-clause`,
  `eq:cross-bound`, `eq:sup-clause`, `eq:production-clause`, `eq:species-production`,
  `prop:old-regions`(ii), `sec:assembly`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

namespace FullDressedLoopForm

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
  (F : FullDressedLoopForm t γ (d := d)) (S : Set (TermGroup C γ t.label.ord_le))

/-! ### The species after deletion -/

section Species

variable {F S} (hS : S ⊆ F.groups)
include hS

/-- A group of the deviation species after deletion was one before
([WL] `def:dressed-loop`(ii)). -/
theorem isDeviationSpecies_of_keepGroups {W : TermGroup C γ t.label.ord_le}
    (h : (F.keepGroups S).IsDeviationSpecies W) : F.IsDeviationSpecies W :=
  ⟨hS h.1, h.2⟩

/-- A group of the wrapping species after deletion was one before
([WL] `def:dressed-loop`(ii)). -/
theorem isWrappingSpecies_of_keepGroups {W : TermGroup C γ t.label.ord_le}
    (h : (F.keepGroups S).IsWrappingSpecies W) : F.IsWrappingSpecies W :=
  ⟨hS h.1, h.2⟩

/-- A group of the cross species after deletion was one before
([WL] `def:dressed-loop`(ii)). -/
theorem isCrossSpecies_of_keepGroups {W : TermGroup C γ t.label.ord_le}
    (h : (F.keepGroups S).IsCrossSpecies W) : F.IsCrossSpecies W :=
  ⟨hS h.1, h.2⟩

theorem deviationGroups_keepGroups_subset (𝔫 : κ × ℕ) :
    (F.keepGroups S).deviationGroups 𝔫 ⊆ F.deviationGroups 𝔫 :=
  fun _ h ↦ ⟨isDeviationSpecies_of_keepGroups hS h.1, h.2⟩

theorem wrappingGroups_keepGroups_subset (𝔫 : κ × ℕ) :
    (F.keepGroups S).wrappingGroups 𝔫 ⊆ F.wrappingGroups 𝔫 :=
  fun _ h ↦ ⟨isWrappingSpecies_of_keepGroups hS h.1, h.2⟩

theorem crossGroups_keepGroups_subset (j : ℕ) :
    (F.keepGroups S).crossGroups j ⊆ F.crossGroups j :=
  fun _ h ↦ ⟨isCrossSpecies_of_keepGroups hS h.1, h.2⟩

theorem boundGroups_keepGroups_subset (𝔫 : κ × ℕ) :
    (F.keepGroups S).boundGroups 𝔫 ⊆ F.boundGroups 𝔫 :=
  fun _ h ↦ ⟨hS h.1, h.2⟩

theorem regularGroups_keepGroups_subset :
    (F.keepGroups S).regularGroups ⊆ F.regularGroups :=
  fun _ h ↦ ⟨hS h.1, h.2⟩

end Species

/-- **The regular part of a form after deletion of groups** ([WL] `prop:old-regions`(ii)): the
regular groups which are kept are regular groups of the original form, with the same insertions,
activities, coefficients `b_W` and sizes `S_W`. -/
theorem regularPartIn_keepGroups (hS : S ⊆ F.groups) : (F.keepGroups S).RegularPartIn F where
  regularGroups_subset := regularGroups_keepGroups_subset hS
  insertion_eq _ _ := rfl
  subtracted_eq _ _ := rfl
  perInsertionCoeff_eq _ _ := rfl
  madeSize_eq _ _ := rfl

/-- Deletion of groups keeps the choice `θ(W) = ν σ(W)/16` of [WL] `sec:assembly`. -/
theorem hasProductionTheta_keepGroups {ν : ℝ} (hS : S ⊆ F.groups)
    (h : F.toDressedLoopForm.HasProductionTheta ν) :
    (F.keepGroups S).toDressedLoopForm.HasProductionTheta ν :=
  fun W hW ↦ h W (hS hW)

/-! ### The sums of the class after deletion -/

section Sums

variable {F S} [Fintype κ] {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  (h : F.toDressedLoopForm.IsDressed π c b a hG) (hS : S ⊆ F.groups)
include h hS

/-- The sum of `ν^{(k)}_𝔫` in [WL] `eq:insertion-bound` after deletion. -/
theorem summable_and_insertionWeight_keepGroups_le {x : t.Field} (hx : t.integrand x ≠ 0)
    (𝔫 : κ × ℕ) :
    Summable (((F.keepGroups S).boundGroups 𝔫).indicator fun W ↦
      Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) ∧
    (F.keepGroups S).insertionWeight a hG x 𝔫 ≤ F.insertionWeight a hG x 𝔫 :=
  summable_and_tsum_indicator_le_of_subset (boundGroups_keepGroups_subset hS 𝔫)
    (fun _ _ ↦ by positivity) (h.summable_insertionWeight x hx 𝔫)

/-- The sum over the families of attached groups in [WL] `eq:carry-product` after deletion: the
families of the new form are families of the original one. -/
theorem summable_and_tsum_attachedFamilyWeight_keepGroups_le {x : t.Field}
    (hx : t.integrand x ≠ 0) :
    Summable ((F.keepGroups S).attachedFamilyWeight a hG x) ∧
    ∑' 𝔅, (F.keepGroups S).attachedFamilyWeight a hG x 𝔅 ≤
      ∑' 𝔅, F.attachedFamilyWeight a hG x 𝔅 :=
  summable_and_tsum_indicator_le_of_subset
    (fun _ h𝔅 ↦ ⟨h𝔅.1, ((F.isFamily_keepGroups_iff S hS).1 h𝔅.2).1⟩)
    (fun _ _ ↦ by positivity) (h.summable_attachedFamilyWeight x hx)

omit hS in
/-- The sums of the weighted coefficients in [WL] `eq:tail-clause` over sets of groups of the
deviation species at a traversal grow with the set. -/
theorem summable_and_tsum_tailCoeff_le_of_subset {𝔫 : κ × ℕ}
    {A B : Set (TermGroup C γ t.label.ord_le)} (hAB : A ⊆ B) (hB : B ⊆ F.deviationGroups 𝔫) :
    Summable (A.indicator (F.tailCoeff c)) ∧
    ∑' W, A.indicator (F.tailCoeff c) W ≤ ∑' W, B.indicator (F.tailCoeff c) W := by
  have h0 : ∀ W ∈ F.deviationGroups 𝔫, 0 ≤ F.tailCoeff c W := fun W hW ↦
    DressedLoopForm.tailCoeff_nonneg (h.perInsertionCoeff_nonneg W hW.1)
  exact summable_and_tsum_indicator_le_of_subset hAB (fun W hW ↦ h0 W (hB hW))
    (summable_and_tsum_indicator_le_of_subset hB h0 (h.summable_tailCoeff 𝔫)).1

/-- The weighted sum of the wrapping species in [WL] `def:dressed-loop`(ii) after deletion. -/
theorem summable_and_tsum_wrappingWeight_keepGroups_le {x : t.Field} (hx : t.integrand x ≠ 0)
    (𝔫 : κ × ℕ) :
    Summable (((F.keepGroups S).wrappingGroups 𝔫).indicator (F.wrappingWeight c a hG x)) ∧
    ∑' W, ((F.keepGroups S).wrappingGroups 𝔫).indicator (F.wrappingWeight c a hG x) W ≤
      ∑' W, (F.wrappingGroups 𝔫).indicator (F.wrappingWeight c a hG x) W :=
  summable_and_tsum_indicator_le_of_subset (wrappingGroups_keepGroups_subset hS 𝔫)
    (fun _ _ ↦ by unfold DressedLoopForm.wrappingWeight; positivity)
    (h.summable_wrappingWeight x hx 𝔫)

/-- The sum of [WL] `eq:cross-bound` after deletion. -/
theorem summable_and_tsum_crossWeight_keepGroups_le {x : t.Field} (hx : t.integrand x ≠ 0)
    (j : ℕ) :
    Summable (((F.keepGroups S).crossGroups j).indicator (F.crossWeight c a hG x)) ∧
    ∑' W, ((F.keepGroups S).crossGroups j).indicator (F.crossWeight c a hG x) W ≤
      ∑' W, (F.crossGroups j).indicator (F.crossWeight c a hG x) W :=
  summable_and_tsum_indicator_le_of_subset (crossGroups_keepGroups_subset hS j)
    (fun _ _ ↦ by unfold DressedLoopForm.crossWeight; positivity)
    (h.summable_crossWeight x hx j)

end Sums

/-! ### The classes after deletion -/

section Classes

variable {F S} [Fintype κ] {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {a : ℂ} {hG : G.LieInput}

/-- **The class of dressed loops is closed under deletion of groups** ([WL] `def:dressed-loop`,
as far as it is formalised in `DressedLoopForm.IsDressed`): the form with the groups `S ⊆ groups`
satisfies the clauses with the same constants and bounds, if the deleted groups made at the
current step have zero activity. -/
theorem isDressed_keepGroups {b : DressedLoopBounds}
    (h : F.toDressedLoopForm.IsDressed π c b a hG) (hS : S ⊆ F.groups)
    (hc : ∀ W ∈ F.madeGroups, W ∉ S → F.subtracted W = 0) :
    (F.keepGroups S).toDressedLoopForm.IsDressed π c b a hG where
  summable_familyTerm x hx := by
    rw [F.familyTerm_keepGroups S π a hG hS hc x]
    simpa only [norm_indicator_eq_indicator_norm] using (h.summable_familyTerm x hx).indicator _
  θ_nonneg W hW := h.θ_nonneg W (hS hW)
  θ_le W hW := h.θ_le W (hS hW)
  summable_clusterNumber := by
    rw [F.clusterNumber_keepGroups S hS hc]
    exact h.summable_clusterNumber
  tsum_incompatible_le W hW := by
    rw [F.clusterNumber_keepGroups S hS hc]
    exact h.tsum_incompatible_le W (hS hW)
  summable_insertionWeight x hx 𝔫 := (summable_and_insertionWeight_keepGroups_le h hS hx 𝔫).1
  insertionWeight_le x hx 𝔫 :=
    (summable_and_insertionWeight_keepGroups_le h hS hx 𝔫).2.trans (h.insertionWeight_le x hx 𝔫)
  attached_eq_empty := h.attached_eq_empty
  atoms_subset_attached := h.atoms_subset_attached
  made_le_of_mem_atoms := h.made_le_of_mem_atoms
  eq_of_mem_atoms := h.eq_of_mem_atoms
  summable_attachedFamilyWeight x hx :=
    (summable_and_tsum_attachedFamilyWeight_keepGroups_le h hS hx).1
  tsum_attachedFamilyWeight_le x hx :=
    (summable_and_tsum_attachedFamilyWeight_keepGroups_le h hS hx).2.trans
      (h.tsum_attachedFamilyWeight_le x hx)
  perInsertionCoeff_nonneg W hW :=
    h.perInsertionCoeff_nonneg W (isDeviationSpecies_of_keepGroups hS hW)
  comparisonRegion_subset W hW :=
    h.comparisonRegion_subset W (isDeviationSpecies_of_keepGroups hS hW)
  perInsertion_le x hx W hW :=
    h.perInsertion_le x hx W (isDeviationSpecies_of_keepGroups hS hW)
  summable_tailCoeff 𝔫 := (summable_and_tsum_tailCoeff_le_of_subset h
    (deviationGroups_keepGroups_subset hS 𝔫) subset_rfl).1
  tsum_tailCoeff_le 𝔫 r hr := (summable_and_tsum_tailCoeff_le_of_subset h
    (B := {W | W ∈ F.deviationGroups 𝔫 ∧ r ≤ W.stepReachIndex (C.L ^ k) 𝔫})
    (fun _ ↦ And.imp_left fun h ↦ deviationGroups_keepGroups_subset hS 𝔫 h)
    fun _ ↦ And.left).2.trans
      (h.tsum_tailCoeff_le 𝔫 r hr)
  summable_wrappingWeight x hx 𝔫 :=
    (summable_and_tsum_wrappingWeight_keepGroups_le h hS hx 𝔫).1
  tsum_wrappingWeight_le x hx 𝔫 :=
    (summable_and_tsum_wrappingWeight_keepGroups_le h hS hx 𝔫).2.trans
      (h.tsum_wrappingWeight_le x hx 𝔫)
  summable_crossWeight x hx j := (summable_and_tsum_crossWeight_keepGroups_le h hS hx j).1
  tsum_crossWeight_le x hx j hj :=
    (summable_and_tsum_crossWeight_keepGroups_le h hS hx j).2.trans
      (h.tsum_crossWeight_le x hx j hj)
  tsum_crossWeight_le_of_noLargeFields hZ x hx j hj :=
    (summable_and_tsum_crossWeight_keepGroups_le h hS hx j).2.trans
      (h.tsum_crossWeight_le_of_noLargeFields hZ x hx j hj)
  isGaugeInvariant_domain W hW := h.isGaugeInvariant_domain W (hS hW)
  ofCurrent_mem_domain W hW := h.ofCurrent_mem_domain W (hS hW)
  trivial_mem_domain W hW := h.trivial_mem_domain W (hS hW)
  insertion_gauge W hW := h.insertion_gauge W (hS hW)
  norm_constant_le := h.norm_constant_le
  summable_localTerm := h.summable_localTerm
  localTerm_eq_zero := h.localTerm_eq_zero
  tsum_localTerm_le := h.tsum_localTerm_le
  tsum_localTerm_le_rCubeCount := h.tsum_localTerm_le_rCubeCount
  isConnected_domain W hW := h.isConnected_domain W (hS hW)
  geomSize_le W hW := h.geomSize_le W (hS hW)
  domains_meet W hW W' hW' := h.domains_meet W (hS hW) W' (hS hW')
  ofCurrent_mem_stepSpace := h.ofCurrent_mem_stepSpace
  reference_mem_stepSpace := h.reference_mem_stepSpace
  stepNbhdPoints_subset_stepSpace := h.stepNbhdPoints_subset_stepSpace
  tsum_stepNorm_le hZ 𝔫 := (tsum_indicator_le_tsum_indicator_of_subset
    (deviationGroups_keepGroups_subset hS 𝔫) _).trans (h.tsum_stepNorm_le hZ 𝔫)
  tsum_productionWeight_le hZ p :=
    le_trans (tsum_indicator_le_tsum_indicator_of_subset
      (fun _ ↦ And.imp_left (@hS _)) _)
      (h.tsum_productionWeight_le hZ p)
  tsum_productionWeight_cross_le hZ p :=
    le_trans (tsum_indicator_le_tsum_indicator_of_subset
      (fun _ ↦ And.imp_left (isCrossSpecies_of_keepGroups hS)) _)
      (h.tsum_productionWeight_cross_le hZ p)
  tsum_productionWeight_wrapping_le hZ p :=
    le_trans (tsum_indicator_le_tsum_indicator_of_subset
      (fun _ ↦ And.imp_left (isWrappingSpecies_of_keepGroups hS)) _)
      (h.tsum_productionWeight_wrapping_le hZ p)

variable {bs : ℕ → DressedLoopBounds}

/-- **The strong class of dressed loops is closed under deletion of groups** ([WL]
`def:dressed-loop`, `thm:inductive-step`): the form with the groups `S ⊆ groups` is in the strong
class with the same constants and bounds, if the deleted groups made at the current step have zero
activity. The term may have large-field regions, and the deleted insertions are arbitrary. -/
theorem isFullyDressed_keepGroups (h : F.IsFullyDressed π c bs a hG) (hS : S ⊆ F.groups)
    (hc : ∀ W ∈ F.madeGroups, W ∉ S → F.subtracted W = 0) :
    (F.keepGroups S).IsFullyDressed π c bs a hG where
  toIsDressed := isDressed_keepGroups h.isDressed hS hc
  realConf_anti := h.realConf_anti
  realPoints_subset := h.realPoints_subset
  smul_mem_realConf := h.smul_mem_realConf
  productionSpace_subset_domain W hW := h.productionSpace_subset_domain W (hS hW)
  holomorphicOn_insertion W hW := h.holomorphicOn_insertion W (hS hW)
  productionSup_add_le W hW := h.productionSup_add_le W (hS hW)
  tsum_madeWeight_le hZ j hj p :=
    le_trans (tsum_indicator_le_tsum_indicator_of_subset
      (fun _ ↦ And.imp_left (@hS _)) _)
      (h.tsum_madeWeight_le hZ j hj p)
  tsum_madeWeight_cross_le hZ j hj p :=
    le_trans (tsum_indicator_le_tsum_indicator_of_subset
      (fun _ ↦ And.imp_left (isCrossSpecies_of_keepGroups hS)) _)
      (h.tsum_madeWeight_cross_le hZ j hj p)
  tsum_madeWeight_wrapping_le hZ j hj p :=
    le_trans (tsum_indicator_le_tsum_indicator_of_subset
      (fun _ ↦ And.imp_left (isWrappingSpecies_of_keepGroups hS)) _)
      (h.tsum_madeWeight_wrapping_le hZ j hj p)
  insertion_trivial W hW := h.insertion_trivial W (isDeviationSpecies_of_keepGroups hS hW)

/-- Deletion of groups keeps the strong class with the choice `θ(W) = ν σ(W)/16` of [WL]
`sec:assembly` (`isFullyDressed_keepGroups`). -/
theorem isFullyDressedAtEndpoint_keepGroups (h : F.IsFullyDressedAtEndpoint π c bs a hG)
    (hS : S ⊆ F.groups) (hc : ∀ W ∈ F.madeGroups, W ∉ S → F.subtracted W = 0) :
    (F.keepGroups S).IsFullyDressedAtEndpoint π c bs a hG where
  toIsFullyDressed := isFullyDressed_keepGroups h.toIsFullyDressed hS hc
  hasProductionTheta := F.hasProductionTheta_keepGroups S hS h.hasProductionTheta

end Classes

end FullDressedLoopForm

end CoreLean.WilsonLoop
