module

public import CoreLean.WilsonLoop.Proof.HistoryCoarsening
public import CoreLean.WilsonLoop.Proof.HistoryMajorants
public import CoreLean.WilsonLoop.Proof.RunDescent
public import CoreLean.WilsonLoop.Proof.StoppingTermsOfRun

/-!
# Stopping terms grouped by label, birth and history volume

## Main definitions

* `Density.historyTerms` groups terms by label and the two numbers of each surviving component.
* `TubeSetting.historyStoppingTerms` and `TubeSetting.descentHistory` give the stopping identity
  and the component histories for this grouping of the run.

## Main statements

* For every key in `historyKeys`, including the adjoined all-small-field key,
  `Density.historyKeys_counts_eq_zero_of_notMem` gives zero birth and volume outside the
  components of its label.
* `TubeSetting.historyCoarsening` recovers the mass and numerator of each labelled term by
  summing over its keys.

## Implementation notes

Only surviving components contribute to a key. This keeps first-class alternatives together
and allows different births or volumes for relics with identical labels. The trivial label
has just one key even if its fibre of terms is empty.

## References

[WL] `eq:history-quantities`, `eq:young-old`, `thm:stopping-identity`, `sec:cauchy-proof`,
Supplement `S-def:matched-terms`(iii), Core `eq:r-exponentiation`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-- The birth `b(X)` and the history volume `P(X)` of a component ([WL] `eq:young-old`,
`eq:history-quantities`), the two numbers of its history which the estimates read. -/
@[ext]
structure HistoryCounts where
  /-- The birth `b(X)`, an order within the run. -/
  birth : ℕ
  /-- The history volume `P(X)`. -/
  volume : ℕ

/-- The birth and the history volume of a set of sites in a history of regions
([WL] `eq:history-quantities`). -/
@[simps]
def RegionHistory.counts (R : RegionHistory C n) (X : Finset (Site C.size)) : HistoryCounts where
  birth := R.birthScale X
  volume := R.historyVolume X

namespace Density

variable (ϱ : Density C G n) (hn : n ≤ C.k)

/-- The data used for [WL] `eq:young-old` and `eq:history-quantities` within a label. -/
@[ext]
structure HistoryKey where
  /-- The key projects to a label of the density. -/
  label : ϱ.labels
  /-- Birth and volume on components, extended by zero elsewhere by `historyKey`. -/
  counts : Finset (C.pi n hn).Idx → HistoryCounts

/-- The key of a label with a specified history ([WL] `eq:history-quantities`). -/
def historyKey (ℓ : ϱ.labels) (R : RegionHistory C n) : ϱ.HistoryKey hn where
  label := ℓ
  counts X := if X ∈ ℓ.1.largeComponents then
    R.counts ((C.pi n hn).unionSites X) else ⟨0, 0⟩

@[simp]
theorem historyKey_label (ℓ : ϱ.labels) (R : RegionHistory C n) :
    (ϱ.historyKey hn ℓ R).label = ℓ := rfl

/-- On components the key gives precisely the two counts of [WL] `eq:history-quantities`
and Supplement `S-def:matched-terms`(iii). -/
@[simp]
theorem historyKey_counts (ℓ : ϱ.labels) (R : RegionHistory C n)
    {X : Finset (C.pi n hn).Idx} (hX : X ∈ ℓ.1.largeComponents) :
    (ϱ.historyKey hn ℓ R).counts X = R.counts ((C.pi n hn).unionSites X) :=
  ite_eq_left hX

/-- Outside the components of the label, the key extends the birth and history volume
of [WL] `eq:young-old` and `eq:history-quantities` by zero. -/
@[simp]
theorem historyKey_counts_of_notMem (ℓ : ϱ.labels) (R : RegionHistory C n)
    {X : Finset (C.pi n hn).Idx} (hX : X ∉ ℓ.1.largeComponents) :
    (ϱ.historyKey hn ℓ R).counts X = ⟨0, 0⟩ :=
  ite_eq_right hX

/-- The keys of the terms together with the key of `ℓ₀` ([WL] `sec:identity`). -/
def historyKeys (R : ϱ.Index → RegionHistory C n) : Set (ϱ.HistoryKey hn) :=
  insert (ϱ.historyKey hn (ϱ.trivialTerm hn) (Label.top C n hn).toRegionHistory)
    (Set.range fun i ↦ ϱ.historyKey hn (ϱ.labelOf i) (R i))

variable (R : ϱ.Index → RegionHistory C n)

instance countableHistoryKeys : Countable (ϱ.historyKeys hn R) :=
  Set.Countable.to_subtype ((Set.countable_range _).insert _)

/-- The index of a term in the grouping of [WL] `eq:history-quantities`. -/
def historyKeyOf (i : ϱ.Index) : ϱ.historyKeys hn R :=
  ⟨ϱ.historyKey hn (ϱ.labelOf i) (R i), Or.inr ⟨i, rfl⟩⟩

/-- The factors `e^{C_w P(X)}` with the volumes of the key of a term are those with the volumes of
its history ([WL] `eq:history-quantities`, `eq:attached-weight`). -/
theorem prod_exp_counts_historyKeyOf (i : ϱ.Index) (Cw : ℝ) :
    ∏ X : (ϱ.historyKeyOf hn R i).1.label.1.largeComponents,
        Real.exp (Cw * ((ϱ.historyKeyOf hn R i).1.counts X.1).volume) =
      ∏ X : (ϱ.term i).label.largeComponents,
        Real.exp (Cw * (R i).historyVolume ((C.pi n hn).unionSites X.1)) :=
  Finset.prod_congr rfl fun X _ ↦ congrArg (fun c : HistoryCounts ↦ Real.exp (Cw * c.volume))
    (ϱ.historyKey_counts hn (ϱ.labelOf i) (R i) X.2)

/-- The all-small-field key ([WL] `sec:identity`). -/
def trivialHistoryKey : ϱ.historyKeys hn R :=
  ⟨ϱ.historyKey hn (ϱ.trivialTerm hn) (Label.top C n hn).toRegionHistory, Or.inl rfl⟩

/-- The all-small-field key projects to the trivial term ([WL] `lem:matched-decomposition`). -/
@[simp]
theorem trivialHistoryKey_label :
    (ϱ.trivialHistoryKey hn R).1.label = ϱ.trivialTerm hn := rfl

/-- Every key in `historyKeys`, including the adjoined all-small-field key, extends the birth
and history volume of its components by zero ([WL] `eq:young-old`, `eq:history-quantities`,
Supplement `S-def:matched-terms`(iii)). -/
theorem historyKeys_counts_eq_zero_of_notMem (k : ϱ.historyKeys hn R)
    {X : Finset (C.pi n hn).Idx} (hX : X ∉ k.1.label.1.largeComponents) :
    k.1.counts X = ⟨0, 0⟩ := by
  rcases k with ⟨k, rfl | ⟨i, rfl⟩⟩ <;> exact ϱ.historyKey_counts_of_notMem hn _ _ hX

@[deprecated (since := "2027-01-01")]
alias counts_eq_zero_of_notMem := historyKeys_counts_eq_zero_of_notMem

/-- The expansion indexed by label, birth and history volume ([WL] `eq:young-old`). -/
def historyTerms : TermExpansion.{0, 0, 0} (GField G (C.cellNum n)) :=
  ϱ.toDensityExpansion.toTermExpansion.regroup (ϱ.historyKeyOf hn R)

/-- No history distinguishes terms of the trivial label ([WL] `thm:stopping-identity`). -/
theorem label_eq_trivialTerm_iff (k : ϱ.historyKeys hn R) :
    k.1.label = ϱ.trivialTerm hn ↔ k = ϱ.trivialHistoryKey hn R := by
  refine ⟨fun h ↦ ?_, fun e ↦ e ▸ rfl⟩
  apply Subtype.ext
  rcases k with ⟨k, rfl | ⟨i, rfl⟩⟩
  · rfl
  change ϱ.labelOf i = ϱ.trivialTerm hn at h
  change ϱ.historyKey hn (ϱ.labelOf i) (R i) = ϱ.historyKey hn _ _
  rw [h]
  refine HistoryKey.ext rfl ?_
  funext X
  simp [historyKey, trivialTerm]

/-- The trivial fibres have the same terms and fields ([WL] `thm:stopping-identity`). -/
def trivialHistoryFieldEquiv :
    ((ϱ.historyTerms hn R).term (ϱ.trivialHistoryKey hn R)).Field ≃
      (ϱ.labelledTerms.term (ϱ.trivialTerm hn)).Field where
  toFun y := ⟨⟨y.1.1, (ϱ.label_eq_trivialTerm_iff hn R _).2 y.1.2⟩, y.2⟩
  invFun y := ⟨⟨y.1.1, (ϱ.label_eq_trivialTerm_iff hn R _).1 y.1.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A key records the counts of a history containing the regions of its label
([WL] `eq:history-quantities`), provided each original history does. -/
theorem exists_regions_historyKey
    (h : ∀ i, (ϱ.term i).label.toRegionHistory.Dominates (R i)) (k : ϱ.historyKeys hn R) :
    ∃ r : RegionHistory C n, k.1.label.1.toRegionHistory.Dominates r ∧
      ∀ X ∈ k.1.label.1.largeComponents, k.1.counts X =
        r.counts ((C.pi n hn).unionSites X) := by
  rcases k with ⟨k, rfl | ⟨i, rfl⟩⟩
  · exact ⟨(Label.top C n hn).toRegionHistory, fun _ ↦ Finset.Subset.rfl,
      fun _ hX ↦ ϱ.historyKey_counts hn (ϱ.trivialTerm hn) _ hX⟩
  · exact ⟨R i, h i, fun _ hX ↦ ϱ.historyKey_counts hn (ϱ.labelOf i) _ hX⟩

/-- The mass of a label is the sum over its keys ([WL] `sec:cauchy-proof`). -/
theorem mass_eq_tsum_historyTerms (ℓ : ϱ.labels) :
    ϱ.labelledTerms.mass ℓ =
      ∑' k : {k : ϱ.historyKeys hn R // k.1.label = ℓ}, (ϱ.historyTerms hn R).mass k.1 := by
  refine (DensityExpansion.mass_labelledTerms _ ℓ).trans ?_
  have h := ϱ.toDensityExpansion.toTermExpansion.tsum_mass_regroup_mul
    (ϱ.historyKeyOf hn R) (fun k ↦ k.1.label = ℓ) (fun _ ↦ 1)
  simp only [mul_one] at h
  exact h.symm

end Density

/-- Form a component history from birth and volume data realised by regions containing
the label's regions ([WL] `eq:history-quantities`, `cor:unmatched-old`). -/
def StoppingTerms.ComponentHistory.ofRegions {W : ℂ} {L : ℕ} (T : StoppingTerms W L n)
    (counts : ∀ ℓ, T.Component ℓ → HistoryCounts)
    (h : ∀ ℓ, ∃ R : RegionHistory T.cubeSystem n, (T.label ℓ).toRegionHistory.Dominates R ∧
      ∀ X : T.Component ℓ, counts ℓ X = R.counts X.sites) :
    T.ComponentHistory where
  birth ℓ X := (counts ℓ X).birth
  volume ℓ X := (counts ℓ X).volume
  one_le_birth ℓ X := by
    obtain ⟨R, -, he⟩ := h ℓ
    rw [he X, RegionHistory.counts_birth]
    exact RegionHistory.one_le_birthScale X.sites_nonempty
  birth_le_birthScale ℓ X := by
    obtain ⟨R, hd, he⟩ := h ℓ
    rw [he X, RegionHistory.counts_birth, ← Label.birthScale_toRegionHistory]
    exact RegionHistory.birthScale_le_of_dominates hd X.sites_nonempty
  historyVolume_le_volume ℓ X := by
    obtain ⟨R, hd, he⟩ := h ℓ
    rw [he X, RegionHistory.counts_volume, ← Label.historyVolume_toRegionHistory]
    exact RegionHistory.historyVolume_le_of_dominates hd _
  sub_birth_le_volume ℓ X := by
    obtain ⟨R, -, he⟩ := h ℓ
    rw [he X, RegionHistory.counts_birth, RegionHistory.counts_volume]
    exact RegionHistory.sub_birthScale_le_historyVolume (CubeGrid.isUnion_unionSites _)
      X.sites_nonempty

namespace ParameterConstants.TubeSetting

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} {PC : ParameterConstants L}
  (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
  (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W)
  (n : ℕ) (hn : n ≤ S.k) (κ : ℂ)

local notation "ρₙ" => historyDensity S 𝔇 β x n hn
local notation "R" => descentRegions S 𝔇 β x n hn
local notation "Fₙ" => Density.historyKeyOf ρₙ hn R

variable (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞)
  (hB : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
  (D : S.StoppingTermsData 𝔇 β x W hW n hn κ)

/-- There are countably many history keys ([WL] `eq:history-quantities`). Here `hn` is stated with
`S.k`, definitionally equal to `S.cubeSystem.k`, which instance search does not see. -/
instance countable_historyKeys_descentRegions : Countable ((ρₙ).historyKeys hn R) :=
  (ρₙ).countableHistoryKeys hn R

/-- [WL] `thm:stopping-identity` with terms grouped by the surviving histories' births and
volumes within each label. The data on the trivial term are those of the labelled terms. -/
def historyStoppingTerms : StoppingTerms (S.stoppingValue 𝔇 β x W hW n hn κ) L n where
  Space := GField G (S.cubeSystem.cellNum n)
  expansion := (ρₙ).historyTerms hn R
  trivialTerm := (ρₙ).trivialHistoryKey hn R
  cubeSystem := S.cubeSystem
  cubeSystem_L := S.cubeSystem_L
  label k := k.1.label.1
  Z_eq_empty_iff k := (DensityExpansion.Z_eq_empty_iff_eq_trivialTerm hn k.1.label).trans
    ((ρₙ).label_eq_trivialTerm_iff hn R k)
  confined k := DensityExpansion.confinedRelics_labelledTerms (ϱ := (ρₙ).toDensityExpansion)
    (fun i ↦ (S.isSpaced_label_historyDensity 𝔇 β x n hn i).confinedRelics) k.1.label
  dressedLoop := S.regroupedStoppingLoop 𝔇 β x W hW n hn κ Fₙ
  measurable_dressedLoop := S.measurable_regroupedStoppingLoop 𝔇 β x W hW n hn κ Fₙ
  loopConstant := D.loopConstant
  leadingWord := D.leadingWord ∘ (ρₙ).trivialHistoryFieldEquiv hn R
  familySum := D.familySum ∘ (ρₙ).trivialHistoryFieldEquiv hn R
  isPositive := TermExpansion.IsPositive.regroup
    (𝔈 := (ρₙ).toDensityExpansion.toTermExpansion) Fₙ
    (S.isPositive_historyDensity 𝔇 β x n hn)
  totalMass_ne_top := ((ρₙ).toDensityExpansion.toTermExpansion.totalMass_regroup Fₙ).trans_ne hfin
  eq_tsum := by
    obtain ⟨_, hb⟩ := hB
    exact (S.hasSum_weight_smul_expect_regroupedStoppingLoop 𝔇 β x W hW n hn κ
      Fₙ hfin hb).tsum_eq.symm
  dressedLoop_trivialTerm y := D.stoppingLoop_trivialTerm ((ρₙ).trivialHistoryFieldEquiv hn R y)

local notation "Tₕ" => historyStoppingTerms S 𝔇 β x W hW n hn κ hfin hB D
local notation "Tₗ" => stoppingTerms S 𝔇 β x W hW n hn κ hfin hB D

/-- The component history carried by the key ([WL] `eq:young-old`, `eq:history-quantities`). -/
def descentHistory : (Tₕ).ComponentHistory :=
  StoppingTerms.ComponentHistory.ofRegions Tₕ (fun k X ↦ k.1.counts X.1) fun k ↦ by
    obtain ⟨r, hd, he⟩ := (ρₙ).exists_regions_historyKey hn R
      (S.dominates_descentRegions 𝔇 β x n hn) k
    exact ⟨r, hd, fun X ↦ he X.1 X.2⟩

local notation "𝔈" => DensityExpansion.toTermExpansion (Density.toDensityExpansion ρₙ)

include hfin hB in
/-- For any countable grouping of the terms, the integrals of the normalised carried loop over the
terms of a group sum to the numerator of the group ([WL] `eq:numerator-terms`). -/
theorem hasSum_numerator_group {ι : Type} [Countable ι] (f : (ρₙ).Index → ι) (k : ι) :
    HasSum (fun i : {i // f i = k} ↦
      ∫ y, S.carriedLoop 𝔇 β x W hW n hn i.1 y / κ ∂((ρₙ).term i.1).weighted)
      ((((𝔈).regroup f).mass k).toReal • (((𝔈).regroup f).term k).expect
        (S.regroupedStoppingLoop 𝔇 β x W hW n hn κ f k)) := by
  obtain ⟨_, hb⟩ := hB
  have hm := ((𝔈).regroup f).mass_ne_top (((𝔈).totalMass_regroup f).trans_ne hfin) k
  have hi := ExpansionTerm.hasSum_integral_weighted_sigma (fun i : {i // f i = k} ↦ (𝔈).term i.1)
    (G := S.regroupedStoppingLoop 𝔇 β x W hW n hn κ f k)
    (S.integrable_regroupedStoppingLoop 𝔇 β x W hW n hn κ f hfin hb k)
  have he := (((𝔈).regroup f).term k).mass_toReal_smul_expect hm
    (S.regroupedStoppingLoop 𝔇 β x W hW n hn κ f k)
  exact (congrArg (HasSum _) he).mpr hi

/-- Summing numerators over the history keys of one label gives its numerator
([WL] `eq:numerator-terms`, `sec:cauchy-proof`). -/
theorem hasSum_termNumerator_historyStoppingTerms (ℓ : (ρₙ).labels) :
    HasSum (fun k : {k : (ρₙ).historyKeys hn R // k.1.label = ℓ} ↦ (Tₕ).termNumerator k.1)
      ((Tₗ).termNumerator ℓ) := by
  let f := Fₙ
  let e := Equiv.sigmaSubtypeFiberEquivSubtype f (p := fun i ↦ (ρₙ).labelOf i = ℓ)
    (q := fun k ↦ k.1.label = ℓ) (fun _ ↦ Iff.rfl)
  have h := S.hasSum_numerator_group 𝔇 β x W hW n hn κ hfin hB (ρₙ).labelOf ℓ
  simp only [StoppingTerms.termNumerator, ← Complex.real_smul]
  exact (e.hasSum_iff.2 h).sigma fun k ↦
    S.hasSum_numerator_group 𝔇 β x W hW n hn κ hfin hB f k.1

/-- Forgetting the history in a key recovers the labelled stopping terms, with their masses
and numerators ([WL] `sec:cauchy-proof`). -/
def historyCoarsening : (Tₕ).Coarsening Tₗ where
  toFun k := k.1.label
  map_trivialTerm := rfl
  mass_eq := (ρₙ).mass_eq_tsum_historyTerms hn R
  hasSum_termNumerator :=
    S.hasSum_termNumerator_historyStoppingTerms 𝔇 β x W hW n hn κ hfin hB D

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
