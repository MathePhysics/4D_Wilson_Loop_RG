module

public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.LabelComponentBonds
public import CoreLean.WilsonLoop.Core.GridParentCentre
public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.DataLocality
public import CoreLean.WilsonLoop.Core.GridParentCentre
public import CoreLean.WilsonLoop.Core.StageTests

/-!
# The groups of a stage move the data near their component only, and its functions read it there

The proof of `lem:r-decomposition` in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) lets the
groups `𝒢^X_j` of a small and old component `X` act on the functions of another component `Y`, and
concludes that they act trivially: "the groups of different components act on different bonds".
This file gives the two halves of that remark in the language of `Data.DependsOnBonds`
(`Core/DataBonds.lean`).

* **What `𝒢^X_j` moves.**  The transformation `ũ` of `u ∈ 𝒢^X_j` (`lem:stage-invariance`) is `1`
  off `W_j^{∼5}(X)` and off `X`, for every `j < n`.  So it fixes the data on the bonds within every
  other component `Y`, up to the scale `n`: among them are the bonds which the functions of `Y`
  read.
* **What the stages of `Y` read.**  The functions of the stages of `Y` read the data on the bonds
  `𝖣_Y` only (`Label.dataBonds`): the bonds of `T^{(j)}`, `j ≤ n`, within `Y` with no end in
  `Ω_{j+1}`.  The bonds of a stage of `Y` (`def:preparatory-tests`) are among them, so the
  successive data `V^{(m)}` of `Y` (`def:successive-sequences`(ii)) carry agreement on `𝖣_Y`, and on
  every larger set, to agreement there, by the locality of the averages (`lem:average`(ii)).  This
  holds for the functions `χ^{(m)}_Y` of the cascade (`def:cascade`), the factors `φ_m`
  (`eq:stage-factors`), the weights `𝗀_jψ_j` and their averages `θ̄_j` over `𝒢^Y_j`
  (`def:r-operation`(i)).

The separation of `X` and `Y` is only that distinct components are disjoint
(`Label.IsSmallOld.disjoint_unionSites`); the freeness `def:treated-components`(v) is not used.

## Main definitions

* `CoreLean.WilsonLoop.Label.termDataBonds`: the bonds `𝖣` on which a term has its data;
  `CoreLean.WilsonLoop.Label.dataBonds`: the part `𝖣_Y` within `Y`, which the functions of `Y` read.
* `CoreLean.WilsonLoop.Label.ReadsTermData`: a function of the data and the outer variables reads
  the data on `𝖣` only.

## Main statements

* `Label.bondsMeeting_oldNbhd_subset_bondsWithin` (for `i ≤ j + 1`, `W_j^{∼k}` in `W_j^{∼(k+1)}`),
  `Label.IsSmallOld.bondsMeeting_stageDomain_subset_bondsWithin` (for `i ≤ j + 1`, `D_j` in `X`):
  the geometry of the bonds of the stages, from `Scales.bondsMeeting_subset_bondsWithin`
  (`Core/BoxWeightLocality.lean`).
* `Label.stageBlockGauge_eq_one_of_notMem_of_isUnion`,
  `Label.stageBlockGauge_eq_one_of_notMem_oldNbhd`,
  `Label.IsSmallOld.stageBlockGauge_eq_one_of_notMem_unionSites`: the support of `ũ`, for every
  `j < n`.
* `Label.IsSmallOld.eqOn_stageGaugeTransform_bondsUpTo_unionSites`: `𝒢^X_j` fixes the data on the
  bonds within `Y ≠ X`.
* `Label.IsSmallOld.eqOn_stageNext`, `Label.IsSmallOld.eqOn_stageData`: the successive data of `Y`
  carry agreement on every set which contains `𝖣_Y` to agreement there;
  `Label.IsSmallOld.dependsOnBonds_comp_stageNext`,
  `Label.IsSmallOld.dependsOnBonds_comp_stageData`: the same for the functions of them.
* `Label.IsSmallOld.eqOn_stageLocalData_bondsUpTo`: the data of `U^{(m)}_{n,Y}` carry agreement on
  `𝖣_Y` to agreement on all the bonds of the scales `≤ n` in `Y`.
* `Label.IsSmallOld.dependsOnBonds_isRegularData_stageLocalData`,
  `.dependsOnBonds_isStageRegular`, `.dependsOnBonds_stageMinimiser`, `.dependsOnBonds_cascadeTest`,
  `.dependsOnBonds_cascadeFunction`, `.dependsOnBonds_stageRegularIndicator`,
  `.dependsOnBonds_stageFactor`, `.dependsOnBonds_stageReferenceField_apply`,
  `.dependsOnBonds_stageDeviation`, `.dependsOnBonds_stageDeviationTest`,
  `.dependsOnBonds_stageCoordinateTest`, `.dependsOnBonds_stageTestFactor`,
  `.dependsOnBonds_stageWeight`, `.dependsOnBonds_stageGaugeAverage`: the functions of the stages
  of `Y` read the data on `𝖣_Y` only.
* `Label.dependsOnBonds_stageGaugeFixing_of_isUnion`, `Label.dependsOnBonds_stageGaugeFixing`: the
  gauge fixing `𝗀_j` of a stage reads the data of the scale `j` (`bondsUpTo j _ ∩ bondsFrom j`) in
  `W_j^{∼5}` only, with no hypothesis on the component.
* `TransportRule.gaugeFixingFunction_congr`, `TransportRule.axialCutoff_congr`,
  `TransportRule.gaugeFixingWeight_congr_of_transport`: the gauge fixing reads the transports only;
  `TransportRule.gaugeFixingWeight_congr`: so it reads the field on the blocks of `𝖯'` only.
* `SupportField.fieldAverage_extend_apply_eq`: the pieces of these functions read their arguments
  locally (with `bondDeviation_congr`, `bondsDeviation_congr`, `bondLog_congr` of
  `Core/DeviationTest.lean`, and `CubeGrid.IsUnion.centre_mem_iff_centre_parent_mem` of
  `Core/GridParentCentre.lean`).

## Implementation notes

* `Label.stageBlockGauge_eq_one_of_notMem_of_isUnion` is the common form of the support lemmas,
  `Label.IsSmallOld.stageBlockGauge_eq_one_of_notMem` (`Core/StageInvariance.lean`, the support in
  `Ω''_{j+1}`) among them.  The support lemmas and `Label.stageDomain_eq_empty_of_lt`, `_of_le`
  belong next to `Label.stageBlockGauge` (`Core/StageTests.lean`) and `Label.stageDomain`
  (`Core/SuccessiveSequences.lean`).
* **The data of `U^{(m)}_{n,Y}` are not local.**  The layer `0` of the `m`-th sequence (the pieces
  of `stageLocalData`) holds every bond off `Ω^{(m)}_1`, so every bond off `Ω₁` outside `Y`, those
  in other components included: the data `stageLocalData` of `Y` read the data far from `Y`.
  Only their bonds in `Y` are read by the functions of `Y`: they carry agreement on `𝖣_Y` to
  agreement on `bondsUpTo n Y` (`Label.IsSmallOld.eqOn_stageLocalData_bondsUpTo`), and the
  locality of the functions goes through that agreement.
* The congruences of the section `Congruences` belong next to the objects they are about
  (`Core/SiteSets.lean`, `Core/DeviationTest.lean`, `Core/StepWeights.lean`,
  `Core/FieldAverageLocality.lean`), modules with many downstream modules; each docstring says
  where.

## References

* Core, `def:treated-components`, `def:successive-sequences`, `def:preparatory-tests`,
  `def:cascade`, `eq:stage-factors`, `def:r-operation`, `lem:stage-invariance`, `lem:average`(ii),
  `lem:r-decomposition`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The bonds of `T^{(i)}`, `i ≤ j + 1`, with an end in `W_j^{∼k}` lie within `W_j^{∼(k+1)}`**:
one layer of cubes of `𝗋_{j+1}`, of side `M R_{j+1} L^{j+1} ≥ L^i`, separates the two sets
(`distGE_oldNbhd`). -/
theorem bondsMeeting_oldNbhd_subset_bondsWithin {i j : ℕ} (hi : i ≤ C.k) (hij : i ≤ j + 1)
    (k : ℕ) :
    C.bondsMeeting i hi (ℓ.oldNbhd X j k) ⊆ C.bondsWithin i hi (ℓ.oldNbhd X j (k + 1)) := by
  by_cases hj : j < n
  · refine Scales.bondsMeeting_subset_bondsWithin hi (oldNbhd_mono k.le_succ)
      (distGE_oldNbhd hj k 1) ?_
    rw [one_mul]
    exact (Nat.pow_le_pow_right C.L_pos hij).trans (C.pow_le_M_mul_R_mul_pow _)
  · simp [oldNbhd, hj]

/-- `D_j = ∅` for `j < h`: below the old order the reduced domains are those of the label. -/
theorem stageDomain_eq_empty_of_lt {j : ℕ} (hj : j < P.oldOrder n) : ℓ.stageDomain P X j = ∅ := by
  rw [stageDomain, reducedΩ_of_le_oldOrder hj, Finset.sdiff_self, inter_empty]

/-- `D_j = ∅` for `j ≥ n`: there is no reduced domain above the scale `n`. -/
theorem stageDomain_eq_empty_of_le {j : ℕ} (hj : n ≤ j) : ℓ.stageDomain P X j = ∅ := by
  rw [stageDomain, reducedΩ_of_gt (by omega), empty_sdiff, inter_empty]

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)
include hX

/-- **`D_j ⊂ W_j^{∼8}`** for every `j`: `D_j ⊂ X \ Ω_{j+1} = W_j^{∼8}` for `h ≤ j < n`
(`def:treated-components`(iii)), and `D_j = ∅` otherwise. -/
theorem stageDomain_subset_oldNbhd (j : ℕ) : ℓ.stageDomain P X j ⊆ ℓ.oldNbhd X j 8 := by
  rcases lt_or_ge j (P.oldOrder n) with hj | hj
  · simp [stageDomain_eq_empty_of_lt hj]
  rcases lt_or_ge j n with hjn | hjn
  · rw [← hX.sdiff_Ω j hj hjn]
    exact fun x hx ↦ mem_sdiff.2 ⟨(mem_inter.1 hx).1, (mem_sdiff.1 (mem_inter.1 hx).2).2⟩
  · simp [stageDomain_eq_empty_of_le hjn]

/-- **The bonds of `T^{(i)}`, `i ≤ j + 1`, with an end in `D_j` lie within `X`** (Core,
`def:preparatory-tests`): they lie within `W_j^{∼9} ⊂ X`. -/
theorem bondsMeeting_stageDomain_subset_bondsWithin {i j : ℕ} (hi : i ≤ C.k) (hij : i ≤ j + 1) :
    C.bondsMeeting i hi (ℓ.stageDomain P X j) ⊆
      C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) := by
  rcases lt_or_ge j (P.oldOrder n) with hj | hj
  · simp [stageDomain_eq_empty_of_lt hj]
  rcases lt_or_ge j n with hjn | hjn
  · exact (Scales.bondsMeeting_mono (hX.stageDomain_subset_oldNbhd j)).trans
      ((bondsMeeting_oldNbhd_subset_bondsWithin hi hij 8).trans
        (Scales.bondsWithin_mono (hX.oldNbhd_subset_unionSites hj hjn (by norm_num))))
  · simp [stageDomain_eq_empty_of_le hjn]

/-- **The bonds `𝖼(D_j)` of `T^{(j+1)}` lie within `X`.** -/
theorem stageCoarseBonds_subset_bondsWithin (j : ℕ) (hj : j < n) :
    ℓ.stageCoarseBonds P X j hj ⊆
      C.bondsWithin (j + 1) (hj.trans_le ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X) :=
  sdiff_subset.trans (hX.bondsMeeting_stageDomain_subset_bondsWithin _ le_rfl)

/-- **The bonds `𝖻(D_j)` of `T^{(j)}` lie within `X`.** -/
theorem stageFineBonds_subset_bondsWithin (j : ℕ) (hj : j < n) :
    ℓ.stageFineBonds P X j hj ⊆
      C.bondsWithin j (hj.trans_le ℓ.ord_le).le ((C.pi n ℓ.ord_le).unionSites X) :=
  sdiff_subset.trans (hX.bondsMeeting_stageDomain_subset_bondsWithin _ j.le_succ)

/-- **The bonds `D*_j` of `T^{(j)}` lie within `X`.** -/
theorem stageStarBonds_subset_bondsWithin (j : ℕ) (hj : j < n) :
    ℓ.stageStarBonds P X j hj ⊆
      C.bondsWithin j (hj.trans_le ℓ.ord_le).le ((C.pi n ℓ.ord_le).unionSites X) :=
  (stageStarBonds_subset j hj).trans (hX.stageFineBonds_subset_bondsWithin j hj)

end IsSmallOld

/-! ### The bonds read by the functions of a component -/

variable (ℓ) in
/-- **The bonds `𝖣` on which a term has its data**: the bonds of `T^{(j)}`, `j ≤ n`, with no end in
`Ω_{j+1}`.

The bonds with an end in `Ω_{j+1}` are left out since there the label has its data on `T^{(j+1)}`
and above: the state of a term has arbitrary values of the scale `j` there, which no statement on
the fields of the term determines (`DensityTerm.ComponentForm.ComponentLocal`,
`Core/ComponentLocality.lean`).

This set is ours.  `𝖣` contains the layers of the label (`DomainSeq.layerBonds`), whose bonds of
the scale `j ≤ n` have an end in `Ω_j` besides, and also the bonds of `T^{(j)}`, `1 ≤ j ≤ n`, with
no end in `Ω_j`, where the data of the run are averages of those of the scale `j - 1`
(`Label.HasAveragedData`, `Core/AveragedData.lean`).  The Core has no field of the term there. -/
def termDataBonds : Set C.toScales.Bond :=
  {b | b.1 ≤ n ∧ ∀ hi : b.1 ≤ C.k, b.2 ∉ C.bondsMeeting b.1 hi (ℓ.Ω (b.1 + 1))}

/-- A bond lies in `𝖣` iff its scale is some `j ≤ n` and it has no end in `Ω_{j+1}`. -/
@[simp]
theorem mem_termDataBonds {b : C.toScales.Bond} :
    b ∈ ℓ.termDataBonds ↔
      b.1 ≤ n ∧ ∀ hi : b.1 ≤ C.k, b.2 ∉ C.bondsMeeting b.1 hi (ℓ.Ω (b.1 + 1)) :=
  Iff.rfl

/-- A bond of `T^{(j)}`, `j ≤ n`, lies in `𝖣` iff it has no end in `Ω_{j+1}`. -/
theorem mk_mem_termDataBonds_iff {j : ℕ} (hjn : j ≤ n) {b : Fin 4 × Site (C.cellNum j)} :
    (⟨j, b⟩ : C.toScales.Bond) ∈ ℓ.termDataBonds ↔
      b ∉ C.bondsMeeting j (hjn.trans ℓ.ord_le) (ℓ.Ω (j + 1)) :=
  mem_termDataBonds.trans ⟨fun h ↦ h.2 _, fun h ↦ ⟨hjn, fun _ ↦ h⟩⟩

/-- The bonds of the layers of the label lie in `𝖣`. -/
theorem mk_mem_termDataBonds_of_mem_layerBonds {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ ℓ.toDomainSeq.layerBonds j hj) :
    (⟨j, b⟩ : C.toScales.Bond) ∈ ℓ.termDataBonds := by
  have hjn : j ≤ n := by
    by_contra h
    simp [layerBonds_of_lt ℓ hj (not_le.1 h)] at hb
  rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff] at hb
  exact (mk_mem_termDataBonds_iff hjn).2 hb.2

variable (ℓ) in
/-- **The bonds `𝖣_Y` within a component `Y` on which a term has its data** (`Label.termDataBonds`):
the bonds of `T^{(j)}`, `j ≤ n`, with both end-centres in `Y` and no end in `Ω_{j+1}`.

This set is not in the Core.  It is our encoding of the data in "the fields of the component" (the
remark after `def:preparatory-tests`).  It contains the bonds `𝖻(D_j)` and `𝖼(D_j)` of the stages of
`Y` (`def:preparatory-tests`; `Label.IsSmallOld.mk_mem_dataBonds_of_mem_stageFineBonds`).

The functions of the stages of `Y` do not read the other bonds: they read the data on the layers of
the sequences of `Y`, whose domains contain those of the label, and averages of the data off
`Ω_{j+1}`.  For the whole product `𝐑_Y` this is
`IsSmallOld.dependsOnBonds_operationProduct` (`Core/OperationLocality.lean`).

With `Label.IsSmallOld.eqOn_stageGaugeTransform_bondsUpTo_unionSites` this formalises the
"different bonds" of the Core in the proof of `lem:r-decomposition`.  Not to be confused with
`DensityTerm.componentBonds` (`Core/ComponentForm.lean`), the bonds of `T^{(n)}` which meet a
component of a term and are not Haar distributed (`def:density`(iv)). -/
def dataBonds (Y : Finset (C.pi n ℓ.ord_le).Idx) : Set C.toScales.Bond :=
  C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites Y) ∩ ℓ.termDataBonds

/-- A bond lies in `𝖣_Y` iff it is a bond of a scale `j ≤ n` within `Y` and has no end in
`Ω_{j+1}`. -/
@[simp]
theorem mem_dataBonds {b : C.toScales.Bond} :
    b ∈ ℓ.dataBonds Y ↔ b ∈ C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites Y) ∧
      ∀ hi : b.1 ≤ C.k, b.2 ∉ C.bondsMeeting b.1 hi (ℓ.Ω (b.1 + 1)) :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.choose_spec.1, h.2⟩⟩

/-- `𝖣_Y ⊆ 𝖣`. -/
theorem dataBonds_subset_termDataBonds : ℓ.dataBonds Y ⊆ ℓ.termDataBonds :=
  Set.inter_subset_right

theorem dataBonds_subset_bondsUpTo :
    ℓ.dataBonds Y ⊆ C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites Y) :=
  Set.inter_subset_left

/-- A bond of `T^{(j)}`, `j ≤ n`, within `Y` and with no end in `Ω_{j+1}` lies in `𝖣_Y`. -/
theorem mk_mem_dataBonds {j : ℕ} {hj : j ≤ C.k} (hjn : j ≤ n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ C.bondsWithin j hj ((C.pi n ℓ.ord_le).unionSites Y))
    (hbΩ : b ∉ C.bondsMeeting j hj (ℓ.Ω (j + 1))) : (⟨j, b⟩ : C.toScales.Bond) ∈ ℓ.dataBonds Y :=
  mem_dataBonds.2 ⟨Scales.mk_mem_bondsUpTo hjn hb, fun _ ↦ hbΩ⟩

/-- A bond of `T^{(n)}` within `Y` lies in `𝖣_Y`: `Ω_{n+1} = ∅`. -/
theorem mk_mem_dataBonds_self {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)) :
    (⟨n, b⟩ : C.toScales.Bond) ∈ ℓ.dataBonds Y :=
  mk_mem_dataBonds le_rfl hb <| by simp [ℓ.Ω_of_lt (n + 1) n.lt_succ_self]

/-- Data which agree on `𝖣_Y` have fields `V_n` which agree on the bonds in `Y`: the form in which
the functions of `V_n` in the factor of the box ask for it (`Core/BoxFieldLocality.lean`). -/
theorem eqOnBondsIn_of_eqOn_dataBonds {G : GaugeGroup N} {W W' : Data G C.toScales}
    (h : Set.EqOn W.toBond W'.toBond (ℓ.dataBonds Y)) :
    EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites Y)) (W n) (W' n) :=
  fun _ hb ↦ h (mk_mem_dataBonds_self (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb))

/-- **The bonds `𝖻(D_j)` lie in `𝖣_X`**: they lie within `X` and have no end in `Ω_{j+1}`. -/
theorem IsSmallOld.mk_mem_dataBonds_of_mem_stageFineBonds (hX : ℓ.IsSmallOld P X) {j : ℕ}
    {hj : j < n} {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ ℓ.stageFineBonds P X j hj) :
    (⟨j, b⟩ : C.toScales.Bond) ∈ ℓ.dataBonds X :=
  mk_mem_dataBonds hj.le (hX.stageFineBonds_subset_bondsWithin j hj hb) (mem_sdiff.1 hb).2

/-- A bond of `T^{(j)}`, `j ≤ n`, within `X \ Ω_{j+1}` lies in `𝖣_X`. -/
theorem mk_mem_dataBonds_of_mem_bondsWithin_sdiff {j : ℕ} {hj : j ≤ C.k} (hjn : j ≤ n)
    {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ C.bondsWithin j hj ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (j + 1))) :
    (⟨j, b⟩ : C.toScales.Bond) ∈ ℓ.dataBonds X := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  obtain ⟨h₁, h₁'⟩ := mem_sdiff.1 h₁
  obtain ⟨h₂, h₂'⟩ := mem_sdiff.1 h₂
  exact mk_mem_dataBonds hjn (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)
    fun h ↦ (Scales.mem_bondsMeeting.1 h).elim h₁' h₂'

/-- **The bonds of `T^{(j)}` within `X \ Ω_{j+1}` lie in `𝖣_X`**, for `j ≤ n`. -/
theorem bondsUpTo_sdiff_inter_bondsFrom_subset_dataBonds {j : ℕ} (hj : j ≤ n) :
    C.bondsUpTo j ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (j + 1)) ∩ C.bondsFrom j ⊆
      ℓ.dataBonds X := by
  rintro ⟨i, b⟩ ⟨hb, hij⟩
  obtain ⟨hi, hi', hb⟩ := Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 hb
  obtain rfl : i = j := le_antisymm hi' hij
  exact mk_mem_dataBonds_of_mem_bondsWithin_sdiff hj hb

/-- `X \ Ω_{j+1}` is a union of cells of `T^{(j+1)}`, for `j < n`. -/
theorem IsSmallOld.isUnion_unionSites_sdiff_Ω (hX : ℓ.IsSmallOld P X) {j : ℕ} (hj : j < n) :
    (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).IsUnion
      ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω (j + 1)) :=
  (hX.isUnion_r.of_dvd ((Scales.cells_side_dvd_cells (hj.trans_le ℓ.ord_le) ℓ.ord_le hj).trans
    (C.cells_side_dvd_r _))).sdiff (ℓ.toDomainSeq.isUnion_cells _)

/-! ### The support of `ũ` -/

variable {G : GaugeGroup N}

/-- **`ũ` is `1` off a union of cells of `T^{(j+1)}` containing `D_j ∩ W_j^{∼5}`**: it is `u` on the
blocks of order one of `T^{(j)}` of the points of `𝖯_j`, which lie in `D_j ∩ W_j^{∼5}`. -/
theorem stageBlockGauge_eq_one_of_notMem_of_isUnion {j : ℕ} {hj : j < n}
    {Z : Finset (Site C.size)} (hZ : (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).IsUnion Z)
    (hDZ : ℓ.stageDomain P X j ∩ ℓ.oldNbhd X j 5 ⊆ Z)
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) {x : Site C.size} (hx : x ∉ Z) :
    ℓ.stageBlockGauge P X j hj u x = 1 := by
  have hk : j + 1 ≤ C.k := hj.trans_le ℓ.ord_le
  by_contra h
  have hz : (C.cells j (by omega)).cubeOf x ∈ ℓ.stageGaugeSites P X j hj := by
    by_contra hz
    exact h (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hz (ha ▸ a.2))
  have hy := Finset.mem_filter.1 (Scales.mem_offCentrePoints.1 hz).1
  rw [CubeGrid.parent_cubeOf (Scales.cells_side_dvd_cells (by omega) hk j.le_succ)] at hy
  exact hx ((hZ.mem_iff_centre x).2 (hDZ hy.2))

/-- **`ũ` is `1` off `W_j^{∼5}`** (Core, `lem:stage-invariance`), for every `j < n`. -/
theorem stageBlockGauge_eq_one_of_notMem_oldNbhd {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) {x : Site C.size}
    (hx : x ∉ ℓ.oldNbhd X j 5) : ℓ.stageBlockGauge P X j hj u x = 1 :=
  stageBlockGauge_eq_one_of_notMem_of_isUnion
    ((isUnion_oldNbhd hj 5).of_dvd (C.cells_side_dvd_r _)) inter_subset_right u hx

/-- **`ũ` is `1` off `X`** (Core, `lem:stage-invariance`), for every `j < n`, `n₀ < j` included:
the points of `𝖯_j` lie in `D_j ⊂ X`, a union of cells of `T^{(j+1)}`. -/
theorem IsSmallOld.stageBlockGauge_eq_one_of_notMem_unionSites (hX : ℓ.IsSmallOld P X) {j : ℕ}
    {hj : j < n} (u : ℓ.stageGaugeSites P X j hj → G.carrier) {x : Site C.size}
    (hx : x ∉ (C.pi n ℓ.ord_le).unionSites X) : ℓ.stageBlockGauge P X j hj u x = 1 :=
  stageBlockGauge_eq_one_of_notMem_of_isUnion
    (hX.isUnion_r.of_dvd ((Scales.cells_side_dvd_cells (hj.trans_le ℓ.ord_le) ℓ.ord_le hj).trans
      (C.cells_side_dvd_r _)))
    (fun _ hy ↦ (mem_inter.1 (mem_inter.1 hy).1).1) u hx

/-! ### Functions which read the data where the term has them -/

section ReadsTermData

variable {α : Type*} {g : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → α}

variable (ℓ) in
/-- **A function of the data and the outer variables reads the data where the term has them**: at
fixed outer variables it reads the bonds `𝖣` only (`Label.termDataBonds`).  The factors of the
operation `𝐑` do (`Label.IsSmallOld.dependsOnBonds_operationProduct`,
`Core/OperationLocality.lean`). -/
def ReadsTermData (g : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → α) : Prop :=
  ∀ A, Data.DependsOnBonds (g · A) ℓ.termDataBonds

/-- A function which reads the data on the bonds `𝖣_X` of a component only reads them where the term
has them. -/
theorem ReadsTermData.of_dataBonds (h : ∀ A, Data.DependsOnBonds (g · A) (ℓ.dataBonds X)) :
    ℓ.ReadsTermData g :=
  fun A ↦ (h A).mono dataBonds_subset_termDataBonds

end ReadsTermData

/-! ### What `𝒢^X_j` moves -/

/-- **`𝒢^X_j` fixes the data on the bonds in a set disjoint from `W_j^{∼5}`**, at every scale. -/
theorem eqOn_stageGaugeTransform_bondsUpTo {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) (m : ℕ)
    {Z : Finset (Site C.size)} (hZ : Disjoint Z (ℓ.oldNbhd X j 5)) :
    Set.EqOn (ℓ.stageGaugeTransform P X j hj u W).toBond W.toBond (C.bondsUpTo m Z) :=
  Data.eqOn_gauge_bondsUpTo W fun _ hx ↦
    stageBlockGauge_eq_one_of_notMem_oldNbhd u (disjoint_left.1 hZ hx)

/-- **`𝒢^X_j` fixes the data on the bonds within a second component `Y`** (Core, the proof of
`lem:r-decomposition`: "the groups of different components acting on different bonds"), for every
`j < n`, `n₀ < j` included.  The separation is that distinct components are disjoint
(`IsSmallOld.disjoint_unionSites`). -/
theorem IsSmallOld.eqOn_stageGaugeTransform_bondsUpTo_unionSites (hX : ℓ.IsSmallOld P X)
    (hY : ℓ.IsSmallOld P Y) (hXY : X ≠ Y) {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) :
    Set.EqOn (ℓ.stageGaugeTransform P X j hj u W).toBond W.toBond
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites Y)) :=
  Data.eqOn_gauge_bondsUpTo W fun _ hx ↦ hX.stageBlockGauge_eq_one_of_notMem_unionSites u
    (disjoint_right.1 (hX.disjoint_unionSites hY hXY) hx)

/-- **A function which reads the data on the bonds within `Y` only, up to the scale `n`, is
invariant under `𝒢^X_j`, `X ≠ Y`** (Core, the proof of `lem:r-decomposition`), for every `j < n`,
`n₀ < j` included.  The functions of `Y` read the smaller set `𝖣_Y`
(`dataBonds_subset_bondsUpTo`). -/
theorem IsSmallOld.apply_stageGaugeTransform_eq_of_dependsOnBonds {α : Type*}
    {F : Data G C.toScales → α}
    (hF : Data.DependsOnBonds F (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites Y)))
    (hX : ℓ.IsSmallOld P X) (hY : ℓ.IsSmallOld P Y) (hXY : X ≠ Y) {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) :
    F (ℓ.stageGaugeTransform P X j hj u W) = F W :=
  hF (hX.eqOn_stageGaugeTransform_bondsUpTo_unionSites hY hXY u W)

/-! ### The successive data of a component read the bonds in it -/

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}

/-- **The passage to the next data of `X` carries agreement on every set `B` of bonds which contains
the bonds of the scales `≤ j` in `𝖣_X` to agreement on `B`** (Core,
`def:successive-sequences`(ii), `lem:average`(ii)): it changes the data on the bonds of `𝖼(D_j)`
only, which lie within `X` and have no end in `Ω_{j+1}`, to the averages of `V_j`, which read `V_j`
in the two cells of the bond only (`stepAverage_apply_congr`). -/
theorem IsSmallOld.eqOn_stageNext (hX : ℓ.IsSmallOld P X) {j : ℕ} {hj : j < n}
    {B : Set C.toScales.Bond}
    (hB : ℓ.dataBonds X ∩ C.bondsUpTo j ((C.pi n ℓ.ord_le).unionSites X) ⊆ B)
    {W W' : Data G C.toScales} (h : Set.EqOn W.toBond W'.toBond B) :
    Set.EqOn (ℓ.stageNext P X hr j hj W).toBond (ℓ.stageNext P X hr j hj W').toBond B := by
  rintro ⟨i, μ, y⟩ hb
  simp only [Data.toBond_apply]
  by_cases hi : i = j + 1
  · subst hi
    by_cases hc : (μ, y) ∈ ℓ.stageCoarseBonds P X j hj
    · rw [stageNext_of_mem _ hc, stageNext_of_mem _ hc]
      have hk : j + 1 ≤ C.k := hj.trans_le ℓ.ord_le
      obtain ⟨hy, hy'⟩ := Scales.mem_bondsWithin.1 (hX.stageCoarseBonds_subset_bondsWithin j hj hc)
      obtain ⟨hyΩ, hyΩ'⟩ := not_or.1 fun h ↦ (mem_sdiff.1 hc).2 (Scales.mem_bondsMeeting.2 h)
      refine stepAverage_apply_congr hr hk (hX.isUnion_unionSites_sdiff_Ω hj) le_rfl
        (mem_sdiff.2 ⟨hy, hyΩ⟩) (mem_sdiff.2 ⟨hy', hyΩ'⟩) (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_)
      rw [mem_bondsIn, CubeGrid.mem_pointsIn, CubeGrid.mem_pointsIn] at hb
      have hb := Scales.mem_bondsWithin.2 hb
      exact h (hB ⟨mk_mem_dataBonds_of_mem_bondsWithin_sdiff hj.le hb,
        Scales.mk_mem_bondsUpTo le_rfl (Scales.bondsWithin_mono sdiff_subset hb)⟩)
    · rw [stageNext_of_notMem _ hc, stageNext_of_notMem _ hc]
      exact h hb
  · rw [stageNext_of_ne _ hi, stageNext_of_ne _ hi]
    exact h hb

/-- **The successive data `V^{(m)}` of `X` carry agreement on every set `B` of bonds which contains
`𝖣_X` to agreement on `B`** (Core, `def:successive-sequences`(ii), `lem:average`(ii)); for instance
on `𝖣_X` itself. -/
theorem IsSmallOld.eqOn_stageData (hX : ℓ.IsSmallOld P X) {B : Set C.toScales.Bond}
    (hB : ℓ.dataBonds X ⊆ B) {V V' : Data G C.toScales}
    (h : Set.EqOn V.toBond V'.toBond B) (m : ℕ) :
    Set.EqOn (ℓ.stageData P X hr V m).toBond (ℓ.stageData P X hr V' m).toBond B := by
  induction m with
  | zero => exact h
  | succ m ih =>
    by_cases hm : P.oldOrder n + m < n
    · rw [stageData_succ hm, stageData_succ hm]
      exact hX.eqOn_stageNext (Set.inter_subset_left.trans hB) ih
    · rw [stageData_succ_of_not_lt hm, stageData_succ_of_not_lt hm]
      exact ih

/-- **A function of the successive data `V^{(m)}` of `X` which reads a set `B` of bonds containing
`𝖣_X` only, as a function of `V`, reads `B` only.** -/
theorem IsSmallOld.dependsOnBonds_comp_stageData {α : Type*} (hX : ℓ.IsSmallOld P X)
    {B : Set C.toScales.Bond} (hB : ℓ.dataBonds X ⊆ B) {F : Data G C.toScales → α}
    (hF : Data.DependsOnBonds F B) (m : ℕ) :
    Data.DependsOnBonds (fun V ↦ F (ℓ.stageData P X hr V m)) B :=
  hF.comp_data fun _ _ h ↦ hX.eqOn_stageData hB h m

/-- **A function of the next data of `X` which reads only a set `B` of bonds containing the bonds of
the scales `≤ j` in `𝖣_X`, as a function of the data, reads `B` only.** -/
theorem IsSmallOld.dependsOnBonds_comp_stageNext {α : Type*} (hX : ℓ.IsSmallOld P X) {j : ℕ}
    {hj : j < n} {B : Set C.toScales.Bond}
    (hB : ℓ.dataBonds X ∩ C.bondsUpTo j ((C.pi n ℓ.ord_le).unionSites X) ⊆ B)
    {F : Data G C.toScales → α} (hF : Data.DependsOnBonds F B) :
    Data.DependsOnBonds (fun V ↦ F (ℓ.stageNext P X hr j hj V)) B :=
  hF.comp_data fun _ _ h ↦ hX.eqOn_stageNext hB h

end Label

/-! ### The pieces of the functions of a stage read their arguments locally -/

section Congruences

variable {G : GaugeGroup N}

/-- **The gauge-fixing function `𝐆(𝖯, V)` reads the transports `V(y, x)`, `x ∈ 𝖯'`, only** (Core,
`eq:gauge-fixing-function`).  Belongs next to `TransportRule.gaugeFixingFunction`
(`Core/StepWeights.lean`). -/
theorem TransportRule.gaugeFixingFunction_congr {S : Scales} (𝔱 : TransportRule G S) {j : ℕ}
    {hj : j + 1 ≤ S.k} (P : Finset (S.cells (j + 1) hj).Idx) {V V' : GField G (S.cellNum j)}
    (h : ∀ z ∈ S.offCentrePoints j hj P, 𝔱.transport j hj V z = 𝔱.transport j hj V' z) :
    𝔱.gaugeFixingFunction j hj P V = 𝔱.gaugeFixingFunction j hj P V' :=
  sum_congr rfl fun z hz ↦ by rw [h z hz]

/-- **The cutoff `χ_Ax(𝖯, V)` of the axial gauge reads the transports `V(y, x)`, `x ∈ 𝖯'`, only**
(Core, `eq:gauge-fixing-function`).  Belongs next to `TransportRule.axialCutoff`
(`Core/StepWeights.lean`). -/
theorem TransportRule.axialCutoff_congr {S : Scales} (𝔱 : TransportRule G S) {j : ℕ}
    {hj : j + 1 ≤ S.k} (ε : ℝ) (P : Finset (S.cells (j + 1) hj).Idx) {V V' : GField G (S.cellNum j)}
    (h : ∀ z ∈ S.offCentrePoints j hj P, 𝔱.transport j hj V z = 𝔱.transport j hj V' z) :
    𝔱.axialCutoff j hj ε P V = 𝔱.axialCutoff j hj ε P V' :=
  prod_congr rfl fun z hz ↦ by rw [h z hz]

/-- **The weight of the gauge fixing reads the transports `V(y, x)`, `x ∈ 𝖯'`, only** (Core,
`def:step-weights`(i), `eq:gauge-fixing-function`).  Belongs next to
`TransportRule.gaugeFixingWeight` (`Core/StepWeights.lean`). -/
theorem TransportRule.gaugeFixingWeight_congr_of_transport [CompactSpace G.carrier] {S : Scales}
    (𝔱 : TransportRule G S) {j : ℕ} {hj : j + 1 ≤ S.k} (g ε : ℝ)
    (P : Finset (S.cells (j + 1) hj).Idx) {V V' : GField G (S.cellNum j)}
    (h : ∀ z ∈ S.offCentrePoints j hj P, 𝔱.transport j hj V z = 𝔱.transport j hj V' z) :
    𝔱.gaugeFixingWeight j hj g ε P V = 𝔱.gaugeFixingWeight j hj g ε P V' := by
  rw [gaugeFixingWeight, gaugeFixingWeight, 𝔱.axialCutoff_congr ε P h,
    𝔱.gaugeFixingFunction_congr P h]

/-- **The weight of the gauge fixing reads the field on the blocks of the points of `𝖯'` only**
(Core, `def:transports`, `eq:gauge-fixing-function`): it is a function of the transports
`V(y, x)`, `x ∈ 𝖯'` (`TransportRule.gaugeFixingWeight_congr_of_transport`), each of which reads
the field on the block of `x` only (`TransportRule.transport_congr`).  Belongs next to
`TransportRule.gaugeFixingWeight` (`Core/StepWeights.lean`). -/
theorem TransportRule.gaugeFixingWeight_congr [CompactSpace G.carrier] {S : Scales}
    (𝔱 : TransportRule G S) {j : ℕ}
    {hj : j + 1 ≤ S.k} (g ε : ℝ) (P : Finset (S.cells (j + 1) hj).Idx)
    {V V' : GField G (S.cellNum j)} (h : ∀ z ∈ S.offCentrePoints j hj P, S.EqOnBlock hj z V V') :
    𝔱.gaugeFixingWeight j hj g ε P V = 𝔱.gaugeFixingWeight j hj g ε P V' :=
  𝔱.gaugeFixingWeight_congr_of_transport g ε P fun z hz ↦ 𝔱.transport_congr j hj V V' z (h z hz)

/-- **The averages of a field on a union `Z` of cells, continued off `Z` by a background, do not
see the background** at the bonds with both end-centres in `Z` (Core, `def:average`,
`lem:average`(ii)): `fieldAverage_apply_congr`.  The same statement for a set which contains the
blocks of the bonds of the layers, at those bonds, is
`DomainSeq.ContainsLayerBlocks.fieldAverage_extend_eq` (`Core/ConstraintLocality.lean`).  Belongs
next to `fieldAverage_apply_congr` (`Core/FieldAverageLocality.lean`). -/
theorem SupportField.fieldAverage_extend_apply_eq [CompactSpace G.carrier] {S : Scales} {r : ℝ}
    (hr : G.IsLogRadius r) {Z : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hZ : (S.cells j hj).IsUnion Z) (U : SupportField G Z) (B B' : GField G S.size) {i : ℕ}
    (hij : i ≤ j) (μ : Fin 4) (y : Site (S.cellNum i)) (hy : (S.cells i (by omega)).centre y ∈ Z)
    (hy' : (S.cells i (by omega)).centre (y + unit _ μ) ∈ Z) :
    fieldAverage S hr i (by omega) (U.extend B) μ y =
      fieldAverage S hr i (by omega) (U.extend B') μ y :=
  fieldAverage_apply_congr S hr hj hZ
    (fun _ _ hx hx' ↦ extend_congr B B' U (mem_bondsIn.2 ⟨hx, hx'⟩)) hij μ y hy hy'

end Congruences

/-! ### The functions of the stages of a component read the data in it only -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The gauge fixing `𝗀_j` of a stage of `X` reads the data of the scale `j` on a union `Z` of
cells of `T^{(j+1)}` which contains `D_j ∩ W_j^{∼5}` only** (Core, `def:preparatory-tests`(ii)):
it reads `V_j` on the blocks of order one of the points of `𝖯_j`, which lie in `D_j ∩ W_j^{∼5}`
(`TransportRule.gaugeFixingWeight_congr`).  The bonds of the scale `j` in `Z` are
`bondsUpTo j Z ∩ bondsFrom j`. -/
theorem dependsOnBonds_stageGaugeFixing_of_isUnion (𝔫 : StageNumbers C G) {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {j : ℕ} {hj : j < n} {Z : Finset (Site C.size)}
    (hZ : (C.cells (j + 1) (hj.trans_le ℓ.ord_le)).IsUnion Z)
    (hDZ : ℓ.stageDomain P X j ∩ ℓ.oldNbhd X j 5 ⊆ Z) :
    Data.DependsOnBonds (ℓ.stageGaugeFixing P X 𝔫 j hj) (C.bondsUpTo j Z ∩ C.bondsFrom j) := by
  intro V V' h
  have hk : j + 1 ≤ C.k := hj.trans_le ℓ.ord_le
  have hdvd := Scales.cells_side_dvd_cells (S := C.toScales) (by omega) hk j.le_succ
  refine 𝔫.𝔱.gaugeFixingWeight_congr _ _ _ fun z hz ↦
    (Scales.eqOnBlock_iff hk).2 fun μ w hw hw' ↦ ?_
  have hy := hDZ (Finset.mem_filter.1 (Scales.mem_offCentrePoints.1 hz).1).2
  refine h (x := ⟨j, μ, w⟩) ⟨Scales.mk_mem_bondsUpTo (hi := Nat.le_of_succ_le hk) le_rfl
    (Scales.mem_bondsWithin.2 ⟨?_, ?_⟩), Scales.mem_bondsFrom.2 le_rfl⟩
  · exact (hZ.centre_mem_iff_centre_parent_mem hdvd w).2 (hw ▸ hy)
  · exact (hZ.centre_mem_iff_centre_parent_mem hdvd _).2 (hw' ▸ hy)

/-- **The gauge fixing `𝗀_j` of a stage of `X` reads the data of the scale `j` in `W_j^{∼5}`
only** (Core, `def:preparatory-tests`(ii)), for every `j < n`: the bonds
`bondsUpTo j W_j^{∼5} ∩ bondsFrom j`. -/
theorem dependsOnBonds_stageGaugeFixing (𝔫 : StageNumbers C G) {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {j : ℕ} {hj : j < n} :
    Data.DependsOnBonds (ℓ.stageGaugeFixing P X 𝔫 j hj)
      (C.bondsUpTo j (ℓ.oldNbhd X j 5) ∩ C.bondsFrom j) :=
  dependsOnBonds_stageGaugeFixing_of_isUnion 𝔫
    ((isUnion_oldNbhd hj 5).of_dvd (C.cells_side_dvd_r _)) inter_subset_right

namespace IsSmallOld

/-! #### The localised configuration and the cascade -/

section LocalData

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

omit [CompactSpace G.carrier] in
/-- **A bond of the layer `i` of the `m`-th sequence of `X` has no end in `Ω_{i+1}`** (Core,
`def:successive-sequences`(i), `lem:reduced-regions`(iii)): the domains of the sequence contain
those of the label. -/
theorem notMem_bondsMeeting_Ω_of_mem_layerBonds {m i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageSeq hL m).layerBonds i hi) :
    b ∉ C.bondsMeeting i hi (ℓ.Ω (i + 1)) := by
  rw [DomainSeq.layerBonds_eq_sdiff] at hb
  refine fun hbΩ ↦ (mem_sdiff.1 hb).2 (Scales.bondsMeeting_mono ?_ hbΩ)
  rw [stageSeq_Ω]
  unfold stageΩ
  split_ifs
  exacts [hX.Ω_subset_reducedΩ _, Subset.rfl]

/-- **The data of `U^{(m)}_{n,X}` carry agreement on the bonds of the scales `j ≤ n` in a union `Z`
of cells of `T^{(n)}` with no end in `Ω_{j+1}` (`Label.termDataBonds`) to agreement on all the bonds
of these scales in `Z`** (Core, `def:successive-sequences`(iii)); for `Z = X` the former are the
bonds `𝖣_X`.  On the bonds of the layers of the `m`-th sequence, whose domains contain those of the
label, they are the data, elsewhere the averages `M^i(Q^{s*}_n V_n)`, which read `V_n` in `Z` only
(`EqOnBondsIn.eqOnBondsUpTo_cubeData`).  The data of `U^{(m)}_{n,X}` do not read the data in `X`
only: the layer `0` of the `m`-th sequence (the pieces of `stageLocalData`) holds every bond off
`Ω^{(m)}_1`, so every bond off `Ω₁` outside `X`. -/
theorem eqOn_stageLocalData_bondsUpTo (m : ℕ) {Z : Finset (Site C.size)}
    (hZ : (C.cells n ℓ.ord_le).IsUnion Z) {W W' : Data G C.toScales}
    (h : Set.EqOn W.toBond W'.toBond (C.bondsUpTo n Z ∩ ℓ.termDataBonds)) :
    (hX.stageLocalData hL 𝔫 m W).EqOnBondsUpTo n Z (hX.stageLocalData hL 𝔫 m W') := by
  rw [hX.stageLocalData_eq_piecewise hL 𝔫 m W, hX.stageLocalData_eq_piecewise hL 𝔫 m W']
  refine Data.eqOn_piecewise (fun b hb ↦ h ⟨hb.1, hb.1.choose_spec.1, fun hi hbΩ ↦ ?_⟩) ?_
  · exact hX.notMem_bondsMeeting_Ω_of_mem_layerBonds hL hb.2.choose_spec hbΩ
  · refine (EqOnBondsIn.eqOnBondsUpTo_cubeData (fun b hb ↦ ?_) 𝔫.cubeTest.hr hZ).mono
      Set.sdiff_subset
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    refine h ⟨Scales.mk_mem_bondsUpTo le_rfl (Scales.mem_bondsWithin.2
      ⟨CubeGrid.mem_pointsIn.1 h₁, CubeGrid.mem_pointsIn.1 h₂⟩), le_rfl, fun _ ↦ ?_⟩
    simp [ℓ.Ω_of_lt (n + 1) n.lt_succ_self]

/-- **The regularity on `X` of the data of `U^{(m)}_{n,X}`, with any constant, reads the data on
`𝖣_X` only** (Core, `def:regular-data`, `lem:average`(ii)). -/
theorem dependsOnBonds_isRegularData_stageLocalData (m : ℕ) (ε₁ : ℝ) :
    Data.DependsOnBonds (fun W ↦ IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
        (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m W) ε₁)
      (ℓ.dataBonds X) :=
  fun _ _ h ↦ propext (((hX.eqOn_stageLocalData_bondsUpTo hL 𝔫 m (ℓ.isUnion_cells_unionSites X)
    h).eqOnLayers
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self)).mono_set
      (ℓ.componentSupport_subset X)).isRegularData_stage_iff

/-- **Whether `U^{(m)}_{n,X}` is defined reads the data on `𝖣_X` only.** -/
theorem dependsOnBonds_isStageRegular (m : ℕ) :
    Data.DependsOnBonds (hX.IsStageRegular hL 𝔫 m) (ℓ.dataBonds X) :=
  hX.dependsOnBonds_isRegularData_stageLocalData hL 𝔫 m _

/-- **`U^{(m)}_{n,X}` reads the data on `𝖣_X` only** (Core,
`def:successive-sequences`(iii), `thm:minimiser` on a support, `lem:average`(ii)). -/
theorem dependsOnBonds_stageMinimiser (m : ℕ) :
    Data.DependsOnBonds (hX.stageMinimiser hL 𝔫 m) (ℓ.dataBonds X) :=
  fun _ _ h ↦ ((hX.eqOn_stageLocalData_bondsUpTo hL 𝔫 m (ℓ.isUnion_cells_unionSites X) h).eqOnLayers
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self)).mono_set (ℓ.componentSupport_subset X)
      |>.measurableAxialMinimiser_stage_eq

end LocalData

section Cascade

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The tests `f^{(m)}_□` of the cascade read the data on `𝖣_X` only** (Core,
`def:cascade`). -/
theorem dependsOnBonds_cascadeTest (m i : ℕ) (hi : i ≤ C.k) (c : (C.s i hi).Idx) :
    Data.DependsOnBonds (hX.cascadeTest hL 𝔫 m i hi c) (ℓ.dataBonds X) := by
  classical
  refine (hX.dependsOnBonds_isStageRegular hL 𝔫 m).ite (fun V V' h ↦ ?_)
    (Data.dependsOnBonds_const _)
  simp only [hX.dependsOnBonds_stageMinimiser hL 𝔫 m h]

/-- **The functions `χ^{(m)}_X` of the cascade read the data on `𝖣_X` only**
(Core, `def:cascade`, `eq:cascade`). -/
theorem dependsOnBonds_cascadeFunction (m : ℕ) :
    Data.DependsOnBonds (hX.cascadeFunction hL 𝔫 m) (ℓ.dataBonds X) :=
  Data.dependsOnBonds_finsetProd _ fun _ _ ↦
    (Data.dependsOnBonds_pi fun c ↦ hX.dependsOnBonds_cascadeTest hL 𝔫 m _ _ c).comp
      fun f ↦ softProduct _ _ f _

end Cascade

/-! #### The factors, the tests and the weights of a stage -/

section Stage

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The indicator `𝟏^{(m+1)}_X` of a stage reads the data on `𝖣_X` only**
(Core, `def:preparatory-tests`(i)). -/
theorem dependsOnBonds_stageRegularIndicator (m : ℕ) (hm : P.oldOrder n + m < n) :
    Data.DependsOnBonds (hX.stageRegularIndicator hL 𝔫 m hm) (ℓ.dataBonds X) := by
  classical
  exact (hX.dependsOnBonds_comp_stageNext Set.inter_subset_left
    (hX.dependsOnBonds_isRegularData_stageLocalData hL 𝔫 (m + 1) _)).ite
      (Data.dependsOnBonds_const _) (Data.dependsOnBonds_const _)

/-- **The factor `φ_m = χ^{(m+1)}_X 𝟏^{(m+1)}_X` of a stage reads the data on `𝖣_X`
only** (Core, `eq:stage-factors`, `def:preparatory-tests`). -/
theorem dependsOnBonds_stageFactor (m : ℕ) (hm : P.oldOrder n + m < n) :
    Data.DependsOnBonds (hX.stageFactor hL 𝔫 m hm) (ℓ.dataBonds X) :=
  (hX.dependsOnBonds_comp_stageNext Set.inter_subset_left
    (hX.dependsOnBonds_cascadeFunction hL 𝔫 (m + 1))).mul
      (hX.dependsOnBonds_stageRegularIndicator hL 𝔫 m hm)

/-- **The reference field `V^{(j)}_X` at a bond in `X` reads the data on `𝖣_X`
only** (Core, `def:preparatory-tests`(iii), `lem:average`(ii)): there the average of the continued
`U^{(m+1)}_{n,X}` does not see the continuation (`SupportField.fieldAverage_extend_apply_eq`). -/
theorem dependsOnBonds_stageReferenceField_apply (m : ℕ) (hm : P.oldOrder n + m < n)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ C.bondsWithin _ (hm.trans_le ℓ.ord_le).le ((C.pi n ℓ.ord_le).unionSites X)) :
    Data.DependsOnBonds (fun W ↦ hX.stageReferenceField hL 𝔫 m hm W b.1 b.2)
      (ℓ.dataBonds X) := fun V V' h ↦ by
  have hU := ((C.pi n ℓ.ord_le).isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
  simp only [stageReferenceField, hX.dependsOnBonds_comp_stageNext Set.inter_subset_left
    (hX.dependsOnBonds_stageMinimiser hL 𝔫 (m + 1)) h]
  have hd := hX.eqOn_stageLocalData_bondsUpTo hL 𝔫 (m + 1) hU
      (hX.eqOn_stageNext (hr := 𝔫.cubeTest.hr) (hj := hm) Set.inter_subset_left h)
  exact fieldAverage_apply_congr C.toScales _ ℓ.ord_le hU (fun _ _ hx hx' ↦ hd.extend_background_eq
      _ hx hx') hm.le _ _ hb₁ hb₂

/-- **The deviation `f'_j` of a stage reads the data on `𝖣_X` only** (Core,
`def:preparatory-tests`(iii)): it reads `V^{(m)}_j` and `V^{(j)}_X` on `D*_j`, which lies within
`X` (`IsSmallOld.stageStarBonds_subset_bondsWithin`). -/
theorem dependsOnBonds_stageDeviation (m : ℕ) (hm : P.oldOrder n + m < n) :
    Data.DependsOnBonds (hX.stageDeviation hL 𝔫 m hm) (ℓ.dataBonds X) := fun _ _ h ↦
  bondsDeviation_congr
    (fun _ hb ↦ h (hX.mk_mem_dataBonds_of_mem_stageFineBonds (stageStarBonds_subset _ hm hb)))
    fun _ hb ↦ hX.dependsOnBonds_stageReferenceField_apply hL 𝔫 m hm
      (hX.stageStarBonds_subset_bondsWithin _ hm hb) h

/-- **The test `χ'_j` of the deviation of a stage reads the data on `𝖣_X` only**
(Core, `def:preparatory-tests`(iii)). -/
theorem dependsOnBonds_stageDeviationTest (m : ℕ) (hm : P.oldOrder n + m < n) :
    Data.DependsOnBonds (hX.stageDeviationTest hL 𝔫 m hm) (ℓ.dataBonds X) := by
  classical
  exact (hX.dependsOnBonds_comp_stageNext Set.inter_subset_left
    (hX.dependsOnBonds_isStageRegular hL 𝔫 (m + 1))).ite
      ((hX.dependsOnBonds_stageDeviation hL 𝔫 m hm).comp fun t ↦ softChi _ (t / _))
      (Data.dependsOnBonds_const _)

/-- **The test `χ'^{(j)}` of the coordinates of a stage reads the data on `𝖣_X`
only** (Core, `def:preparatory-tests`(v)). -/
theorem dependsOnBonds_stageCoordinateTest (m : ℕ) (hm : P.oldOrder n + m < n) :
    Data.DependsOnBonds (hX.stageCoordinateTest hL 𝔫 m hm) (ℓ.dataBonds X) := by
  classical
  have hlog (b) (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) :
      Data.DependsOnBonds
        (fun W ↦ bondLog (W (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm W) b)
        (ℓ.dataBonds X) := fun _ _ h ↦
    have hb' := hX.stageStarBonds_subset_bondsWithin _ hm hb
    bondLog_congr (h (hX.mk_mem_dataBonds_of_mem_stageFineBonds (stageStarBonds_subset _ hm hb)))
      (hX.dependsOnBonds_stageReferenceField_apply hL 𝔫 m hm hb' h)
  exact (((hX.dependsOnBonds_stageDeviationTest hL 𝔫 m hm).comp (· ≠ 0)).comp₂
    (fun _ _ h ↦ propext <| forall₂_congr fun b hb ↦ by
      have h' := hlog b hb h
      beta_reduce at h'
      rw [h']) And).ite
      (Data.dependsOnBonds_const _) (Data.dependsOnBonds_const _)

/-- **The factor `ψ_j` of a stage reads the data on `𝖣_X` only** (Core,
`eq:stage-factors`). -/
theorem dependsOnBonds_stageTestFactor (m : ℕ) (hm : P.oldOrder n + m < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    Data.DependsOnBonds (fun W ↦ hX.stageTestFactor hL 𝔫 m hm W A) (ℓ.dataBonds X) :=
  ((hX.dependsOnBonds_stageDeviationTest hL 𝔫 m hm).mul (Data.dependsOnBonds_const _)).mul
    (hX.dependsOnBonds_stageCoordinateTest hL 𝔫 m hm)

/-- **The weight `𝗀_jψ_j` of a stage reads the data on `𝖣_X` only** (Core,
`def:r-operation`(i); the remark after `def:preparatory-tests`: the reference field is formed from
the localised configuration, "so that the coordinates, and with them the factor of the component,
are functions of the fields of the component"). -/
theorem dependsOnBonds_stageWeight (m : ℕ) (hm : P.oldOrder n + m < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    Data.DependsOnBonds (fun W ↦ hX.stageWeight hL 𝔫 m hm W A) (ℓ.dataBonds X) :=
  ((dependsOnBonds_stageGaugeFixing_of_isUnion 𝔫 (hX.isUnion_unionSites_sdiff_Ω hm) fun _ hx ↦
    have hx := mem_inter.1 (mem_inter.1 hx).1
    mem_sdiff.2 ⟨hx.1, (mem_sdiff.1 hx.2).2⟩).mono
      (bondsUpTo_sdiff_inter_bondsFrom_subset_dataBonds hm.le)).mul
      (hX.dependsOnBonds_stageTestFactor hL 𝔫 m hm A)

/-- **The average `θ̄_j` of a stage reads the data on `𝖣_X` only** (Core,
`def:r-operation`(i)): a gauge transformation preserves agreement on every set of bonds
(`Data.DependsOnBonds.comp_gauge`). -/
theorem dependsOnBonds_stageGaugeAverage (m : ℕ) (hm : P.oldOrder n + m < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    Data.DependsOnBonds (fun W ↦ hX.stageGaugeAverage hL 𝔫 m hm W A) (ℓ.dataBonds X) :=
  Data.dependsOnBonds_integral _ fun u ↦
    (hX.dependsOnBonds_stageWeight hL 𝔫 m hm A).comp_gauge (ℓ.stageBlockGauge _ X _ hm u)

end Stage

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
