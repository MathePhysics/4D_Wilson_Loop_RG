module

public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.DataLocality
public import CoreLean.WilsonLoop.Core.StageTests

@[expose] public section

/-!
# The groups of a stage move the data near their component only, and its functions read it there

The proof of `lem:r-decomposition` in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) lets the
groups `𝒢^X_j` of a small and old component `X` act on the functions of another component `Y`, and
concludes that they act trivially: "the groups of different components act on different bonds".
This file gives the two halves of that remark in the language of `Data.DependsOnBonds`
(`Core/DataBonds.lean`).

* **What `𝒢^X_j` moves.**  The transformation `ũ` of `u ∈ 𝒢^X_j` (`lem:stage-invariance`) is `1`
  off `W_j^{∼5}(X)` and off `X`, for every `j < n`; it fixes the scales `> j`.  So it fixes the data
  on `B_Y = bondsUpTo n Y ∪ bondsFrom n`, the bonds of `Y` up to the scale `n` and all the bonds of
  the scales `≥ n` (`Label.readBonds`), for every other component `Y`: the bonds on which the
  functions of `Y` depend, as the locality of its factors shows.
* **What the stages of `Y` read.**  The bonds of a stage of `Y` (`def:preparatory-tests`) lie within
  `Y`, so the successive data `V^{(m)}` of `Y` (`def:successive-sequences`(ii)) carry agreement on
  `B_Y` to agreement on `B_Y`, by the locality of the averages (`lem:average`(ii)).  The functions
  of the stages of `Y` read the data in `Y` up to the scale `n` only, `bondsUpTo n Y ⊆ B_Y`: the
  functions `χ^{(m)}_Y` of the cascade (`def:cascade`), the factors `φ_m` (`eq:stage-factors`), the
  weights `𝗀_jψ_j` and their averages `θ̄_j` over `𝒢^Y_j` (`def:r-operation`(i)).

The separation of `X` and `Y` is only that distinct components are disjoint
(`Label.IsSmallOld.disjoint_unionSites`); the freeness `def:treated-components`(v) is not used.

## Main definitions

* `CoreLean.WilsonLoop.Label.readBonds`: the bonds `B_Y` on which the functions of a component `Y`
  depend, and on which the groups of the other components fix the data.

## Main statements

* `Label.bondsMeeting_oldNbhd_subset_bondsWithin` (for `i ≤ j + 1`, `W_j^{∼k}` in `W_j^{∼(k+1)}`),
  `Label.IsSmallOld.bondsMeeting_stageDomain_subset_bondsWithin` (for `i ≤ j + 1`, `D_j` in `X`):
  the geometry of the bonds of the stages, from `Scales.bondsMeeting_subset_bondsWithin`
  (`Core/BoxWeightLocality.lean`).
* `Label.stageBlockGauge_eq_one_of_notMem_of_isUnion`,
  `Label.stageBlockGauge_eq_one_of_notMem_oldNbhd`,
  `Label.IsSmallOld.stageBlockGauge_eq_one_of_notMem_unionSites`: the support of `ũ`, for every
  `j < n`.
* `Label.IsSmallOld.eqOn_stageGaugeTransform_readBonds`: `𝒢^X_j` fixes the data on `B_Y`, `Y ≠ X`.
* `Label.IsSmallOld.eqOn_stageNext`, `Label.IsSmallOld.eqOn_stageData`: the successive data of `Y`
  carry agreement on `B_Y` to agreement on `B_Y`; `Label.IsSmallOld.dependsOnBonds_comp_stageNext`,
  `Label.IsSmallOld.dependsOnBonds_comp_stageData`: the same for the functions of them.
* `Label.IsSmallOld.eqOn_stageLocalData_bondsUpTo`: the data of `U^{(m)}_{n,Y}` carry agreement on
  the bonds of the scales `≤ n` in a union of cells of `T^{(n)}` to agreement there.
* `Label.IsSmallOld.dependsOnBonds_isRegularData_stageLocalData`,
  `.dependsOnBonds_isStageRegular`, `.dependsOnBonds_stageMinimiser`, `.dependsOnBonds_cascadeTest`,
  `.dependsOnBonds_cascadeFunction`, `.dependsOnBonds_stageRegularIndicator`,
  `.dependsOnBonds_stageFactor`, `.dependsOnBonds_stageReferenceField_apply`,
  `.dependsOnBonds_stageDeviation`, `.dependsOnBonds_stageDeviationTest`,
  `.dependsOnBonds_stageCoordinateTest`, `.dependsOnBonds_stageTestFactor`,
  `.dependsOnBonds_stageWeight`, `.dependsOnBonds_stageGaugeAverage`: the functions of the stages
  of `Y` read the data in `Y` up to the scale `n` only; the `_readBonds` forms state it on `B_Y`.
* `Label.dependsOnBonds_stageGaugeFixing_of_isUnion`, `Label.dependsOnBonds_stageGaugeFixing`: the
  gauge fixing `𝗀_j` of a stage reads the data of the scale `j` (`bondsUpTo j _ ∩ bondsFrom j`) in
  `W_j^{∼5}` only, with no hypothesis on the component.
* `TransportRule.gaugeFixingFunction_congr`, `TransportRule.axialCutoff_congr`,
  `TransportRule.gaugeFixingWeight_congr_of_transport`: the gauge fixing reads the transports only;
  `TransportRule.gaugeFixingWeight_congr`: so it reads the field on the blocks of `𝖯'` only.
* `CubeGrid.IsUnion.centre_mem_iff_centre_parent_mem`, `SupportField.fieldAverage_extend_apply_eq`:
  the pieces of these functions read their arguments locally (with `bondDeviation_congr`,
  `bondsDeviation_congr`, `bondLog_congr` of `Core/DeviationTest.lean`).

## Implementation notes

* `Label.stageBlockGauge_eq_one_of_notMem_of_isUnion` is the common form of the support lemmas,
  `Label.IsSmallOld.stageBlockGauge_eq_one_of_notMem` (`Core/StageInvariance.lean`, the support in
  `Ω''_{j+1}`) among them.  The support lemmas and `Label.stageDomain_eq_empty_of_lt`, `_of_le`
  belong next to `Label.stageBlockGauge` (`Core/StageTests.lean`) and `Label.stageDomain`
  (`Core/SuccessiveSequences.lean`).
* **The data of `U^{(m)}_{n,Y}` are not local.**  The layer `0` of the `m`-th sequence (the pieces
  of `stageLocalData`) holds every bond off `Ω^{(m)}_1`, so every bond off `Ω₁` outside `Y`, those
  in other components included: the data `stageLocalData` of `Y` read the data far from `Y`.
  Only their bonds in `Y` are read by the functions of `Y`: they carry agreement on
  `bondsUpTo n Y` to agreement there (`Label.IsSmallOld.eqOn_stageLocalData_bondsUpTo`), and the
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
/-- **The bonds `B_Y` on which the functions of a component `Y` depend**: the bonds of the scales
`≤ n` with both end-centres in `Y`, and all the bonds of the scales `≥ n`.  That the functions of
`Y` read them only is shown factor by factor; here for the functions of the stages (`χ^{(m)}_Y`,
`φ_m`, `𝗀_jψ_j`, `θ̄_j`: `IsSmallOld.dependsOnBonds_stageFactor_readBonds` and its neighbours),
for the box factor `φ_Λ` (`IsSmallOld.dependsOnBonds_boxFactor`, `Core/OperationLocality.lean`)
and for the whole product `𝐑_Y` (`IsSmallOld.dependsOnBonds_operationProduct`, there).
The groups of the other components fix the data on them
(`Label.IsSmallOld.eqOn_stageGaugeTransform_readBonds`).  This formalises the "different bonds" of
the Core in the proof of `lem:r-decomposition`.  Not to be confused with
`DensityTerm.componentBonds` (`Core/ComponentForm.lean`), the bonds of `T^{(n)}` which meet a
component of a term and are not Haar distributed (`def:density`(iv)). -/
def readBonds (Y : Finset (C.pi n ℓ.ord_le).Idx) : Set C.toScales.Bond :=
  C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites Y) ∪ C.bondsFrom n

theorem bondsUpTo_subset_readBonds {m : ℕ} (hm : m ≤ n) :
    C.bondsUpTo m ((C.pi n ℓ.ord_le).unionSites Y) ⊆ ℓ.readBonds Y :=
  (Scales.bondsUpTo_mono hm Subset.rfl).trans Set.subset_union_left

theorem bondsFrom_subset_readBonds : C.bondsFrom n ⊆ ℓ.readBonds Y :=
  Set.subset_union_right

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

/-! ### What `𝒢^X_j` moves -/

/-- **`𝒢^X_j` fixes the data on the bonds in a set disjoint from `W_j^{∼5}`**, at every scale. -/
theorem eqOn_stageGaugeTransform_bondsUpTo {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) (m : ℕ)
    {Z : Finset (Site C.size)} (hZ : Disjoint Z (ℓ.oldNbhd X j 5)) :
    Set.EqOn (ℓ.stageGaugeTransform P X j hj u W).toBond W.toBond (C.bondsUpTo m Z) :=
  Data.eqOn_gauge_bondsUpTo W fun _ hx ↦
    stageBlockGauge_eq_one_of_notMem_oldNbhd u (disjoint_left.1 hZ hx)

/-- **`𝒢^X_j` fixes the data of the scales `> j`.** -/
theorem eqOn_stageGaugeTransform_bondsFrom {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) :
    Set.EqOn (ℓ.stageGaugeTransform P X j hj u W).toBond W.toBond (C.bondsFrom (j + 1)) :=
  fun b hb ↦ by simp only [Data.toBond_apply, stageGaugeTransform_apply_of_lt u W hb]

/-- **`𝒢^X_j` fixes the data on the bonds `B_Y` of a second component `Y`** (Core, the proof of
`lem:r-decomposition`: "the groups of different components acting on different bonds"), for every
`j < n`, `n₀ < j` included.  The separation is that distinct components are disjoint
(`IsSmallOld.disjoint_unionSites`). -/
theorem IsSmallOld.eqOn_stageGaugeTransform_readBonds (hX : ℓ.IsSmallOld P X)
    (hY : ℓ.IsSmallOld P Y) (hXY : X ≠ Y) {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) :
    Set.EqOn (ℓ.stageGaugeTransform P X j hj u W).toBond W.toBond (ℓ.readBonds Y) :=
  Set.EqOn.union
    (Data.eqOn_gauge_bondsUpTo W fun _ hx ↦ hX.stageBlockGauge_eq_one_of_notMem_unionSites u
      (disjoint_right.1 (hX.disjoint_unionSites hY hXY) hx))
    ((eqOn_stageGaugeTransform_bondsFrom u W).mono (Scales.bondsFrom_anti hj))

/-- **A function which reads `B_Y` only is invariant under `𝒢^X_j`, `X ≠ Y`** (Core, the proof of
`lem:r-decomposition`), for every `j < n`, `n₀ < j` included. -/
theorem IsSmallOld.apply_stageGaugeTransform_eq_of_dependsOnBonds {α : Type*}
    {F : Data G C.toScales → α} (hF : Data.DependsOnBonds F (ℓ.readBonds Y))
    (hX : ℓ.IsSmallOld P X) (hY : ℓ.IsSmallOld P Y) (hXY : X ≠ Y) {j : ℕ} {hj : j < n}
    (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales) :
    F (ℓ.stageGaugeTransform P X j hj u W) = F W :=
  hF (hX.eqOn_stageGaugeTransform_readBonds hY hXY u W)

/-! ### The successive data of a component read the bonds in it -/

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}

/-- **The passage to the next data of `X` carries agreement on every set `B` of bonds which contains
the bonds in `X` of the scales `≤ j` to agreement on `B`** (Core, `def:successive-sequences`(ii),
`lem:average`(ii)): it changes the data on the bonds of `𝖼(D_j)` only, which lie within `X`, to the
averages of `V_j`, which read `V_j` on the bonds in `X` only (`stepAverage_apply_congr`). -/
theorem IsSmallOld.eqOn_stageNext (hX : ℓ.IsSmallOld P X) {j : ℕ} {hj : j < n}
    {B : Set C.toScales.Bond} (hB : C.bondsUpTo j ((C.pi n ℓ.ord_le).unionSites X) ⊆ B)
    {W W' : Data G C.toScales} (h : Set.EqOn W.toBond W'.toBond B) :
    Set.EqOn (ℓ.stageNext P X hr j hj W).toBond (ℓ.stageNext P X hr j hj W').toBond B := by
  rintro ⟨i, μ, y⟩ hb
  simp only [Data.toBond_apply]
  by_cases hi : i = j + 1
  · subst hi
    by_cases hc : (μ, y) ∈ ℓ.stageCoarseBonds P X j hj
    · rw [stageNext_of_mem _ hc, stageNext_of_mem _ hc]
      obtain ⟨hy, hy'⟩ := Scales.mem_bondsWithin.1 (hX.stageCoarseBonds_subset_bondsWithin j hj hc)
      have hV := Data.eqOnBondsUpTo_iff.1 (h.mono hB) j (hj.trans_le ℓ.ord_le).le le_rfl
      exact stepAverage_apply_congr hr ℓ.ord_le (hX.isUnion_r.of_dvd (C.cells_side_dvd_r _))
        hj hy hy' (eqOnBondsIn_toConfig_iff.2 hV)
    · rw [stageNext_of_notMem _ hc, stageNext_of_notMem _ hc]
      exact h hb
  · rw [stageNext_of_ne _ hi, stageNext_of_ne _ hi]
    exact h hb

/-- **The successive data `V^{(m)}` of `X` carry agreement on every set `B` of bonds which contains
the bonds in `X` of the scales `≤ n` to agreement on `B`** (Core, `def:successive-sequences`(ii),
`lem:average`(ii)); for instance on `B_X` (`Label.readBonds`). -/
theorem IsSmallOld.eqOn_stageData (hX : ℓ.IsSmallOld P X) {B : Set C.toScales.Bond}
    (hB : C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X) ⊆ B) {V V' : Data G C.toScales}
    (h : Set.EqOn V.toBond V'.toBond B) (m : ℕ) :
    Set.EqOn (ℓ.stageData P X hr V m).toBond (ℓ.stageData P X hr V' m).toBond B := by
  induction m with
  | zero => exact h
  | succ m ih =>
    by_cases hm : P.oldOrder n + m < n
    · rw [stageData_succ hm, stageData_succ hm]
      exact hX.eqOn_stageNext ((Scales.bondsUpTo_mono hm.le Subset.rfl).trans hB) ih
    · rw [stageData_succ_of_not_lt hm, stageData_succ_of_not_lt hm]
      exact ih

/-- **A function of the successive data `V^{(m)}` of `X` which reads a set `B` of bonds containing
the bonds in `X` of the scales `≤ n` only, as a function of `V`, reads `B` only.** -/
theorem IsSmallOld.dependsOnBonds_comp_stageData {α : Type*} (hX : ℓ.IsSmallOld P X)
    {B : Set C.toScales.Bond} (hB : C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X) ⊆ B)
    {F : Data G C.toScales → α} (hF : Data.DependsOnBonds F B) (m : ℕ) :
    Data.DependsOnBonds (fun V ↦ F (ℓ.stageData P X hr V m)) B :=
  hF.comp_data fun _ _ h ↦ hX.eqOn_stageData hB h m

/-- **A function of the next data of `X` which reads a set `B` of bonds containing the bonds in `X`
of the scales `≤ j` only, as a function of the data, reads `B` only.** -/
theorem IsSmallOld.dependsOnBonds_comp_stageNext {α : Type*} (hX : ℓ.IsSmallOld P X) {j : ℕ}
    {hj : j < n} {B : Set C.toScales.Bond}
    (hB : C.bondsUpTo j ((C.pi n ℓ.ord_le).unionSites X) ⊆ B) {F : Data G C.toScales → α}
    (hF : Data.DependsOnBonds F B) :
    Data.DependsOnBonds (fun V ↦ F (ℓ.stageNext P X hr j hj V)) B :=
  hF.comp_data fun _ _ h ↦ hX.eqOn_stageNext hB h

end Label

/-! ### The pieces of the functions of a stage read their arguments locally -/

section Congruences

variable {G : GaugeGroup N}

/-- **The centre of a cell lies in a union of cells of a coarser grid iff the centre of its parent
does.**  Belongs next to `CubeGrid.IsUnion.mem_iff_centre` (`Core/SiteSets.lean`). -/
theorem CubeGrid.IsUnion.centre_mem_iff_centre_parent_mem {m : ℕ} [NeZero m] {g g' : CubeGrid m}
    {Z : Finset (Site m)} (hZ : g'.IsUnion Z) (h : g.side ∣ g'.side) (c : g.Idx) :
    g.centre c ∈ Z ↔ g'.centre (CubeGrid.parent g g' c) ∈ Z := by
  rw [hZ.mem_iff_centre, CubeGrid.cubeOf_centre_eq_parent h]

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

/-- **The data of `U^{(m)}_{n,X}` carry agreement on the bonds of the scales `≤ n` in a union `Z`
of cells of `T^{(n)}` to agreement there** (Core, `def:successive-sequences`(iii)): on the bonds of
the layers they are the data, elsewhere the averages `M^i(Q^{s*}_n V_n)`, which read `V_n` in `Z`
only (`EqOnBondsIn.eqOnBondsUpTo_cubeData`).  The data of `U^{(m)}_{n,X}` do not read the data in
`X` only: the layer `0` of the `m`-th sequence (the pieces of `stageLocalData`) holds every bond
off `Ω^{(m)}_1`, so every bond off `Ω₁` outside `X`. -/
theorem eqOn_stageLocalData_bondsUpTo (m : ℕ) {Z : Finset (Site C.size)}
    (hZ : (C.cells n ℓ.ord_le).IsUnion Z) {W W' : Data G C.toScales}
    (h : W.EqOnBondsUpTo n Z W') :
    (hX.stageLocalData hL 𝔫 m W).EqOnBondsUpTo n Z (hX.stageLocalData hL 𝔫 m W') := by
  rw [hX.stageLocalData_eq_piecewise hL 𝔫 m W, hX.stageLocalData_eq_piecewise hL 𝔫 m W']
  exact Data.eqOn_piecewise (h.mono Set.inter_subset_left)
    (((h.eqOnBondsIn ℓ.ord_le le_rfl).eqOnBondsUpTo_cubeData 𝔫.cubeTest.hr hZ).mono
      Set.sdiff_subset)

/-- **The regularity on `X` of the data of `U^{(m)}_{n,X}`, with any constant, reads the data in
`X` up to the scale `n` only** (Core, `def:regular-data`, `lem:average`(ii)). -/
theorem dependsOnBonds_isRegularData_stageLocalData (m : ℕ) (ε₁ : ℝ) :
    Data.DependsOnBonds (fun W ↦ IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
        ((C.pi n ℓ.ord_le).unionSites X) (hX.stageLocalData hL 𝔫 m W) ε₁)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) :=
  have hU := (CubeGrid.isUnion_unionSites _).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  (Data.dependsOnBonds_isRegularData ℓ.ord_le hU
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) ε₁).comp_data
    fun _ _ ↦ hX.eqOn_stageLocalData_bondsUpTo hL 𝔫 m hU

/-- **Whether `U^{(m)}_{n,X}` is defined reads the data in `X` up to the scale `n` only.** -/
theorem dependsOnBonds_isStageRegular (m : ℕ) :
    Data.DependsOnBonds (hX.IsStageRegular hL 𝔫 m)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) :=
  hX.dependsOnBonds_isRegularData_stageLocalData hL 𝔫 m _

/-- **`U^{(m)}_{n,X}` reads the data in `X` up to the scale `n` only** (Core,
`def:successive-sequences`(iii), `thm:minimiser` on a support, `lem:average`(ii)). -/
theorem dependsOnBonds_stageMinimiser (m : ℕ) :
    Data.DependsOnBonds (hX.stageMinimiser hL 𝔫 m)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) :=
  have hU := (CubeGrid.isUnion_unionSites _).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  (Data.dependsOnBonds_measurableAxialMinimiser ℓ.ord_le hU DomainSeq.localisedSeq_Ω_one_subset
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self)).comp_data
      fun _ _ h ↦ hX.eqOn_stageLocalData_bondsUpTo hL 𝔫 m hU h

end LocalData

section Cascade

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The tests `f^{(m)}_□` of the cascade read the data in `X` up to the scale `n` only** (Core,
`def:cascade`). -/
theorem dependsOnBonds_cascadeTest (m i : ℕ) (hi : i ≤ C.k) (c : (C.s i hi).Idx) :
    Data.DependsOnBonds (hX.cascadeTest hL 𝔫 m i hi c)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) := by
  classical
  refine (hX.dependsOnBonds_isStageRegular hL 𝔫 m).ite (fun V V' h ↦ ?_)
    (Data.dependsOnBonds_const _)
  simp only [hX.dependsOnBonds_stageMinimiser hL 𝔫 m h]

/-- **The functions `χ^{(m)}_X` of the cascade read the data in `X` up to the scale `n` only**
(Core, `def:cascade`, `eq:cascade`). -/
theorem dependsOnBonds_cascadeFunction (m : ℕ) :
    Data.DependsOnBonds (hX.cascadeFunction hL 𝔫 m)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) :=
  Data.dependsOnBonds_finsetProd _ fun _ _ ↦
    (Data.dependsOnBonds_pi fun c ↦ hX.dependsOnBonds_cascadeTest hL 𝔫 m _ _ c).comp
      fun f ↦ softProduct _ _ f _

end Cascade

/-! #### The factors, the tests and the weights of a stage -/

section Stage

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The indicator `𝟏^{(m+1)}_X` of a stage reads the data in `X` up to the scale `n` only**
(Core, `def:preparatory-tests`(i)). -/
theorem dependsOnBonds_stageRegularIndicator (m : ℕ) (hm : P.oldOrder n + m < n) :
    Data.DependsOnBonds (hX.stageRegularIndicator hL 𝔫 m hm)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) := by
  classical
  exact (hX.dependsOnBonds_comp_stageNext (Scales.bondsUpTo_mono hm.le Subset.rfl)
    (hX.dependsOnBonds_isRegularData_stageLocalData hL 𝔫 (m + 1) _)).ite
      (Data.dependsOnBonds_const _) (Data.dependsOnBonds_const _)

/-- **The factor `φ_m = χ^{(m+1)}_X 𝟏^{(m+1)}_X` of a stage reads the data in `X` up to the scale
`n` only** (Core, `eq:stage-factors`, `def:preparatory-tests`). -/
theorem dependsOnBonds_stageFactor (m : ℕ) (hm : P.oldOrder n + m < n) :
    Data.DependsOnBonds (hX.stageFactor hL 𝔫 m hm)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) :=
  (hX.dependsOnBonds_comp_stageNext (Scales.bondsUpTo_mono hm.le Subset.rfl)
    (hX.dependsOnBonds_cascadeFunction hL 𝔫 (m + 1))).mul
      (hX.dependsOnBonds_stageRegularIndicator hL 𝔫 m hm)

/-- **The reference field `V^{(j)}_X` at a bond in `X` reads the data in `X` up to the scale `n`
only** (Core, `def:preparatory-tests`(iii), `lem:average`(ii)): there the average of the continued
`U^{(m+1)}_{n,X}` does not see the continuation (`SupportField.fieldAverage_extend_apply_eq`). -/
theorem dependsOnBonds_stageReferenceField_apply (m : ℕ) (hm : P.oldOrder n + m < n)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ C.bondsWithin _ (hm.trans_le ℓ.ord_le).le ((C.pi n ℓ.ord_le).unionSites X)) :
    Data.DependsOnBonds (fun W ↦ hX.stageReferenceField hL 𝔫 m hm W b.1 b.2)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) := fun V V' h ↦ by
  have hU := ((C.pi n ℓ.ord_le).isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
  simp only [stageReferenceField, hX.dependsOnBonds_comp_stageNext
    (Scales.bondsUpTo_mono hm.le Subset.rfl) (hX.dependsOnBonds_stageMinimiser hL 𝔫 (m + 1)) h]
  exact SupportField.fieldAverage_extend_apply_eq _ ℓ.ord_le hU _ _ _ hm.le _ _ hb₁ hb₂

/-- **The deviation `f'_j` of a stage reads the data in `X` up to the scale `n` only** (Core,
`def:preparatory-tests`(iii)): it reads `V^{(m)}_j` and `V^{(j)}_X` on `D*_j`, which lies within
`X` (`IsSmallOld.stageStarBonds_subset_bondsWithin`). -/
theorem dependsOnBonds_stageDeviation (m : ℕ) (hm : P.oldOrder n + m < n) :
    Data.DependsOnBonds (hX.stageDeviation hL 𝔫 m hm)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) := fun _ _ h ↦
  bondsDeviation_congr
    (fun _ hb ↦ Data.EqOnBondsUpTo.apply_eq h hm.le
      (hX.stageStarBonds_subset_bondsWithin _ hm hb))
    fun _ hb ↦ hX.dependsOnBonds_stageReferenceField_apply hL 𝔫 m hm
      (hX.stageStarBonds_subset_bondsWithin _ hm hb) h

/-- **The test `χ'_j` of the deviation of a stage reads the data in `X` up to the scale `n` only**
(Core, `def:preparatory-tests`(iii)). -/
theorem dependsOnBonds_stageDeviationTest (m : ℕ) (hm : P.oldOrder n + m < n) :
    Data.DependsOnBonds (hX.stageDeviationTest hL 𝔫 m hm)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) := by
  classical
  exact (hX.dependsOnBonds_comp_stageNext (Scales.bondsUpTo_mono hm.le Subset.rfl)
    (hX.dependsOnBonds_isStageRegular hL 𝔫 (m + 1))).ite
      ((hX.dependsOnBonds_stageDeviation hL 𝔫 m hm).comp fun t ↦ softChi _ (t / _))
      (Data.dependsOnBonds_const _)

/-- **The test `χ'^{(j)}` of the coordinates of a stage reads the data in `X` up to the scale `n`
only** (Core, `def:preparatory-tests`(v)). -/
theorem dependsOnBonds_stageCoordinateTest (m : ℕ) (hm : P.oldOrder n + m < n) :
    Data.DependsOnBonds (hX.stageCoordinateTest hL 𝔫 m hm)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) := by
  classical
  have hlog (b) (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) :
      Data.DependsOnBonds
        (fun W ↦ bondLog (W (P.oldOrder n + m)) (hX.stageReferenceField hL 𝔫 m hm W) b)
        (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) := fun _ _ h ↦
    have hb' := hX.stageStarBonds_subset_bondsWithin _ hm hb
    bondLog_congr (Data.EqOnBondsUpTo.apply_eq h hm.le hb')
      (hX.dependsOnBonds_stageReferenceField_apply hL 𝔫 m hm hb' h)
  exact (((hX.dependsOnBonds_stageDeviationTest hL 𝔫 m hm).comp (· ≠ 0)).comp₂
    (fun _ _ h ↦ propext <| forall₂_congr fun b hb ↦ by
      have h' := hlog b hb h
      beta_reduce at h'
      rw [h']) And).ite
      (Data.dependsOnBonds_const _) (Data.dependsOnBonds_const _)

/-- **The factor `ψ_j` of a stage reads the data in `X` up to the scale `n` only** (Core,
`eq:stage-factors`). -/
theorem dependsOnBonds_stageTestFactor (m : ℕ) (hm : P.oldOrder n + m < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    Data.DependsOnBonds (fun W ↦ hX.stageTestFactor hL 𝔫 m hm W A)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) :=
  ((hX.dependsOnBonds_stageDeviationTest hL 𝔫 m hm).mul (Data.dependsOnBonds_const _)).mul
    (hX.dependsOnBonds_stageCoordinateTest hL 𝔫 m hm)

/-- **The weight `𝗀_jψ_j` of a stage reads the data in `X` up to the scale `n` only** (Core,
`def:r-operation`(i); the remark after `def:preparatory-tests`: the reference field is formed from
the localised configuration, "so that the coordinates, and with them the factor of the component,
are functions of the fields of the component"). -/
theorem dependsOnBonds_stageWeight (m : ℕ) (hm : P.oldOrder n + m < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    Data.DependsOnBonds (fun W ↦ hX.stageWeight hL 𝔫 m hm W A)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) :=
  ((dependsOnBonds_stageGaugeFixing 𝔫).mono (Set.inter_subset_left.trans
    (Scales.bondsUpTo_mono hm.le
      (hX.oldNbhd_subset_unionSites (Nat.le_add_right _ _) hm (by norm_num))))).mul
      (hX.dependsOnBonds_stageTestFactor hL 𝔫 m hm A)

/-- **The average `θ̄_j` of a stage reads the data in `X` up to the scale `n` only** (Core,
`def:r-operation`(i)): a gauge transformation preserves agreement on every set of bonds
(`Data.DependsOnBonds.comp_gauge`). -/
theorem dependsOnBonds_stageGaugeAverage (m : ℕ) (hm : P.oldOrder n + m < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    Data.DependsOnBonds (fun W ↦ hX.stageGaugeAverage hL 𝔫 m hm W A)
      (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X)) :=
  Data.dependsOnBonds_integral _ fun u ↦
    (hX.dependsOnBonds_stageWeight hL 𝔫 m hm A).comp_gauge (ℓ.stageBlockGauge _ X _ hm u)

/-! #### On the bonds `B_X` -/

/-- **`χ^{(m)}_X` reads the data on `B_X` only** (`Label.readBonds`). -/
theorem dependsOnBonds_cascadeFunction_readBonds (m : ℕ) :
    Data.DependsOnBonds (hX.cascadeFunction hL 𝔫 m) (ℓ.readBonds X) :=
  (hX.dependsOnBonds_cascadeFunction hL 𝔫 m).mono (bondsUpTo_subset_readBonds le_rfl)

/-- **`φ_m` reads the data on `B_X` only** (`Label.readBonds`). -/
theorem dependsOnBonds_stageFactor_readBonds (m : ℕ) (hm : P.oldOrder n + m < n) :
    Data.DependsOnBonds (hX.stageFactor hL 𝔫 m hm) (ℓ.readBonds X) :=
  (hX.dependsOnBonds_stageFactor hL 𝔫 m hm).mono (bondsUpTo_subset_readBonds le_rfl)

/-- **`𝗀_jψ_j` reads the data on `B_X` only** (`Label.readBonds`). -/
theorem dependsOnBonds_stageWeight_readBonds (m : ℕ) (hm : P.oldOrder n + m < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    Data.DependsOnBonds (fun W ↦ hX.stageWeight hL 𝔫 m hm W A) (ℓ.readBonds X) :=
  (hX.dependsOnBonds_stageWeight hL 𝔫 m hm A).mono (bondsUpTo_subset_readBonds le_rfl)

/-- **`θ̄_j` reads the data on `B_X` only** (`Label.readBonds`). -/
theorem dependsOnBonds_stageGaugeAverage_readBonds (m : ℕ) (hm : P.oldOrder n + m < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    Data.DependsOnBonds (fun W ↦ hX.stageGaugeAverage hL 𝔫 m hm W A) (ℓ.readBonds X) :=
  (hX.dependsOnBonds_stageGaugeAverage hL 𝔫 m hm A).mono (bondsUpTo_subset_readBonds le_rfl)

end Stage

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
