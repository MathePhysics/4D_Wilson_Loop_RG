module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.FluctuationJacobianLocality
public import CoreLean.WilsonLoop.Core.LabelDataBackground
public import CoreLean.WilsonLoop.Core.StageChangeOfVariables

/-!
# The bonds which a stage reads

The stage `j = h + m` of the operation on a small and old component `X` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:successive-sequences`, `def:preparatory-tests`,
`lem:stage-coordinates`) is a change of variables whose map, density and domain are functions of
the data `V^{(m)}` (`IsSmallOld.stageMap`, `stageDensity`, `stageCoordinateDomain`).  The Core fixes
"the fields of the term other than `V^{(m)}_j` on `𝖻(D_j)`" and never says which of them a stage
reads.
This file says it, for every stage.

* **The data of `U^{(m)}_{n,X}`.**  The minimiser `U^{(m)}_{n,X}` and the regularity of its data
  read the data on the bonds of the layers of the `m`-th sequence localised to `X` with both ends in
  `X` (`Data.EqOnLayers.measurableAxialMinimiser_eq`, `isRegularData_iff_of_isUnion`).  There the
  data of `U^{(m)}_{n,X}` (`stageLocalData`) are `V^{(m)}` on the layers of the `m`-th sequence, and
  `M^i(Q^{s*}_n V_n)` on the other bonds, which lie in the outer band of `X`: their ends lie outside
  `Ω_{i+1}(X) ⊇ W_{n-1}^{∼9}`, so in `X \ W_{n-1}^{∼8} = X ∩ Ω_n`.  So they read `V^{(m)}` on the
  bonds `stageLocalReadBonds m`: those of the layers of the `m`-th sequence within `X`, and those of
  `T^{(n)}` within `X ∩ Ω_n`.
* **A stage.**  The stage `j = h + m` reads the data of `U^{(m+1)}_{n,X}` at `V^{(m)}` with its
  averages `W` on `𝖼(D_j)`, and the fixed field `V_j` on the bonds `𝖿'` of the blocks of `𝖼(D_j)`
  (`fluctCoord_congr`, `fluctJacobian_congr`).  So it reads `V^{(m)}` on the bonds
  `stageReadBonds m`: those of `stageLocalReadBonds (m + 1)` off `𝖼(D_j)`, and `𝖿'(D_j)`.
* **No other variable of the chain.**  These bonds avoid `𝖻(D_i)` for `i ≤ j`
  (`disjoint_stageReadBonds_stageVariableBonds`): a bond of `𝖻(D_i)` meets `D_i ⊂ Ω''_{i+1}`, the
  domain of the scale `i + 1` of the `(m+1)`-th sequence.  They avoid `𝖼(D_i)` for `i ≥ j`
  (`disjoint_stageReadBonds_stageAverageBonds`): for `i > j` the domain of the scale `i + 1` of the
  `(m+1)`-th sequence is `Ω_{i+1}`, and a bond of `𝖼(D_i)` has no end in it.

## Main definitions

* `CoreLean.WilsonLoop.Label.stageAverageBonds`, `CoreLean.WilsonLoop.Label.stageFixedBonds`: the
  bonds of `𝖼(D_j)` and of `𝖿'(D_j)` as bonds of the data.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageLocalReadBonds`: the bonds on which the data of
  `U^{(m)}_{n,X}` read the data `V^{(m)}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageReadBonds`: the bonds on which the stage `h + m` reads
  the data `V^{(m)}`.

## Main statements

* `Label.IsSmallOld.mem_bondsWithin_Ω_of_mem_layerBonds_stageLocalSeq`: the band of `X` lies in
  `Ω_n`.
* `Label.IsSmallOld.eqOnLayers_stageLocalData`: agreement on `stageLocalReadBonds m` gives the
  agreement of the data of `U^{(m)}_{n,X}` on the layers of its sequence within `X`; so
  `dependsOnBonds_stageMinimiser_stageLocalReadBonds`, `dependsOnBonds_isStageRegular_…`,
  `dependsOnBonds_cascadeFunction_…`.
* `Label.IsSmallOld.dependsOnBonds_stageMap`, `dependsOnBonds_stageDensity`,
  `dependsOnBonds_stageCoordinateDomain`: a stage reads its data on `stageReadBonds m` only.
* `Label.IsSmallOld.disjoint_stageReadBonds_stageVariableBonds`,
  `Label.IsSmallOld.disjoint_stageReadBonds_stageAverageBonds`: no bond of another stage is read.

## Implementation notes

* The read sets of `Core/StageLocality.lean` are the coarser `𝖣_X` (`Label.dataBonds`), which
  contains the bonds of every stage; `stageLocalReadBonds_subset_dataBonds` relates the two.  The
  cascade lemmas `dependsOnBonds_cascadeTest_of`, `dependsOnBonds_cascadeFunction_of` take any set
  of bonds; the `𝖣_X` versions there are their instances, to be derived from them when that file is
  next edited.

## References

* Core, `def:successive-sequences`, `def:preparatory-tests`, `lem:stage-coordinates`,
  `def:localised-sequence`, `lem:preparatory-geometry`(iv), `eq:old-component`, `thm:minimiser`,
  `def:regular-data`, `lem:average`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-! ### The bonds of `𝖼(D_j)` and `𝖿'(D_j)` as bonds of the data -/

section Bonds

variable (ℓ) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The bonds of `𝖼(D_j)` as bonds of the data** (Core, `def:preparatory-tests`): the bonds of
the scale `j + 1` on which the stage `j` writes its averages (`stageNewData`). -/
def stageAverageBonds (j : ℕ) (hj : j < n) : Set C.toScales.Bond :=
  Sigma.mk (j + 1) '' (ℓ.stageCoarseBonds P X j hj : Set (Fin 4 × Site (C.cellNum (j + 1))))

/-- **The bonds `𝖿'(D_j)` of the fixed field as bonds of the data** (Core, `def:coordinate-setting`
(ii), `lem:stage-coordinates`(i)): the bonds of the scale `j` in the blocks of `𝖼(D_j)` and not in
`𝖻(D_j)`, at which the coordinates of the stage read the field `V_j`. -/
def stageFixedBonds (j : ℕ) (hj : j < n) : Set C.toScales.Bond :=
  Sigma.mk j '' ((C.unitBond j (hj.trans_le ℓ.ord_le)).symm ''
    (ℓ.stageCoordinateSets P X j hj).fixedBonds)

variable {ℓ P X} {j : ℕ} {hj : j < n}

@[simp]
theorem mk_mem_stageAverageBonds {b : Fin 4 × Site (C.cellNum (j + 1))} :
    (⟨j + 1, b⟩ : C.toScales.Bond) ∈ ℓ.stageAverageBonds P X j hj ↔
      b ∈ ℓ.stageCoarseBonds P X j hj :=
  sigma_mk_injective.mem_set_image.trans mem_coe

theorem fst_eq_of_mem_stageAverageBonds {b : C.toScales.Bond}
    (hb : b ∈ ℓ.stageAverageBonds P X j hj) : b.1 = j + 1 := by
  obtain ⟨_, _, rfl⟩ := hb
  rfl

theorem fst_eq_of_mem_stageFixedBonds {b : C.toScales.Bond}
    (hb : b ∈ ℓ.stageFixedBonds P X j hj) : b.1 = j := by
  obtain ⟨_, _, rfl⟩ := hb
  rfl

theorem fst_eq_of_mem_stageVariableBonds {b : C.toScales.Bond}
    (hb : b ∈ ℓ.stageVariableBonds P X j hj) : b.1 = j := by
  obtain ⟨_, _, rfl⟩ := hb
  rfl

/-- **The data `stageNewData` carry agreement off `𝖼(D_j)` to agreement**: on `𝖼(D_j)` both are
the averages `W`. -/
theorem eqOn_stageNewData {B : Set C.toScales.Bond} {V V' : Data G C.toScales}
    (h : Set.EqOn V.toBond V'.toBond (B \ ℓ.stageAverageBonds P X j hj))
    (w : (ℓ.stageCoordinateSets P X j hj).coarse → G.carrier) :
    Set.EqOn (ℓ.stageNewData P X j hj V w).toBond (ℓ.stageNewData P X j hj V' w).toBond B := by
  rintro ⟨i, b⟩ hb
  change ℓ.stageNewData P X j hj V w i b.1 b.2 = ℓ.stageNewData P X j hj V' w i b.1 b.2
  rcases ne_or_eq i (j + 1) with hi | rfl
  · rw [stageNewData_of_ne hi, stageNewData_of_ne hi]
    exact h ⟨hb, fun h' ↦ hi (fst_eq_of_mem_stageAverageBonds h')⟩
  rw [stageNewData_succ, stageNewData_succ]
  by_cases hc : b ∈ (ℓ.stageCoordinateSets P X j hj).coarse
  · rw [GField.glue_of_mem hc, GField.glue_of_mem hc]
  · rw [GField.glue_of_notMem hc, GField.glue_of_notMem hc]
    exact h ⟨hb, fun h' ↦ hc (mk_mem_stageAverageBonds.1 h')⟩

end Bonds

/-! ### The bonds which the data of `U^{(m)}_{n,X}` read -/

namespace IsSmallOld

section LocalData

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L)

/-- The domains of the `m`-th sequence are empty beyond the order `n`. -/
theorem stageSeq_Ω_of_lt (m : ℕ) {i : ℕ} (hi : n < i) : (hX.stageSeq hL m).Ω i = ∅ := by
  rw [stageSeq_Ω]
  unfold stageΩ
  split_ifs
  exacts [reducedΩ_of_gt hi, ℓ.Ω_of_lt i hi]

/-- **The bonds on which the data of `U^{(m)}_{n,X}` read the data `V^{(m)}`** (Core,
`def:successive-sequences`(iii), `thm:minimiser`): the bonds of the scales `i ≤ n` of the layers of
the `m`-th sequence within `X`, on which they are `V^{(m)}`, and the bonds of `T^{(n)}` within
`X ∩ Ω_n`, on which `M^i(Q^{s*}_n V_n)` reads `V_n` at the outer band of `X`
(`mem_bondsWithin_Ω_of_mem_layerBonds_stageLocalSeq`). -/
def stageLocalReadBonds (m : ℕ) : Set C.toScales.Bond :=
  C.bondSet (fun i hi ↦ (hX.stageSeq hL m).layerBonds i hi) ∩
      C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X) ∪
    C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites X ∩ ℓ.Ω n) ∩ C.bondsFrom n

/-- **`stageLocalReadBonds m ⊆ 𝖣_X`**: the layers of the `m`-th sequence have no end in `Ω_{i+1}`
(`notMem_bondsMeeting_Ω_of_mem_layerBonds`). -/
theorem stageLocalReadBonds_subset_dataBonds (m : ℕ) :
    hX.stageLocalReadBonds hL m ⊆ ℓ.dataBonds X := by
  rintro ⟨i, b⟩ (⟨⟨hi, hb⟩, hbX⟩ | ⟨hbX, hin⟩)
  · obtain ⟨_, hin, hbW⟩ := Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 hbX
    exact mk_mem_dataBonds hin hbW (hX.notMem_bondsMeeting_Ω_of_mem_layerBonds hL hb)
  · obtain ⟨hi, hin', hb⟩ := Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 hbX
    obtain rfl : i = n := le_antisymm hin' hin
    exact mk_mem_dataBonds_self (Scales.bondsWithin_mono inter_subset_left hb)

variable {G : GaugeGroup N} [CompactSpace G.carrier] (𝔫 : StageNumbers C G)

omit [CompactSpace G.carrier] in
/-- **The band of `X` lies in `Ω_n`** (Core, `def:successive-sequences`(iii),
`lem:preparatory-geometry`(iv), `eq:old-component`): a bond of a layer of the `m`-th sequence
localised to `X` within `X` which is not a bond of the layer of the `m`-th sequence has an end in
`Ω^{(m)}_{i+1}` outside `Ω_{i+1}(X) ⊇ W_{n-1}^{∼9}`.  So its scale is `i < n`, and it has no end in
`W_{n-1}^{∼8} = X \ Ω_n`: it lies within `X ∩ Ω_n`. -/
theorem mem_bondsWithin_Ω_of_mem_layerBonds_stageLocalSeq {m i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
    (hbS : b ∉ (hX.stageSeq hL m).layerBonds i hi) :
    i < n ∧ b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X ∩ ℓ.Ω n) := by
  rw [DomainSeq.mem_layerBonds] at hb hbS
  obtain ⟨h₀, h₁, h₂⟩ := hb
  simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, mem_inter] at h₀ h₁ h₂
  -- an end lies in `Ω^{(m)}_{i+1}`
  have hx : (C.cells i hi).centre b.2 ∈ (hX.stageSeq hL m).Ω (i + 1) ∨
      (C.cells i hi).centre (b.2 + unit _ b.1) ∈ (hX.stageSeq hL m).Ω (i + 1) := by
    by_contra h
    exact hbS ⟨h₀.imp And.left And.left, not_or.1 h⟩
  have hin : i < n := by
    by_contra h
    rw [hX.stageSeq_Ω_of_lt hL m (by omega)] at hx
    simp at hx
  rw [minimalΩ_of_le (by omega)] at h₁ h₂
  have hW (y : Site C.size)
      (hy : y ∉ minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
        ((C.pi n ℓ.ord_le).unionSites X) (i + 1)) : y ∉ ℓ.oldNbhd X (n - 1) 9 := fun hyW ↦
    hy (hX.oldNbhd_subset_minimalDomain le_rfl hL 𝔫.M₁_le 𝔫.eMc_add_two_le
      (by have := hX.oldOrder_lt; omega) (by omega) (by omega) hyW)
  have hb8 : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (n - 1) 8) := fun h ↦ by
    have hw := Scales.mem_bondsWithin.1 (bondsMeeting_oldNbhd_subset_bondsWithin hi (by omega) 8 h)
    rcases hx with hx | hx
    exacts [hW _ (fun hm ↦ h₁ ⟨hx, hm⟩) hw.1, hW _ (fun hm ↦ h₂ ⟨hx, hm⟩) hw.2]
  rw [Scales.mem_bondsMeeting, not_or] at hb8
  obtain ⟨hX₁, hX₂⟩ := Scales.mem_bondsWithin.1 hbX
  have hΩ (y : Site C.size) (hy : y ∈ (C.pi n ℓ.ord_le).unionSites X)
      (hy' : y ∉ ℓ.oldNbhd X (n - 1) 8) : y ∈ ℓ.Ω n := by
    by_contra h
    exact hy' (hX.unionSites_sdiff_Ω_eq_oldNbhd ▸ mem_sdiff.2 ⟨hy, h⟩)
  exact ⟨hin, Scales.mem_bondsWithin.2
    ⟨mem_inter.2 ⟨hX₁, hΩ _ hX₁ hb8.1⟩, mem_inter.2 ⟨hX₂, hΩ _ hX₂ hb8.2⟩⟩⟩

/-- **The data of `U^{(m)}_{n,X}` carry agreement on `stageLocalReadBonds m` to agreement on the
layers of their sequence within `X`** (Core, `def:successive-sequences`(iii)): on the layers of the
`m`-th sequence they are the data, and on the other bonds of the localised layers, in the band of
`X`, the averages `M^i(Q^{s*}_n V_n)`, which read `V_n` within `X ∩ Ω_n`
(`EqOnBondsIn.eqOnBondsUpTo_cubeData`). -/
theorem eqOnLayers_stageLocalData (m : ℕ) {W W' : Data G C.toScales}
    (h : Set.EqOn W.toBond W'.toBond (hX.stageLocalReadBonds hL m)) :
    (hX.stageLocalData hL 𝔫 m W).EqOnLayers (hX.stageLocalSeq hL 𝔫 m)
      ((C.pi n ℓ.ord_le).unionSites X) (hX.stageLocalData hL 𝔫 m W') := by
  refine ⟨fun i hi b hb h₁ h₂ ↦ ?_⟩
  have hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) :=
    Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩
  by_cases hbS : b ∈ (hX.stageSeq hL m).layerBonds i hi
  · rw [stageLocalData_of_mem _ _ _ hi hbS, stageLocalData_of_mem _ _ _ hi hbS]
    have hin : i ≤ n := not_lt.1 fun h ↦
      DomainSeq.notMem_layerBonds_of_lt (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hi h b hb
    exact h (x := ⟨i, b⟩) (Or.inl ⟨⟨hi, hbS⟩, Scales.mk_mem_bondsUpTo hin hbX⟩)
  obtain ⟨hin, hbZ⟩ := hX.mem_bondsWithin_Ω_of_mem_layerBonds_stageLocalSeq hL 𝔫 hb hbX hbS
  rw [stageLocalData_of_notMem _ _ _ hi hbS, stageLocalData_of_notMem _ _ _ hi hbS]
  have hZ : (C.cells n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X ∩ ℓ.Ω n) :=
    ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)).inter
      (ℓ.toDomainSeq.isUnion_cells ℓ.ord_le)
  refine (EqOnBondsIn.eqOnBondsUpTo_cubeData (fun c hc ↦ ?_) 𝔫.cubeTest.hr hZ).apply_eq hin.le hbZ
  obtain ⟨hc₁, hc₂⟩ := mem_bondsIn.1 hc
  exact h (x := ⟨n, c⟩) (Or.inr ⟨Scales.mk_mem_bondsUpTo le_rfl (Scales.mem_bondsWithin.2
    ⟨CubeGrid.mem_pointsIn.1 hc₁, CubeGrid.mem_pointsIn.1 hc₂⟩), Scales.mem_bondsFrom.2 le_rfl⟩)

/-- **The regularity on `X` of the data of `U^{(m)}_{n,X}`, with any constant, reads the data on
`stageLocalReadBonds m` only** (Core, `def:regular-data`, `lem:average`(ii);
`Data.EqOnLayers.isRegularData_iff_of_isUnion`). -/
theorem dependsOnBonds_isRegularData_stageLocalData_stageLocalReadBonds (m : ℕ) (ε₁ : ℝ) :
    Data.DependsOnBonds (fun W ↦ IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
        (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m W) ε₁)
      (hX.stageLocalReadBonds hL m) := fun _ _ h ↦
  propext ((hX.eqOnLayers_stageLocalData hL 𝔫 m h).mono_set
    (ℓ.componentSupport_subset X)).isRegularData_stage_iff

/-- **Whether `U^{(m)}_{n,X}` is defined reads the data on `stageLocalReadBonds m` only.** -/
theorem dependsOnBonds_isStageRegular_stageLocalReadBonds (m : ℕ) :
    Data.DependsOnBonds (hX.IsStageRegular hL 𝔫 m) (hX.stageLocalReadBonds hL m) :=
  hX.dependsOnBonds_isRegularData_stageLocalData_stageLocalReadBonds hL 𝔫 m _

/-- **`U^{(m)}_{n,X}` reads the data on `stageLocalReadBonds m` only** (Core,
`def:successive-sequences`(iii), `thm:minimiser` on a support;
`Data.EqOnLayers.measurableAxialMinimiser_eq`). -/
theorem dependsOnBonds_stageMinimiser_stageLocalReadBonds (m : ℕ) :
    Data.DependsOnBonds (hX.stageMinimiser hL 𝔫 m) (hX.stageLocalReadBonds hL m) := fun _ _ h ↦
  ((hX.eqOnLayers_stageLocalData hL 𝔫 m h).mono_set
    (ℓ.componentSupport_subset X)).measurableAxialMinimiser_stage_eq

end LocalData

/-! ### The cascade -/

section Cascade

variable {G : GaugeGroup N} [CompactSpace G.carrier] {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {m : ℕ} {B : Set C.toScales.Bond}

/-- **The tests `f^{(m)}_□` of the cascade read the data on a set `B` of bonds only if
`U^{(m)}_{n,X}` and whether it is defined do** (Core, `def:cascade`). -/
theorem dependsOnBonds_cascadeTest_of (hR : Data.DependsOnBonds (hX.IsStageRegular hL 𝔫 m) B)
    (hU : Data.DependsOnBonds (hX.stageMinimiser hL 𝔫 m) B) (i : ℕ) (hi : i ≤ C.k)
    (c : (C.s i hi).Idx) : Data.DependsOnBonds (hX.cascadeTest hL 𝔫 m i hi c) B := by
  classical
  refine hR.ite (fun V V' h ↦ ?_) (Data.dependsOnBonds_const _)
  simp only [hU h]

/-- **The function `χ^{(m)}_X` of the cascade reads the data on a set `B` of bonds only if
`U^{(m)}_{n,X}` and whether it is defined do** (Core, `def:cascade`, `eq:cascade`). -/
theorem dependsOnBonds_cascadeFunction_of (hR : Data.DependsOnBonds (hX.IsStageRegular hL 𝔫 m) B)
    (hU : Data.DependsOnBonds (hX.stageMinimiser hL 𝔫 m) B) :
    Data.DependsOnBonds (hX.cascadeFunction hL 𝔫 m) B :=
  Data.dependsOnBonds_finsetProd _ fun _ _ ↦
    (Data.dependsOnBonds_pi fun c ↦ dependsOnBonds_cascadeTest_of hR hU _ _ c).comp
      fun f ↦ softProduct _ _ f _

variable (hX hL 𝔫 m)

/-- **The function `χ^{(m)}_X` of the cascade reads the data on `stageLocalReadBonds m` only.** -/
theorem dependsOnBonds_cascadeFunction_stageLocalReadBonds :
    Data.DependsOnBonds (hX.cascadeFunction hL 𝔫 m) (hX.stageLocalReadBonds hL m) :=
  dependsOnBonds_cascadeFunction_of (hX.dependsOnBonds_isStageRegular_stageLocalReadBonds hL 𝔫 m)
    (hX.dependsOnBonds_stageMinimiser_stageLocalReadBonds hL 𝔫 m)

end Cascade

/-! ### The bonds which a stage reads -/

section Stage

variable {G : GaugeGroup N} [CompactSpace G.carrier] {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)

/-- **The bonds on which the stage `j = h + m` reads the data `V^{(m)}`** (Core,
`lem:stage-coordinates`, `def:successive-sequences`(ii), (iii)): those on which the data of
`U^{(m+1)}_{n,X}` read the data `V^{(m+1)}` (`stageLocalReadBonds`), except `𝖼(D_j)`, where
`V^{(m+1)}` are the averages `W`, and the bonds `𝖿'(D_j)` of the fixed field. -/
def stageReadBonds (m : ℕ) (hm : P.oldOrder n + m < n) : Set C.toScales.Bond :=
  hX.stageLocalReadBonds hL (m + 1) \
      ℓ.stageAverageBonds P.toOperationParams X (P.oldOrder n + m) hm ∪
    ℓ.stageFixedBonds P.toOperationParams X (P.oldOrder n + m) hm

variable (𝔫 : StageNumbers C G) {m : ℕ} {hm : P.oldOrder n + m < n} {V V' : Data G C.toScales}

omit [CompactSpace G.carrier] in
/-- **The data `V` with the averages `W` on `𝖼(D_j)` carry agreement on the bonds which the stage
reads to agreement on the bonds which the data of `U^{(m+1)}_{n,X}` read.** -/
theorem eqOn_stageNewData_stageLocalReadBonds
    (h : Set.EqOn V.toBond V'.toBond (hX.stageReadBonds hL m hm))
    (w : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
      G.carrier) :
    Set.EqOn (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V w).toBond
      (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V' w).toBond
      (hX.stageLocalReadBonds hL (m + 1)) :=
  eqOn_stageNewData (h.mono Set.subset_union_left) w

/-- **The reference field `V^ref_W` on `𝖻(D_j)` reads the data on the bonds of the stage only**
(Core, `lem:stage-coordinates`(i)): there it is `V^{(j)}_X`, the average within `X` of
`U^{(m+1)}_{n,X}`, continued off its support by the data of the layer zero. -/
theorem stageReference_apply_eq_of_mem_fine
    (h : Set.EqOn V.toBond V'.toBond (hX.stageReadBonds hL m hm))
    (w : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
      G.carrier)
    {b : Fin 4 × Site (C.L * C.cellNum (P.oldOrder n + m + 1))}
    (hb : b ∈ (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine) :
    hX.stageReference hL 𝔫 m hm V w b.1 b.2 = hX.stageReference hL 𝔫 m hm V' w b.1 b.2 := by
  have hW := hX.eqOn_stageNewData_stageLocalReadBonds hL h w
  have hU := hX.dependsOnBonds_stageMinimiser_stageLocalReadBonds hL 𝔫 (m + 1) hW
  have hD := hX.eqOnLayers_stageLocalData hL 𝔫 (m + 1) hW
  rw [stageReference, stageReference, GField.glue_of_mem hb, GField.glue_of_mem hb]
  change (hX.stageEvaluationField hL 𝔫 m hm _).cast _ b.1 b.2 =
    (hX.stageEvaluationField hL 𝔫 m hm _).cast _ b.1 b.2
  rw [GField.cast_apply_eq, GField.cast_apply_eq, stageEvaluationField, stageEvaluationField, hU]
  have hbj : (C.unitBond _ (hm.trans_le ℓ.ord_le)).symm b ∈
      ℓ.stageFineBonds P.toOperationParams X _ hm := by
    rw [hX.fine_stageCoordinateSets] at hb
    obtain ⟨c, hc, rfl⟩ := mem_map.1 hb
    rwa [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 (hX.stageFineBonds_subset_bondsWithin _ hm hbj)
  refine fieldAverage_apply_congr C.toScales _ ℓ.ord_le
    ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)) (fun μ x hx hx' ↦ ?_)
    hm.le _ _ hc₁ hc₂
  by_cases hbW : (μ, x) ∈ bondsIn (ℓ.componentSupport X)
  · rw [SupportField.extend_of_mem _ _ hbW, SupportField.extend_of_mem _ _ hbW]
  -- off the support the bond has no end in the first domain
  have hbP : (μ, x) ∉ bondsIn ℓ.supportPlus := fun h ↦ hbW (mem_bondsIn.2
    ⟨mem_componentSupport.2 ⟨hx, (mem_bondsIn.1 h).1⟩,
      mem_componentSupport.2 ⟨hx', (mem_bondsIn.1 h).2⟩⟩)
  have h₁ := not_or.1 (mt ((hX.hasCollar_stageSeq_supportPlus hL (m + 1)).containsΩOneBonds (μ, x))
    hbP)
  rw [SupportField.extend_of_notMem _ _ hbW, SupportField.extend_of_notMem _ _ hbW]
  exact hD.background_apply_eq (b := (μ, x)) (mem_bondsIn.2 ⟨hx, hx'⟩)
    ⟨fun h ↦ h₁.1 (DomainSeq.localisedSeq_Ω_subset 1 h),
      fun h ↦ h₁.2 (DomainSeq.localisedSeq_Ω_subset 1 h)⟩

/-- **The reference field `V^ref_W` on `𝖿'(D_j)` is the field `V_j`.** -/
theorem stageReference_apply_eq_of_mem_fixedBonds
    (h : Set.EqOn V.toBond V'.toBond (hX.stageReadBonds hL m hm))
    (w : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
      G.carrier)
    {b : Fin 4 × Site (C.L * C.cellNum (P.oldOrder n + m + 1))}
    (hb : b ∈ (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fixedBonds) :
    hX.stageReference hL 𝔫 m hm V w b.1 b.2 = hX.stageReference hL 𝔫 m hm V' w b.1 b.2 := by
  rw [stageReference, stageReference, GField.glue_of_notMem hb.1, GField.glue_of_notMem hb.1,
    GField.cast_apply_eq, GField.cast_apply_eq]
  exact h (Or.inr ⟨_, ⟨b, hb, rfl⟩, rfl⟩)

/-- **The map `(W, B) ↦ Ψ(W, g_j B)` of a stage reads the data on `stageReadBonds m` only** (Core,
`eq:preparatory-field`; `fluctCoord_congr`). -/
theorem dependsOnBonds_stageMap :
    Data.DependsOnBonds (hX.stageMap hL 𝔫 m hm) (hX.stageReadBonds hL m hm) := fun _ _ h ↦
  funext fun p ↦ fluctCoord_congr _ _ C.odd_L (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le))
    (fun _ hb ↦ hX.stageReference_apply_eq_of_mem_fine hL 𝔫 h p.1 hb)
    (fun _ hb ↦ hX.stageReference_apply_eq_of_mem_fixedBonds hL 𝔫 h p.1 hb) _

/-- **The density of a stage reads the data on `stageReadBonds m` only** (Core,
`eq:stage-jacobian`; `fluctJacobian_congr`). -/
theorem dependsOnBonds_stageDensity :
    Data.DependsOnBonds (hX.stageDensity hL 𝔫 m hm) (hX.stageReadBonds hL m hm) := fun _ _ h ↦
  funext fun p ↦ congrArg (_ * ·) <| fluctJacobian_congr _ C.odd_L
    (by have := C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le); omega)
    (fun _ hb ↦ hX.stageReference_apply_eq_of_mem_fine hL 𝔫 h p.1 hb)
    (fun _ hb ↦ hX.stageReference_apply_eq_of_mem_fixedBonds hL 𝔫 h p.1 hb) _

/-- **The set `𝒲 = {W | φ_m ≠ 0}` of a stage reads the data on `stageReadBonds m` only** (Core,
`lem:stage-coordinates`): `χ^{(m+1)}_X` and the regularity of the data of `U^{(m+1)}_{n,X}` read
`stageLocalReadBonds (m + 1)` only. -/
theorem dependsOnBonds_stageFactorSet_stageReadBonds :
    Data.DependsOnBonds (hX.stageFactorSet hL 𝔫 m hm) (hX.stageReadBonds hL m hm) :=
  fun _ _ h ↦ by
    ext w
    have e := hX.eqOn_stageNewData_stageLocalReadBonds hL h w
    simp only [stageFactorSet, stageRegularSet, Set.mem_inter_iff, Set.mem_ofPred_eq,
      hX.dependsOnBonds_cascadeFunction_stageLocalReadBonds hL 𝔫 (m + 1) e,
      hX.dependsOnBonds_isRegularData_stageLocalData_stageLocalReadBonds hL 𝔫 (m + 1) _ e]

/-- **The domain of the coordinates of a stage reads the data on `stageReadBonds m` only** (Core,
`lem:stage-coordinates`(iii)). -/
theorem dependsOnBonds_stageCoordinateDomain :
    Data.DependsOnBonds (hX.stageCoordinateDomain hL 𝔫 m hm) (hX.stageReadBonds hL m hm) :=
  fun _ _ h ↦ by
    rw [stageCoordinateDomain, stageCoordinateDomain,
      hX.dependsOnBonds_stageFactorSet_stageReadBonds hL 𝔫 h]

/-! ### A stage reads no bond of another stage -/

/-- **The stage `j` reads no bond of `𝖻(D_i)`, `i ≤ j`** (Core, `def:successive-sequences`,
`def:preparatory-tests`): a bond of `𝖻(D_i)` meets `D_i ⊂ Ω''_{i+1}`, the domain of the scale
`i + 1` of the `(m+1)`-th sequence, so it is not a bond of its layer `i`; for `i = j` it is not a
bond of `𝖿'(D_j)` either. -/
theorem disjoint_stageReadBonds_stageVariableBonds {i : ℕ} (hij : i ≤ P.oldOrder n + m)
    (hi : i < n) :
    Disjoint (hX.stageReadBonds hL m hm) (ℓ.stageVariableBonds P.toOperationParams X i hi) := by
  rw [Set.disjoint_left]
  rintro ⟨i', b⟩ hb hbv
  obtain rfl : i = i' := (fst_eq_of_mem_stageVariableBonds hbv).symm
  have hbf := mk_mem_stageVariableBonds.1 hbv
  rcases hb with ⟨⟨⟨hik, hl⟩, -⟩ | ⟨-, hn⟩, -⟩ | hfix
  · dsimp only at hik hl
    rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_of_le (i := i + 1) (by omega)] at hl
    have hD (x : Site C.size) (hx : x ∈ ℓ.stageDomain P.toOperationParams X i) :
        x ∈ ℓ.reducedΩ P.toOperationParams X (i + 1) :=
      (mem_sdiff.1 (mem_inter.1 hx).2).1
    rcases Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 hbf).1 with hx | hx
    exacts [hl.2.1 (hD _ hx), hl.2.2 (hD _ hx)]
  · exact absurd (show n ≤ i from hn) (by omega)
  · obtain rfl : i = P.oldOrder n + m := fst_eq_of_mem_stageFixedBonds hfix
    obtain ⟨c, hc, hcb⟩ := sigma_mk_injective.mem_set_image.1 hfix
    refine hc.1 ?_
    rw [hX.fine_stageCoordinateSets, ← (C.unitBond _ _).apply_symm_apply c, hcb]
    exact mem_map_of_mem _ hbf

/-- **The stage `j` reads no bond of `𝖼(D_i)`, `i ≥ j`** (Core, `def:successive-sequences`,
`def:preparatory-tests`): for `i = j` by definition; for `i > j` the domain of the scale `i + 1` of
the `(m+1)`-th sequence is `Ω_{i+1}`, which a bond of `𝖼(D_i)` does not meet, and the bonds of
`T^{(n)}` which the stage reads lie within `Ω_n`. -/
theorem disjoint_stageReadBonds_stageAverageBonds {i : ℕ} (hji : P.oldOrder n + m ≤ i)
    (hi : i < n) :
    Disjoint (hX.stageReadBonds hL m hm) (ℓ.stageAverageBonds P.toOperationParams X i hi) := by
  rw [Set.disjoint_left]
  rintro ⟨i', b⟩ hb hba
  obtain rfl : i' = i + 1 := fst_eq_of_mem_stageAverageBonds hba
  have hΩ := (mem_stageCoarseBonds.1 (mk_mem_stageAverageBonds.1 hba)).2
  rcases hb with ⟨hloc, hnot⟩ | hfix
  · rcases eq_or_lt_of_le hji with rfl | hlt
    · exact hnot hba
    rcases hloc with ⟨⟨hik, hl⟩, -⟩ | ⟨hbn, hn⟩
    · dsimp only at hik hl
      rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_of_gt (by omega)] at hl
      exact hΩ (Scales.mem_bondsMeeting.2 hl.1)
    · obtain ⟨hk, hin, hbw⟩ := Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 hbn
      change i + 1 ≤ n at hin
      change b ∈ C.bondsWithin (i + 1) hk _ at hbw
      have e : ℓ.Ω (i + 1) = ℓ.Ω n := by rw [le_antisymm hin (show n ≤ i + 1 from hn)]
      rw [e] at hΩ
      exact hΩ (Scales.mem_bondsMeeting.2 (Or.inl (mem_inter.1 (Scales.mem_bondsWithin.1 hbw).1).2))
  · have : i + 1 = P.oldOrder n + m := fst_eq_of_mem_stageFixedBonds hfix
    omega

end Stage

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
