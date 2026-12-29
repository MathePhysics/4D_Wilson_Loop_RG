module

public import CoreLean.WilsonLoop.Core.BoxFieldLocality
public import CoreLean.WilsonLoop.Core.CubeSystemSides
public import CoreLean.WilsonLoop.Core.LayerLocality
public import CoreLean.WilsonLoop.Core.StageLocality

/-!
# The factor of the box and the products of a component read the bonds `𝖣_X` only

The proof of `lem:r-decomposition` in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) lets
the groups `𝒢^X_j` of a small and old component `X` act on the product `P_Y` of a second component
`Y`, and concludes that they act trivially: "the groups of different components act on different
bonds".  `Core/StageLocality.lean` shows that `𝒢^X_j` fixes the data on the bonds of the scales
`≤ n` within `Y`; this file shows that the factor `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}` of the box of `Y`
(`def:r-operation`(i), `def:box-fluctuation`), and with it the products `Π^Θ_Y` and `P_Y`, read the
data on the bonds `𝖣_Y` (`Label.dataBonds`) among them only, in the language of
`Data.DependsOnBonds` (`Core/DataBonds.lean`).

* **The gauge of the tree.**  The gauge of `def:box-fluctuation`(iv) at the reference data `W₀` and
  the data `W` reads `W` on the bonds of `T^r_0` only, whether or not it is unique: the
  characterisation `IsBoxTreeGauge` reads `W` there only, and so do its unique solution
  (`Label.boxTreeGaugeOfUnique_eq_of_forall_iff`) and the measurable form.  No hypothesis that
  `Λ_Y` does not wrap around the torus is needed.
* **The tests.**  `χ'` reads the data in this gauge on `𝐁₀`, `χ_{h,1/2}` reads them at the scales
  `≤ h` within `W_h^{∼2}` (through the data `D_h`, the regularity and the minimiser on
  `Y_h = W_h^{∼3}`), and `χ_{n,Λ}` and the reference data read the field `V_n`.
* **The geometry.**  The bonds of `T^r_0` and `𝐁₀` have an end in `Λ_Y`
  (`Label.exists_mem_bondEnds_of_mem_boxTree`, `Core/BoxFluctuation.lean`), so those of the scales
  `≤ n` lie within `Y`; `W_h^{∼2}` lies in `Y`.

## Main statements

* `Label.IsSmallOld.bondSet_boxTree_subset_dataBonds`,
  `Label.IsSmallOld.bondSet_boxBonds_subset_dataBonds`: the bonds of `T^r_0` and `𝐁₀` lie in `𝖣_X`
  (`Label.dataBonds`).
* `Label.dependsOnBonds_boxTreeGauge`: the gauge of `def:box-fluctuation`(iv) reads the data on
  `T^r_0` only; `Label.eqOn_boxGaugedData`, `Data.DependsOnBonds.comp_boxGaugedData`: so the data
  in this gauge carry agreement on `B ∪ T^r_0` to agreement on `B`.
* `Label.IsSmallOld.dependsOnBonds_boxFluctuationTest`: `χ'` reads the data on `𝐁₀ ∪ T^r_0` only.
* `Label.dependsOnBonds_boxHalfTest`: `f_{h,1/2}` reads the data in its gauge at the scales `≤ h`
  within `W_h^{∼2}` only; `Label.dependsOnBonds_boxHalfFactor_of`: `χ_{h,1/2}` reads the data where
  `f_{h,1/2}` reads those in the gauge, and on `T^r_0`.
* `Label.IsSmallOld.dependsOnBonds_boxHalfTest_dataBonds`: `f_{h,1/2}` reads the data in its gauge
  on `𝖣_X` only.
* `Label.IsSmallOld.dependsOnBonds_boxFluctuationFactor_boxReadBonds`: `χ' χ_{h,1/2}` reads the
  data on the bonds `B_Λ` only (`Label.IsSmallOld.boxReadBonds`: the field `V_n`, `𝐁₀`, `T^r_0`
  and the bonds of the scales `≤ h` within `W_h^{∼2}`), the set the definitions read.
* `Label.IsSmallOld.dependsOnBonds_boxFactor`: `φ_Λ` reads the data on `𝖣_X` only.
* `Label.IsSmallOld.dependsOnBonds_operationProduct`: the products `Π^Θ_X` and `P_X` of the
  operation read the data on `𝖣_X` only, since their functions of the stages do.

## Implementation notes

* The read sets of `χ'` and `χ_{h,1/2}` are the sets the definitions read; the own-group
  invariance of `φ_Λ` (`Label.IsSmallOld.boxFluctuationFactor_stageGaugeTransform`,
  `Core/BoxStageInvariance.lean`) rests on them.
* The definition of `χ_{h,1/2}` reads the data at the scales `≤ h` within `W_h^{∼2}`, also on bonds
  with an end in `Ω_{j+1}`.  That it reads `𝖣_X` only asks `M_c ≥ L`
  (`Label.IsSmallOld.dependsOnBonds_boxHalfTest_dataBonds`), a condition of the numbers of the
  stages (`StageNumbers.one_le_eMc`).
* The factor `χ' χ_{h,1/2}` is treated once, over a set `B` of bonds
  (`Label.IsSmallOld.dependsOnBonds_boxFluctuationFactor_of`).

## References

* Core, `def:box-fluctuation`(i)–(v), `def:r-operation`(i), `def:regular-data`, `thm:minimiser`,
  `lem:average`(ii), `lem:r-decomposition`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The bonds of `T^r_0` and `𝐁₀` lie in the component -/

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)
include hX

/-- **The bonds of `T^r_0` have an end in `Λ_X`** (Core, `def:box-fluctuation`(iii)): the sets `P_q`
decrease from `P_0 = Λ_X`. -/
theorem boxTree_subset_bondsMeeting (R : SignedPerm (Fin 4)) (i : ℕ) (hi : i ≤ C.k) :
    ℓ.boxTree P X R i hi ⊆ C.bondsMeeting i hi (ℓ.treatedBox P X) := fun _ hb ↦ by
  obtain ⟨y, hy, hyP⟩ := exists_mem_bondEnds_of_mem_boxTree hb
  refine Scales.mem_bondsMeeting_of_mem_bondEnds hy ?_
  rw [← boxShell_zero ℓ P X]
  rcases hyP with hyP | hyP <;> exact hX.boxShell_subset_of_le (Nat.zero_le _) hyP

/-- **The bonds of the layers of the last sequence of `X` with an end in `Λ_X` lie in `𝖣_X`** (Core,
`def:successive-sequences`(i)): they lie within `X`, and the domains of the sequence contain those
of the label. -/
theorem mk_mem_dataBonds_of_mem_layerBonds_stageSeq (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hl : b ∈ (hX.stageSeq hL P.depth).layerBonds i hi)
    (hm : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P X)) : (⟨i, b⟩ : C.Bond) ∈ ℓ.dataBonds X := by
  have hΩ : (hX.stageSeq hL P.depth).Ω (n + 1) = ∅ := by
    rw [stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le, reducedΩ_of_gt n.lt_succ_self]
  have hin : i ≤ n := not_lt.1 fun h ↦ DomainSeq.notMem_layerBonds_of_lt hΩ hi h b hl
  exact mk_mem_dataBonds hin (hX.bondsMeeting_treatedBox_subset_bondsWithin hi hin hm)
    (hX.notMem_bondsMeeting_Ω_of_mem_layerBonds hL hl)

/-- **The bonds of `𝐁₀` lie in `𝖣_X`**: they are bonds of the layers of the last sequence of `X` and
have an end in `Λ°_X ⊂ Λ_X`. -/
theorem bondSet_boxBonds_subset_dataBonds (hL : 28 ≤ C.L) :
    C.bondSet (hX.boxBonds hL) ⊆ ℓ.dataBonds X := by
  rintro ⟨i, b⟩ ⟨hi, hb⟩
  obtain ⟨hl, hm, -⟩ := (hX.mem_boxBonds hL).1 hb
  exact hX.mk_mem_dataBonds_of_mem_layerBonds_stageSeq hL hl
    (Scales.bondsMeeting_mono sdiff_subset hm)

/-- **The bonds of `T^r_0` lie in `𝖣_X`**: they are bonds of the layers of the last sequence of `X`
(`boxTree_subset_layerBonds`) and have an end in `Λ_X`. -/
theorem bondSet_boxTree_subset_dataBonds (hL : 28 ≤ C.L) (R : SignedPerm (Fin 4)) :
    C.bondSet (ℓ.boxTree P X R) ⊆ ℓ.dataBonds X := by
  rintro ⟨i, b⟩ ⟨hi, hb⟩
  exact hX.mk_mem_dataBonds_of_mem_layerBonds_stageSeq hL
    (hX.boxTree_subset_layerBonds hL R i hi hb) (hX.boxTree_subset_bondsMeeting R i hi hb)

omit hX in
/-- **The bonds `B_Λ` read by the factor `χ' χ_{h,1/2}` of the box** (Core, `def:box-fluctuation`,
`def:r-operation`(i)): the bonds of the scale `n` (the field `V_n`, through the reference data and
whether `U^r_0` is defined), the bonds of `𝐁₀` (`χ'`), the bonds of the scales `≤ h` within
`W_h^{∼2}` (`χ_{h,1/2}`) and the bonds of `T^r_0` (the gauge of (iv)).  That the factor reads them
only is `IsSmallOld.dependsOnBonds_boxFluctuationFactor_boxReadBonds`. -/
def boxReadBonds (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (R : SignedPerm (Fin 4)) : Set C.Bond :=
  {b | b.1 = n} ∪ C.bondSet (hX.boxBonds hL) ∪
    C.bondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 2) ∪ C.bondSet (ℓ.boxTree P X R)

end IsSmallOld

end Geometry

/-! ### The gauge of `def:box-fluctuation`(iv) reads the data on `T^r_0` only -/

section TreeGauge

variable {G : GaugeGroup N} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {R : SignedPerm (Fin 4)}

/-- **The transformations in the gauge of `def:box-fluctuation`(iv) read the data on `T^r_0`
only.** -/
theorem isBoxTreeGauge_congr_right {W₀ W W' : Data G C.toScales} {u : Site C.size → G.carrier}
    (h : Set.EqOn W.toBond W'.toBond (C.bondSet (ℓ.boxTree P X R))) :
    ℓ.IsBoxTreeGauge P X R W₀ W u ↔ ℓ.IsBoxTreeGauge P X R W₀ W' u :=
  and_congr Iff.rfl <| forall₂_congr fun i hi ↦ forall₂_congr fun b hb ↦ by
    rw [show W.gauge u i b.1 b.2 = W'.gauge u i b.1 b.2 from
      Data.eqOn_gauge_iff.2 h (x := ⟨i, b⟩) ⟨hi, hb⟩]

/-- **The gauge of `def:box-fluctuation`(iv) reads the data on `T^r_0` only**, whether or not it is
unique (no hypothesis that `Λ_X` does not wrap around the torus): so do its characterisation, its
unique solution where there is one, and its measurable form. -/
theorem dependsOnBonds_boxTreeGauge (W₀ : Data G C.toScales) :
    Data.DependsOnBonds (fun W ↦ ℓ.boxTreeGauge P X R (W₀, W)) (C.bondSet (ℓ.boxTree P X R)) :=
  fun _ _ h ↦ measurableOrConst_apply_congr <|
    boxTreeGaugeOfUnique_eq_of_forall_iff fun _ ↦ isBoxTreeGauge_congr_right h

/-- **The data in the gauge of `def:box-fluctuation`(iv) carry agreement on `B ∪ T^r_0` to agreement
on `B`**: the gauge is the same (`dependsOnBonds_boxTreeGauge`), and agreement survives a common
gauge transformation. -/
theorem eqOn_boxGaugedData {B : Set C.Bond} {W₀ W W' : Data G C.toScales}
    (h : Set.EqOn W.toBond W'.toBond (B ∪ C.bondSet (ℓ.boxTree P X R))) :
    Set.EqOn (ℓ.boxGaugedData P X R W₀ W).toBond (ℓ.boxGaugedData P X R W₀ W').toBond B := by
  rw [boxGaugedData_def, boxGaugedData_def, show ℓ.boxTreeGauge P X R (W₀, W) =
    ℓ.boxTreeGauge P X R (W₀, W') from
      dependsOnBonds_boxTreeGauge W₀ (h.mono Set.subset_union_right)]
  exact Data.eqOn_gauge_iff.2 (h.mono Set.subset_union_left)

end TreeGauge

end Label

/-- **A function which reads `B` only, of the data in the gauge of `def:box-fluctuation`(iv), reads
`B ∪ T^r_0` only.** -/
theorem Data.DependsOnBonds.comp_boxGaugedData {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {G : GaugeGroup N} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {α : Type*}
    {F : Data G C.toScales → α} {B : Set C.Bond}
    (hF : DependsOnBonds F B) (R : SignedPerm (Fin 4)) (W₀ : Data G C.toScales) :
    DependsOnBonds (fun W ↦ F (ℓ.boxGaugedData P X R W₀ W)) (B ∪ C.bondSet (ℓ.boxTree P X R)) :=
  hF.comp_data fun _ _ h ↦ Label.eqOn_boxGaugedData h

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The tests `χ'` and `χ_{h,1/2}` -/

section Tests

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

omit [CompactSpace G.carrier] in
/-- **`χ'` reads the data on `𝐁₀` and `T^r_0` only** (Core, `def:box-fluctuation`(iv)), whether or
not the gauge of (iv) is unique: it reads the data in this gauge on `𝐁₀`. -/
theorem IsSmallOld.dependsOnBonds_boxFluctuationTest (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (R : SignedPerm (Fin 4)) (W₀ : Data G C.toScales) :
    Data.DependsOnBonds (hX.boxFluctuationTest hL R W₀)
      (C.bondSet (hX.boxBonds hL) ∪ C.bondSet (ℓ.boxTree P.toOperationParams X R)) :=
  fun W W' h ↦ hX.boxFluctuationTest_eq_of_forall_iff hL fun i hi b hb ↦ by
    have e : ℓ.boxGaugedData P.toOperationParams X R W₀ W i b.1 b.2 =
        ℓ.boxGaugedData P.toOperationParams X R W₀ W' i b.1 b.2 :=
      eqOn_boxGaugedData h (x := ⟨i, b⟩) ⟨hi, hb⟩
    rw [IsBoxBondSmall, IsBoxBondSmall, boxFluctuation, boxFluctuation,
      bondDeviation_congr e rfl, bondLog_congr e rfl]

omit [CompactSpace G.carrier] in
/-- **The data `D_h` of the data `W'` at the scales `≤ h` within `W_h^{∼3}` read `W'` at the scales
`≤ h` within `W_h^{∼2}` only** (Core, `def:box-fluctuation`(v)): they are `W'` on the bonds with an
end in `W_h^{∼1}`, which lie within `W_h^{∼2}`, and `1` elsewhere. -/
theorem eqOn_boxHalfData {X : Finset (C.pi n ℓ.ord_le).Idx} {W W' : Data G C.toScales}
    (h : W.EqOnBondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 2) W') :
    (ℓ.boxHalfData P X W).EqOnBondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X W') :=
  Data.eqOn_piecewise (fun _ ⟨⟨_, hih, _⟩, hi, hm⟩ ↦ h.apply_eq hih
    (bondsMeeting_oldNbhd_subset_bondsWithin hi (by omega) 1 hm)) fun _ _ ↦ rfl

/-- `W_h^{∼3}` is a union of cells of `T^{(h)}`. -/
theorem isUnion_cells_oldNbhd_oldOrder (P : OperationParams) (k : ℕ) :
    (C.cells (P.oldOrder n) ((P.oldOrder_le n).trans ℓ.ord_le)).IsUnion
      (ℓ.oldNbhd X (P.oldOrder n) k) := by
  by_cases hj : P.oldOrder n < n
  · exact (isUnion_oldNbhd hj k).of_dvd ((Scales.cells_side_dvd_cells _
      (hj.trans_le ℓ.ord_le) (Nat.le_succ _)).trans (C.cells_side_dvd_r _))
  · simpa [oldNbhd, hj] using CubeGrid.isUnion_empty

variable (P X) in
/-- The support `Y_h ∩ W⁺` contains the blocks of the bonds of the layers of the sequence of the
box (Core, `def:box-fluctuation`(v)). -/
theorem containsLayerBlocks_boxHalfSites (𝔫 : StageNumbers C G) :
    (ℓ.boxHalfSeq P X 𝔫).ContainsLayerBlocks (ℓ.boxHalfSites P X) :=
  ℓ.hasCollar_supportPlus.containsLayerBlocks_inter C.two_mul_L_le_mul_pow_eM
    (fun i ↦ DomainSeq.localisedSeq_Ω_subset i)
    (isUnion_cells_oldNbhd_oldOrder P.toOperationParams 3)
    (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _))

variable (P X) in
/-- The support `Y_h ∩ W⁺` contains the blocks of the data plaquettes of the sequence of the
box (Core, `def:box-fluctuation`(v)). -/
theorem containsPlaquetteBlocks_boxHalfSites (𝔫 : StageNumbers C G) :
    (ℓ.boxHalfSeq P X 𝔫).ContainsPlaquetteBlocks (ℓ.boxHalfSites P X) :=
  ℓ.hasCollar_supportPlus.containsPlaquetteBlocks_inter C.two_mul_L_le_mul_pow_eM
    (fun i ↦ DomainSeq.localisedSeq_Ω_subset i)
    (isUnion_cells_oldNbhd_oldOrder P.toOperationParams 3)
    (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _))

variable (P X) in
/-- The first domain of the sequence of the box lies in `Y_h ∩ W⁺`. -/
theorem boxHalfSeq_Ω_one_subset (𝔫 : StageNumbers C G) :
    (ℓ.boxHalfSeq P X 𝔫).Ω 1 ⊆ ℓ.boxHalfSites P X :=
  subset_inter DomainSeq.localisedSeq_Ω_one_subset
    ((DomainSeq.localisedSeq_Ω_subset 1).trans ℓ.hasCollar_supportPlus.Ω_one_subset)

/-- **`f_{h,1/2}` reads a set `B` of bonds only if the regularity of `D_h` and the minimiser
`U_{h,1/2}` do** (Core, `def:box-fluctuation`(v)). -/
theorem dependsOnBonds_boxHalfTest_of {𝔫 : StageNumbers C G} {B : Set C.Bond}
    (hreg : ∀ ε₁, Data.DependsOnBonds (fun W ↦ IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫)
      (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X W) ε₁) B)
    (hU : Data.DependsOnBonds (ℓ.boxHalfMinimiser P X 𝔫) B) :
    Data.DependsOnBonds (ℓ.boxHalfTest P X 𝔫) B := by
  classical
  have hR : Data.DependsOnBonds (ℓ.IsBoxHalfRegular P X 𝔫) B := (hreg _).comp₂ (hreg _) And
  exact hR.ite (hU.comp _) (Data.dependsOnBonds_const ⊤)

variable (P X) in
/-- **`f_{h,1/2}` reads the data `W'` at the scales `≤ h` within `W_h^{∼2}` only** (Core,
`def:box-fluctuation`(v)): the regularity of `D_h` on `Y_h = W_h^{∼3}` and the minimiser
`U_{h,1/2}` read `D_h` at the scales `≤ h` within `Y_h` only (`thm:minimiser` on a support,
`lem:average`(ii)), and these read `W'` within `W_h^{∼2}` only (`eqOn_boxHalfData`). -/
theorem dependsOnBonds_boxHalfTest (𝔫 : StageNumbers C G) :
    Data.DependsOnBonds (ℓ.boxHalfTest P X 𝔫)
      (C.bondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 2)) :=
  have hRM := 𝔫.two_mul_L_le_mul_pow_eMc
  have h {W W' : Data G C.toScales} (h : Set.EqOn W.toBond W'.toBond
      (C.bondsUpTo (P.oldOrder n) (ℓ.oldNbhd X (P.oldOrder n) 2))) :
      (ℓ.boxHalfData P X W).EqOnLayers (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
        (ℓ.boxHalfData P X W') :=
    ((eqOn_boxHalfData h).eqOnLayers
      (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _))).mono_set inter_subset_left
  dependsOnBonds_boxHalfTest_of
    (fun ε₁ _ _ h' ↦ propext ((h h').isRegularData_iff_of_containsPlaquetteBlocks hRM
      (containsPlaquetteBlocks_boxHalfSites P X 𝔫)))
    fun _ _ h' ↦ (h h').measurableAxialMinimiser_eq_of_containsBlocks hRM
      (containsPlaquetteBlocks_boxHalfSites P X 𝔫) (containsLayerBlocks_boxHalfSites P X 𝔫)
      (boxHalfSeq_Ω_one_subset P X 𝔫)

section DataBonds

variable (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
include hX hL

omit [CompactSpace G.carrier] in
/-- **The points of `Ω_{j+1}` in `W_h^{∼2}` lie in the domain of the sequence localised to
`Y_h = W_h^{∼3}`**, for `j < h` (Core, `def:box-fluctuation`(v), `def:localised-sequence`): a layer
of cubes of `𝗋_{h+1}` separates `W_h^{∼2}` from the complement of `Y_h`, more than the depth of the
minimal sequence of `Y_h`. -/
theorem IsSmallOld.mem_boxHalfSeq_Ω_succ {j : ℕ} (hj : j < P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 2) (hxΩ : x ∈ ℓ.Ω (j + 1)) :
    x ∈ (ℓ.boxHalfSeq P X 𝔫).Ω (j + 1) := by
  have hhn := hX.oldOrder_lt
  have hhk : P.oldOrder n + 1 ≤ C.k := hhn.trans_le ℓ.ord_le
  have hjk : j + 1 ≤ C.k := by omega
  have hΩ : (ℓ.boxHalfSeq P X 𝔫).Ω (j + 1) = ℓ.Ω (j + 1) ∩ minimalDomain C.toScales 𝔫.cubeTest.eMc
      𝔫.cubeTest.M₁ (ℓ.oldNbhd X (P.oldOrder n) 3) (j + 1) := DomainSeq.localisedSeq_Ω_of_le hj
  rw [hΩ]
  refine mem_inter.2 ⟨hxΩ, mem_minimalDomain_of_distGE
    (Nat.add_le_add 𝔫.cubeTest.heMc hjk) ?_⟩
  refine (distGE_oldNbhd hhn 2 1).symm.mono ?_ subset_rfl (singleton_subset_iff.2 hx)
  rw [one_mul, ← C.r_side hhk]
  have hR : 0 < C.R (j + 1) := pow_pos C.L_pos _
  exact (C.minimalDepth_le_r_side hjk 𝔫.M₁_le 𝔫.eMc_add_two_le (by nlinarith)).trans
    (Nat.le_of_dvd (C.r _ hhk).side_pos (C.r_side_dvd_r_of_le (by omega) hhk))

omit [CompactSpace G.carrier] in
/-- **The bonds of the layers of the sequence of `U_{h,1/2}` with an end in `W_h^{∼1}` lie in
`𝖣_X`** (Core, `def:box-fluctuation`(v)): they lie within `W_h^{∼2} ⊂ X`, and an end in `Ω_{j+1}`
would lie in the domain `j + 1` of the sequence for `j < h` (`mem_boxHalfSeq_Ω_succ`), while
`W_h^{∼2}` does not meet `Ω_{h+1}`. -/
theorem IsSmallOld.mk_mem_dataBonds_of_mem_layerBonds_boxHalfSeq {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj)
    (hbW : b ∈ C.bondsMeeting j hj (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    (⟨j, b⟩ : C.Bond) ∈ ℓ.dataBonds X := by
  have hhn := hX.oldOrder_lt
  have hjh : j ≤ P.oldOrder n := not_lt.1 fun h ↦ DomainSeq.notMem_layerBonds_of_lt
    (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)) hj h b hb
  have hb₂ := bondsMeeting_oldNbhd_subset_bondsWithin hj (by omega) 1 hbW
  rcases hjh.eq_or_lt with rfl | hjh
  · refine mk_mem_dataBonds_of_mem_bondsWithin_sdiff hhn.le (Scales.bondsWithin_mono ?_ hb₂)
    rw [hX.sdiff_Ω _ le_rfl hhn]
    exact oldNbhd_mono (by norm_num)
  · refine mk_mem_dataBonds (by omega) (Scales.bondsWithin_mono
      (hX.oldNbhd_subset_unionSites le_rfl hhn (by norm_num)) hb₂) fun hbΩ ↦ ?_
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb₂
    obtain ⟨-, h₁', h₂'⟩ := (DomainSeq.mem_layerBonds _).1 hb
    exact (Scales.mem_bondsMeeting.1 hbΩ).elim (fun h ↦ h₁' (hX.mem_boxHalfSeq_Ω_succ hL hjh h₁ h))
      fun h ↦ h₂' (hX.mem_boxHalfSeq_Ω_succ hL hjh h₂ h)

omit [CompactSpace G.carrier] in
/-- **The data `D_h` carry agreement on `𝖣_X` to agreement on the layers of the sequence of
`U_{h,1/2}`** (Core, `def:box-fluctuation`(v)): on a bond of a layer with no end in `W_h^{∼1}` they
are `1`. -/
theorem IsSmallOld.eqOnLayers_boxHalfData {W W' : Data G C.toScales}
    (h : Set.EqOn W.toBond W'.toBond (ℓ.dataBonds X)) :
    (ℓ.boxHalfData P X W).EqOnLayers (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
      (ℓ.boxHalfData P X W') := by
  refine ⟨fun j hj b hb _ _ ↦ ?_⟩
  by_cases hbW : b ∈ C.bondsMeeting j hj (ℓ.oldNbhd X (P.oldOrder n) 1)
  · rw [boxHalfData_of_mem hj hbW, boxHalfData_of_mem hj hbW]
    exact h (hX.mk_mem_dataBonds_of_mem_layerBonds_boxHalfSeq hL hb hbW)
  · rw [boxHalfData_of_notMem hj hbW, boxHalfData_of_notMem hj hbW]

/-- **`f_{h,1/2}` reads the data `W'` on `𝖣_X` only** (Core, `def:box-fluctuation`(v)): the
regularity of `D_h` and the minimiser `U_{h,1/2}` read `D_h` on the layers of the sequence only
(`Data.EqOnLayers.measurableAxialMinimiser_eq`), whose domains have the separation `27 M_c ≥ 2 L`
(`StageNumbers.two_mul_L_le_mul_pow_eMc`). -/
theorem IsSmallOld.dependsOnBonds_boxHalfTest_dataBonds :
    Data.DependsOnBonds (ℓ.boxHalfTest P X 𝔫) (ℓ.dataBonds X) := by
  have hRM := 𝔫.two_mul_L_le_mul_pow_eMc
  exact dependsOnBonds_boxHalfTest_of
    (fun ε₁ _ _ h ↦ propext ((hX.eqOnLayers_boxHalfData hL
      h).isRegularData_iff_of_containsPlaquetteBlocks hRM
        (containsPlaquetteBlocks_boxHalfSites P X 𝔫)))
    fun _ _ h ↦ (hX.eqOnLayers_boxHalfData hL h).measurableAxialMinimiser_eq_of_containsBlocks hRM
      (containsPlaquetteBlocks_boxHalfSites P X 𝔫) (containsLayerBlocks_boxHalfSites P X 𝔫)
      (boxHalfSeq_Ω_one_subset P X 𝔫)

end DataBonds

/-- **`χ_{h,1/2}` reads the data on `B ∪ T^r_0` only if `f_{h,1/2}` reads the data in the gauge on
`B` only** (Core, `def:box-fluctuation`(iv), (v)), whether or not the gauge of (iv) is unique. -/
theorem dependsOnBonds_boxHalfFactor_of {𝔫 : StageNumbers C G} {B : Set C.Bond}
    (h : Data.DependsOnBonds (ℓ.boxHalfTest P X 𝔫) B) (R : SignedPerm (Fin 4))
    (W₀ : Data G C.toScales) :
    Data.DependsOnBonds (ℓ.boxHalfFactor P X 𝔫 R W₀)
      (B ∪ C.bondSet (ℓ.boxTree P.toOperationParams X R)) :=
  (h.comp_boxGaugedData (ℓ := ℓ) (P := P.toOperationParams) (X := X) R W₀).comp fun t ↦
    softChi 𝔫.κs (2 * t / 𝔫.ε (P.oldOrder n))

end Tests

/-! ### The factor of the box -/

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

variable {𝔫} in
/-- **`χ' χ_{h,1/2}` reads a set `B` of bonds only**, if `B` contains the bonds of `T^{(n)}` within
`X`, on which it reads `V_n` (whether `U^r_0` is defined, and the reference data,
`boxReferenceData_congr`), those of `𝐁₀` (`χ'`) and `T^r_0` (the gauge of (iv)), and `f_{h,1/2}`
reads `B` only (Core, `def:box-fluctuation`, `def:r-operation`(i)), whether or not `Λ_X` wraps
around the torus. -/
theorem dependsOnBonds_boxFluctuationFactor_of {B : Set C.Bond} {R : SignedPerm (Fin 4)}
    (hn : ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X), (⟨n, b⟩ : C.Bond) ∈ B)
    (hB : C.bondSet (hX.boxBonds hL) ⊆ B)
    (hT : C.bondSet (ℓ.boxTree P.toOperationParams X R) ⊆ B)
    (hH : Data.DependsOnBonds (ℓ.boxHalfTest P X 𝔫) B) (s : ℝ) :
    Data.DependsOnBonds (hX.boxFluctuationFactor hL 𝔫 R s) B := by
  classical
  intro W W' h
  have hV : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites X)) (W n) (W' n) :=
    fun b hb ↦ h (hn b (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb))
  simp only [boxFluctuationFactor, boxReferenceData_congr hX hV]
  exact if_congr (isBoxDefinedAt_congr hX hV) (congrArg₂ (· * ·)
    (hX.dependsOnBonds_boxFluctuationTest hL R _ (h.mono (Set.union_subset hB hT)))
    (dependsOnBonds_boxHalfFactor_of hH R _ (h.mono (Set.union_subset subset_rfl hT)))) rfl

/-- **`χ' χ_{h,1/2}` reads the data on the bonds `B_Λ` only** (Core, `def:box-fluctuation`,
`def:r-operation`(i)), whether or not `Λ_X` wraps around the torus: whether `U^r_0` is defined and
the reference data are functions of `V_n`, `χ'` reads the data on `𝐁₀ ∪ T^r_0`, and `χ_{h,1/2}`
at the scales `≤ h` within `W_h^{∼2}` and on `T^r_0`. -/
theorem dependsOnBonds_boxFluctuationFactor_boxReadBonds (R : SignedPerm (Fin 4)) (s : ℝ) :
    Data.DependsOnBonds (hX.boxFluctuationFactor hL 𝔫 R s) (hX.boxReadBonds hL R) :=
  hX.dependsOnBonds_boxFluctuationFactor_of hL (fun _ _ ↦ Or.inl (Or.inl (Or.inl rfl)))
    (fun _ hb ↦ Or.inl (Or.inl (Or.inr hb))) Set.subset_union_right
    ((dependsOnBonds_boxHalfTest P X 𝔫).mono fun _ hb ↦ Or.inl (Or.inr hb)) s

/-- **`φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}` reads the data on `𝖣_X` only** (Core, `def:r-operation`(i)),
whether or not `Λ_X` wraps around the torus: `χ_{n,Λ}` reads `V_n` within `X`
(`boxTestFactorAt_congr`), the bonds of `𝐁₀` and `T^r_0` lie in `𝖣_X`, and `f_{h,1/2}` reads `𝖣_X`
only (`dependsOnBonds_boxHalfTest_dataBonds`). -/
theorem dependsOnBonds_boxFactor (R : SignedPerm (Fin 4)) (s : ℝ) :
    Data.DependsOnBonds (hX.boxFactor hL 𝔫 R s) (ℓ.dataBonds X) :=
  .mul (fun _ _ h ↦ boxTestFactorAt_congr hX (eqOnBondsIn_of_eqOn_dataBonds h))
    (hX.dependsOnBonds_boxFluctuationFactor_of hL (fun _ ↦ mk_mem_dataBonds_self)
      (hX.bondSet_boxBonds_subset_dataBonds hL)
      (hX.bondSet_boxTree_subset_dataBonds hL R) (hX.dependsOnBonds_boxHalfTest_dataBonds hL) s)

/-! ### The products of the operation -/

/-- **The products of the operation read the data on `𝖣_X` only if their functions of the stages
do** (Core, `def:r-operation`(i), `eq:operation-factors`, the proof of `lem:r-decomposition`):
`χ^{(0)}_X`, `φ_m` (`IsSmallOld.dependsOnBonds_cascadeFunction`,
`IsSmallOld.dependsOnBonds_stageFactor`) and `φ_Λ` (`dependsOnBonds_boxFactor`) do, and the
successive data `V^{(m)}` carry agreement on `𝖣_X` to agreement on `𝖣_X`
(`IsSmallOld.dependsOnBonds_comp_stageData`). -/
theorem dependsOnBonds_operationProduct
    {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}
    (hF : ∀ m hm A, Data.DependsOnBonds (fun W ↦ F m hm W A) (ℓ.dataBonds X))
    (R : SignedPerm (Fin 4)) (s : ℝ) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    Data.DependsOnBonds (fun V ↦ hX.operationProduct hL 𝔫 F R s V A) (ℓ.dataBonds X) := by
  have hD {f : Data G C.toScales → ℝ} (hf : Data.DependsOnBonds f (ℓ.dataBonds X)) (m : ℕ) :=
    hX.dependsOnBonds_comp_stageData (hr := 𝔫.cubeTest.hr) subset_rfl hf m
  exact ((hX.dependsOnBonds_cascadeFunction hL 𝔫 0).mul
    (Data.dependsOnBonds_finsetProd (univ : Finset (Fin P.depth)) fun m _ ↦
      (hD (hX.dependsOnBonds_stageFactor hL 𝔫 m _) m).mul
        (hD (hF m _ (A (P.oldOrder n + m))) m))).mul
    (hD (hX.dependsOnBonds_boxFactor hL 𝔫 R s) P.depth)

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
