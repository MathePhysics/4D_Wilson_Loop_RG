module

public import CoreLean.WilsonLoop.Core.BoxLayerPoints
public import CoreLean.WilsonLoop.Core.LastStageTested
public import CoreLean.WilsonLoop.Core.LastStageThresholds
public import CoreLean.WilsonLoop.Core.OldRegionCollar
public import CoreLean.WilsonLoop.Core.StageChainEnds

/-!
# The data of the last stage at old data near `1`

Core `prop:last-tests` bounds the last stage of the operation where the tests of the box do not
vanish.  Here the tests of the box are not assumed: the fields of the layers below the order `n` are
near `1`, as those which a term has after the operations on the earlier scales.  Such data are
within a small `θ` of `1`, and within a much smaller `η` of `1` on the bonds whose blocks do not
meet the old region `Z_h`, `h = n - N`.

The old data enter the last stage at two places: on the bonds with an end in `W_h^{∼1}`, and on the
bonds of `𝐁_0` of the scales `h ≤ i ≤ n₀` which no stage writes.  The blocks of the second do not
meet `Z_h`.

## Main definitions

* `Label.IsOldDataNear`: the fields of the layers `i < n` of the label in `X` are near `1`.

## Main statements

* `Label.IsSmallOld.mem_layerBonds_of_notMem_stageChainIndex`,
  `Label.IsSmallOld.le_baseOrder_of_mem_bondsMeeting_Ω`,
  `Label.IsSmallOld.disjoint_bondCells_Z_of_notMem_stageChainIndex`: the bonds of `𝐁_0` which no
  stage writes.
* `Label.IsSmallOld.stageLocalData_eq_of_forall_boxBonds`: the data of the last stage in terms of a
  field `B'` on `𝐁_0`.
* `Label.IsSmallOld.exists_isRegularData_boxHalfData`: the constant of the data `D_h` of the test
  `f_{h,1/2}` at old data near `1`.
* `Label.IsSmallOld.LastStageNear.boxHalfTest_le`, `softChi_boxHalfTest_ne_zero`: at old data near
  `1` the test `χ_{h,1/2}` does not vanish.
* `HasSupportMovedMinimiser.exists_norm_boxReferenceData_sub_one_le`: the reference data `V_0` of
  the box are near `1` on `𝐁_0` below the order `n`.

## References

* Core, `prop:last-tests`, `eq:reference-averages`, `def:box-fluctuation`, `def:label-data`,
  `def:treated-components`, `prop:regular-data`, `lem:two-minimisers`, `prop:box-pair`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Old data near `1` -/

/-- **The old data of a component are near `1`** (Core, `def:treated-components`,
`prop:last-tests`): on the bonds within `X` of the layers `i < n` of the label, `W` is within `θ` of
`1`, and within `η` of `1` where the blocks of the bond do not meet the old region `Z_h`,
`h = n - N`. -/
def Label.IsOldDataNear {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (θ η : ℝ≥0∞) (W : Data G C.toScales) : Prop :=
  ∀ i (hi : i ≤ C.k), i < n → ∀ b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X),
    b ∈ ℓ.toDomainSeq.layerBonds i hi →
    bondDeviation (W i) 1 b ≤ θ ∧
      (Disjoint (C.bondCells hi b) (ℓ.Z (P.oldOrder n)) → bondDeviation (W i) 1 b ≤ η)

/-- The data `1` are near `1`. -/
theorem Label.isOldDataNear_one {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (θ η : ℝ≥0∞) :
    ℓ.IsOldDataNear P X θ η (1 : Data G C.toScales) := fun i _ _ b _ _ ↦ by
  have h : bondDeviation ((1 : Data G C.toScales) i) 1 b = 0 := bondDeviation_self 1 b
  exact ⟨h ▸ zero_le, fun _ ↦ h ▸ zero_le⟩

theorem Label.IsOldDataNear.mono {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {θ θ' η η' : ℝ≥0∞} {W : Data G C.toScales}
    (h : ℓ.IsOldDataNear P X θ η W) (hθ : θ ≤ θ') (hη : η ≤ η') : ℓ.IsOldDataNear P X θ' η' W :=
  fun i hi hin b hb hl ↦ (h i hi hin b hb hl).imp (·.trans hθ) fun h' hd ↦ (h' hd).trans hη

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The bonds of `𝐁_0` which no stage writes -/

section Geometry

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k}
  {b : Fin 4 × Site (C.cellNum i)}
include hX hL

/-- **A bond within `X` which leaves `W_j^{∼1}` does not meet the old region** (Core,
`def:treated-components`(iii)), for `h ≤ j < n` and a bond of a scale `i ≤ j + 1`: `Z_h ∩ X ⊆ W_j`,
and a layer of cubes of `𝗋_{j+1}` is thicker than the blocks of the bond. -/
theorem disjoint_bondCells_Z_of_notMem {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n)
    (hij : i ≤ j + 1) (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
    (hb : b ∉ C.bondsWithin i hi (ℓ.oldNbhd X j 1)) :
    Disjoint (C.bondCells hi b) (ℓ.Z (P.oldOrder n)) := by
  refine disjoint_left.2 fun z hz hzZ ↦ hb ?_
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbX
  have hzX := C.bondCells_subset hi ((CubeGrid.isUnion_unionSites X).of_dvd
    ((Scales.cells_side_dvd_cells hi ℓ.ord_le (by omega)).trans
      (C.cells_side_dvd_pi ℓ.ord_le))) h₁ h₂ hz
  have hzW : z ∈ ℓ.oldNbhd X j 0 := by
    have h₀ := inter_Z_subset_oldNbhd (hX.oldOrder_lt) 0 (mem_inter.2 ⟨hzZ, hzX⟩)
    rcases hj.eq_or_lt with h | h
    · rwa [← h]
    · exact hX.oldNbhd_subset_oldNbhd le_rfl h hjn (Nat.zero_le _) h₀
  have key {x : Site C.size} (hx : x ∈ C.bondCells hi b) : x ∈ ℓ.oldNbhd X j 1 := by
    by_contra hx'
    have h₃ := distGE_oldNbhd (ℓ := ℓ) (X := X) hjn 0 1 z hzW x (mem_compl.2 hx')
    have h₄ := C.dinf_le_of_mem_bondCells hz hx
    have h₅ := C.mul_pow_le_M_mul_R_mul_pow hL (j + 1)
    have h₆ := Nat.pow_le_pow_right C.L_pos hij
    have h₇ := pow_pos C.L_pos (j + 1)
    omega
  exact Scales.mem_bondsWithin.2
    ⟨key (C.centre_mem_bondCells_left hi b), key (C.centre_mem_bondCells_right hi b)⟩

/-- A bond of `𝐁_0` lies within `X`. -/
theorem mem_bondsWithin_of_mem_boxBonds (hb : b ∈ hX.boxBonds hL i hi) :
    b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) :=
  hX.bondsMeeting_treatedBox_subset_bondsWithin hi (hX.mem_boxBonds_cases hL hb).2.1
    (Scales.bondsMeeting_mono sdiff_subset ((hX.mem_boxBonds hL).1 hb).2.1)

/-- **The bonds of `𝐁_0` which no stage writes are bonds of the layers of the label** (Core,
`def:successive-sequences`, `def:box-fluctuation`(i)), below the order `n`: a bond of the last
sequence with no end in `Ω_i` is a bond of `𝖼(D_{i-1})` and not one of `𝖻(D_i)`. -/
theorem mem_layerBonds_of_notMem_stageChainIndex (hin : i < n) (hb : b ∈ hX.boxBonds hL i hi)
    (hc : .inl ⟨i, b⟩ ∉ ℓ.stageChainIndex P.toOperationParams X n) :
    b ∈ ℓ.toDomainSeq.layerBonds i hi := by
  have hbX := Scales.mem_bondsWithin.1 (hX.mem_bondsWithin_of_mem_boxBonds hL hb)
  have hl := ((hX.mem_boxBonds hL).1 hb).1
  have hΩ := hX.notMem_bondsMeeting_Ω_of_mem_layerBonds hL hl
  rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff] at hl ⊢
  simp only [stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le] at hl
  refine ⟨?_, hΩ⟩
  by_contra hΩi
  obtain hih | hih := le_or_gt i (P.oldOrder n)
  · rw [reducedΩ_of_le_oldOrder hih] at hl
    exact hΩi hl.1
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : P.oldOrder n ≤ j ∧ j < n := ⟨Nat.lt_succ_iff.1 hih, Nat.lt_of_succ_lt hin⟩
  rw [inl_mk_mem_stageChainIndex, stageChainBonds_self_succ, dite_eq_left hj, stageFreeCoarseBonds,
    dite_eq_left hin, mem_sdiff, mem_stageCoarseBonds, mem_stageFineBonds] at hc
  refine hc ⟨⟨?_, hΩi⟩, fun h ↦ hl.2 (Scales.bondsMeeting_mono
    (fun x hx ↦ (mem_sdiff.1 (mem_inter.1 hx).2).1) h.1)⟩
  have hΩi' := not_or.1 (mt Scales.mem_bondsMeeting.2 hΩi)
  exact Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hl.1).imp
    (fun h ↦ mem_inter.2 ⟨hbX.1, mem_sdiff.2 ⟨h, hΩi'.1⟩⟩)
    fun h ↦ mem_inter.2 ⟨hbX.2, mem_sdiff.2 ⟨h, hΩi'.2⟩⟩)

/-- **The bonds of `𝐁_0` below the order `n` with an end in `Ω_i` have a scale `i ≤ n₀`** (Core,
`def:reduced-regions`): both ends lie in `Λ_X = W_{n₀}^{∼4}`, which misses `Ω_i` for `i > n₀`. -/
theorem le_baseOrder_of_mem_bondsMeeting_Ω (hin : i < n) (hb : b ∈ hX.boxBonds hL i hi)
    (hΩ : b ∈ C.bondsMeeting i hi (ℓ.Ω i)) : i ≤ P.toOperationParams.baseOrder C n := by
  by_contra! hi₀
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hsub : ℓ.treatedBox P.toOperationParams X ⊆ ℓ.oldNbhd X j 8 := by
    rcases (Nat.lt_succ_iff.1 hi₀).eq_or_lt with h | h
    · rw [treatedBox, h]
      exact oldNbhd_mono (by norm_num)
    · exact (hX.oldNbhd_subset_oldNbhd h₁.le h (by omega) (by norm_num)).trans
        (oldNbhd_mono (Nat.zero_le _))
  rw [← hX.sdiff_Ω j (by omega) (by omega)] at hsub
  obtain ⟨h₂, h₃⟩ := Scales.mem_bondsWithin.1
    (hX.mem_bondsWithin_treatedBox_of_mem hL (R := 1) (.inr hb) hin)
  exact (Scales.mem_bondsMeeting.1 hΩ).elim (mem_sdiff.1 (hsub h₂)).2 (mem_sdiff.1 (hsub h₃)).2

/-- **The bonds of `𝐁_0` which no stage writes do not meet the old region** (Core,
`def:treated-components`(iii), `def:box-fluctuation`(i)), below the order `n`. -/
theorem disjoint_bondCells_Z_of_notMem_stageChainIndex (hin : i < n)
    (hb : b ∈ hX.boxBonds hL i hi) (hc : .inl ⟨i, b⟩ ∉ ℓ.stageChainIndex P.toOperationParams X n) :
    Disjoint (C.bondCells hi b) (ℓ.Z (P.oldOrder n)) := by
  have hbX := hX.mem_bondsWithin_of_mem_boxBonds hL hb
  rcases (hX.mem_boxBonds_cases hL hb).1.eq_or_lt with rfl | hih
  · exact hX.disjoint_bondCells_Z_of_notMem hL le_rfl hin (Nat.le_succ _) hbX fun h ↦
      ((hX.mem_boxBonds hL).1 hb).2.2 (Scales.bondsWithin_subset_bondsMeeting _ h)
  · have hl := hX.mem_layerBonds_of_notMem_stageChainIndex hL hin hb hc
    rw [DomainSeq.layerBonds_eq_sdiff] at hl
    have hΩ := (mem_sdiff.1 hl).1
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine hX.disjoint_bondCells_Z_of_notMem hL (by omega) (by omega) le_rfl hbX fun h ↦ ?_
    have hsub := oldNbhd_mono (ℓ := ℓ) (X := X) (j := j) (by norm_num : 1 ≤ 8)
    rw [← hX.sdiff_Ω j (by omega) (by omega)] at hsub
    obtain ⟨h₂, h₃⟩ := Scales.mem_bondsWithin.1 h
    exact (Scales.mem_bondsMeeting.1 hΩ).elim (mem_sdiff.1 (hsub h₂)).2 (mem_sdiff.1 (hsub h₃)).2

/-- **The distance of the region of the test `f_{h,1/2}` from the old region** (Core,
`def:box-fluctuation`(v)): a bond of a scale `i ≤ h` which meets `Z_h ∩ X` has its ends at a
distance of at least `¼ M R_h a_h` from the centres of the blocks of the region. -/
theorem le_siteDist_of_not_disjoint (𝔫 : StageNumbers C G)
    (hih : i ≤ P.oldOrder n) {x : Site C.size} (hx : x ∈ ℓ.boxHalfRegion P X)
    (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
    (hb : ¬ Disjoint (C.bondCells hi b) (ℓ.Z (P.oldOrder n))) {y : Site (C.cellNum i)}
    (hy : y ∈ bondEnds b) :
    (C.M * C.R (P.oldOrder n) : ℝ) / 4 ≤ (ℓ.boxHalfSeq P X 𝔫).siteDist
      (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq x) ((C.cells i hi).centre y) := by
  refine le_trans ?_ (DomainSeq.dinf_div_pow_le_siteDist _ (ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫) _ _)
  obtain ⟨z, hz, hzZ⟩ := not_disjoint_iff.1 hb
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbX
  have hzX := C.bondCells_subset hi ((CubeGrid.isUnion_unionSites X).of_dvd
    ((Scales.cells_side_dvd_cells hi ℓ.ord_le (hih.trans (P.oldOrder_le n))).trans
      (C.cells_side_dvd_pi ℓ.ord_le))) h₁ h₂ hz
  have hzW := inter_Z_subset_oldNbhd hX.oldOrder_lt 0 (mem_inter.2 ⟨hzZ, hzX⟩)
  have hxz := (mem_filter.1 hx).2 z hzW
  have hyb : (C.cells i hi).centre y ∈ C.bondCells hi b := by
    rcases mem_bondEnds.1 hy with rfl | rfl
    exacts [C.centre_mem_bondCells_left hi b, C.centre_mem_bondCells_right hi b]
  have hyz := C.dinf_le_of_mem_bondCells hyb hz
  have hbc := (SmallFieldBlocks.dinf_bc_lt (ℓ.boxHalfSeq P X 𝔫).toDomSeq x).le.trans
    (Nat.pow_le_pow_right C.L_pos ((ℓ.boxHalfSeq P X 𝔫).sc_le_of_notMem (i := P.oldOrder n) (by
      rw [boxHalfSeq_Ω_succ_oldOrder]; exact notMem_empty x)))
  set x' := SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq x
  set y' := (C.cells i hi).centre y
  have h₃ := Blocks.dinf_triangle x x' z
  have h₄ := Blocks.dinf_triangle x' y' z
  have h₅ := C.two_mul_add_M_mul_R_mul_pow_le_two_mul_succ hL 𝔫.eMc_add_two_le
    (hX.oldOrder_lt.trans_le ℓ.ord_le)
  have h₆ := Nat.pow_le_pow_right C.L_pos hih
  have h₇ := Nat.mul_le_mul_right (C.L ^ P.oldOrder n)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.one_le_pow 𝔫.cubeTest.eMc _ C.L_pos)) 2)
  have h₈ : C.M * C.R (P.oldOrder n) * C.L ^ P.oldOrder n ≤ 4 * Blocks.dinf x' y' := by omega
  have h₈' : (C.M * C.R (P.oldOrder n) : ℝ) * (C.L : ℝ) ^ P.oldOrder n ≤
      4 * Blocks.dinf x' y' := by exact_mod_cast h₈
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _)]
  linarith

end Geometry

/-! ### The data of the last stage -/

section Data

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}

/-- **The data of the last stage in terms of a field on `𝐁_0`** (Core, `def:label-data`(i),
`lem:label-data-background`): let `W` be `e^{iB'} V₀` on `𝐁_0`, and let `V` be the field of the
order `n` of `W` on the bonds in `X` with no end in `Λ_X`.  Then the data of the last stage are
`e^{iB'} V₀` on `𝐁_0`, `W` on the other bonds with an end in `W_h^{∼1}`, and `M^i(Q^{s*}_n V)` on
the rest of the bonds of the layers in `X`.  For data in the gauge of the box this is
`stageLocalData_boxGaugedData_eq`. -/
theorem stageLocalData_eq_of_forall_boxBonds {V₀ W : Data G C.toScales}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat} {V : GField G (C.cellNum n)}
    (hV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), V b.1 b.2 = W n b.1 b.2)
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
      expU (Complex.I • B' i b) * (V₀ i b.1 b.2 : GLN) = W i b.1 b.2)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi) :
    (b ∈ hX.boxBonds hL i hi → (hX.stageLocalData hL 𝔫 P.depth W i b.1 b.2 : GLN) =
      expU (Complex.I • B' i b) * V₀ i b.1 b.2) ∧
    (b ∉ hX.boxBonds hL i hi → b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
      (hX.stageLocalData hL 𝔫 P.depth W i b.1 b.2 : GLN) =
        C.complexStraightData n ℓ.ord_le V.toConfig i b.1 b.2) ∧
    (b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
      hX.stageLocalData hL 𝔫 P.depth W i b.1 b.2 = W i b.1 b.2) := by
  have key := congrFun₂ (congrFun (hX.lastStageData_eq_toComplex hL 𝔫 (Vn := V.toConfig)
    (V₀ := V₀.toComplex) (B := B') (F := W) (V := W)
    (fun b hb ↦ congrArg Subtype.val (hV b hb)) hB fun _ _ _ _ _ _ ↦ rfl) i) b.1 b.2
  rw [supportStageData, Data.toComplex_piecewise, ComplexData.piecewise_apply_of_mem hi hb,
    lastStageData, ComplexData.piecewise_apply_of_mem hi hb] at key
  refine ⟨fun hB ↦ ?_, fun hB hW ↦ ?_, fun hW ↦ Subtype.ext ?_⟩
  · rw [ComplexData.piecewise_apply_of_mem hi hB] at key
    exact key.symm
  · rw [ComplexData.piecewise_apply_of_notMem hi hB,
      ComplexData.piecewise_apply_of_notMem hi hW] at key
    exact key.symm
  · rw [ComplexData.piecewise_apply_of_notMem hi fun hB ↦ ((hX.mem_boxBonds hL).1 hB).2.2 hW,
      ComplexData.piecewise_apply_of_mem hi hW] at key
    exact key.symm

omit [CompactSpace G.carrier] in
include hX hL in
/-- **The data `D_h` of the test `f_{h,1/2}` at old data near `1`** (Core,
`def:box-fluctuation`(v)): on the bonds of the layers of the sequence of the box in `W_h^{∼3} ∩ W⁺`
they are within `θ` of `1`, and within `η` where the blocks of the bond do not meet `Z_h`. -/
theorem bondDeviation_boxHalfData_le {θ η : ℝ≥0∞} {F W : Data G C.toScales}
    (hF : ℓ.IsOldDataNear P X θ η F)
    (hW : ∀ i (hi : i ≤ C.k), i < n → ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → W i b.1 b.2 = F i b.1 b.2)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi)
    (hbH : b ∈ C.bondsWithin i hi (ℓ.boxHalfSites P X)) :
    bondDeviation (ℓ.boxHalfData P X W i) 1 b ≤ θ ∧
      (Disjoint (C.bondCells hi b) (ℓ.Z (P.oldOrder n)) →
        bondDeviation (ℓ.boxHalfData P X W i) 1 b ≤ η) := by
  by_cases hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
  swap
  · rw [bondDeviation_congr (V' := 1) (boxHalfData_of_notMem hi hbW) rfl, bondDeviation_self]
    exact ⟨zero_le, fun _ ↦ zero_le⟩
  have hbY := Scales.bondsWithin_mono inter_subset_left hbH
  have hl := (hX.mem_layerBonds_or_isBoundaryBond_boxHalfSeq hL 𝔫 hb hbY).resolve_right
    fun h ↦ notMem_bondsMeeting_of_isBoundaryBond_boxHalfRim 𝔫 h hbW
  have hΛ := Scales.bondsMeeting_mono ((oldNbhd_mono (by norm_num)).trans
    hX.oldNbhd_oldOrder_three_subset_treatedBox) hbW
  obtain ⟨hih, hbl⟩ := hX.le_oldOrder_and_mem_layerBonds_of_mem_oldNbhd hL
    (hX.mem_layerBonds_stageSeq_of_mem_treatedBox hL 𝔫 hl hΛ) hbW
  rw [bondDeviation_congr (V' := F i) (W' := 1)
    ((boxHalfData_of_mem hi hbW).trans (hW i hi (hih.trans_lt hX.oldOrder_lt) b hbl hbW)) rfl]
  exact hF i hi (hih.trans_lt hX.oldOrder_lt) b
    (Scales.bondsWithin_mono hX.oldNbhd_oldOrder_three_subset_unionSites hbY) hbl

end Data

end Label.IsSmallOld

/-! ### The test `χ_{h,1/2}` -/

section Test

variable [CompactSpace G.carrier] [NeZero N]

/-- **The data `D_h` are regular where they are near `1`** (Core, `def:box-fluctuation`(v),
`prop:regular-data`): there are `c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L` only, such that
data `D_h` within `t ≤ c` of `1` on the layers of the sequence of the box in `W_h^{∼3} ∩ W⁺` are
regular with the constant `A t`. -/
theorem Label.IsSmallOld.exists_isRegularData_boxHalfData {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P.toOperationParams X → ∀ {t : ℝ}, 0 ≤ t → t ≤ c → ∀ {W : Data G C.toScales},
      (ℓ.boxHalfData P X W).DeviationOnLayersLe (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) 1 t →
      IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
        (ℓ.boxHalfData P X W) (A * t) := by
  obtain ⟨c, A, hc, hA, H⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  refine ⟨c, A, hc, hA, fun {K eMc C 𝔫} hS n ℓ P X hX t ht htc W hW ↦ ?_⟩
  have hM := (hS.minimiserHyp hS.eMc_eq.ge _ (hS.boxHalfSupport hX)).two_mul_L_le
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  exact H rfl _ hM (hS.boxHalfSupport hX) (by have := K.two_le_eM₁; omega)
    (by have := K.twentyOne_mul_le_R₂; have := C.L_pos; omega) ht htc
    ((isRegularData_one _ _ _).mono ht) hW

namespace Label.IsSmallOld.LastStageNear

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {a a' ϖ r : ℝ} {V W : Data G C.toScales} {L eMc : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants} {α' θ η : ℝ}

/-- **The test `f_{h,1/2}` is small at data near `1`** (Core, `def:box-fluctuation`(v), by
`lem:two-minimisers`(ii)): let the data `D_h` be within `θ` of `1`, and within `η` on the bonds
whose blocks do not meet the old region `Z_h`.  Then `U_{h,1/2}`, compared with the configuration
`1`, gives

`f_{h,1/2} ≤ 10 C_c (2η + 2 e^{-⅛ δ₂ M R_h} θ)`,

as the region of the test is at the distance `½ M R_{h+1} a_{h+1}` from the old region. -/
theorem boxHalfTest_le (h : hX.LastStageNear hL 𝔫 a a' ϖ V W) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (hK : K.TwoMinimisersComparison hr hG eMc Kd Q) (hα : K.IsOperationClass Kd eMc α')
    (ha' : a' ≤ K.a₁v) (haα : K.B₃ * a' ≤ α') (haP : a' ≤ P.aStar) (hη₀ : 0 ≤ η) (hηθ : η ≤ θ)
    (hθr : θ ≤ r) (hsum : 2 * η + 2 * θ ≤ 8 * Q.Cs * K.B₃ * Q.aCirc)
    (hdev : ∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.boxHalfSites P X) →
      bondDeviation (ℓ.boxHalfData P X V i) 1 b ≤ ENNReal.ofReal θ ∧
        (Disjoint (C.bondCells hi b) (ℓ.Z (P.oldOrder n)) →
          bondDeviation (ℓ.boxHalfData P X V i) 1 b ≤ ENNReal.ofReal η)) :
    ℓ.boxHalfTest P X 𝔫 V ≤ ENNReal.ofReal (10 * Q.Cc *
      (2 * η + Real.exp (-(Q.δ₂ / 8 * (C.M * C.R (P.oldOrder n)))) * (2 * θ))) := by
  have hθ₀ := hη₀.trans hηθ
  have hπ := Real.pi_le_four
  have hCc := Q.Cc_nonneg
  have H := hS.minimiserHyp hS.eMc_eq.ge _ (hS.boxHalfSupport hX)
  have hregular : ℓ.IsBoxHalfRegular P X 𝔫 V :=
    ⟨h.isRegularData_boxHalfData.mono haP,
      h.isRegularData_boxHalfData.mono (ha'.trans hS.a₁v_eq.ge)⟩
  rw [boxHalfTest_of_isBoxHalfRegular hregular]
  have hβ : 0 ≤ 10 * Q.Cc *
      (2 * η + Real.exp (-(Q.δ₂ / 8 * (C.M * C.R (P.oldOrder n)))) * (2 * θ)) := by positivity
  refine C.plaqTestValue_le_of_forall_plaqDev_le _ hβ fun p hp ↦ ?_
  -- the data `D_h` against the data `1`
  have hD : (ℓ.boxHalfData P X V).DeviationOnLayersLe (ℓ.boxHalfSeq P X 𝔫)
      (ℓ.boxHalfSites P X) 1 θ := fun i hi b hb h₁ h₂ ↦
    (hdev i hi b hb (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)).1
  obtain ⟨B, hEq, hB, hBd, hB₀⟩ := hD.exists_eqOnLayers_expMul_bondDeviation hr hG hθ₀ hθr
  -- the two configurations
  obtain ⟨hU₂, hm₂⟩ := h.isCritical_boxHalfMinimiser hS ha'
  have hU₁ : IsCritical 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) 𝔫.cubeTest.hG
      𝔫.cubeTest.a₀v 1 1 := H.minimalOrbit.isCritical_of_isMinimal le_rfl H.a₁v_nonneg
    (isRegularData_one _ _ _) (isMinimal_one _ _ _ _ (hS.a₀v_eq ▸ K.a₀v_pos.le))
  rw [hS.a₀v_eq] at hU₁ hU₂
  have hα₀ := hα.nonneg
  have hεs : 0 ≤ K.εStar Kd eMc := le_trans (by positivity) hα.le_εStar
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have hset : K.IsTwoMinimisersSetting hr hG eMc Kd (hS.boxHalfSupport hX) 1
      (ℓ.boxHalfData P X V) 1 (ℓ.boxHalfMinimiser P X 𝔫 V) B
      (fun i ↦ {b | ∃ hi : i ≤ C.k, b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi ∧
        b ∈ C.bondsWithin i hi (ℓ.boxHalfSites P X) ∧
        ¬ Disjoint (C.bondCells hi b) (ℓ.Z (P.oldOrder n))}) (2 * η) (2 * θ) :=
    { fits := hS.fits hS.eMc_eq.ge (by norm_num) _
      eMc_le := hS.eMc_eq.ge
      twentySeven_le := le_rfl
      isCritical_left := hU₁
      isCritical_right := hU₂
      isRegularData := (isRegularData_one _ _ _).mono hεs
      b₁_nonneg := by positivity
      b₂_nonneg := by positivity
      eqOnLayers := hEq
      norm_le_of_notMem := fun i hi b hb hbS ↦ by
        by_cases hbY : b ∈ C.bondsWithin i hi (ℓ.boxHalfSites P X)
        · have hdis : Disjoint (C.bondCells hi b) (ℓ.Z (P.oldOrder n)) := by
            by_contra hdis
            exact hbS ⟨hi, hb, hbY, hdis⟩
          have := ENNReal.toReal_le_of_le_ofReal hη₀ ((hdev i hi b hb hbY).2 hdis)
          exact (hBd i b).trans ((mul_le_mul_of_nonneg_left this (by positivity)).trans
            (by nlinarith))
        · rw [hB₀ i hi b fun h' ↦ hbY (Scales.mem_bondsWithin.2 h'), map_zero, norm_zero]
          positivity
      norm_le_of_mem := fun i _ b _ _ ↦ (hB i b).trans (by nlinarith) }
  obtain ⟨hp', hpA⟩ := mem_plaquettesIn.1 hp
  have key := hK.abs_plaqDev_sub_le hset hsum hα (one_mem_regularFields hα₀)
    (regularFields_mono haα hm₂) (p := p) (j := P.oldOrder n)
    (d := C.M * C.R (P.oldOrder n) / 4)
    (mem_plaquettesIn.2 ⟨hp', hpA.trans hX.boxHalfRegion_subset_boxHalfSites⟩)
    (fun z hz ↦ ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.mem_iff z _).1
      ((DomainSeq.mem_toDomSeq_Ω _).2 (hX.boxHalfRegion_subset_boxHalfSeq_Ω hL 𝔫 (hpA hz))))
    (fun z hz i hi b hbl ⟨_, _, hbY, hdis⟩ y hy ↦ hX.le_siteDist_of_not_disjoint hL 𝔫
      (DomainSeq.le_of_mem_layerBonds (ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫) hbl) (hpA hz)
      (Scales.bondsWithin_mono (inter_subset_left.trans
        hX.oldNbhd_oldOrder_three_subset_unionSites) hbY) hdis hy) 1 1
  rw [SupportField.extend_one_one, plaqDev_one, NNReal.coe_zero, zero_sub, abs_neg,
    abs_of_nonneg (NNReal.coe_nonneg _)] at key
  refine key.trans_eq ?_
  ring_nf

/-- **The test `χ_{h,1/2}` does not vanish at data near `1`** (Core, `def:box-fluctuation`(v)): it
is `1` where the bound of `boxHalfTest_le` is at most `½ ε_h`. -/
theorem softChi_boxHalfTest_ne_zero (h : hX.LastStageNear hL 𝔫 a a' ϖ V W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hK : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hα : K.IsOperationClass Kd eMc α') (ha' : a' ≤ K.a₁v) (haα : K.B₃ * a' ≤ α')
    (haP : a' ≤ P.aStar) (hη₀ : 0 ≤ η) (hηθ : η ≤ θ) (hθr : θ ≤ r)
    (hsum : 2 * η + 2 * θ ≤ 8 * Q.Cs * K.B₃ * Q.aCirc)
    (hdev : ∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.boxHalfSites P X) →
      bondDeviation (ℓ.boxHalfData P X V i) 1 b ≤ ENNReal.ofReal θ ∧
        (Disjoint (C.bondCells hi b) (ℓ.Z (P.oldOrder n)) →
          bondDeviation (ℓ.boxHalfData P X V i) 1 b ≤ ENNReal.ofReal η))
    (hκ₀ : 0 < 𝔫.κs) {εh : ℝ} (hε : 𝔫.ε (P.oldOrder n) = ENNReal.ofReal εh)
    (hle : 10 * Q.Cc * (2 * η + Real.exp (-(Q.δ₂ / 8 * (C.M * C.R (P.oldOrder n)))) * (2 * θ)) ≤
      εh / 2) :
    softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 V / 𝔫.ε (P.oldOrder n)) ≠ 0 := by
  rw [softChi_eq_one hκ₀]
  · exact one_ne_zero
  have key := (h.boxHalfTest_le hS hK hα ha' haα haP hη₀ hηθ hθr hsum hdev).trans
    (ENNReal.ofReal_le_ofReal hle)
  refine ENNReal.div_le_of_le_mul ((mul_le_mul_right key 2).trans_eq ?_)
  rw [hε, one_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]

end Label.IsSmallOld.LastStageNear

/-! ### The reference data of the box -/

/-- **The reference data `V_0` of the box are near `1` on `𝐁_0` below the order `n`** (Core,
`eq:reference-averages`, `prop:box-pair`): in the setting of
`HasSupportMovedMinimiser.exists_lastStageFields`, `V_0` is within `C₀ M⁷ ε a_i/a_n` of `1` on the
bonds of `𝐁_0` of a scale `i < n`. -/
theorem HasSupportMovedMinimiser.exists_norm_boxReferenceData_sub_one_le {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
    {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ} (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c C₀ : ℝ, 0 < c ∧ 0 ≤ C₀ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X),
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (i : ℕ) (hi : i ≤ C.k), i < n → ∀ b ∈ hX.boxBonds hL i hi,
        ‖((ℓ.boxReferenceData P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V i b.1 b.2 : GLN) : Mat) - 1‖ ≤
          C₀ * ((C.M : ℝ) ^ 7 * ε * (C.spacing i / C.spacing n)) := by
  obtain ⟨c₁, _, hc₁, -, -, H₁⟩ := hS.exists_lastStageFields hL28 hK hMc hc hb
  obtain ⟨c₂, b₂, C₂, hc₂, -, hb₂, hC₂, H₂⟩ := hS.exists_boxPairProperty hL28 hK hMc hc hb
  obtain ⟨c₃, C₃, hc₃, hC₃, H₃⟩ :=
    Label.IsSmallOld.BoxPairProperty.exists_norm_reference_sub_one_le G hG L
  have hC₂₀ : 0 < C₂ := zero_lt_one.trans_le hC₂
  have hm₀ : 0 < min b₂ c₃ / C₂ := by positivity
  refine ⟨min (min c₁ c₂) (min b₂ c₃ / C₂), C₃ * C₂, by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε h16 h5 V hV R i hi hin b hbB
  have hle₁ : min (min c₁ c₂) (min b₂ c₃ / C₂) ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : min (min c₁ c₂) (min b₂ c₃ / C₂) ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hϑ : C₂ * (C.M : ℝ) ^ 7 * ε ≤ min b₂ c₃ := by
    have h7 := ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num : 7 ≤ 16))
      hε.le).trans h16).trans (min_le_right _ _)
    rw [le_div_iff₀ hC₂₀] at h7
    linarith
  have ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  have hbox := H₂ C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ _ ht n ℓ P X hX ε hε
    (h16.trans (by linarith)) (h5.trans (by linarith)) (hϑ.trans (min_le_left _ _)) V hV R
    V.toConfig (.self hG hε.le)
  have he := (H₁ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) V
    hV R).1 i hi b hbB
  rw [← he]
  exact (H₃ h𝔫.L_eq hX hL hbox (hϑ.trans (min_le_right _ _)) i hi hin b
    (hX.bondCells_subset_siteNbhd_reducedRegion hL hin hbB)).trans_eq (by ring)

end Test

end CoreLean.WilsonLoop
