module

public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.BoxFactorCovariance
public import CoreLean.WilsonLoop.Core.ChainLink
public import CoreLean.WilsonLoop.Core.LabelDataBackground
public import CoreLean.WilsonLoop.Core.MinimalSequenceCollar

/-!
# The data of the label at a pair at the last stage

The data `𝖵^{(N)}_X[𝐔]` of the last stage of a small and old component `X` at a pair (Core,
`def:label-data`(i)), and the case `m = N` of `lem:label-data-background`: where the parts of these
data are the parts of data `V` with values in `G`, they are the data of `U^{(N)}_{n,X}` formed with
`V`, on the bonds of the layers of `𝒮^X_N` in `X`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.stageDataBonds`: the bonds of the layers of `𝒮^X_m` in `X`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.lastStageData`: the data `𝖵^{(N)}_X[𝐔]`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.supportStageData`: the data of `U^{(m)}_{n,X}` on these
  bonds, with the value `1` elsewhere.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.le_oldOrder_and_mem_layerBonds_of_mem_oldNbhd`: the bonds of
  the layers of `𝐁^{(N)}` with an end in `W_h^{∼1}` are bonds of the layers `i ≤ h` of the label.
* `CoreLean.WilsonLoop.Label.IsSmallOld.complexStraightData_eq_one_or_of_mem_stageDataBonds`: which
  values of `M^n(𝐔)` the data of the last stage read.
* `CoreLean.WilsonLoop.Label.IsSmallOld.lastStageData_apply_of_mem`,
  `lastStageData_apply_of_notMem`: the data are `F` near the old region, and the straight
  extension of `M^n(𝐔)` off the box.
* `CoreLean.WilsonLoop.Label.IsSmallOld.lastStageData_congr`: what these data read.
* `CoreLean.WilsonLoop.Label.IsSmallOld.lastStageData_eq_toComplex`: the case `m = N`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.lastStageData_bondRows_eq_toComplex`: the same with
  `B' = (1/i) log(V V₀⁻¹)`, wherever `B'` is defined.

## Implementation notes

* The value of `lastStageData` off the bonds of `stageDataBonds` is `1`.  These bonds are those on
  which the Core defines the data.
* The averages `M^n(𝐔)`, the reference field `V_0[𝐔]` and the fields `B'` and `F` are arguments.
  The reference field of the box at a pair is `Label.boxPairReferenceAt` in
  `Core/LabelDataNewBackground.lean`.

## References

* Core, `def:label-data`, `lem:label-data-background`, `def:successive-sequences`(iii),
  `def:box-fluctuation`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L) {G : GaugeGroup N} (𝔫 : StageNumbers C G) {i : ℕ} {hi : i ≤ C.k}
  {b : Fin 4 × Site (C.cellNum i)}

/-- **The bonds of the layers of `𝒮^X_m` in `X`** (Core, `def:label-data`): the bonds of the scale
`i` on which the data `𝖵^{(m)}_X` are given. -/
def stageDataBonds (m i : ℕ) (hi : i ≤ C.k) : Finset (Fin 4 × Site (C.cellNum i)) :=
  (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi ∩
    C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)

include hX hL in
/-- **The bonds of `T^{(i)}`, `i < n`, with an end in `Λ_X` lie within `Ω_{i+1}(X)`**, the domain of
the minimal sequence of `X` (Core, `lem:preparatory-geometry`(iv)): `Λ_X ⊆ W_{n-1}`. -/
theorem bondsMeeting_treatedBox_subset_minimalDomain {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) (hin : i < n) :
    C.bondsMeeting i hi (ℓ.treatedBox P X) ⊆ C.bondsWithin i hi
      (minimalDomain C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) (i + 1)) := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  exact (Scales.bondsMeeting_mono (hX.oldNbhd_subset_oldNbhd (j' := n - 1) h1.le (by omega)
    (by omega) (by norm_num))).trans <|
    (bondsMeeting_oldNbhd_subset_bondsWithin hi (by omega) 0).trans
      (Scales.bondsWithin_mono (hX.oldNbhd_subset_minimalDomain (by norm_num) hL hM₁ heMc
        (by omega) (by omega) (by omega)))

include hX hL in
/-- **The bonds of the layers of `𝒮^X_N` with an end in `Λ_X` are bonds of the layers of `𝐁^{(N)}`**
(Core, `def:label-data`(i)): the outer bonds of the localisation have no end in `Λ_X`. -/
theorem mem_layerBonds_stageSeq_of_mem_treatedBox
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
    (hbΛ : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P X)) :
    b ∈ (hX.stageSeq hL P.depth).layerBonds i hi := by
  have hin := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  rw [DomainSeq.mem_layerBonds] at hb ⊢
  simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, mem_inter] at hb
  refine ⟨hb.1.imp And.left And.left, ?_⟩
  rcases hin.eq_or_lt with rfl | hin
  · simp [stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le, reducedΩ_of_gt]
  · have hw := Scales.mem_bondsWithin.1 (hX.bondsMeeting_treatedBox_subset_minimalDomain hL
      𝔫.M₁_le 𝔫.eMc_add_two_le hin hbΛ)
    rw [← minimalΩ_of_le (n := n) hin] at hw
    exact ⟨fun h ↦ hb.2.1 ⟨h, hw.1⟩, fun h ↦ hb.2.2 ⟨h, hw.2⟩⟩

include hX hL in
/-- **The bonds of the layers of the last sequence with an end in `W_h^{∼1}` are bonds of the layers
of the label, of the scales `i ≤ h`** (Core, `def:label-data`, "the bonds of its layers with an end
in `W_h^{∼1}`"): up to the scale `h` the domains are those of the label. -/
theorem le_oldOrder_and_mem_layerBonds_of_mem_oldNbhd
    (hb : b ∈ (hX.stageSeq hL P.depth).layerBonds i hi)
    (hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    i ≤ P.oldOrder n ∧ b ∈ ℓ.toDomainSeq.layerBonds i hi := by
  have hN := hX.isActive.depth_lt.le
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_depth hN, stageΩ_depth hN] at hb
  have hih : i ≤ P.oldOrder n := by
    by_contra hih
    rw [not_le] at hih
    have hin : i ≤ n := by
      by_contra h
      simp [reducedΩ_of_gt (not_le.1 h)] at hb
    -- the bond lies within `Z''_i`, which misses `Ω''_i`
    have hZ : C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) ⊆
        C.bondsWithin i hi (ℓ.reducedRegion P X i) := by
      rcases Nat.lt_or_ge (P.oldOrder n + 1) i with h | h
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hj : P.oldOrder n < j := by omega
        refine (Scales.bondsMeeting_mono ?_).trans (Scales.bondsMeeting_subset_bondsWithin hi ?_
          (hX.distGE_reducedRegion_succ hL hj hin) ?_)
        · rw [← boxShell_of_depth_lt ℓ X (Nat.lt_succ_self _),
            ← boxShell_succ_sub_eq_reducedRegion hj (by omega)]
          exact hX.boxShell_subset_of_le (by unfold OperationParams.oldOrder at hj; omega)
        · rw [← boxShell_succ_sub_eq_reducedRegion hj (by omega),
            ← boxShell_succ_sub_eq_reducedRegion hih hin]
          exact hX.boxShell_subset_of_le (by omega)
        · rw [pow_succ, mul_comm]
          exact (Nat.mul_le_mul_right _ (C.L_le_M.trans (Nat.le_mul_of_pos_left _
            (by norm_num)))).trans (Nat.le_succ _)
      · obtain rfl : i = P.oldOrder n + 1 := by omega
        rw [reducedRegion_of_le_baseOrder hih h1 hin, Nat.add_sub_cancel]
        exact (bondsMeeting_oldNbhd_subset_bondsWithin hi le_rfl 1).trans
          (Scales.bondsWithin_mono (oldNbhd_mono (by norm_num)))
    obtain ⟨hz₁, hz₂⟩ := Scales.mem_bondsWithin.1 (hZ hbW)
    have hout {x : Site C.size} (hx : x ∈ ℓ.reducedRegion P X i) : x ∉ ℓ.reducedΩ P X i := fun h ↦
      (mem_reducedΩ_iff_of_mem_unionSites hih (hX.reducedRegion_subset_unionSites _ hx)).1 h hx
    exact hb.1.elim (hout hz₁) (hout hz₂)
  refine ⟨hih, ?_⟩
  rw [reducedΩ_of_le_oldOrder hih] at hb
  exact (DomainSeq.mem_layerBonds _).2 ⟨hb.1, fun h ↦ hb.2.1 (hX.Ω_subset_reducedΩ _ h),
    fun h ↦ hb.2.2 (hX.Ω_subset_reducedΩ _ h)⟩

end Geometry

/-! ### The data `𝖵^{(N)}_X[𝐔]` -/

section Data

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L) {G : GaugeGroup N} (𝔫 : StageNumbers C G)

/-- **The data `𝖵^{(N)}_X[𝐔]` of the last stage at a pair** (Core, `def:label-data`(i)), for the
averages `Vn = M^n(𝐔)`, the reference field `V₀ = V_0[𝐔]` and the fields `B = B'` and `F`: on the
bonds of the layers of `𝒮^X_N` in `X` they are `e^{iB'} V_0[𝐔]` on `𝐁_0`, `F` on the other bonds
with an end in `W_h^{∼1}`, and `M^i(Q^{s*}_n M^n(𝐔))` on the rest, which is `M^n(𝐔)` on the bonds of
the layer `n` with no end in `Λ_X`.  Elsewhere the value is `1`. -/
def lastStageData (Vn : Config N (C.cellNum n)) (V₀ : ComplexData N C.toScales)
    (B : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) (F : ComplexData N C.toScales) :
    ComplexData N C.toScales :=
  .piecewise (hX.stageDataBonds hL 𝔫 P.depth)
    (.piecewise (hX.boxBonds hL) (fun i μ y ↦ expU (Complex.I • B i (μ, y)) * V₀ i μ y)
      (.piecewise (fun i hi ↦ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) F
        (C.complexStraightData n ℓ.ord_le Vn))) 1

/-- **The data of `U^{(m)}_{n,X}` on the bonds of the layers of `𝒮^X_m` in `X`** (Core,
`def:successive-sequences`(iii)), for the data `W = V^{(m)}`, and `1` elsewhere. -/
def supportStageData [CompactSpace G.carrier] (m : ℕ) (W : Data G C.toScales) :
    Data G C.toScales :=
  .piecewise (hX.stageDataBonds hL 𝔫 m) (hX.stageLocalData hL 𝔫 m W) 1

variable [CompactSpace G.carrier]

/-- `supportStageData` agrees with the data of `U^{(m)}_{n,X}` on the bonds of the layers of `𝒮^X_m`
with both ends in `X ∩ W⁺`. -/
theorem supportStageData_eqOnLayers (m : ℕ) (W : Data G C.toScales) :
    (hX.supportStageData hL 𝔫 m W).EqOnLayers (hX.stageLocalSeq hL 𝔫 m)
      (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m W) :=
  ⟨fun _ hi _ hb hb₁ hb₂ ↦ Data.piecewise_apply_of_mem hi
    (mem_inter.2 ⟨hb, Scales.mem_bondsWithin.2 ⟨ℓ.componentSupport_subset X hb₁,
      ℓ.componentSupport_subset X hb₂⟩⟩)⟩

omit [CompactSpace G.carrier] in
/-- **The bonds on which the data of the last stage are `F`** (Core, `def:label-data`(i)): a bond of
the layers of `𝒮^X_N` in `X` with an end in `W_h^{∼1}` is a bond of the same layer of `𝐁^{(N)}` and
of the label, and its scale is at most `h`. -/
theorem mem_layerBonds_of_mem_stageDataBonds {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi)
    (hW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    b ∈ (hX.stageSeq hL P.depth).layerBonds i hi ∧
      i ≤ P.oldOrder n ∧ b ∈ ℓ.toDomainSeq.layerBonds i hi :=
  have hs := hX.mem_layerBonds_stageSeq_of_mem_treatedBox hL 𝔫 (mem_inter.1 hb).1
    (Scales.bondsMeeting_mono ((hX.oldNbhd_subset_oldNbhd le_rfl
      hX.isActive.oldOrder_lt_baseOrder (by have := hX.isActive.baseOrder_add_one_lt; omega)
      (by norm_num)).trans (oldNbhd_mono (Nat.zero_le 4))) hW)
  ⟨hs, hX.le_oldOrder_and_mem_layerBonds_of_mem_oldNbhd hL hs hW⟩

omit [CompactSpace G.carrier] in
/-- **The bonds of the layers of `𝒮^X_N` in `X` outside `𝐁_0`, with no end in `W_h^{∼1}`, have no
end in `Λ_X`** (Core, `def:label-data`(i)). -/
theorem notMem_bondsMeeting_treatedBox_of_mem_stageDataBonds {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi)
    (hB : b ∉ hX.boxBonds hL i hi)
    (hW : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    b ∉ C.bondsMeeting i hi (ℓ.treatedBox P X) := fun h ↦ hB <|
  (hX.mem_boxBonds hL).2
    ⟨hX.mem_layerBonds_stageSeq_of_mem_treatedBox hL 𝔫 (mem_inter.1 hb).1 h,
      (Scales.mem_bondsMeeting.1 h).elim
        (fun h ↦ Scales.mem_bondsMeeting.2 (.inl (mem_sdiff.2
          ⟨h, fun h' ↦ hW (Scales.mem_bondsMeeting.2 (.inl h'))⟩)))
        fun h ↦ Scales.mem_bondsMeeting.2 (.inr (mem_sdiff.2
          ⟨h, fun h' ↦ hW (Scales.mem_bondsMeeting.2 (.inr h'))⟩)), hW⟩

omit [CompactSpace G.carrier] in
/-- **The data `M^i(Q^{s*}_n V)` of the last stage read `V` at one bond of `T^{(n)}` in `X` with no
end in `Λ_X`, or are `1`** (Core, `lem:chain-transport`(iii), `def:label-data`(i)), at a bond of the
layers of `𝒮^X_N` in `X` outside `𝐁_0`, with no end in `W_h^{∼1}`. -/
theorem complexStraightData_eq_one_or_of_mem_stageDataBonds {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi)
    (hB : b ∉ hX.boxBonds hL i hi)
    (hW : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    (∀ V : Config N (C.cellNum n), C.complexStraightData n ℓ.ord_le V i b.1 b.2 = 1) ∨
      ∃ b' ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
        ∀ V : Config N (C.cellNum n),
          C.complexStraightData n ℓ.ord_le V i b.1 b.2 = V b'.1 b'.2 := by
  obtain ⟨hl, hbX⟩ := mem_inter.1 hb
  have hin := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hl
  have hend := not_or.1 (mt Scales.mem_bondsMeeting.2
    (hX.notMem_bondsMeeting_treatedBox_of_mem_stageDataBonds hL 𝔫 hb hB hW))
  have hZ : (C.cells n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X) :=
    ((CubeGrid.isUnion_unionSites X).sdiff hX.isUnion_treatedBox).of_dvd
      (C.cells_side_dvd_pi ℓ.ord_le)
  have hbX' := Scales.mem_bondsWithin.1 hbX
  simp only [Scales.complexStraightData_apply _ hin]
  split_ifs with hc
  · exact .inl fun _ ↦ rfl
  have hr := Scales.mem_bondsWithin.1 (Scales.mem_bondsWithin_of_cubeOf_ne ℓ.ord_le hZ hin
    (Scales.mem_bondsWithin.2
      ⟨mem_sdiff.2 ⟨hbX'.1, hend.1⟩, mem_sdiff.2 ⟨hbX'.2, hend.2⟩⟩) hc)
  exact .inr ⟨_, mem_sdiff.2 ⟨Scales.mem_bondsWithin.2
    ⟨(mem_sdiff.1 hr.1).1, (mem_sdiff.1 hr.2).1⟩, fun h ↦ (Scales.mem_bondsMeeting.1 h).elim
      (mem_sdiff.1 hr.1).2 (mem_sdiff.1 hr.2).2⟩, fun _ ↦ rfl⟩

omit [CompactSpace G.carrier] in
/-- **At the bonds with an end in `W_h^{∼1}` the data of the last stage are `F`** (Core,
`def:label-data`(i)): these bonds are not bonds of `𝐁_0`. -/
theorem lastStageData_apply_of_mem {Vn : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales}
    {B : ∀ i, Fin 4 × Site (C.cellNum i) → Mat} {F : ComplexData N C.toScales} {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi)
    (hW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    hX.lastStageData hL 𝔫 Vn V₀ B F i b.1 b.2 = F i b.1 b.2 := by
  rw [lastStageData, ComplexData.piecewise_apply_of_mem hi hb,
    ComplexData.piecewise_apply_of_notMem hi fun h ↦ ((hX.mem_boxBonds hL).1 h).2.2 hW,
    ComplexData.piecewise_apply_of_mem hi hW]

omit [CompactSpace G.carrier] in
/-- **At the bonds outside `𝐁_0` with no end in `W_h^{∼1}` the data of the last stage are the
straight extension of `M^n(𝐔)`** (Core, `def:label-data`(i)). -/
theorem lastStageData_apply_of_notMem {Vn : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales}
    {B : ∀ i, Fin 4 × Site (C.cellNum i) → Mat} {F : ComplexData N C.toScales} {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi)
    (hB : b ∉ hX.boxBonds hL i hi)
    (hW : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    hX.lastStageData hL 𝔫 Vn V₀ B F i b.1 b.2 =
      C.complexStraightData n ℓ.ord_le Vn i b.1 b.2 := by
  rw [lastStageData, ComplexData.piecewise_apply_of_mem hi hb,
    ComplexData.piecewise_apply_of_notMem hi hB, ComplexData.piecewise_apply_of_notMem hi hW]

omit [CompactSpace G.carrier] in
/-- **What the data `𝖵^{(N)}_X[𝐔]` of the last stage read** (Core, `def:label-data`(i)): `M^n(𝐔)` on
the bonds of `T^{(n)}` in `X` with no end in `Λ_X`, `V_0[𝐔]` and `B'` on `𝐁_0`, and `F` on the bonds
of the layers of the label with an end in `W_h^{∼1}`. -/
theorem lastStageData_congr {Vn Vn' : Config N (C.cellNum n)} {V₀ V₀' : ComplexData N C.toScales}
    {B B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat} {F F' : ComplexData N C.toScales}
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
      Vn b.1 b.2 = Vn' b.1 b.2)
    (hV₀ : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, V₀ i b.1 b.2 = V₀' i b.1 b.2)
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B i b = B' i b)
    (hF : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → F i b.1 b.2 = F' i b.1 b.2) :
    hX.lastStageData hL 𝔫 Vn V₀ B F = hX.lastStageData hL 𝔫 Vn' V₀' B' F' := by
  funext i μ y
  rw [lastStageData, lastStageData]
  by_cases hi : i ≤ C.k
  swap
  · exact (congrFun₂ (LayerValues.piecewise_apply_of_not_le hi) μ y).trans
      (congrFun₂ (LayerValues.piecewise_apply_of_not_le hi) μ y).symm
  by_cases hb : (μ, y) ∈ hX.stageDataBonds hL 𝔫 P.depth i hi
  swap
  · rw [ComplexData.piecewise_apply_of_notMem hi hb, ComplexData.piecewise_apply_of_notMem hi hb]
  rw [ComplexData.piecewise_apply_of_mem hi hb, ComplexData.piecewise_apply_of_mem hi hb]
  by_cases hB₀ : (μ, y) ∈ hX.boxBonds hL i hi
  · rw [ComplexData.piecewise_apply_of_mem hi hB₀, ComplexData.piecewise_apply_of_mem hi hB₀]
    simp only [hV₀ i hi _ hB₀, hB i hi _ hB₀]
  rw [ComplexData.piecewise_apply_of_notMem hi hB₀, ComplexData.piecewise_apply_of_notMem hi hB₀]
  by_cases hW : (μ, y) ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
  · rw [ComplexData.piecewise_apply_of_mem hi hW, ComplexData.piecewise_apply_of_mem hi hW]
    exact hF i hi _ (hX.mem_layerBonds_of_mem_stageDataBonds hL 𝔫 hb hW).2.2 hW
  rw [ComplexData.piecewise_apply_of_notMem hi hW, ComplexData.piecewise_apply_of_notMem hi hW]
  obtain h | ⟨b', hb', h⟩ :=
    hX.complexStraightData_eq_one_or_of_mem_stageDataBonds hL 𝔫 hb hB₀ hW
  · exact (h _).trans (h _).symm
  · exact (h _).trans ((hVn b' hb').trans (h _).symm)

/-- **The case `m = N` of `lem:label-data-background`** (Core), for data `V = V^{(N)}` with values
in `G`: if `M^n(𝐔) = V_n` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X`, `e^{iB'} V_0 = V`
on `𝐁_0`, and `F = V` on the bonds of the layers of the label with an end in `W_h^{∼1}`, then
`𝖵^{(N)}_X` is the data of `U^{(N)}_{n,X}` on the bonds on which it is defined. -/
theorem lastStageData_eq_toComplex {Vn : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales}
    {B : ∀ i, Fin 4 × Site (C.cellNum i) → Mat} {F V : Data G C.toScales}
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
      Vn b.1 b.2 = V n b.1 b.2)
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
      expU (Complex.I • B i b) * V₀ i b.1 b.2 = V i b.1 b.2)
    (hF : ∀ i (hi : i ≤ C.k), i ≤ P.oldOrder n → ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → F i b.1 b.2 = V i b.1 b.2) :
    hX.lastStageData hL 𝔫 Vn V₀ B F.toComplex =
      (hX.supportStageData hL 𝔫 P.depth V).toComplex := by
  funext i μ y
  rw [supportStageData, Data.toComplex_piecewise, lastStageData]
  by_cases hi : i ≤ C.k
  swap
  · exact (congrFun₂ (LayerValues.piecewise_apply_of_not_le hi) μ y).trans
      (congrFun₂ (LayerValues.piecewise_apply_of_not_le hi) μ y).symm
  by_cases hb : (μ, y) ∈ hX.stageDataBonds hL 𝔫 P.depth i hi
  swap
  · rw [ComplexData.piecewise_apply_of_notMem hi hb, ComplexData.piecewise_apply_of_notMem hi hb]
    rfl
  rw [ComplexData.piecewise_apply_of_mem hi hb, ComplexData.piecewise_apply_of_mem hi hb,
    Data.toComplex_apply]
  obtain ⟨hl, hbX⟩ := mem_inter.1 hb
  have hin := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hl
  by_cases hB₀ : (μ, y) ∈ hX.boxBonds hL i hi
  · rw [ComplexData.piecewise_apply_of_mem hi hB₀,
      hX.stageLocalData_of_mem hL 𝔫 hi ((hX.mem_boxBonds hL).1 hB₀).1]
    exact hB i hi _ hB₀
  rw [ComplexData.piecewise_apply_of_notMem hi hB₀]
  by_cases hW : (μ, y) ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
  · obtain ⟨hs, hih, hlℓ⟩ := hX.mem_layerBonds_of_mem_stageDataBonds hL 𝔫 hb hW
    rw [ComplexData.piecewise_apply_of_mem hi hW, hX.stageLocalData_of_mem hL 𝔫 hi hs,
      Data.toComplex_apply]
    exact congrArg _ (hF i hi hih _ hlℓ hW)
  rw [ComplexData.piecewise_apply_of_notMem hi hW]
  -- a bond with an end in `Λ_X` is one of the two kinds before
  have hend := not_or.1 (mt Scales.mem_bondsMeeting.2
    (hX.notMem_bondsMeeting_treatedBox_of_mem_stageDataBonds hL 𝔫 hb hB₀ hW))
  -- the data `M^i(Q^{s*}_n V)` read `V` on the bonds in `X` with no end in `Λ_X`
  have hread : C.complexStraightData n ℓ.ord_le Vn i μ y =
      C.complexStraightData n ℓ.ord_le (V n).toConfig i μ y := by
    obtain h | ⟨b', hb', h⟩ :=
      hX.complexStraightData_eq_one_or_of_mem_stageDataBonds hL 𝔫 hb hB₀ hW
    · exact (h _).trans (h _).symm
    · exact (h _).trans ((hVn b' hb').trans (h (V n).toConfig).symm)
  refine (hread.trans
    (congrFun₂ (toComplex_cubeData_apply 𝔫.cubeTest.hr C ℓ.ord_le (V n) hin) μ y).symm).trans
      (congrArg (Subtype.val : G.carrier → Matˣ) ?_)
  by_cases hs : (μ, y) ∈ (hX.stageSeq hL P.depth).layerBonds i hi
  · -- a bond of `𝐁^{(N)}` in `X` with no end in `Λ_X` is one of the layer `n`
    obtain rfl : i = n := by
      by_contra hne
      refine hend.1 (boxShell_zero ℓ P X ▸ hX.boxShell_subset_of_le (Nat.zero_le 1) ?_)
      exact hX.centre_mem_boxShell_one_of_mem_layerBonds hL hs hbX (by omega)
        (Sym2.mem_mk_left _ _)
    rw [hX.stageLocalData_of_mem hL 𝔫 hi hs, cubeData_self]
  · rw [hX.stageLocalData_of_notMem hL 𝔫 hi hs]

/-- **The case `m = N` of `lem:label-data-background`, with the field `B'` of `def:label-data`(i)**
(Core): for any reference field `V₀` at which `B' = (1/i) log(V V₀⁻¹)` is defined on `𝐁_0`,
`‖V V₀⁻¹ - 1‖ < 1`, the data `𝖵^{(N)}_X` are those of `U^{(N)}_{n,X}`, as `e^{iB'} V₀ = V`. -/
theorem lastStageData_bondRows_eq_toComplex {Vn : Config N (C.cellNum n)}
    {V₀ : ComplexData N C.toScales} {F V : Data G C.toScales}
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
      Vn b.1 b.2 = V n b.1 b.2)
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
      ‖(((V i b.1 b.2 : Matˣ) * (V₀ i b.1 b.2)⁻¹ : Matˣ) : Mat) - 1‖ < 1)
    (hF : ∀ i (hi : i ≤ C.k), i ≤ P.oldOrder n → ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → F i b.1 b.2 = V i b.1 b.2) :
    hX.lastStageData hL 𝔫 Vn V₀ (V.toComplex.bondRows V₀) F.toComplex =
      (hX.supportStageData hL 𝔫 P.depth V).toComplex :=
  hX.lastStageData_eq_toComplex hL 𝔫 hVn
    (fun i hi b hb ↦ expU_I_smul_bondRows_mul (hB i hi b hb)) hF

end Data

end Label.IsSmallOld

end WilsonLoop

end CoreLean
