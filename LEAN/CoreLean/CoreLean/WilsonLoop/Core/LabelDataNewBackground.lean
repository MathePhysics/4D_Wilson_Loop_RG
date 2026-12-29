module

public import CoreLean.WilsonLoop.Core.BoxFieldLocality
public import CoreLean.WilsonLoop.Core.BoxPairCentreExists
public import CoreLean.WilsonLoop.Core.BoxPairLocality
public import CoreLean.WilsonLoop.Core.BoxTreeGauge
public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair
public import CoreLean.WilsonLoop.Core.LabelDataLastStage
public import CoreLean.WilsonLoop.Core.OperationFactorsSupport

/-!
# The data of the label at the new background

`lem:label-data-background` of the Core.  At a pair with the configuration `𝐔`, `def:label-data`
builds the data `𝖵^{(m)}_X[𝐔]` of the stages of a small and old component `X` from the averages
`M^n(𝐔)`, the field `B'` of the box, the coordinates `B_j` of the stages and the field `F` of the
label.  At the new background `U_n`, and where the factor `Π^Θ_X` of the operation does not vanish,
they are the data of the configurations `U^{(m)}_{n,X}`.

`Core/LabelDataBackground.lean` proves this from the case `m = N`, for the recursion with values in
`G`, and `Core/LabelDataLastStage.lean` proves that case for every reference field at which `B'` is
defined.  This file joins them, and passes to the recursion for complex data
(`Label.IsSmallOld.pairLabelData`), which agrees with the one with values in `G` at small data
(`Label.IsSmallOld.exists_pairLabelData_eq`).  It also shows that `B'` is defined, and smaller than
`δ'_n`, for the reference field `V_0[U_n]` of the box at a pair (`def:box-pair`), in the gauge of
the box.

## Main definitions

* `CoreLean.WilsonLoop.Label.boxPairReferenceAt`: the reference field `V_0[𝐔]` of the box of `X`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.LabelDataHyp`: the hypotheses of the lemma on the fields.
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsLabelDataCentre`: the real pair as its own centre.
* `CoreLean.WilsonLoop.Label.IsSmallOld.RecoversStages`: the conclusion of the lemma.
* `CoreLean.WilsonLoop.MinimiserConstants.IsLabelPairConstant`: a number for which the data at a
  real pair are those with values in `G`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxMinimiserAt_congr_of_outerBonds`: the background `U^r_0`
  of the box reads the field on the bonds in `X` with no end in `Λ_X` only;
  `boxBackgroundAt_congr_of_outerBonds`: so does `V^r_Λ`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.norm_bondRows_boxPairReferenceAt_lt`: `B'` is defined and
  `‖B'‖ < δ'_n` in the gauge of the box.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_isLabelPairConstant`: the numbers exist, together
  with the property of `eq:preparatory-field`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageFieldConstant.exists_labelData_newBackground`: the
  lemma.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageFieldConstant.recoversStages`: the lemma for the
  data of a centre of the recursion.
* `CoreLean.WilsonLoop.MinimiserConstants.IsLabelPairConstant.pairLabelConfig_newBackground`: the
  configurations `c^{(m)}_X[U_n]` at the pair are those with values in `G`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsLabelPairConstant.pairLabelData_newBackground`: its last
  statement for `𝖵^{(0)}_X[U_n]`.

## Implementation notes

* **`B'` and the gauge of the box.**  Of the reference field the lemma needs only that
  `B' = (1/i) log(V^{(N)} V_0⁻¹)` of `def:box-fluctuation`(i) is defined on `𝐁_0`,
  `‖V^{(N)} V_0⁻¹ - 1‖ < 1`.  This is weaker than the gauge of `def:box-fluctuation`(iv),
  `V^{(N)} = V_0` on the tree `T^r_0`, and is given by it where `Π^Θ_X ≠ 0`
  (`norm_bondRows_boxPairReferenceAt_lt`).  It is not a consequence of `Π^Θ_X ≠ 0` alone: the test
  `χ'`, which bounds `B'`, is evaluated in this gauge, and says nothing about `B'` in another one.
  The Core takes the fields of a term in this gauge (the proofs of `prop:last-tests` and
  `prop:chain-regular`), which is no restriction, since every field with `Π^Θ_X ≠ 0` reaches it by
  a transformation which does not change `Π^Θ_X` (`exists_gauge_labelData_newBackground` in
  `Core/LabelDataGauge.lean`).

## References

* Core, `lem:label-data-background`, `def:label-data`, `def:box-fluctuation`, `def:box-pair`,
  `def:r-operation`(i), `def:preparatory-tests`(i), (iii), (v), `eq:operation-factors`,
  `lem:logarithm`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The reference field `V_0[𝐔]` of the box of `X` at a pair** (Core, `def:box-pair`(iv)), as a
function of the averages `Vn = M^n(𝐔)`: `CubeTestParams.boxPairReference` for the regions
`X ⊃ Λ_X`, the isometry `r` the signed permutation `R` of the axes, and the number `s` of the
critical set. -/
abbrev Label.boxPairReferenceAt [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
    (z : BoxPairCentre C n G) (Vn : Config N (C.cellNum n)) : ComplexData N C.toScales :=
  𝔫.cubeTest.boxPairReference 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z Vn

/-- A field which is `V` on the bonds in `X` with no end in `Λ_X` agrees on the bonds in `X` with a
field which is `V` on all the bonds with no end in `Λ_X`. -/
theorem Label.exists_mem_extensions_eqOnBondsIn {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {V V' : GField G (C.cellNum n)}
    (h : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), V' b.1 b.2 = V b.1 b.2) :
    ∃ W ∈ GField.extensions (ℓ.treatedBoxBonds P X) V, EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites X)) V' W := by
  refine ⟨_, GField.glue_mem_extensions (C.bondsMeeting n ℓ.ord_le
    (ℓ.treatedBox P.toOperationParams X)) (GField.restrict _ V') V, fun b hb ↦ ?_⟩
  by_cases hbΛ : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)
  · exact (GField.glue_of_mem (v := GField.restrict _ V') hbΛ).symm
  · refine (h b (mem_sdiff.2 ⟨Scales.mem_bondsWithin.2 ?_, hbΛ⟩)).trans
      (GField.glue_of_notMem hbΛ).symm
    exact (mem_bondsIn.1 hb).imp CubeGrid.mem_pointsIn.1 CubeGrid.mem_pointsIn.1

namespace Label.IsSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ} {z : BoxPairCentre C n G}

include hX in
omit [NeZero N] in
/-- **The background `U^r_0` of the box reads the field on the bonds in `X` with no end in `Λ_X`
only** (Core, `def:box-background`(iii) with `sec:free-data`), where it is defined. -/
theorem boxMinimiserAt_congr_of_outerBonds {V V' : GField G (C.cellNum n)}
    (hV : ℓ.IsBoxDefinedAt P X 𝔫 R s V)
    (h : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), V' b.1 b.2 = V b.1 b.2) :
    ℓ.boxMinimiserAt P X 𝔫 R s V' = ℓ.boxMinimiserAt P X 𝔫 R s V := by
  obtain ⟨W, hW, hV'⟩ := exists_mem_extensions_eqOnBondsIn h
  exact ((hX.isFreeLocal 𝔫.cubeTest 𝔫.𝔱).boxMinimiser_congr
    hX.treatedBoxBonds_subset_bondsWithin hV').trans
      (CubeTestParams.boxMinimiser_eq_of_mem_extensions hV.1 hW)

include hX in
omit [NeZero N] in
/-- **The background `V^r_Λ` of the box reads the field on the bonds in `X` with no end in `Λ_X`
only** (Core, `def:box-background`(iii)), on the bonds with an end in `Λ_X` and where it is
defined. -/
theorem boxBackgroundAt_congr_of_outerBonds {V V' : GField G (C.cellNum n)}
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    (h : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), V' b.1 b.2 = V b.1 b.2)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ℓ.treatedBoxBonds P X) :
    ℓ.boxBackgroundAt P X 𝔫 R s V' b.1 b.2 = ℓ.boxBackgroundAt P X 𝔫 R s V b.1 b.2 := by
  obtain ⟨W, hW, hV'⟩ := exists_mem_extensions_eqOnBondsIn h
  exact ((hX.isFreeLocal 𝔫.cubeTest 𝔫.𝔱).boxBackground_congr
    hX.treatedBoxBonds_subset_bondsWithin hV' hb).trans
      (congrFun₂ (CubeTestParams.boxBackground_eq_of_mem_extensions hV hW) b.1 b.2)

/-- **The reference field `V_0[𝐔]` of the box of `X` reads `M^n(𝐔)` on the bonds of `T^{(n)}` in `X`
with no end in `Λ_X` only** (Core, `def:box-pair`(iv)), on the tree `T^r_0` and on `𝐁_0`. -/
theorem boxPairReferenceAt_apply_congr {Vn Vn' : Config N (C.cellNum n)}
    (h : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn b.1 b.2 = Vn' b.1 b.2)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi) :
    ℓ.boxPairReferenceAt P X 𝔫 R s z Vn i b.1 b.2 =
      ℓ.boxPairReferenceAt P X 𝔫 R s z Vn' i b.1 b.2 :=
  CubeTestParams.boxPairReference_apply_congr
    ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)) h
    (hX.le_and_mem_bondsWithin_of_mem hL hb).2

variable {B₃ : ℝ} {W : Data G C.toScales} {Vn : Config N (C.cellNum n)}

/-- **In the gauge of the box, the field `B'` of `def:label-data` is defined and smaller than
`δ'_n`** (Core, `def:box-fluctuation`(i), (iv)): let `V_0[U_n]` be the reference field of the box of
`X` at a pair, for a centre whose outer field is `V_n`, and let `W = V^{(N)}` be data with values in
`G` for which

* `M^n(U_n) = V_n` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X` (`hVn`),
* the factor `φ_Λ` of the box does not vanish,
* `W = V_0[U_n]` on the bonds of the tree `T^r_0`, the gauge of `def:box-fluctuation`(iv) (`hT`).

Then on `𝐁_0` the logarithm in `B' = (1/i) log(W V_0[U_n]⁻¹)` is that of the series about `1`, and
`‖B'‖ < δ'_n`. -/
theorem norm_bondRows_boxPairReferenceAt_lt (H : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃)
    (hG : 𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z)
    (hz : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), z.outer b.1 b.2 = W n b.1 b.2)
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn b.1 b.2 = W n b.1 b.2)
    (hφ : hX.boxFactor hL 𝔫 R s W ≠ 0)
    (hT : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
      W i b.1 b.2 = ℓ.boxPairReferenceAt P X 𝔫 R s z Vn i b.1 b.2)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.boxBonds hL i hi) :
    ‖(((W i b.1 b.2 : Matˣ) * (ℓ.boxPairReferenceAt P X 𝔫 R s z Vn i b.1 b.2)⁻¹ : Matˣ) : Mat) -
        1‖ < 1 ∧
      ‖W.toComplex.bondRows (ℓ.boxPairReferenceAt P X 𝔫 R s z Vn) i b‖ < P.δ' n := by
  obtain ⟨u, hu, -, hu'⟩ := hX.exists_boxPairReference_eq_averages hL H fun x _ ↦ hG x
  have hdef := isBoxDefinedAt_of_boxFactor_ne_zero hφ
  have hUr := hX.boxMinimiserAt_congr_of_outerBonds hdef hz
  rw [hUr] at hu'
  set W₀ : Data G C.toScales := Data.averages 𝔫.cubeTest.hr
    (((ℓ.boxMinimiserAt P X 𝔫 R s (W n)).extend 1).gauge u) with hW₀
  -- `V_0[U_n]` is the reference data `V_0` on `𝐁_0` and `T^r_0`
  have hV₀ (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i))
      (hb : b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi) :
      ℓ.boxPairReferenceAt P X 𝔫 R s z Vn i b.1 b.2 = W₀ i b.1 b.2 :=
    (hX.boxPairReferenceAt_apply_congr hL
      (fun c hc ↦ (hVn c hc).trans (congrArg _ (hz c hc)).symm) hb).trans (hu' i hi b hb)
  -- the data are in the gauge of the box
  have hgauge : ℓ.boxGaugedData P.toOperationParams X R W₀ W = W :=
    hX.boxGaugedData_eq_self hL fun i hi b hb ↦
      Subtype.ext ((hT i hi b hb).trans (hV₀ i hi b (.inl hb)))
  have htest := (hX.boxFluctuationTest_eq_one_iff hL).1
    ((hX.boxFluctuationTest_boxReferenceData_gauge hL 𝔫 R s (W n) W hu).trans
      (boxFluctuationTest_eq_one_of_boxFactor_ne_zero hφ))
  simp only [IsBoxBondSmall, boxFluctuation, ← hW₀, hgauge] at htest
  obtain ⟨hdev, hlog⟩ := htest i hi b hb
  rw [ComplexData.bondRows_toComplex (hV₀ i hi b (.inr hb)), hV₀ i hi b (.inr hb)]
  rw [bondDeviation_eq_ofReal, ENNReal.ofReal_lt_one] at hdev
  exact ⟨hdev, hlog⟩

variable (𝔫) in
omit [NeZero N] [CompactSpace G.carrier] in
/-- **The layers of `𝒮^X_0` are those of the label on `X^{∼-1}`** (Core, the last sentence of the
proof of `lem:label-data-background`): a bond of a layer of the label with both ends in `X^{∼-1}` is
a bond of the same layer of the sequence localised to `X`, whose domains contain `X^{∼-1}`
(`componentInterior_subset_minimalDomain`). -/
theorem mem_layerBonds_stageLocalSeq_zero {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) :
    b ∈ (hX.stageLocalSeq hL 𝔫 0).layerBonds i hi := by
  rw [DomainSeq.mem_layerBonds] at hb ⊢
  simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω, stageΩ_zero, mem_inter]
  have hin : i ≤ n := by
    by_contra h
    have h0 : ℓ.toDomainSeq.Ω i = ∅ := ℓ.Ω_of_lt i (not_le.1 h)
    simp [h0] at hb
  have hcell (x : Site C.size) (hx : x ∈ ℓ.componentInterior X) :
      x ∈ minimalΩ C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
        ((C.pi n ℓ.ord_le).unionSites X) n i := by
    rw [minimalΩ_of_le hin]
    exact componentInterior_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le hin hx
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbX
  exact ⟨hb.1.imp (⟨·, hcell _ h₁⟩) (⟨·, hcell _ h₂⟩), fun h ↦ hb.2.1 h.1, fun h ↦ hb.2.2 h.1⟩

/-! ### The hypotheses and the conclusion of the lemma -/

/-- **The hypotheses of `lem:label-data-background` on the fields in a component** `X` (Core), for
the field `V` of the label, the field `F` of `def:label-data`(i), the fields `A` of the operations
and the reference field `V₀`, in the Core `V_0[U_n]`: with `V^{(N)}` the data of the last stage at
`V`,

* `Π^Θ_X ≠ 0`;
* the field `B' = (1/i) log(V^{(N)} V₀⁻¹)` is defined on `𝐁_0`;
* `F` is the field of the label on the bonds with an end in `W_h^{∼1}`.

The second is weaker than the gauge of `def:box-fluctuation`(iv) for `V^{(N)}`, and follows from it
where `Π^Θ_X ≠ 0` (`norm_bondRows_boxPairReferenceAt_lt`).  In another gauge it can fail. -/
structure LabelDataHyp (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V F : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j))
    (V₀ : ComplexData N C.toScales) : Prop where
  /-- `Π^Θ_X ≠ 0`. -/
  operationGaugeProduct_ne_zero : hX.operationGaugeProduct hL 𝔫 R s V A ≠ 0
  /-- The logarithm in `B'` is that of the series about `1`. -/
  norm_sub_one_lt : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
    ‖(((ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth i b.1 b.2 : Matˣ) *
      (V₀ i b.1 b.2)⁻¹ : Matˣ) : Mat) - 1‖ < 1
  /-- `F = V` on the bonds of the layers of the label with an end in `W_h^{∼1}`. -/
  oldField_eq : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
    b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → F i b.1 b.2 = V i b.1 b.2

/-- **`Z` is the centre of the recursion of `def:label-data` at a real pair** (Core): the pair is
its own centre.  With `Vn = M^n(U_n)`, the reference field `V₀` and `B' = (1/i) log(V^{(N)} V₀⁻¹)`,
its data are `𝖵^{(N)}_X[U_n]`, its coordinates the `g_jB_j` at the field `V` of the label, and it
consists of bases of the background field. -/
structure IsLabelDataCentre (𝔫 : StageNumbers C G) (V F : Data G C.toScales)
    (Vn : Config N (C.cellNum n)) (V₀ : ComplexData N C.toScales)
    (Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) : Prop where
  /-- The centre consists of bases of the background field (`def:label-data`(ii)). -/
  isBackgroundCentre : hX.IsBackgroundCentre hL 𝔫 Z
  /-- The data of the centre are `𝖵^{(N)}_X[U_n]` (`def:label-data`(i)). -/
  data_eq : Z.data.toComplex = hX.lastStageData hL 𝔫 Vn V₀
    ((ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth).toComplex.bondRows V₀)
      F.toComplex
  /-- The coordinates of the centre are the `g_jB_j` at `V`. -/
  coord_eq : Z.coord = hX.labelCoordinates hL 𝔫 V

/-- **The recursion of `def:label-data` from the data `W` of the last stage gives the data and the
configurations of the stages at `V`** (Core, the conclusion of `lem:label-data-background`), with
the coordinates `g_jB_j` at `V`. -/
structure RecoversStages (𝔫 : StageNumbers C G) (V W : Data G C.toScales) : Prop where
  /-- `𝖵^{(m)}_X` is the data of `U^{(m)}_{n,X}` on the bonds of the layers of `𝒮^X_m` in `X`. -/
  data_eqOnLayers : ∀ m, P.oldOrder n + m ≤ n →
    (hX.realLabelData hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) m).EqOnLayers
      (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
      (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m))
  /-- `c^{(m)}_X = U^{(m)}_{n,X}`. -/
  config_eq : ∀ m, P.oldOrder n + m ≤ n →
    hX.realLabelConfig hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) m =
      hX.stageMinimiser hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)
  /-- `𝖵^{(0)}_X` is `V` on the bonds of the layers of the label with both ends in `X^{∼-1}`. -/
  data_zero_eq : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
    b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
      hX.realLabelData hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) 0 i b.1 b.2 = V i b.1 b.2

omit [NeZero N] in
/-- **The coordinates `g_jB_j` are at most `4 δ'_j`** (Core, `def:preparatory-tests`(iii), (v),
`lem:logarithm`(ii)), where `χ'_j ≠ 0`, for `δ'_j ≤ a_8/(5π)`.  Where `Π^Θ_X ≠ 0` they are smaller
than `δ'_j`, by the test `χ'^{(j)}` (`norm_lieForm_labelCoordinates_lt_δ'`). -/
theorem norm_lieForm_labelCoordinates_le {hX : ℓ.IsSmallOld P.toOperationParams X}
    {hL : 28 ≤ C.L} (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4) (V : Data G C.toScales) {m : ℕ}
    (hm : P.oldOrder n + m < n)
    (hδ : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (h : hX.stageDeviationTest hL 𝔫 m hm
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0) :
    ‖(hX.labelCoordinates hL 𝔫 V).toForms m hm‖ ≤ 4 * P.δ' (P.oldOrder n + m) :=
  (norm_lieForm_stageScaledCoordinate_le_δ' hκ hκ' hδ h).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (P.δ'_pos _).le)

end Label.IsSmallOld

namespace Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The recursion leaves the real data at a bond which belongs to no `𝖻(D_j)`** (Core,
`def:label-data`(iii)): if a bond is in none of the sets `𝖻(D_j)`, `j ≥ h + m`, the datum of the
stage `m` there is that of the last stage. -/
theorem realLabelData_apply_of_forall_notMem (W : Data G C.toScales)
    (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG) (m : ℕ) {i : ℕ}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : ∀ m' (hm' : P.oldOrder n + m' < n) (e : i = P.oldOrder n + m'),
      (b.1, b.2.cast (congrArg C.cellNum e)) ∉
        ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m') hm') :
    hX.realLabelData hL 𝔫 W B m i b.1 b.2 = W i b.1 b.2 := by
  by_cases hm : P.oldOrder n + m < n
  · rw [hX.realLabelData_of_lt hL 𝔫 hm, realStageStep]
    refine Eq.trans ?_ (realLabelData_apply_of_forall_notMem W B (m + 1) hb)
    rcases eq_or_ne i (P.oldOrder n + m) with rfl | hij
    · refine stageFieldData_apply_of_notMem fun hmem ↦ ?_
      rw [hX.fine_stageCoordinateSets] at hmem
      exact hb m hm rfl ((mem_map' _).1 hmem)
    · exact congrFun₂ (stageFieldData_of_ne hij) _ _
  · rw [hX.realLabelData_of_not_lt hL 𝔫 hm]
termination_by n - m
decreasing_by omega

end Label.IsSmallOld

open Label Label.IsSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-! ### The numbers -/

variable (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) in
/-- **`c` is a number for the data of the label at a real pair** for the numbers `K` of
`thm:minimiser` (Core, `def:label-data`): `c ≤ a_8/(5π)`, and at a centre of bases of the background
field whose data are regular with the constant `c` at the stages and whose coordinates are at most
`4c`, the data `𝖵^{(m)}_X` of the recursion for complex data are those with values in `G`.  Such
numbers exist (`MinimiserConstants.exists_isLabelPairConstant`). -/
structure MinimiserConstants.IsLabelPairConstant (c : ℝ) : Prop where
  /-- The coordinates of `lem:stage-coordinates` are defined for `δ'_j ≤ c`. -/
  le_radius : c ≤ fluctCoordRadius r L / (5 * Real.pi)
  /-- The data at the centre are those with values in `G`. -/
  pairLabelData_eq : ∀ {eMc : ℕ} {C : CubeSystem} (𝔫 : StageNumbers C G),
    𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsBackgroundCentre hL 𝔫 Z →
    (∀ m, P.oldOrder n + m < n → IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1))
      (ℓ.componentSupport X) (hX.realLabelData hL 𝔫 Z.data Z.coord (m + 1)) c) →
    (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ 4 * c) → ∀ m,
      hX.pairLabelData hL 𝔫 Z Z.data.toComplex Z.coord.toForms m =
        (hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex

/-- A smaller number is a number for the data of the label at a real pair as well. -/
theorem MinimiserConstants.IsLabelPairConstant.mono {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {c c' : ℝ} (h : K.IsLabelPairConstant hr hG c)
    (hc : c' ≤ c) : K.IsLabelPairConstant hr hG c' where
  le_radius := hc.trans h.le_radius
  pairLabelData_eq 𝔫 hS _ _ _ _ hX hL _ hZ hreg hB :=
    h.pairLabelData_eq 𝔫 hS hX hL hZ (fun m hm ↦ (hreg m hm).mono hc)
      fun m hm ↦ (hB m hm).trans (by linarith)

variable (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) in
/-- **There is a number for the data of the label at the new background** (Core,
`lem:label-data-background`), for a connected `G`: it has the property of `eq:preparatory-field` and
that of the data at a real pair. -/
theorem MinimiserConstants.exists_isLabelPairConstant [ConnectedSpace G.carrier] (hL0 : 0 < L) :
    ∃ c > (0 : ℝ), K.IsStageFieldConstant hr hG c ∧ K.IsLabelPairConstant hr hG c := by
  obtain ⟨c₁, hc₁, h₁⟩ := K.exists_isStageFieldConstant hr hG
  obtain ⟨c₂, hc₂, h₂⟩ := exists_pairLabelData_eq K hr hG
  have ha := fluctCoordRadius_pos hr.pos hL0
  refine ⟨min c₁ (min (c₂ / 4) (fluctCoordRadius r L / (5 * Real.pi))), by positivity,
    h₁.mono (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    fun 𝔫 hS _ _ _ _ hX hL _ hZ hreg hB m ↦ ?_⟩
  have hc := (min_le_right c₁ _).trans (min_le_left (c₂ / 4) (fluctCoordRadius r L / (5 * Real.pi)))
  exact (h₂ 𝔫 hS hX hL hZ (fun m hm ↦ (hreg m hm).mono (hc.trans (by linarith)))
    (fun m hm ↦ (hB m hm).trans (by linarith)) m).1

/-! ### The lemma -/

namespace MinimiserConstants

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ}
  {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  {R : SignedPerm (Fin 4)} {s : ℝ} {Vn : Config N (C.cellNum n)} {V F : Data G C.toScales}
  {A : (j : ℕ) → Form1 N (C.cellNum j)} {V₀ : ComplexData N C.toScales}

/-- **The data of the label at the new background** (Core, `lem:label-data-background`).  Let `X` be
a small and old component of a label, `V` its field and `V^{(m)}` the data of the stages at `V`.  In
the Core `Vn = M^n(U_n)` are the averages of the new background and `V₀ = V_0[U_n]` is the reference
field of the box of `X` at its pair, `Label.boxPairReferenceAt`.  Let `Vn = V^{(N)}` on the bonds of
`T^{(n)}` in `X` with no end in `Λ_X`, and let the hypotheses `LabelDataHyp` hold, `Π^Θ_X ≠ 0` among
them.

Then the data `𝖵^{(N)}_X`, formed with `Vn`, `V₀`, `B' = (1/i) log(V^{(N)} V₀⁻¹)` and `F`, have
values in `G`, and with the coordinates `g_j B_j` at `V`, for every `m`, `𝖵^{(m)}_X` is the data of
`U^{(m)}_{n,X}` on the bonds of the layers of `𝒮^X_m` in `X`, `c^{(m)}_X = U^{(m)}_{n,X}`, and
`𝖵^{(0)}_X` is `V` on the bonds of the layers of the label with both ends in `X^{∼-1}`
(`RecoversStages`).

The number `c` is one of `eq:preparatory-field`.  The proof uses of `V₀` only `e^{iB'} V₀ = V^{(N)}`
on `𝐁_0`, so the statement is for any complex reference field. -/
theorem IsStageFieldConstant.exists_labelData_newBackground (hc : K.IsStageFieldConstant hr hG c)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (hκ : 0 < 𝔫.κs)
    (hκ' : 𝔫.κs ≤ 1 / 4) (hP : 2 * P.aStar ≤ c) (hδ : ∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c)
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        Vn b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2)
    (H : hX.LabelDataHyp hL 𝔫 R s V F A V₀) :
    ∃ W : Data G C.toScales,
      W.toComplex = hX.lastStageData hL 𝔫 Vn V₀
        ((ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth).toComplex.bondRows V₀)
          F.toComplex ∧
      hX.RecoversStages hL 𝔫 V W := by
  have hN := hX.isActive.depth_lt.le
  have hdata := hX.lastStageData_bondRows_eq_toComplex hL 𝔫 (F := F) hVn H.norm_sub_one_lt
    fun i hi hih b hb hbW ↦ by
      rw [stageData_apply_of_le_oldOrder _ _ hih]
      exact H.oldField_eq i hi b hb hbW
  have hW (m : ℕ) (hm : P.oldOrder n + m = n) :
      (hX.supportStageData hL 𝔫 P.depth
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth)).EqOnLayers
          (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
          (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) := by
    obtain rfl : m = P.depth := by unfold OperationParams.oldOrder at hm; omega
    exact hX.supportStageData_eqOnLayers hL 𝔫 P.depth _
  have hΘ := H.operationGaugeProduct_ne_zero
  have h₁ (m : ℕ) (hm : P.oldOrder n + m < n) :=
    stageFactor_ne_zero_of_operationProduct_ne_zero hΘ hm
  have h₂ (m : ℕ) (hm : P.oldOrder n + m < n) :=
    stageDeviationTest_ne_zero_of_operationGaugeProduct_ne_zero hΘ hm
  have key (m : ℕ) (hm : P.oldOrder n + m ≤ n) :=
    hc.realLabelData_eqOnLayers hS h𝔱 hκ hκ' hX hL V hP hδ h₁ h₂ hW hm
  refine ⟨_, hdata.symm, key, fun m hm ↦
    hc.realLabelConfig_eq hS h𝔱 hκ hκ' hX hL V hP hδ h₁ h₂ hW hm, fun i hi b hb hbX ↦ ?_⟩
  have hbX' := Scales.bondsWithin_mono (componentInterior_subset X) hbX
  by_cases hbP : b ∈ C.bondsWithin i hi ℓ.supportPlus
  swap
  · -- a bond off `W⁺` is one of the layer zero, which no stage changes
    have hbΩ := (DomainSeq.mem_layerBonds _).1 hb
    obtain rfl : i = 0 := by
      by_contra h0
      have hsub := ℓ.hasCollar_supportPlus.bondCells_subset C.two_mul_L_le_mul_pow_eM hi
        (Nat.pos_of_ne_zero h0) le_rfl (Scales.mem_bondsMeeting.2 hbΩ.1)
      exact hbP (Scales.mem_bondsWithin.2 ⟨hsub (C.centre_mem_bondCells_left hi b),
        hsub (C.centre_mem_bondCells_right hi b)⟩)
    have hΩ : (hX.stageLocalSeq hL 𝔫 P.depth).Ω 1 ⊆ ℓ.Ω 1 := fun x hx ↦
      (hX.stageΩ_one P.depth).subset (DomainSeq.localisedSeq_Ω_subset 1 hx)
    have hb₀ : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds 0 hi :=
      (DomainSeq.mem_layerBonds_zero _).2 ⟨fun h ↦ hbΩ.2.1 (hΩ h), fun h ↦ hbΩ.2.2 (hΩ h)⟩
    rw [hX.realLabelData_apply_of_forall_notMem hL 𝔫 _ _ 0 fun m' _ e ↦
      absurd e (by have := hX.isActive.one_le_oldOrder; omega)]
    refine (Data.piecewise_apply_of_mem hi (mem_inter.2 ⟨hb₀, hbX'⟩)).trans
      ((hX.stageLocalData_of_mem hL 𝔫 hi ?_).trans
        (congrFun₂ (stageData_apply_of_le_oldOrder _ _ (Nat.zero_le _)) _ _))
    exact (DomainSeq.mem_layerBonds_zero _).2 ⟨fun h ↦ hbΩ.2.1 ((hX.stageΩ_one P.depth).subset h),
      fun h ↦ hbΩ.2.2 ((hX.stageΩ_one P.depth).subset h)⟩
  obtain ⟨hb₁, hb₂⟩ := mem_bondsWithin_componentSupport.1 ⟨hbX', hbP⟩
  refine ((key 0 (P.oldOrder_le n)).layer i hi b
    (hX.mem_layerBonds_stageLocalSeq_zero hL 𝔫 hb hbX) hb₁ hb₂).trans ?_
  refine (hX.stageLocalData_of_mem hL 𝔫 hi ?_).trans (by rw [stageData_zero])
  rw [DomainSeq.mem_layerBonds] at hb ⊢
  simp only [stageSeq_Ω, stageΩ_zero]
  exact hb

/-- **At a centre of the recursion of `def:label-data` the recursion gives the data of the stages**
(Core, `lem:label-data-background`), under the hypotheses of `exists_labelData_newBackground`: the
data of the centre are those of the last stage. -/
theorem IsStageFieldConstant.recoversStages (hc : K.IsStageFieldConstant hr hG c)
    (hO : K.IsStageSetting hr hG eMc c 𝔫 P n)
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        Vn b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2)
    (H : hX.LabelDataHyp hL 𝔫 R s V F A V₀)
    {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
    (hZ : hX.IsLabelDataCentre hL 𝔫 V F Vn V₀ Z) : hX.RecoversStages hL 𝔫 V Z.data := by
  obtain ⟨W, hW, h⟩ := hc.exists_labelData_newBackground hX hL hO.minimiserSetting
    hO.usesMeanTransports hO.κs_pos hO.κs_le hO.two_mul_aStar_le (fun j hj hjn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact hO.δ'_le hjn) hVn H
  rwa [Data.toComplex_injective (hZ.data_eq.trans hW.symm)]

/-- **At the centre of the new background the recursion of `def:label-data` for complex data is the
one with values in `G`** (Core, `lem:label-data-background`), at every stage: the data are regular
with the constant `2a_⋆` at the stages, as `φ_m ≠ 0`, and the coordinates are at most `4 δ'_j`, as
`χ'_j ≠ 0`. -/
theorem IsLabelPairConstant.pairLabelData_eq_of_recoversStages (hp : K.IsLabelPairConstant hr hG c)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4)
    (hP : 2 * P.aStar ≤ c) (hδ : ∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c)
    (hΘ : hX.operationGaugeProduct hL 𝔫 R s V A ≠ 0)
    {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
    (hZ : hX.IsLabelDataCentre hL 𝔫 V F Vn V₀ Z) (hstage : hX.RecoversStages hL 𝔫 V Z.data)
    (m : ℕ) : hX.pairLabelData hL 𝔫 Z Z.data.toComplex Z.coord.toForms m =
      (hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex := by
  have hδ' (m : ℕ) (hm : P.oldOrder n + m < n) : P.δ' (P.oldOrder n + m) ≤ c :=
    hδ _ (Nat.le_add_right _ _) hm
  refine hp.pairLabelData_eq 𝔫 hS hX hL hZ.isBackgroundCentre (fun m hm ↦ ?_) (fun m hm ↦ ?_) m
  · have H' := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
    rw [hZ.coord_eq, (hstage.data_eqOnLayers (m + 1) hm).isRegularData_iff H'.two_mul_L_le
      H'.hasCollar]
    exact (isRegularData_stageData_succ_of_stageFactor_ne_zero
      (stageFactor_ne_zero_of_operationProduct_ne_zero hΘ hm)).mono hP
  · rw [hZ.coord_eq]
    refine (norm_lieForm_labelCoordinates_le hκ hκ' V hm ?_
      (stageDeviationTest_ne_zero_of_operationGaugeProduct_ne_zero hΘ hm)).trans
        (mul_le_mul_of_nonneg_left (hδ' m hm) (by norm_num))
    obtain rfl := hS.L_eq
    obtain rfl := hS.r_eq
    exact (hδ' m hm).trans hp.le_radius

/-- **The configurations `c^{(m)}_X[U_n]` of the label at the pair of the new background** (Core,
`def:label-data`(ii), `lem:label-data-background`) are the fields of the centre, which continue the
configurations with values in `G` (`IsBackgroundCentre.restrict_field`). -/
theorem IsLabelPairConstant.pairLabelConfig_newBackground (hp : K.IsLabelPairConstant hr hG c)
    (hc : K.IsStageFieldConstant hr hG c) (hO : K.IsStageSetting hr hG eMc c 𝔫 P n)
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        Vn b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2)
    (H : hX.LabelDataHyp hL 𝔫 R s V F A V₀)
    {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
    (hZ : hX.IsLabelDataCentre hL 𝔫 V F Vn V₀ Z) {m : ℕ} (hm : P.oldOrder n + m ≤ n) :
    hX.pairLabelConfig hL 𝔫 Z Z.data.toComplex Z.coord.toForms m = (Z.field m).toConfig := by
  rw [pairLabelConfig, hp.pairLabelData_eq_of_recoversStages hX hL hO.minimiserSetting hO.κs_pos
    hO.κs_le hO.two_mul_aStar_le (fun j hj hjn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact hO.δ'_le hjn) H.operationGaugeProduct_ne_zero hZ (hc.recoversStages hX hL hO hVn H hZ)]
  exact hZ.isBackgroundCentre.pairMinimiser_toComplex hm

/-- **The data of the label at the pair of the new background** (Core, `lem:label-data-background`,
the last statement), for the data `𝖵^{(0)}_X[U_n]` of `def:label-data` at the pair, which is real
and its own centre (`IsLabelDataCentre`), under the hypotheses of
`IsStageFieldConstant.exists_labelData_newBackground`: the recursion is the one with values in `G`
(`pairLabelData_eq_of_recoversStages`). -/
theorem IsLabelPairConstant.pairLabelData_newBackground (hp : K.IsLabelPairConstant hr hG c)
    (hc : K.IsStageFieldConstant hr hG c) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4) (hP : 2 * P.aStar ≤ c)
    (hδ : ∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c)
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        Vn b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2)
    (H : hX.LabelDataHyp hL 𝔫 R s V F A V₀)
    {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
    (hZ : hX.IsLabelDataCentre hL 𝔫 V F Vn V₀ Z)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) :
    hX.pairLabelData hL 𝔫 Z Z.data.toComplex Z.coord.toForms 0 i b.1 b.2 =
      (V i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨W', hW', hstage⟩ :=
    hc.exists_labelData_newBackground hX hL hS h𝔱 hκ hκ' hP hδ hVn H
  obtain rfl : Z.data = W' := Data.toComplex_injective (hZ.data_eq.trans hW'.symm)
  rw [hp.pairLabelData_eq_of_recoversStages hX hL hS hκ hκ' hP hδ H.operationGaugeProduct_ne_zero hZ
    hstage 0, Data.toComplex_apply, hZ.coord_eq, hstage.data_zero_eq i hi b hb hbX]

end MinimiserConstants

end CoreLean.WilsonLoop
