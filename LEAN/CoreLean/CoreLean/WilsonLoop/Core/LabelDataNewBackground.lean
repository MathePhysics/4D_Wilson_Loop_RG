module

public import CoreLean.WilsonLoop.Core.BoxFieldLocality
public import CoreLean.WilsonLoop.Core.BoxPairCentreExists
public import CoreLean.WilsonLoop.Core.BoxPairLocality
public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.LabelDataLastStage

/-!
# The data of the label at the new background

`lem:label-data-background` of the Core.  At a pair with the configuration `𝐔`, `def:label-data`
builds the data `𝖵^{(m)}_X[𝐔]` of the stages of a small and old component `X` from the averages
`M^n(𝐔)`, the field `B'` of the box, the coordinates `B_j` of the stages and the field `F` of the
label.  At the new background `U_n`, and where the factor `Π^Θ_X` of the operation does not vanish,
they are the data of the configurations `U^{(m)}_{n,X}`.

`Core/LabelDataBackground.lean` proves this from the case `m = N`.  Here that case is proved, for
the reference field `V_0[U_n]` of the box at a pair (`def:box-pair`), and with it the lemma.

## Main definitions

* `CoreLean.WilsonLoop.ComplexData.bondRows`: `(1/i) log(V V₀⁻¹)` for complex data.
* `CoreLean.WilsonLoop.Label.boxPairReferenceAt`: the reference field `V_0[𝐔]` of the box of `X`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxMinimiserAt_congr_of_outerBonds`: the background `U^r_0`
  of the box reads the field on the bonds in `X` with no end in `Λ_X` only.
* `CoreLean.WilsonLoop.Label.IsSmallOld.lastStageData_boxPairReferenceAt`: the case `m = N`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageFieldConstant.exists_labelData_newBackground`: the
  lemma.

## Implementation notes

* **The gauge of the box.**  `def:box-fluctuation`(i) defines `B' = (1/i) log(V^{(N)} V_0⁻¹)` for
  the field `V^{(N)}` itself, and (iv) evaluates the test `χ'`, which bounds `B'`, in the gauge in
  which `V^{(N)} = V_0` on the tree `T^r_0`.  Outside this gauge `χ' ≠ 0` says nothing about `B'` of
  (i).  The gauge is therefore a hypothesis (`hT`) of the statements here.  The data `V^{(N)}` have
  exactly one transformation into it which is trivial off the points of the layers in
  `P_0 \ P_{N+1}` (`Label.IsSmallOld.existsUnique_isBoxTreeGauge`), since `T^r_0` is a spanning tree
  of these points (the remark after `def:box-fluctuation`); it is trivial at the points of
  `W_h^{∼1} = P_{N+1}`.  The Core takes this gauge in the proof of `prop:last-tests` ("we may assume
  that `V^{(N)}` is in the gauge of Definition (iv)") and for the regularity of the configurations
  of the chain.  `exists_gauge_labelData_newBackground` in `Core/LabelDataGauge.lean` reaches it by
  a gauge transformation of the field of the label which does not change `Π^Θ_X`.

## References

* Core, `lem:label-data-background`, `def:label-data`, `def:box-fluctuation`, `def:box-pair`,
  `def:r-operation`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The field `(1/i) log(V V₀⁻¹)` of two complex data** at the bonds of the lattices (Core,
`def:box-fluctuation`(i): `B' = (1/i) log V'`, `V' = V^{(N)} V₀⁻¹`), by the series of the logarithm
(`layerRows`), as a field on the bonds of each scale. -/
def ComplexData.bondRows {S : Scales} (V V₀ : ComplexData N S) (i : ℕ)
    (b : Fin 4 × Site (S.cellNum i)) : Mat :=
  layerRows (fun b : Fin 4 × Site (S.cellNum i) ↦ V i b.1 b.2) (fun b ↦ V₀ i b.1 b.2) b

/-- At values in `G` the field `bondRows` is the logarithm `bondLog` of the deviation. -/
theorem ComplexData.bondRows_toComplex {S : Scales} {G : GaugeGroup N} {V W : Data G S}
    {V₀ : ComplexData N S} {i : ℕ} {b : Fin 4 × Site (S.cellNum i)}
    (h : V₀ i b.1 b.2 = W i b.1 b.2) :
    ComplexData.bondRows V.toComplex V₀ i b = bondLog (V i) (W i) b := by
  simp only [bondRows, layerRows, h]
  rfl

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
  -- the field `V` with the values of `V'` on the bonds with an end in `Λ_X`
  have h₁ := GField.glue_mem_extensions (C.bondsMeeting n ℓ.ord_le
    (ℓ.treatedBox P.toOperationParams X)) (GField.restrict _ V') V
  refine Eq.trans ?_ (CubeTestParams.boxMinimiser_eq_of_mem_extensions hV.1 h₁)
  refine (hX.isFreeLocal 𝔫.cubeTest 𝔫.𝔱).boxMinimiser_congr
    hX.treatedBoxBonds_subset_bondsWithin fun b hb ↦ ?_
  by_cases hbΛ : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)
  · exact (GField.glue_of_mem (v := GField.restrict _ V') hbΛ).symm
  · refine (h b (mem_sdiff.2 ⟨Scales.mem_bondsWithin.2 ?_, hbΛ⟩)).trans
      (GField.glue_of_notMem hbΛ).symm
    exact (mem_bondsIn.1 hb).imp CubeGrid.mem_pointsIn.1 CubeGrid.mem_pointsIn.1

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

/-- **The case `m = N` of `lem:label-data-background`** (Core): let `V_0[U_n]` be the reference
field of the box of `X` at a pair, for a centre whose outer field is `V_n`, and let `W = V^{(N)}` be
data with values in `G` for which

* `M^n(U_n) = V_n` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X` (`hVn`),
* the factor `φ_Λ` of the box does not vanish,
* `W = V_0[U_n]` on the bonds of the tree `T^r_0`, the gauge of `def:box-fluctuation`(iv) (`hT`),
* `F = W` on the bonds of the layers of the label with an end in `W_h^{∼1}`.

Then the data `𝖵^{(N)}_X[U_n]`, with `B' = (1/i) log(W V_0[U_n]⁻¹)`, are the data of
`U^{(N)}_{n,X}`, and `‖B'‖ < δ'_n` on `𝐁_0`. -/
theorem lastStageData_boxPairReferenceAt (H : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃)
    (hG : 𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z)
    (hz : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), z.outer b.1 b.2 = W n b.1 b.2)
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn b.1 b.2 = W n b.1 b.2)
    (hφ : hX.boxFactor hL 𝔫 R s W ≠ 0)
    (hT : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
      W i b.1 b.2 = ℓ.boxPairReferenceAt P X 𝔫 R s z Vn i b.1 b.2)
    {F : Data G C.toScales}
    (hF : ∀ i (hi : i ≤ C.k), i ≤ P.oldOrder n → ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → F i b.1 b.2 = W i b.1 b.2) :
    hX.lastStageData hL 𝔫 Vn (ℓ.boxPairReferenceAt P X 𝔫 R s z Vn)
        (W.toComplex.bondRows (ℓ.boxPairReferenceAt P X 𝔫 R s z Vn)) F.toComplex =
        (hX.supportStageData hL 𝔫 P.depth W).toComplex ∧
      ∀ i hi, ∀ b ∈ hX.boxBonds hL i hi,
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
  have hgauge : ℓ.boxGaugedData P.toOperationParams X R W₀ W = W := by
    have h1 : ℓ.IsBoxTreeGauge P.toOperationParams X R W₀ W 1 := ⟨fun _ _ ↦ rfl, fun i hi b hb ↦ by
      rw [Data.gauge_apply_of_le _ _ hi]
      simpa [GField.gauge] using Subtype.ext ((hT i hi b hb).trans (hV₀ i hi b (.inl hb)))⟩
    rw [boxGaugedData_def, (hX.existsUnique_isBoxTreeGauge hL R W₀ W).unique
      (hX.isBoxTreeGauge_boxTreeGauge hL R W₀ W) h1]
    funext i μ y
    by_cases hi : i ≤ C.k
    · rw [Data.gauge_apply_of_le _ _ hi]
      simp [GField.gauge]
    · simp [Data.gauge, hi]
  have htest := (hX.boxFluctuationTest_eq_one_iff hL).1
    ((hX.boxFluctuationTest_boxReferenceData_gauge hL 𝔫 R s (W n) W hu).trans
      (boxFluctuationTest_eq_one_of_boxFactor_ne_zero hφ))
  simp only [IsBoxBondSmall, boxFluctuation, ← hW₀, hgauge] at htest
  refine ⟨hX.lastStageData_eq_toComplex hL 𝔫 hVn (fun i hi b hb ↦ ?_) hF, fun i hi b hb ↦ ?_⟩
  · rw [ComplexData.bondRows_toComplex (hV₀ i hi b (.inr hb)), hV₀ i hi b (.inr hb)]
    exact expU_I_smul_bondLog_mul (htest i hi b hb).1
  · rw [ComplexData.bondRows_toComplex (hV₀ i hi b (.inr hb))]
    exact (htest i hi b hb).2

variable (𝔫) in
omit [NeZero N] [CompactSpace G.carrier] in
/-- **The layers of `𝒮^X_0` are those of the label on `X^{∼-1}`** (Core, the last sentence of the
proof of `lem:label-data-background`): a bond of a layer of the label with both ends in `X^{∼-1}` is
a bond of the same layer of the sequence localised to `X`, whose domains contain the points at the
distance `M a_n` from the complement of `X`. -/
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
    have he := 𝔫.eMc_add_two_le
    have hmT := C.eM_le_mT
    have hnk := ℓ.ord_le
    rw [minimalΩ_of_le hin]
    refine mem_minimalDomain_of_distGE (by omega) ?_
    have hd := CubeGrid.distGE_unionSites_shrink (g := C.pi n ℓ.ord_le) X 1
    rw [C.pi_side, one_mul] at hd
    refine hd.symm.mono ((minimalDepth_le_two_mul 𝔫.M₁_le i).trans ?_) Subset.rfl
      (singleton_subset_iff.2 hx)
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right C.L_pos (by omega))
    calc 2 * (27 + C.L) * C.L ^ 𝔫.cubeTest.eMc ≤ C.L ^ 2 * C.L ^ 𝔫.cubeTest.eMc :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = C.L ^ (𝔫.cubeTest.eMc + 2) := by ring
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos he
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbX
  exact ⟨hb.1.imp (⟨·, hcell _ h₁⟩) (⟨·, hcell _ h₂⟩), fun h ↦ hb.2.1 h.1, fun h ↦ hb.2.2 h.1⟩

end Label.IsSmallOld

/-! ### The lemma -/

namespace MinimiserConstants.IsStageFieldConstant

open Label Label.IsSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ}
  (hc : K.IsStageFieldConstant hr hG c) {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}
  (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (hκ : 0 < 𝔫.κs)
  (hκ' : 𝔫.κs ≤ 1 / 4) {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  {R : SignedPerm (Fin 4)} {s : ℝ} {z : BoxPairCentre C n G} {B₃ : ℝ}
  {Vn : Config N (C.cellNum n)}

include hc hS h𝔱 hκ hκ' in
/-- **The data of the label at the new background** (Core, `lem:label-data-background`).  Let `X` be
a small and old component of a label, `V` its field, and `V^{(m)}` the data of the stages at `V`;
let `V_0[U_n]` be the reference field of the box of `X` at a pair, for a centre whose outer field is
`V^{(N)}` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X` (`hz`), and let

* `M^n(U_n) = V^{(N)}` on these bonds (`hVn`),
* `F = V` on the bonds of the layers of the label with an end in `W_h^{∼1}` (`hF`),
* `Π^Θ_X ≠ 0` at `V` (`hΘ`),
* `V^{(N)} = V_0[U_n]` on the bonds of the tree `T^r_0`, the gauge of `def:box-fluctuation`(iv)
  (`hT`; the Core does not name it in the lemma, see the implementation notes).

Then the data `𝖵^{(N)}_X[U_n]`, formed with `B' = (1/i) log(V^{(N)} V_0[U_n]⁻¹)`, have values in
`G`, and with the coordinates `g_j B_j` at `V`, for every `m`, `𝖵^{(m)}_X[U_n]` is the data of
`U^{(m)}_{n,X}` on the bonds of the layers of `𝒮^X_m` in `X`, `c^{(m)}_X[U_n] = U^{(m)}_{n,X}`, and
`𝖵^{(0)}_X[U_n]` is `V` on the bonds of the layers of the label with both ends in `X^{∼-1}`.

The centre with `H` and `hGz` is given by `HasSupportMovedMinimiser.exists_isBoxPairCentreAt`; the
number `c` is one of `eq:preparatory-field`. -/
theorem exists_labelData_newBackground (hP : 2 * P.aStar ≤ c)
    (hδ : ∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c)
    (H : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃)
    (hGz : 𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z)
    (V F : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j))
    (hz : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        z.outer b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2)
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        Vn b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2)
    (hF : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → F i b.1 b.2 = V i b.1 b.2)
    (hΘ : hX.operationGaugeProduct hL 𝔫 R s V A ≠ 0)
    (hT : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth i b.1 b.2 =
        ℓ.boxPairReferenceAt P X 𝔫 R s z Vn i b.1 b.2) :
    ∃ W : Data G C.toScales,
      W.toComplex = hX.lastStageData hL 𝔫 Vn (ℓ.boxPairReferenceAt P X 𝔫 R s z Vn)
        ((ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth).toComplex.bondRows
          (ℓ.boxPairReferenceAt P X 𝔫 R s z Vn)) F.toComplex ∧
      (∀ m, P.oldOrder n + m ≤ n →
        (hX.realLabelData hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) m).EqOnLayers
            (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
            (hX.stageLocalData hL 𝔫 m
              (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) ∧
          hX.realLabelConfig hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) m =
            hX.stageMinimiser hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
          hX.realLabelData hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) 0 i b.1 b.2 = V i b.1 b.2 := by
  -- the factors of `Π^Θ_X`
  have hN := hX.isActive.depth_lt.le
  have hΛ := right_ne_zero_of_mul hΘ
  have hφ (m : ℕ) (hm : P.oldOrder n + m < n) := prod_ne_zero_iff.1
    (right_ne_zero_of_mul (left_ne_zero_of_mul hΘ))
      ⟨m, by unfold OperationParams.oldOrder at hm; omega⟩ (mem_univ _)
  obtain ⟨hdata, -⟩ := hX.lastStageData_boxPairReferenceAt hL H hGz hz hVn hΛ hT (F := F)
    fun i hi hih b hb hbW ↦ by
      rw [stageData_apply_of_le_oldOrder _ _ hih]
      exact hF i hi b hb hbW
  have hW (m : ℕ) (hm : P.oldOrder n + m = n) :
      (hX.supportStageData hL 𝔫 P.depth
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth)).EqOnLayers
          (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
          (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) := by
    obtain rfl : m = P.depth := by unfold OperationParams.oldOrder at hm; omega
    exact hX.supportStageData_eqOnLayers hL 𝔫 P.depth _
  have h₁ (m : ℕ) (hm : P.oldOrder n + m < n) := left_ne_zero_of_mul (hφ m hm)
  have h₂ (m : ℕ) (hm : P.oldOrder n + m < n) := left_ne_zero_of_mul
    (left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul (hφ m hm))))
  have key {m : ℕ} (hm : P.oldOrder n + m ≤ n) :=
    hc.realLabelData_eqOnLayers hS h𝔱 hκ hκ' hX hL V hP hδ h₁ h₂ hW hm
  refine ⟨_, hdata.symm, fun m hm ↦ ⟨key hm,
    hc.realLabelConfig_eq hS h𝔱 hκ hκ' hX hL V hP hδ h₁ h₂ hW hm⟩, fun i hi b hb hbX ↦ ?_⟩
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1
    (Scales.bondsWithin_mono (componentInterior_subset X) hbX)
  refine ((key (m := 0) (P.oldOrder_le n)).layer i hi b
    (hX.mem_layerBonds_stageLocalSeq_zero hL 𝔫 hb hbX) hb₁ hb₂).trans ?_
  refine (hX.stageLocalData_of_mem hL 𝔫 hi ?_).trans (by rw [stageData_zero])
  rw [DomainSeq.mem_layerBonds] at hb ⊢
  simp only [stageSeq_Ω, stageΩ_zero]
  exact hb

end MinimiserConstants.IsStageFieldConstant

end CoreLean.WilsonLoop
