module

public import CoreLean.WilsonLoop.Core.BondLogDeviation
public import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.DeviationLower
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground
public import CoreLean.WilsonLoop.Core.LastStageReference
public import CoreLean.WilsonLoop.Core.LastStageRegular
public import CoreLean.WilsonLoop.Core.StageCellGauge
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul

/-!
# The data of the last stage where the tests of the box do not vanish

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:last-tests`, "The gauge",
"The reference field", "The data is regular") starts from data `V^{(N)}` at which the tests
`χ_{n,Λ} χ' χ_{h,1/2}` of the box and the test function `χ_n` of the label do not vanish.  In the
gauge of `def:box-fluctuation`(iv) the data are `e^{iB'} V_0` on `𝐁_0` with `‖B'‖_∞ < δ'_n`, the
data `D_h` are formed with them, and `V_n` has an extension into `Λ_X` with small plaquettes.  This
file shows that the background `U^♮_0` of the box is then a reference field for the data of the last
stage, and that these are regular with the constant `2 a_⋆`.

## Main statements

In the namespace `CoreLean.WilsonLoop.Label.IsSmallOld`:

* `isRegularData_stageLocalData_boxGaugedData_iff`, `cascadeFunction_boxGaugedData`: the regularity
  of the data of the last stage and `χ^{(N)}_X` do not change under the gauge of the box.
* `boxFluctuation_mem_lie_and_norm_lt`, `isRegularData_boxHalfData_boxGaugedData`: the field `B'`
  and the data `D_h` where the tests of the box do not vanish.
* `lastStageData_boxFluctuation_eq_toComplex`: the data `𝖵^{(N)}_X` of `def:label-data` at the
  fields of the box are the data of the last stage in its gauge.
* `stageLocalData_boxGaugedData_eq`: the data of the last stage in the gauge of the box, on `𝐁_0`,
  on the bonds with an end in `W_h^{∼1}`, and on the other bonds.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_lastStage_of_boxFactor_ne_zero`: **the data
  of the last stage are regular with the constant `2 a_⋆`**, and the hypotheses of the two
  comparisons of the proof hold (`LastStageReference`, `LastStageNear`).

## References

* Core, `prop:last-tests` ("The gauge", "The reference field", "The data is regular"),
  `def:box-fluctuation`(i), (iv), (v), `prop:box-background`(i), `eq:reference-averages`,
  `lem:stage-invariance`, `def:label-data`(i).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal Topology

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)}

/-! ### The gauge of the box -/

section Gauge

variable [CompactSpace G.carrier] (W₀ W : Data G C.toScales)

include hX hL in
/-- The gauge transformation of `def:box-fluctuation`(iv) is trivial off `Λ_X`. -/
theorem boxTreeGauge_eq_one_of_notMem {x : Site C.size}
    (hx : x ∉ ℓ.treatedBox P.toOperationParams X) :
    ℓ.boxTreeGauge P.toOperationParams X R (W₀, W) x = 1 :=
  (hX.isBoxTreeGauge_boxTreeGauge hL R W₀ W).1 x fun h ↦
    hx (mem_sdiff.1 (hX.boxVertices_subset h)).1

include hX hL in
/-- The gauge transformation of `def:box-fluctuation`(iv) is constant on the blocks of the points
of `T^{(n)}` off `X \ Ω_n`: it is trivial there. -/
theorem boxTreeGauge_centre {x : Site C.size}
    (hx : x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) :
    ℓ.boxTreeGauge P.toOperationParams X R (W₀, W)
        ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) =
      ℓ.boxTreeGauge P.toOperationParams X R (W₀, W) x := by
  have hU := hX.isUnion_treatedBox.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have hxΛ : x ∉ ℓ.treatedBox P.toOperationParams X := fun h ↦ hx <| mem_sdiff.2
    ⟨hX.treatedBox_subset_unionSites h, fun hΩ ↦ by
      have h₁ := hX.distGE_treatedBox_Ω x h x hΩ
      have h₂ : 0 < C.M * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
      rw [Blocks.dinf_self] at h₁
      omega⟩
  rw [hX.boxTreeGauge_eq_one_of_notMem hL W₀ W hxΛ,
    hX.boxTreeGauge_eq_one_of_notMem hL W₀ W (mt (hU.mem_iff_centre x).2 hxΛ)]

/-- **The regularity of the data of a stage does not change under the gauge of the box** (Core, the
proof of `prop:last-tests`, "The gauge"; `lem:stage-invariance`). -/
theorem isRegularData_stageLocalData_boxGaugedData_iff
    (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc) (l : ℕ) (ε : ℝ) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 l) (ℓ.componentSupport X)
        (hX.stageLocalData hL 𝔫 l (ℓ.boxGaugedData P.toOperationParams X R W₀ W)) ε ↔
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 l) (ℓ.componentSupport X)
        (hX.stageLocalData hL 𝔫 l W) ε :=
  hX.isRegularData_stageLocalData_gauge_iff hL 𝔫 hRM l
    (fun _ ↦ hX.boxTreeGauge_centre hL W₀ W) W ε

/-- **`χ^{(l)}_X` does not change under the gauge of the box** (Core, the proof of
`prop:last-tests`, "The gauge"; `lem:stage-invariance`(iii)). -/
theorem cascadeFunction_boxGaugedData [NeZero N] {l : ℕ} {B₃ : ℝ}
    (H : (hX.stageLocalSeq hL 𝔫 l).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃) :
    hX.cascadeFunction hL 𝔫 l (ℓ.boxGaugedData P.toOperationParams X R W₀ W) =
      hX.cascadeFunction hL 𝔫 l W :=
  cascadeFunction_gauge H (fun _ _ hxΩ ↦ hX.boxTreeGauge_centre hL W₀ W fun h ↦
    (mem_sdiff.1 h).2 hxΩ) W

include hX hL in
/-- The gauge of the box does not change the data on the bonds of `T^{(n)}` with no end in `Λ_X`. -/
theorem boxGaugedData_apply_of_notMem {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)) :
    ℓ.boxGaugedData P.toOperationParams X R W₀ W n b.1 b.2 = W n b.1 b.2 := by
  obtain ⟨h₁, h₂⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 hb)
  rw [boxGaugedData_def, Data.gauge_apply_of_le _ _ ℓ.ord_le]
  refine (congrArg₂ (fun v w ↦ v * W n b.1 b.2 * w⁻¹) (hX.boxTreeGauge_eq_one_of_notMem hL W₀ W h₁)
    (hX.boxTreeGauge_eq_one_of_notMem hL W₀ W h₂)).trans ?_
  rw [one_mul, inv_one, mul_one]

end Gauge

/-! ### The data of the last stage in the gauge of the box -/

section Data

variable [CompactSpace G.carrier] {W₀ W : Data G C.toScales}

omit [CompactSpace G.carrier] in
/-- **The field `B'` of the box where `χ' = 1`** (Core, `def:box-fluctuation`(i), (iv)): on `𝐁_0` it
has values in `𝔤` and is smaller than `δ'_n`, if `δ'_n ≤ r_G`. -/
theorem boxFluctuation_mem_lie_and_norm_lt {r : ℝ} (hr : G.IsLogRadius r) (hδ : P.δ' n ≤ r)
    (h : hX.boxFluctuationTest hL R W₀ W = 1) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.boxBonds hL i hi) :
    ℓ.boxFluctuation P.toOperationParams X R W₀ W i b ∈ G.lie ∧
      ‖ℓ.boxFluctuation P.toOperationParams X R W₀ W i b‖ < P.δ' n := by
  obtain ⟨h₁, h₂⟩ := (hX.boxFluctuationTest_eq_one_iff hL).1 h i hi b hb
  exact ⟨bondLog_mem_lie hr ((bondDeviation_le_of_norm_bondLog_le h₁ h₂.le).trans
    (ENNReal.ofReal_le_ofReal hδ)), h₂⟩

/-- **The data `D_h` where `φ_Λ` does not vanish** (Core, `def:box-fluctuation`(v)): formed with
`V^{(N)}` in the gauge of the box they are regular with the constant `a_⋆`. -/
theorem isRegularData_boxHalfData_boxGaugedData {s : ℝ} (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤)
    (h : hX.boxFactor hL 𝔫 R s W ≠ 0) :
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
      (ℓ.boxHalfData P X (ℓ.boxGaugedData P.toOperationParams X R
        (ℓ.boxReferenceData P X 𝔫 R s (W n)) W)) P.aStar :=
  (not_not.1 fun h' ↦ boxHalfFactor_ne_zero_of_boxFactor_ne_zero h
    (boxHalfFactor_of_not_isBoxHalfRegular hε h')).1

/-- **The data of the last stage in the gauge of the box are the data `𝖵^{(N)}_X` of a real pair**
(Core, `lem:label-data-background`, the case `m = N`), where `χ' = 1` at the reference data `W₀`:
for the field `B'` of the box, `F = V^{(N)}` in this gauge, a field `V` which is `V_n` on the bonds
in `X` with no end in `Λ_X`, and a reference field `V₀` which is `W₀` on `𝐁_0`. -/
theorem lastStageData_boxFluctuation_eq_toComplex (h : hX.boxFluctuationTest hL R W₀ W = 1)
    {V : GField G (C.cellNum n)}
    (hV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), V b.1 b.2 = W n b.1 b.2)
    {V₀ : ComplexData N C.toScales}
    (hV₀ : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, V₀ i b.1 b.2 = W₀ i b.1 b.2) :
    hX.lastStageData hL 𝔫 V.toConfig V₀ (ℓ.boxFluctuation P.toOperationParams X R W₀ W)
        (ℓ.boxGaugedData P.toOperationParams X R W₀ W).toComplex =
      (hX.supportStageData hL 𝔫 P.depth
        (ℓ.boxGaugedData P.toOperationParams X R W₀ W)).toComplex := by
  refine hX.lastStageData_eq_toComplex hL 𝔫 (fun b hb ↦ congrArg Subtype.val ((hV b hb).trans
    (hX.boxGaugedData_apply_of_notMem hL W₀ W (mem_sdiff.1 hb).2).symm))
    (fun i hi b hb ↦ ?_) fun _ _ _ _ _ _ ↦ rfl
  have e : expU (Complex.I • ℓ.boxFluctuation P.toOperationParams X R W₀ W i b) =
      ((ℓ.boxGaugedData P.toOperationParams X R W₀ W i b.1 b.2 * (W₀ i b.1 b.2)⁻¹ : G.carrier) :
        GLN) := Units.ext (by
    rw [expU_val]
    exact exp_I_smul_bondLog ((hX.boxFluctuationTest_eq_one_iff hL).1 h i hi b hb).1)
  rw [e, hV₀ i hi b hb, ← Subgroup.coe_mul, inv_mul_cancel_right]

/-- **The data of the last stage in the gauge of the box** (Core, the proof of `prop:last-tests`,
"The gauge"; `def:label-data`(i), `lem:label-data-background`), where `χ' = 1` at the reference data
`W₀`: with `V' = V^{(N)}` in the gauge of the box and `B' = (1/i) log(V' W₀⁻¹)`, they are
`e^{iB'} W₀` on `𝐁_0`, `V'` on the other bonds with an end in `W_h^{∼1}`, and `M^i(Q^{s*}_n V)` on
the rest of the bonds of the layers in `X`, for every field `V` which is `V_n` on the bonds in `X`
with no end in `Λ_X`. -/
theorem stageLocalData_boxGaugedData_eq (h : hX.boxFluctuationTest hL R W₀ W = 1)
    {V : GField G (C.cellNum n)}
    (hV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), V b.1 b.2 = W n b.1 b.2)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi) :
    (b ∈ hX.boxBonds hL i hi →
      (hX.stageLocalData hL 𝔫 P.depth (ℓ.boxGaugedData P.toOperationParams X R W₀ W) i b.1 b.2 :
          GLN) = expU (Complex.I • ℓ.boxFluctuation P.toOperationParams X R W₀ W i b) *
        W₀ i b.1 b.2) ∧
    (b ∉ hX.boxBonds hL i hi → b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
      (hX.stageLocalData hL 𝔫 P.depth (ℓ.boxGaugedData P.toOperationParams X R W₀ W) i b.1 b.2 :
          GLN) = C.complexStraightData n ℓ.ord_le V.toConfig i b.1 b.2) ∧
    (b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
      hX.stageLocalData hL 𝔫 P.depth (ℓ.boxGaugedData P.toOperationParams X R W₀ W) i b.1 b.2 =
        ℓ.boxGaugedData P.toOperationParams X R W₀ W i b.1 b.2) := by
  have key := congrFun₂ (congrFun (hX.lastStageData_boxFluctuation_eq_toComplex hL (𝔫 := 𝔫) h hV
    (V₀ := W₀.toComplex) fun _ _ _ _ ↦ rfl) i) b.1 b.2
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

end Data

end Label.IsSmallOld

/-! ### The tests of the box -/

section Main

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
  {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **An extension of `V_n` with small plaquettes in `X`** (Core, `prop:box-background`(i)): at a
field `V_n` at which `χ_{n,Λ}` and the test function `χ_n` of the label do not vanish
(`Label.IsBoxTested`), for `κ_s ≤ ¼`, there is a field equal to `V_n` on the bonds of `T^{(n)}` in
`X` with no end in `Λ_X`, whose plaquettes in `X` are at most `5 ε_n`. -/
theorem Label.IsBoxTested.exists_plaqSmallOn {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {V : GField G (C.cellNum n)} (h : ℓ.IsBoxTested P X 𝔫 V)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hκ₀ : 0 < 𝔫.κs) (hκ : 𝔫.κs ≤ 1 / 4) (hR : 7 ≤ C.R n) {ε : ℝ} (hε₀ : 0 < ε)
    (hε : 𝔫.ε n = ENNReal.ofReal ε) (h16 : (C.M : ℝ) ^ 16 * ε ≤ c₁₀)
    (h5 : (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₁₀) :
    ∃ V' : GField G (C.cellNum n),
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), V' b.1 b.2 = V b.1 b.2) ∧
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (5 * ε) V' := by
  have h1 := h.boxTestFactorAt_ne_zero
  have h2 := h.testProduct_ne_zero
  rw [Label.boxTestFactorAt, hε, ENNReal.toReal_ofReal hε₀.le, hS.cubeTest_eq] at h1
  rw [hε, hS.cubeTest_eq] at h2
  obtain ⟨⟨V', hV', hsm, -⟩, -⟩ := box_background hr hG K eMc hMc hb C hS.L_eq hS.eMc_le_mT
    hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ P.toOperationParams X hX 𝔫.κs hκ₀ hκ hR ε hε₀ h16 h5 V h1 h2
  exact ⟨V', fun b hb ↦ hV' b (mem_sdiff.1 hb).2, hsm⟩

/-- **The data of the last stage where the test `χ'` of the box is one** (Core, the proof of `prop:last-tests`, "The gauge", "The reference field", "The data is regular"), without a hypothesis on the test `χ_{h,1/2}`, as in the proof of `prop:operation-failures`, step (h):
`U^♮_0` is a reference field for the data of the last stage in the gauge of the box, and where the data `D_h` are regular with the constant `a_⋆` the conclusions of `exists_lastStage_of_boxFactor_ne_zero` hold. -/
theorem HasSupportMovedMinimiser.exists_lastStage_of_boxFluctuationTest_eq_one (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧ c ≤ c₁₀ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
        𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 0 < 𝔫.κs → 𝔫.κs ≤ 1 / 4 →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a → 7 ≤ C.R n →
      ∀ ε : ℝ, 0 < ε → 𝔫.ε n = ENNReal.ofReal ε → (C.M : ℝ) ^ 16 * ε ≤ c →
        (C.M : ℝ) ^ 5 * C.R n * ε ≤ c → P.δ' n ≤ c →
      ∀ (R : SignedPerm (Fin 4)) (W V' : Data G C.toScales),
        ℓ.IsBoxDefinedAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (W n) →
        hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (W n)) W = 1 → ℓ.IsBoxTested P X 𝔫 (W n) →
        V' = ℓ.boxGaugedData P.toOperationParams X R
          (ℓ.boxReferenceData P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (W n)) W →
        hX.LastStageFields hL 𝔫 (5 * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε)) (P.δ' n)
            (C₀ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε))
            (ℓ.boxFluctuation P.toOperationParams X R
              (ℓ.boxReferenceData P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (W n)) W)
            (hX.stageLocalData hL 𝔫 P.depth V')
            (ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (W n)) ∧
        (IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X V') P.aStar →
        hX.LastStageReference hL 𝔫 (5 * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε)) (2 * P.aStar) (P.δ' n)
            (C₀ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε))
            (ℓ.boxFluctuation P.toOperationParams X R
              (ℓ.boxReferenceData P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (W n)) W)
            (hX.stageLocalData hL 𝔫 P.depth V')
            (ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (W n)) ∧
          hX.LastStageNear hL 𝔫 (2 * P.aStar) P.aStar
            (P.δ' n + C₀ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε)) V'
            (hX.stageLocalData hL 𝔫 P.depth V')) := by
  obtain ⟨c₁, C₁, hc₁, hc₁', hC₁, H₁⟩ := hS.exists_lastStageFields hL28 hK hMc hc hb
  obtain ⟨c₂, A, hc₂, hA, H₂⟩ := Label.IsSmallOld.LastStageFields.exists_isRegularData hr hG L
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  refine ⟨5 * C₁, by positivity, fun a ha ↦ ?_⟩
  obtain ⟨c, hc₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
      (eventually_const_mul_le_nhdsGT_zero 1 hc₁).and <|
      (eventually_const_mul_le_nhdsGT_zero 1 hr.pos).and <|
      (eventually_const_mul_le_nhdsGT_zero (5 * (K.B₃ * B₈)) hc₂).and <|
      (eventually_const_mul_le_nhdsGT_zero 1 hc₂).and <|
      (eventually_const_mul_le_nhdsGT_zero (A * (5 * (K.B₃ * B₈) + 1))
        (by positivity : 0 < 2 * a)).and
      (eventually_const_mul_le_nhdsGT_zero (4 * (1 + 5 * C₁)) ha)).exists
  rw [one_mul] at h₁ h₂ h₄
  refine ⟨c, hc₀, h₁.trans hc₁', ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 hκ₀ hκ n ℓ P X hX hPa hR ε hε hεn h16 h5 hδ R W V' hdef htest hbox hV'
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hpow {k : ℕ} (hk : k ≤ 16) : (C.M : ℝ) ^ k * ε ≤ c :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hk) hε.le).trans h16
  obtain ⟨V, hV, hsm⟩ := hbox.exists_plaqSmallOn hX h𝔫
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hMc) hb hκ₀ hκ hR hε hεn
    (h16.trans (h₁.trans hc₁')) (h5.trans (h₁.trans hc₁'))
  -- the background of the box reads the outer field only
  have hUr := hX.boxMinimiserAt_congr_of_outerBonds
    hdef hV
  have hU : ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V =
      ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (W n) := by
    rw [Label.boxReferenceField, Label.boxReferenceField, hUr]
  obtain ⟨-, H₁⟩ := H₁ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX (5 * ε) (by positivity) (by linarith)
    (by linarith) V hsm R
  rw [Label.boxReferenceData, hU] at H₁
  -- the fields in the gauge of the box
  have hD {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi) :=
    hX.stageLocalData_boxGaugedData_eq hL htest hV hi hb
  rw [← hV'] at hD
  have hLN : ((C.L : ℝ) ^ P.depth)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast C.L_pos))
  have hδ₀ : 0 ≤ P.δ' n := (P.δ'_pos n).le
  have hF := H₁ (ℓ.boxFluctuation P.toOperationParams X R
      (ℓ.boxReferenceData P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (W n)) W) hδ₀
    (fun i hi b hb ↦
      (hX.boxFluctuation_mem_lie_and_norm_lt hL hr (hδ.trans h₂) htest hi hb).imp_right le_of_lt)
    (hX.stageLocalData hL 𝔫 P.depth V') (fun i hi b hb ↦ (hD hi hb).1)
    (fun i hi b hb ↦ (hD hi hb).2.1)
  have hVW : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
        hX.stageLocalData hL 𝔫 P.depth V' i b.1 b.2 = V' i b.1 b.2 :=
    fun i hi b hb ↦ (hD hi hb).2.2
  rw [show K.B₃ * B₈ * (C.M : ℝ) ^ 6 * (5 * ε) = 5 * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) by ring,
    show C₁ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * (5 * ε)) =
      5 * C₁ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε) by ring] at hF
  refine ⟨hF, fun hDh ↦ ?_⟩
  -- the numbers
  have hα : 5 * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) ≤ 5 * (K.B₃ * B₈) * c := by
    linarith [mul_le_mul_of_nonneg_left (hpow (k := 6) (by norm_num))
      (by positivity : 0 ≤ 5 * (K.B₃ * B₈))]
  have hϑ : 5 * C₁ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε) ≤ 5 * C₁ * c := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hpow (k := 7) (by norm_num))) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hLN) hε.le
  have hreg := (H₂ h𝔫 hF (hα.trans h₃) (hδ.trans h₄) hDh hVW).mono (ε₁' := 2 * P.aStar) <|
    max_le ((mul_le_mul_of_nonneg_left (add_le_add hα hδ) hA₀.le).trans (by rw [hPa]; linarith))
      (by rw [hPa]; linarith)
  have href : hX.LastStageReference hL 𝔫 _ (2 * P.aStar) _ _ _ _ _ :=
    { hF with a_nonneg := by have := P.aStar_pos; positivity
              isRegularData := hreg }
  exact ⟨href, href.lastStageNear P.aStar_pos.le hDh hVW⟩

/-- **The data of the last stage where the tests of the box do not vanish** (Core, the proof of
`prop:last-tests`, "The gauge", "The reference field", "The data is regular").  Let `K` and
`Kd` be numbers of `thm:minimiser` and `lem:support-moved-minimiser`,
`M_c ≥ L R₂ M₁`, and `c₉`, `B₈`, `c₁₀` numbers of `prop:free-data` and `prop:box-general`.  There is
`C₀ ≥ 0`, and for every `a > 0` a number `0 < c ≤ c₁₀`, which do not depend on `M`, the lattice, the
label and the fields, with the following property.  Let `X` be small and old, `a_⋆ = a`, `κ_s ≤ ¼`,
`R_n ≥ 7`, let `ε_n` satisfy `eq:box-smallness` with `c`, and `δ'_n ≤ c`.  Let `W = V^{(N)}` be data
at which `χ_{n,Λ} χ' χ_{h,1/2}` and the test function `χ_n` of the label do not vanish, `V'` these
data in the gauge of the box, and `B'` the field of `def:box-fluctuation`(i).  Then

* `U^♮_0` is a reference field for the data of the last stage formed with `V'`, with
  `α = 5 B₃ B₈ M⁶ ε_n`, `δ = δ'_n` and `ϑ = C₀ M⁷ L^{-N} ε_n`, and these data are regular with the
  constant `2 a_⋆`;
* the data `D_h` of `V'` are regular with the constant `a_⋆`, and the hypotheses `LastStageNear` of
  the comparison near the old region hold, with `ϖ = δ + ϑ`. -/
theorem HasSupportMovedMinimiser.exists_lastStage_of_boxFactor_ne_zero (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧ c ≤ c₁₀ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
        𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 0 < 𝔫.κs → 𝔫.κs ≤ 1 / 4 →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a → 7 ≤ C.R n →
        𝔫.ε (P.oldOrder n) ≠ ⊤ →
      ∀ ε : ℝ, 0 < ε → 𝔫.ε n = ENNReal.ofReal ε → (C.M : ℝ) ^ 16 * ε ≤ c →
        (C.M : ℝ) ^ 5 * C.R n * ε ≤ c → P.δ' n ≤ c →
      ∀ (R : SignedPerm (Fin 4)) (W V' : Data G C.toScales),
        hX.boxFactor hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) W ≠ 0 → ℓ.IsBoxTested P X 𝔫 (W n) →
        V' = ℓ.boxGaugedData P.toOperationParams X R
          (ℓ.boxReferenceData P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (W n)) W →
        hX.LastStageReference hL 𝔫 (5 * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε)) (2 * P.aStar) (P.δ' n)
            (C₀ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε))
            (ℓ.boxFluctuation P.toOperationParams X R
              (ℓ.boxReferenceData P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (W n)) W)
            (hX.stageLocalData hL 𝔫 P.depth V')
            (ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (W n)) ∧
          hX.LastStageNear hL 𝔫 (2 * P.aStar) P.aStar
            (P.δ' n + C₀ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε)) V'
            (hX.stageLocalData hL 𝔫 P.depth V') := by
  obtain ⟨C₀, hC₀, H⟩ := hS.exists_lastStage_of_boxFluctuationTest_eq_one hL28 hK hMc hc hb
  refine ⟨C₀, hC₀, fun a ha ↦ ?_⟩
  obtain ⟨c, hc₀, hc₁, H⟩ := H a ha
  refine ⟨c, hc₀, hc₁, fun C hL 𝔫 h𝔫 h𝔱 hκ₀ hκ n ℓ P X hX hPa hR hεh ε hε hεn h16 h5 hδ R W V' hφ hbox hV' ↦ ?_⟩
  refine (H C hL 𝔫 h𝔫 h𝔱 hκ₀ hκ n ℓ P X hX hPa hR ε hε hεn h16 h5 hδ R W V' (Label.IsSmallOld.isBoxDefinedAt_of_boxFactor_ne_zero hφ)
    (Label.IsSmallOld.boxFluctuationTest_eq_one_of_boxFactor_ne_zero hφ) hbox hV').2 ?_
  rw [hV']
  exact hX.isRegularData_boxHalfData_boxGaugedData hL hεh hφ

end Main

end CoreLean.WilsonLoop
