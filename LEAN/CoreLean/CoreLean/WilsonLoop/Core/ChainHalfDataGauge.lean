module

public import CoreLean.WilsonLoop.Core.BoxGaugeAt
public import CoreLean.WilsonLoop.Core.BoxPairNear
public import CoreLean.WilsonLoop.Core.ChainHalfData
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground

/-!
# The data `D_h` of a term in the gauge of the boxes are regular

"The four sets of data" in the proof of `prop:chain-regular` (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`) reads the regularity of the data `D_h` in a component `X` off the last
test of the operation, `def:box-fluctuation`(v), for the data in the gauge of
`def:box-fluctuation`(iv).  In that gauge the data are `V_0`, the averages of the transform of
`U^r_0` by the gauge transformation `u₀`, on the tree `T^r_0`.  The test `χ_{h,1/2}` is formed with
the same `V_0` (`Label.boxReferenceData`), so that it is the test of the data themselves.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.BoxPairProperty.exists_norm_reference_sub_one_le`: the
  averages of `e^{ia₀𝔸_0}` below the scale `n` are near `1` on all the bonds in `Z''_n`, and not
  only on those of `𝐁_0`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isRegularData_boxHalfData_of_boxFactor_ne_zero`: the data
  `D_h` of data in the gauge of the boxes at which the factor of the box does not vanish are regular
  with the constant `a_⋆`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isRegularData_boxHalfData_stageData`: the same at the fields
  of a term at which the function under its operation does not vanish.

## References

* Core, `prop:chain-regular`, `def:box-fluctuation`(i), (iv), (v), `def:box-pair`, `prop:box-pair`,
  `prop:box-general`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Label

variable (G) in
/-- **The averages of `e^{ia₀𝔸_0}` are near `1`** (Core, `prop:box-pair`(iv), on more bonds): there
are `c > 0` and `C' ≥ 1`, depending on `G` and `L`, such that where the box at a pair has the bounds
of `prop:box-pair` with `ϑ ≤ c`, the reference field `V_0[𝐔]` is within `C' ϑ a_i/a_n` of `1` on
every bond of `T^{(i)}`, `i < n`, with its blocks within `a_n` of `Z''_n`.  The bonds of `𝐁_0` are
among them, for which this is `BoxPairProperty.norm_reference_sub_one_le_of_lt`. -/
theorem Label.IsSmallOld.BoxPairProperty.exists_norm_reference_sub_one_le (hG : G.LieInput)
    (L : ℕ) :
    ∃ c C' : ℝ, 0 < c ∧ 1 ≤ C' ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
      {R : SignedPerm (Fin 4)} {s : ℝ} {z : BoxPairCentre C n G} {W : Config N (C.cellNum n)}
      {ϑ : ℝ}, hX.BoxPairProperty hL 𝔫 R s z W ϑ → ϑ ≤ c → ∀ (i : ℕ) (hi : i ≤ C.k), i < n →
      ∀ b, C.bondCells hi b ⊆ siteNbhd (ℓ.reducedRegion P.toOperationParams X n) (C.L ^ n) →
        ‖(ℓ.boxPairReferenceAt P X 𝔫 R s z W i b.1 b.2 : Mat) - 1‖ ≤
          C' * ϑ * (C.spacing i / C.spacing n) := by
  obtain ⟨c, C', hc, hC', H⟩ := exists_norm_complexAverage_moveC_spacing_sub_one_le G hG L
  refine ⟨c, C', hc, hC', fun {C} hCL {n ℓ P X} hX hL {𝔫 R s z W ϑ} h hϑ i hi hin b hb ↦ ?_⟩
  have hD := h.isBoxPairDefined.form
  have e : ℓ.boxPairReferenceAt P X 𝔫 R s z W i =
      C.complexAverage i hi (AverageHolo.moveC 1 (((C.spacing 0 : ℝ) : ℂ) •
        𝔫.cubeTest.boxPairForm 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z W)) :=
    (Function.update_of_ne hin.ne _ _).trans (Scales.complexAverages_of_le _ hi)
  rw [e]
  exact (H (S := C.toScales) hCL
    (by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega)
    (hD.isSupportBackgroundBase.complexAxialForm_mem_lieC hD.layerRows_mem)
    ((norm_nonneg _).trans (h.norm_gauge_sub_one_le 0)) hϑ hi hin.le
    fun ν x hx ↦ h.norm_form_le ν x (hb hx)).2

@[deprecated (since := "2026-12-27")]
alias exists_norm_boxPairReference_sub_one_le :=
  Label.IsSmallOld.BoxPairProperty.exists_norm_reference_sub_one_le

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- `W_h^{∼3} ⊂ Z''_n`. -/
theorem oldNbhd_three_subset_reducedRegion {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) :
    ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ ℓ.reducedRegion P X n := by
  have h : ℓ.AreSmallOld P {X} := fun Y hY ↦ mem_singleton.1 hY ▸ hX
  simpa [chainNbhd, chainReducedRegion] using h.chainNbhd_three_subset_chainReducedRegion

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s B₃ : ℝ} {z : BoxPairCentre C n G}
include hX hL

/-- **The data `D_h` of data in the gauge of the boxes are regular** (Core, the proof of
`prop:chain-regular`, "The four sets of data", with `def:box-fluctuation`(iv), (v)).  Let `z` be a
centre of the box of `X` at which `boxGauge` is the Core's `u₀`, and let `W` be data at which the
factor `φ_Λ` of the box does not vanish, with the outer field of `z` on the bonds of `T^{(n)}` in
`X` with no end in `Λ_X`, and in the gauge of the boxes: `W = V_0` on the tree `T^r_0`.  Then the
data `D_h` of `W` are regular on `W_h^{∼3}` with the constant `a_⋆`. -/
theorem isRegularData_boxHalfData_of_boxFactor_ne_zero (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤)
    (H : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃) (hu : ℓ.IsBoxGaugeAt P X 𝔫 z)
    {W : Data G C.toScales}
    (hz : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), z.outer b.1 b.2 = W n b.1 b.2)
    (hT : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
      (W i b.1 b.2 : GLN) = ℓ.boxPairReferenceAt P X 𝔫 R s z z.outer.toConfig i b.1 b.2)
    (hφ : hX.boxFactor hL 𝔫 R s W ≠ 0) :
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X W) P.aStar := by
  have hdef := isBoxDefinedAt_of_boxFactor_ne_zero hφ
  refine hX.isRegularData_boxHalfData_of_boxHalfFactor_ne_zero hL hε (R := R)
    (W₀ := ℓ.boxReferenceData P X 𝔫 R s (W n)) (fun i hi b hb ↦ ?_)
    (boxHalfFactor_ne_zero_of_boxFactor_ne_zero hφ)
  rw [boxReferenceData, boxReferenceField, ← hX.boxMinimiserAt_congr_of_outerBonds hdef hz]
  exact Subtype.ext ((hT i hi b hb).trans
    (H.boxPairReferenceAt_eq_boxReferenceData hu hX hL (.inl hb)))

/-- **The hypothesis on the data `D_h` at the fields of a term** (Core, the proof of
`prop:chain-regular`, "The four sets of data"): in the setting of
`isRegularData_boxHalfData_of_boxFactor_ne_zero`, let `V` be a field of the label at which the
factor `Π^Θ_X` of the operation does not vanish, and whose data `V^{(N)}` are in the gauge of the
boxes, as those of `MinimiserConstants.IsStageFieldConstant.exists_gauge_boxes`.  Then the data
`D_h` of `V^{(N)}` are regular on `W_h^{∼3}` with the constant `a_⋆`.  The hypothesis `hh` of
`AreSmallOld.isRegularData_chainCutData` is about the data `D_h` of `V''`, which is `V^{(N)}` on the
bonds which `D_h` reads (`AreSmallOld.chainOldData_of_mem_bondsMeeting`). -/
theorem isRegularData_boxHalfData_stageData (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤)
    (H : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃) (hu : ℓ.IsBoxGaugeAt P X 𝔫 z)
    {V : Data G C.toScales}
    (hz : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), z.outer b.1 b.2 =
        ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2)
    (hT : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth i b.1 b.2 : GLN) =
        ℓ.boxPairReferenceAt P X 𝔫 R s z z.outer.toConfig i b.1 b.2)
    {Θ : (j : ℕ) → Form1 N (C.cellNum j)} (hΘ : hX.operationGaugeProduct hL 𝔫 R s V Θ ≠ 0) :
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth)) P.aStar :=
  hX.isRegularData_boxHalfData_of_boxFactor_ne_zero hL hε H hu hz hT
    (hX.boxFactor_ne_zero_of_operationProduct_ne_zero hΘ)

end Label.IsSmallOld

end CoreLean.WilsonLoop
