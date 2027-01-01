module

public import CoreLean.WilsonLoop.Core.WilsonCentreNewBackground

/-!
# The real fields of a component at a point of an operation

Core, `lem:label-data-real`, `lem:label-data-background`: the fields of a treated component at the new background satisfy the hypotheses of `lem:label-data-real`.  In `IsChainRegularTerm.isRealFields_newBackgroundFields` this is proved at a term; here the hypotheses are those which hold at a point of an operation, the gauge of the boxes and a centre of the box.

* `Label.RChoice.IsGaugeOfBoxes.isRealFields_newBackgroundFields`: **the real fields of a component in the gauge of the boxes**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label HistoryTests _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The fields of a component in the gauge of the boxes satisfy the hypotheses of `lem:label-data-real`** (Core, `def:box-fluctuation`(iv), (v), `lem:label-data-background`): for data `V` of the label in the gauge `v` of the boxes, a centre of the box whose outer field is the data of the last stage on the bonds with no end in the box, a gauge field `U`
whose averages are this outer field there, and a bound `ε` of the plaquettes of `M^n(U)` in `X`. The field `B'` of the box is smaller than `δ'_n`, the coordinates of the stages are smaller than `δ'_j` as `Π^Θ_X ≠ 0`, and the data `D_h` are regular with `a_⋆`. -/
theorem Label.RChoice.IsGaugeOfBoxes.isRealFields_newBackgroundFields {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {V : Data G C.toScales} {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)} {v : Site C.size → G.carrier} (H : ρ.IsGaugeOfBoxes hρ hL 𝔫 R s z V Θ v) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated)
    {B₃ : ℝ} (HB : ℓ.IsBoxPairCentreAt P X 𝔫 (R X) s (z X) B₃) (Hu : ℓ.IsBoxGaugeAt P X 𝔫 (z X)) {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {eMc : ℕ} {c' : ℝ} (hO : K'.IsStageNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n) (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤) (hδ : P.δ' n ≤ 𝔫.cubeTest.r)
    (hout : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X), (z X).outer b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2) {U : GField G C.size}
    (hU : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X), C.complexAverages U.toConfig n b.1 b.2 = (z X).outer.toConfig b.1 b.2) {ε : ℝ} {V₁ : GField G (C.cellNum n)} (hplaq : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V₁) :
    (hρ X hX).IsRealFields hL 𝔫 ε V₁ (V.gauge v) ((hρ X hX).newBackgroundFields hL 𝔫 (R X) s (z X) (V.gauge v) U).box ((hρ X hX).labelCoordinates hL 𝔫 (V.gauge v)) := by
  have hU' : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X), C.complexAverages U.toConfig n b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2 := fun b hb ↦
    (hU b hb).trans (congrArg ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hout b hb))
  have hlabel := H.labelDataHyp X hX (C.complexAverages U.toConfig n) hU' V fun _ _ _ _ _ ↦ rfl
  have hgauge : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X), ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth n b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2 := fun b hb ↦ by
    rw [stageData_gauge, Data.gauge_apply_of_notMem_bondsMeeting H.eq_one_of_notMem _ (AreSmallOld.notMem_bondsMeeting_treatedBoxRegion hρ hX hb)]
  refine ⟨hplaq, fun i hi b hb ↦ ?_, fun m hm ↦ (IsSmallOld.norm_lieForm_labelCoordinates_lt_δ' hO hlabel.operationGaugeProduct_ne_zero hm).le, ?_⟩
  · have hlt := H.norm_bondRows_lt X hX (C.complexAverages U.toConfig n) hU' i hi b hb
    have hdev := hlabel.norm_sub_one_lt i hi b hb
    -- the reference field has its values in `G`
    have href : ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages U.toConfig n) i b.1 b.2 = (ℓ.boxReferenceData P X 𝔫 (R X) s (z X).outer i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) :=
      (CubeTestParams.boxPairReference_apply_congr (isUnion_cells_unionSites ℓ X) (W' := (z X).outer.toConfig) hU ((hρ X hX).bondsMeeting_treatedBox_subset_bondsWithin hi
        ((hρ X hX).le_and_mem_bondsWithin_of_mem hL (R := R X) (.inr hb)).1 ((hρ X hX).mem_bondsMeeting_treatedBox_of_mem hL (R := R X) (.inr hb)))).trans (HB.boxPairReferenceAt_eq_boxReferenceData Hu (hρ X hX) hL (.inr hb))
    refine ⟨?_, hlt.le⟩
    simp only [IsSmallOld.newBackgroundFields]
    rw [ComplexData.bondRows_toComplex href] at hlt ⊢
    rw [href] at hdev
    refine bondLog_mem_lie 𝔫.cubeTest.hr ((bondDeviation_le_of_norm_bondLog_le ?_ hlt.le).trans (ENNReal.ofReal_le_ofReal hδ))
    rwa [bondDeviation_eq_ofReal, ENNReal.ofReal_lt_one]
  · exact IsSmallOld.isRegularData_boxHalfData_stageData_iff.1 ((hρ X hX).isRegularData_boxHalfData_stageData hL hε HB Hu (fun b hb ↦ (hout b hb).trans (hgauge b hb).symm)
      (H.stageData_eq X hX (z X).outer.toConfig fun b hb ↦ congrArg ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hout b hb)) hlabel.operationGaugeProduct_ne_zero)

end CoreLean.WilsonLoop

end
