module

public import CoreLean.WilsonLoop.Core.ChainHalfDataGauge
public import CoreLean.WilsonLoop.Core.DeviationLower
public import CoreLean.WilsonLoop.Core.LabelDataGauge

/-!
# The fields of the box at the tests of an operation

The first step of the proof of `lem:operation-tests` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`): at the data `W = V^{(N)}` at which the factor
`φ_Λ = χ_{n,Λ}χ'χ_{h,1/2}` of the box does not vanish, there is a gauge in which the hypotheses of
`lem:label-data-real` on the fields `F` and `B'` hold, with values in `G`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_blockGauge_boxFields`: the gauge.

## Implementation notes

* **The gauge** is that of `def:box-fluctuation`(iv), `V^{(N)} = V_0` on the tree `T^r_0`, extended
  to be constant on the blocks of the last sequence
  (`Label.IsSmallOld.exists_blockGauge_eq_on_boxTree`).  The tests `χ'` and `χ_{h,1/2}` are formed
  with the same `V_0` (`Label.boxReferenceData`), so that in this gauge they are the two hypotheses:
  `‖B'‖ < δ'_n` for `B' = (1/i) log(V^{(N)}V_0⁻¹)`, and the regularity of `D_h` with `a_⋆`.
* `Label.IsSmallOld.operationGaugeProduct` is not used: `lem:operation-tests` assumes the tests of
  the box only, and proves that the other factors of `Π^Θ_X` equal one.  So
  `MinimiserConstants.IsStageFieldConstant.exists_gauge_labelData_newBackground`, which assumes
  `Π^Θ_X ≠ 0`, does not apply.

## References

* Core, `lem:operation-tests` (its proof), `def:box-fluctuation`(i), (iv), (v),
  `prop:box-pair`(iii), `lem:label-data-real`, `lem:logarithm`.
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.IsSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The gauge of the box for `lem:label-data-real`** (Core, the proof of `lem:operation-tests`,
"The box", with `def:box-fluctuation`(iv), (v)). Let `z` be a real centre of the box of `X` at which
`boxGauge` is the Core's `u₀`, let `δ'_n ≤ r_G`, and let `W = V^{(N)}` be data at which `φ_Λ` does
not vanish, with the outer field of `z` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X`. Then
there is a gauge transformation `v`, constant on the blocks of the last sequence and trivial off
`Λ_X`, such that

* the data `D_h` of `W^v` are regular on `W_h^{∼3}` with the constant `a_⋆`;
* on `𝐁_0` the field `B' = (1/i) log(W^v V_0⁻¹)` is defined, has values in `𝔤`, and is smaller than
  `δ'_n`. -/
theorem exists_blockGauge_boxFields {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    {R : SignedPerm (Fin 4)} {s B₃ : ℝ} {z : BoxPairCentre C n G}
    (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤) (H : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃)
    (hu : ℓ.IsBoxGaugeAt P X 𝔫 z)
    (hGz : 𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z)
    (hδ : P.δ' n ≤ r) {W : Data G C.toScales}
    (hz : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), z.outer b.1 b.2 = W n b.1 b.2)
    (hφ : hX.boxFactor hL 𝔫 R s W ≠ 0) :
    ∃ v : Site C.size → G.carrier, (hX.stageSeq hL P.depth).cellGauge v = v ∧
      (∀ x ∉ ℓ.treatedBox P.toOperationParams X, v x = 1) ∧
      IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
        (ℓ.boxHalfData P X (W.gauge v)) P.aStar ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
        ‖(((W.gauge v i b.1 b.2 : GLN) *
          (ℓ.boxPairReferenceAt P X 𝔫 R s z z.outer.toConfig i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1 ∧
        (W.gauge v).toComplex.bondRows (ℓ.boxPairReferenceAt P X 𝔫 R s z z.outer.toConfig) i b ∈
          G.lie ∧
        ‖(W.gauge v).toComplex.bondRows (ℓ.boxPairReferenceAt P X 𝔫 R s z z.outer.toConfig) i b‖ <
          P.δ' n := by
  have hdef := isBoxDefinedAt_of_boxFactor_ne_zero hφ
  obtain ⟨v, hv, hvΛ, -, hvT⟩ :=
    hX.exists_blockGauge_eq_on_boxTree hL R (ℓ.boxReferenceData P X 𝔫 R s z.outer) W
  -- `W^v` is `W` on the bonds which the box reads
  have hz' : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), z.outer b.1 b.2 = W.gauge v n b.1 b.2 := by
    intro b hb
    have hb' := not_or.1 (mt Scales.mem_bondsMeeting.2 (mem_sdiff.1 hb).2)
    rw [Data.gauge_apply_of_le _ _ ℓ.ord_le]
    exact (hz b hb).trans
      ((congrArg₂ (fun g g' ↦ g * _ * g'⁻¹) (hvΛ _ hb'.1) (hvΛ _ hb'.2)).trans (by simp)).symm
  have hφ' : hX.boxFactor hL 𝔫 R s (W.gauge v) ≠ 0 :=
    (hX.boxFactor_gauge_of_minimiserSetting hL hS R s W v).trans_ne hφ
  have hV₀ {i : ℕ} {hi : i ≤ C.k} {b} (hb : b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨
      b ∈ hX.boxBonds hL i hi) : ℓ.boxPairReferenceAt P X 𝔫 R s z z.outer.toConfig i b.1 b.2 =
        (ℓ.boxReferenceData P X 𝔫 R s z.outer i b.1 b.2 : GLN) :=
    H.boxPairReferenceAt_eq_boxReferenceData hu hX hL hb
  have hT : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
      (W.gauge v i b.1 b.2 : GLN) = ℓ.boxPairReferenceAt P X 𝔫 R s z z.outer.toConfig i b.1 b.2 :=
    fun i hi b hb ↦ (congrArg Subtype.val (hvT i hi b hb)).trans (hV₀ (.inl hb)).symm
  refine ⟨v, hv, hvΛ, hX.isRegularData_boxHalfData_of_boxFactor_ne_zero hL hε H hu hz' hT hφ',
    fun i hi b hb ↦ ?_⟩
  obtain ⟨hdev, hlog⟩ := hX.norm_bondRows_boxPairReferenceAt_lt hL H hGz hz'
    (fun b hb ↦ congrArg Subtype.val (hz' b hb)) hφ' hT hb
  refine ⟨hdev, ?_, hlog⟩
  rw [ComplexData.bondRows_toComplex (hV₀ (.inr hb))] at hlog ⊢
  rw [hV₀ (.inr hb)] at hdev
  refine bondLog_mem_lie hr ((bondDeviation_le_ofReal_norm_bondLog ?_).trans
    (ENNReal.ofReal_le_ofReal (hlog.le.trans hδ)))
  rwa [bondDeviation_eq_ofReal, ENNReal.ofReal_lt_one]

end Label.IsSmallOld

end CoreLean.WilsonLoop
