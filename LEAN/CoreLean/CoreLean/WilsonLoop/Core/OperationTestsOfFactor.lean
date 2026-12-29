module

public import CoreLean.WilsonLoop.Core.GaugeOfBoxes
public import CoreLean.WilsonLoop.Core.OperationTestsConstants

/-!
# The data of the label where the factor of the operation does not vanish

`lem:operation-tests` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) starts from fields at
which the listed tests of a small and old component `X` do not vanish.  They are factors of
`Π^Θ_X`, but for the test function `χ_n` of the label, so that the lemma holds at the fields at
which `Π^Θ_X` and `χ_n` do not vanish, with the coordinates `g_jB_j` of the field.  So the
data of all `U^{(m)}_{n,X}` are regular with the constant `2a_⋆` there.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.norm_lieForm_labelCoordinates_lt_δ'`: `g_j‖B_j‖_∞ < δ'_j`
  where `Π^Θ_X ≠ 0`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.operationTestsHold_of_operationGaugeProduct_ne_zero`: the
  tests of `lem:operation-tests` hold there.
* `CoreLean.WilsonLoop.MinimiserConstants.IsOperationTestsConstants.isRegularData_stageLocalData`:
  the data of the stages at the fields of the label are regular with `2a_⋆`.

## Implementation notes

* **The bound of the coordinates.**  The test `χ'_j` of `def:preparatory-tests`(iii) alone gives
  `g_j‖B_j‖ ≤ (5π/4) δ'_j` (`norm_lieForm_stageScaledCoordinate_le_δ'`).  The bound `δ'_j` of the
  Core is that of the characteristic function `χ'^{(j)}` of (v), which is a factor of `ψ_j` too.
* **The coordinates of the field.**  The hypotheses `Label.IsSmallOld.OperationTestsHold` are for
  any coordinates of the fields of the stages; here they are `Label.IsSmallOld.labelCoordinates`.

## References

* Core, `lem:operation-tests`, `def:preparatory-tests`(iii), (v), `eq:stage-factors`,
  `eq:operation-factors`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ} {V : Data G C.toScales}
  {A : (j : ℕ) → Form1 N (C.cellNum j)} {m : ℕ} {hm : P.oldOrder n + m < n}

/-! ### The coordinates of the stages -/

/-- **`g_j‖B_j(b)‖ < δ'_j` where `χ'^{(j)} ≠ 0`** (Core, `def:preparatory-tests`(v)), for
`κ_s ≤ 1/4` and `δ'_j ≤ a_8/(5π)`: `χ'^{(j)}` is the characteristic function of this bound on
`D*_j`. -/
theorem norm_val_stageScaledCoordinate_lt (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4)
    (hδ : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (hg : 𝔫.g (P.oldOrder n + m) ≠ 0) (h : hX.stageCoordinateTest hL 𝔫 m hm V ≠ 0)
    (b : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds) :
    ‖val (hX.stageScaledCoordinate hL 𝔫 m hm V b)‖ < P.δ' (P.oldOrder n + m) := by
  classical
  obtain ⟨hdev, hlt⟩ := (ite_ne_right_iff.1 h).1
  obtain ⟨b, hb'⟩ := b
  obtain ⟨b, hb, rfl⟩ := exists_mem_stageStarBonds ⟨b, hb'⟩
  rw [val_stageScaledCoordinate hκ hκ' hδ hg hdev hb, stageCoordinate,
    ite_eq_left (ite_ne_right_iff.1 hdev).1, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hg)]
  exact hlt b hb

/-- **`χ^{(j)}_cpl χ'^{(j)} ≠ 0` where `Π^Θ_X ≠ 0`** (Core, `eq:operation-factors`,
`eq:stage-factors`), at the data `V^{(m)}` and the outer variable `A'_j`, `j = h + m`: both are
factors of `𝗀_j ψ_j`. -/
theorem stageTests_ne_zero_of_operationGaugeProduct_ne_zero
    (h : hX.operationGaugeProduct hL 𝔫 R s V A ≠ 0) (hm : P.oldOrder n + m < n) :
    ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm (A (P.oldOrder n + m)) ≠ 0 ∧
      hX.stageCoordinateTest hL 𝔫 m hm
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0 :=
  have h' := right_ne_zero_of_mul (stageFunction_ne_zero_of_operationProduct_ne_zero h hm)
  ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h'), right_ne_zero_of_mul h'⟩

omit [CompactSpace G.carrier] in
/-- Where `χ^{(j)}_cpl` does not vanish, it does not vanish at the outer variable `0`. -/
theorem stageOuterTest_zero_ne_zero {j : ℕ} {hj : j < n}
    {A : Form1 N (C.cellNum j)} (h : ℓ.stageOuterTest X 𝔫 j hj A ≠ 0) :
    ℓ.stageOuterTest X 𝔫 j hj 0 ≠ 0 := by
  classical
  refine prod_ne_zero_iff.2 fun c hc ↦ ite_ne_right_iff.2 ⟨fun b hb ↦ ?_, one_ne_zero⟩
  refine lt_of_le_of_lt ?_ ((ite_ne_right_iff.1 (prod_ne_zero_iff.1 h c hc)).1 b hb)
  simp

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {c : ℝ} {eMc : ℕ}

/-- **`g_j‖B_j‖_∞ < δ'_j` where `Π^Θ_X ≠ 0`** (Core, `def:preparatory-tests`(v)), for the
coordinates `g_jB_j` of the data `V` of the label. -/
theorem norm_lieForm_labelCoordinates_lt_δ' (hO : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (h : hX.operationGaugeProduct hL 𝔫 R s V A ≠ 0) (hm : P.oldOrder n + m < n) :
    ‖(hX.labelCoordinates hL 𝔫 V).toForms m hm‖ < P.δ' (P.oldOrder n + m) := by
  refine (pi_norm_lt_iff (P.δ'_pos _)).2 fun μ ↦ (pi_norm_lt_iff (P.δ'_pos _)).2 fun x ↦ ?_
  change ‖lieForm _ _ _ μ x‖ < _
  by_cases hx : (μ, x) ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds
  · rw [lieForm_apply_of_mem _ hx]
    exact norm_val_stageScaledCoordinate_lt hO.κs_pos hO.κs_le (hO.δ'_le_radius hm)
      (hO.g_pos hm).ne' (stageTests_ne_zero_of_operationGaugeProduct_ne_zero h hm).2 _
  · rw [lieForm_apply_of_notMem _ hx, norm_zero]
    exact P.δ'_pos _

/-- **The tests of `lem:operation-tests` hold at the outer variables `0` where `Π^Θ_X` and `χ_n` do
not vanish** (Core), at the data `V` of the label and its coordinates `g_jB_j`: the listed tests but
`χ_n` are factors of `Π^Θ_X`, and `χ^{(j)}_cpl` does not vanish at the outer variables `0`.  Those
of a term need not have values in `𝔤`, and the conclusions on the data of the label do not depend
on them. -/
theorem operationTestsHold_of_operationGaugeProduct_ne_zero (hc : K.IsStageFieldConstant hr hG c)
    (hO : K.IsStageNumbers hr hG eMc c 𝔫 P n) (h : hX.operationGaugeProduct hL 𝔫 R s V A ≠ 0)
    (hχ : 𝔫.cubeTest.testProduct n ℓ.ord_le 𝔫.κs (𝔫.ε n)
      ((C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites
        (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n))))
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n) ≠ 0) :
    hX.OperationTestsHold hL 𝔫 R s V (hX.labelCoordinates hL 𝔫 V) 0 := by
  obtain ⟨h₁, -, h₂, h₃⟩ :=
    boxFactor_ne_zero_iff.1 (boxFactor_ne_zero_of_operationProduct_ne_zero h)
  exact {
    isBoxTested := ⟨h₁, hχ⟩
    boxFluctuationTest_ne_zero := h₂.trans_ne one_ne_zero
    boxHalfFactor_ne_zero := h₃
    isStageCoordinate := fun m hm ↦ hc.isStageCoordinate_stageScaledCoordinate hX hL hm _
      (hO.isStageSettingAt hm) (stageFactor_ne_zero_of_operationProduct_ne_zero h hm)
      (stageDeviationTest_ne_zero_of_operationGaugeProduct_ne_zero h hm)
    norm_coord_lt := fun _ hm ↦ norm_lieForm_labelCoordinates_lt_δ' hO h hm
    stageOuterTest_ne_zero := fun _ hm ↦ stageOuterTest_zero_ne_zero
      (stageTests_ne_zero_of_operationGaugeProduct_ne_zero h hm).1 }

end Label.IsSmallOld

/-! ### The data of the stages -/

namespace MinimiserConstants.IsOperationTestsConstants

open Label Label.IsSmallOld

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {c₉ aStar β γ₀ : ℝ} {a : AdmissibleConstants} {M : ℕ}
  {S : ParameterSystem} {ĝ : ℕ → ℝ} {𝔫 : StageNumbers S.toCubeSystem G} {n : ℕ}
  {ℓ : Label S.toCubeSystem n} {P : ROperationParams} {c : ℝ} {V : Data G S.toScales}

/-- **The data of all `U^{(m)}_{n,X}` are regular with the constant `2a_⋆`** (Core,
`lem:operation-tests`, "The last stage", "From `m + 1` to `m`"), at the data `V` of the label at
which `Π^Θ_X` and the test function `χ_n` in `X` do not vanish.  The stages `m ≥ 1` have it by the
test `𝟏^{(m)}_X`; it is a conclusion for `m = 0`. -/
theorem isRegularData_stageLocalData (h : K.IsOperationTestsConstants hr hG eMc c₉ aStar a β M γ₀)
    (hadm : S.IsAdmissible a ĝ) (hM : S.M = M) (hγ : ĝ S.k ≤ γ₀) {hL : 28 ≤ S.L}
    (hnum : 𝔫.HasSystemNumbers n) (hβ : P.β = β) (hκ : S.κs ≤ P.β / 4) (haStar : P.aStar = aStar)
    (hdepth : P.depth = S.depth a ĝ n) (hδ' : ∀ i ≤ n, P.δ' i = a.opThreshold ĝ i)
    (hc : K.IsStageFieldConstant hr hG c) (hO : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X}
    {R : SignedPerm (Fin 4)} {A : (j : ℕ) → Form1 N (S.cellNum j)}
    (hΘ : hX.operationGaugeProduct hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V A ≠ 0)
    (hχ : 𝔫.cubeTest.testProduct n ℓ.ord_le 𝔫.κs (𝔫.ε n)
      ((S.pi n ℓ.ord_le).unionSites X ∩ (S.r n ℓ.ord_le).unionSites
        (Cubes.enlargeIter 4 ((S.r n ℓ.ord_le).inner (ℓ.Ω n))))
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n) ≠ 0)
    {m : ℕ} (hm : P.oldOrder n + m ≤ n) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((S.pi n ℓ.ord_le).unionSites X)
      (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m))
        (2 * P.aStar) := by
  refine (h S ĝ hadm hM hγ hL 𝔫 hO.minimiserSetting hO.usesMeanTransports n ℓ P X hX hnum hβ hκ
    haStar hdepth hδ' R V _ 0
      (operationTestsHold_of_operationGaugeProduct_ne_zero hc hO hΘ hχ)).isRegularData m ?_
  have := hX.isActive.depth_lt
  unfold OperationParams.oldOrder at hm
  omega

end MinimiserConstants.IsOperationTestsConstants

end CoreLean.WilsonLoop
