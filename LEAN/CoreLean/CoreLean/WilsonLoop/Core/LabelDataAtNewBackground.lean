module

public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground

/-!
# The data of the label at the pair of the new background

`def:label-data` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) defines the data
`𝖵^{(m)}_X[𝐔]` of the label at a pair, for complex data, about the regular data of its real part
(`Label.IsSmallOld.pairLabelData`).  `lem:label-data-background` is proved in
`Core/LabelDataNewBackground.lean` for the recursion with values in `G`
(`Label.IsSmallOld.realLabelData`), and the two recursions agree at small data
(`Label.IsSmallOld.exists_pairLabelData_eq`).  This file joins the two: where the factor `Π^Θ_X`
does not vanish the data and the coordinates of the stages are small, by the tests `φ_m` and `χ'_j`,
and `𝖵^{(0)}_X[U_n]` itself is the data of the label.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsLabelPairConstant`: a number for which the data at a
  real pair are those with values in `G`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_isLabelPairConstant`: such numbers exist, together
  with the property of `eq:preparatory-field`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.norm_lieForm_labelCoordinates_le`: the coordinates `g_jB_j`
  are at most `4 δ'_j`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsLabelPairConstant.pairLabelData_newBackground`: the
  last statement of `lem:label-data-background` for `𝖵^{(0)}_X[U_n]`.

## References

* Core, `def:label-data`, `lem:label-data-background`, `def:preparatory-tests`(i), (iii), (v),
  `eq:operation-factors`, `lem:logarithm`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

omit [NeZero N] [CompactSpace G.carrier] in
/-- Data with values in `G` are determined by their embedding. -/
theorem Data.toComplex_injective {S : Scales} :
    Function.Injective (Data.toComplex : Data G S → ComplexData N S) := fun V V' h ↦ by
  funext i μ y
  exact Subtype.ext ((V.toComplex_apply i μ y).symm.trans
    ((congrFun (congrFun₂ h i μ) y).trans (V'.toComplex_apply i μ y)))

open Label Label.IsSmallOld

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
      ((C.pi n ℓ.ord_le).unionSites X) (hX.realLabelData hL 𝔫 Z.data Z.coord (m + 1)) c) →
    (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ 4 * c) → ∀ m,
      hX.pairLabelData hL 𝔫 Z Z.data.toComplex Z.coord.toForms m =
        (hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex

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

/-! ### The coordinates -/

variable {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

omit [NeZero N] in
/-- **The coordinates `g_jB_j` are at most `4 δ'_j`** (Core, `def:preparatory-tests`(iii), (v),
`lem:logarithm`(ii)): where `χ'_j ≠ 0`, for `δ'_j ≤ a_8/(5π)`, they are at most
`(π/2) (5/2) δ'_j`. -/
theorem Label.IsSmallOld.norm_lieForm_labelCoordinates_le
    {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} (hκ : 0 < 𝔫.κs) (hκ' : 𝔫.κs ≤ 1 / 4)
    (V : Data G C.toScales) {m : ℕ} (hm : P.oldOrder n + m < n)
    (hδ : P.δ' (P.oldOrder n + m) ≤ fluctCoordRadius 𝔫.cubeTest.r C.L / (5 * Real.pi))
    (h : hX.stageDeviationTest hL 𝔫 m hm
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0) :
    ‖(hX.labelCoordinates hL 𝔫 V).toForms m hm‖ ≤ 4 * P.δ' (P.oldOrder n + m) := by
  have hδ₀ := P.δ'_pos (P.oldOrder n + m)
  refine (norm_lieForm_le_iff (by positivity)).2 fun ⟨b, hb'⟩ ↦ ?_
  obtain ⟨b, hb, rfl⟩ := exists_mem_stageStarBonds ⟨b, hb'⟩
  have hd := norm_sub_one_le_of_stageDeviationTest_ne_zero hκ hκ' h hb
  rw [labelCoordinates, stageScaledCoordinate_apply hb]
  refine (GaugeGroup.LieSpace.norm_val_logChart_le _ 𝔫.cubeTest.hr (hd.trans ?_)).trans ?_
  · refine le_trans ?_ (fluctCoordRadius_div_two_pi_le 𝔫.cubeTest.hr.pos C.L_pos)
    refine (mul_le_mul_of_nonneg_left hδ (by norm_num)).trans_eq ?_
    field_simp
  · refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
    nlinarith [Real.pi_lt_d2]

/-! ### The lemma -/

namespace MinimiserConstants.IsLabelPairConstant

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ}
  (hp : K.IsLabelPairConstant hr hG c) (hc : K.IsStageFieldConstant hr hG c) {eMc : ℕ}
  (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (hκ : 0 < 𝔫.κs)
  (hκ' : 𝔫.κs ≤ 1 / 4) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  {R : SignedPerm (Fin 4)} {s : ℝ} {z : BoxPairCentre C n G} {B₃ : ℝ}
  {Vn : Config N (C.cellNum n)}

include hp hc hS h𝔱 hκ hκ' in
/-- **The data of the label at the pair of the new background** (Core, `lem:label-data-background`,
the last statement), for the data `𝖵^{(0)}_X[U_n]` of `def:label-data` at the pair.  The hypotheses
are those of `IsStageFieldConstant.exists_labelData_newBackground`, and the centre `Z` of the
recursion is the pair itself, which is real: its data are `𝖵^{(N)}_X[U_n]` and its coordinates the
`g_jB_j` at `V`, and it consists of bases of the background field.

The data are regular with the constant `2a_⋆` at the stages, as `φ_m ≠ 0`, and the coordinates are
at most `4 δ'_j`, as `χ'_j ≠ 0`.  So the recursion is the one with values in `G`. -/
theorem pairLabelData_newBackground (hP : 2 * P.aStar ≤ c)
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
        ℓ.boxPairReferenceAt P X 𝔫 R s z Vn i b.1 b.2)
    {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} (hZ : hX.IsBackgroundCentre hL 𝔫 Z)
    (hZW : Z.data.toComplex = hX.lastStageData hL 𝔫 Vn (ℓ.boxPairReferenceAt P X 𝔫 R s z Vn)
      ((ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth).toComplex.bondRows
        (ℓ.boxPairReferenceAt P X 𝔫 R s z Vn)) F.toComplex)
    (hZV : Z.coord = hX.labelCoordinates hL 𝔫 V)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) :
    hX.pairLabelData hL 𝔫 Z Z.data.toComplex Z.coord.toForms 0 i b.1 b.2 =
      (V i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  classical
  obtain ⟨W', hW', hstage, hdata⟩ := hc.exists_labelData_newBackground hS h𝔱 hκ hκ' hX hL hP hδ H
    hGz V F A hz hVn hF hΘ hT
  obtain rfl : Z.data = W' := Data.toComplex_injective (hZW.trans hW'.symm)
  -- the factors of `Π^Θ_X`
  have hφ (m : ℕ) (hm : P.oldOrder n + m < n) := prod_ne_zero_iff.1
    (right_ne_zero_of_mul (left_ne_zero_of_mul hΘ))
      ⟨m, by unfold OperationParams.oldOrder at hm; omega⟩ (mem_univ _)
  have h₂ (m : ℕ) (hm : P.oldOrder n + m < n) := left_ne_zero_of_mul
    (left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul (hφ m hm))))
  have hδ' (m : ℕ) (hm : P.oldOrder n + m < n) : P.δ' (P.oldOrder n + m) ≤ c :=
    hδ _ (Nat.le_add_right _ _) hm
  have key := hp.pairLabelData_eq 𝔫 hS hX hL hZ (fun m hm ↦ ?_) (fun m hm ↦ ?_) 0
  · rw [key, Data.toComplex_apply, hZV, hdata i hi b hb hbX]
  · -- the data of the stages are regular with the constant `2 a_⋆`
    have H' := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
    rw [hZV, (hstage (m + 1) hm).1.isRegularData_iff H'.two_mul_L_le H'.hasCollar,
      stageData_succ hm]
    exact (ite_ne_right_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul (hφ m hm)))).1.mono hP
  · rw [hZV]
    refine (norm_lieForm_labelCoordinates_le hκ hκ' V hm ?_ (h₂ m hm)).trans
      (mul_le_mul_of_nonneg_left (hδ' m hm) (by norm_num))
    obtain rfl := hS.L_eq
    obtain rfl := hS.r_eq
    exact (hδ' m hm).trans hp.le_radius

end MinimiserConstants.IsLabelPairConstant

end CoreLean.WilsonLoop
