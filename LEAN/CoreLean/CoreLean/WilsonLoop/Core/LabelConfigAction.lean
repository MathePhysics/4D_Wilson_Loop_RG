module

public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.LabelDataAverages
public import CoreLean.WilsonLoop.Core.LabelDataRealExists
public import CoreLean.WilsonLoop.Core.StageAction

/-!
# The action along the stages of the label at a real pair — `prop:lumped-real`, step (1)

The configurations `c^{(m)}_X` of `def:label-data` are the minimal configurations of the successive
sequences for the data `𝖵^{(m)}_X`.  The action does not increase with the stage: `c^{(m)}_X` has
the data of the stage `m + 1` as well, since the averages of `𝖵^{(m)}_X` on `𝖼(D_j)` are
`𝖵^{(m+1)}_X`, and it is regular for the sequence of the stage `m + 1` with a constant larger by the
factor `L³`.  So it competes with `c^{(m+1)}_X`.  This is `lem:stage-action`, applied up to `N`
times.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_action_realLabelConfig_le`:
  `A_X(c^{(m')}_X) ≤ A_X(c^{(m)}_X)` for `m ≤ m'`, for data which are regular at every stage.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_action_realLabelConfig_le`: the same under
  the hypotheses of `lem:label-data-real`.

## Implementation notes

* The Core cites the hypotheses of `lem:stage-action` for the data: they agree on the common bonds,
  and their averages on `𝖼(D_j)` are the data of the next stage.  Both together say that
  `c^{(m)}_X` has the data of the stage `m + 1`
  (`Label.IsSmallOld.exists_realLabelConfig_mem_fieldsWithData`), which is what is used here.

## References

* Core, `prop:lumped-real` (the proof, "The local part", (1)), `lem:stage-action`, `def:label-data`,
  `lem:label-data-real`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The action does not increase along the stages of the label** (Core, `prop:lumped-real`, "The
local part", (1); `lem:stage-action` for the data of `def:label-data`).  There is `c > 0`, depending
on `G`, `r_G` and `L` only, with the following property.  Let `thm:minimiser` hold at the numbers of
the tests, and let `V` be data and `B` coordinates, `‖B_j‖_∞ ≤ c`, for which the data of every stage
are regular on the support `X ∩ W⁺` with a constant `0 ≤ a ≤ a^v_1`, `B₃a ≤ c`, `L³B₃a ≤ a^v_0`.
Then `A_X(c^{(m')}_X) ≤ A_X(c^{(m)}_X)` for `m ≤ m'`, `h + m' ≤ n`, the actions on the support. -/
theorem Label.IsSmallOld.exists_action_realLabelConfig_le (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {hG : G.LieInput} {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
      (hL : 28 ≤ C.L) {V : Data G C.toScales} {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG} {a : ℝ},
      0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ c → (L : ℝ) ^ 3 * (K.B₃ * a) ≤ K.a₀v →
      (∀ m, P.oldOrder n + m ≤ n → IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
        (ℓ.componentSupport X) (hX.realLabelData hL 𝔫 V B m) a) →
      (∀ m hm, ‖B.toForms m hm‖ ≤ c) → ∀ {m m' : ℕ}, m ≤ m' → P.oldOrder n + m' ≤ n →
        (hX.realLabelConfig hL 𝔫 V B m').action ≤ (hX.realLabelConfig hL 𝔫 V B m).action := by
  obtain ⟨c, hc, Hdata⟩ := exists_realLabelConfig_mem_fieldsWithData hr L
  refine ⟨c, hc, ?_⟩
  intro hG K eMc C 𝔫 hS n ℓ P X hX hL V B a ha haK hac ha₀ hV hB m m' hmm' hm'
  have hBa := mul_nonneg K.B₃_nonneg ha
  induction m', hmm' using Nat.le_induction with
  | base => exact le_rfl
  | succ m' _ ih =>
    refine le_trans ?_ (ih (by omega))
    have hmem := localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK
      (hV m' (by omega))
    have hdata := Hdata hS hX hL ha haK hac hV hB m'.le_succ hm'
    have hmin := (hS.minimiserHyp_stageLocalSeq hX hL (m' + 1)).isMinimal_measurableAxialMinimiser
      𝔫.𝔱 ((hV (m' + 1) hm').mono (haK.trans hS.a₁v_eq.ge))
    refine isMinOn_iff.1 hmin.2 _ ⟨regularFields_mono ?_
      ((hX.isGrowthAt_stageLocalSeqOn hL 𝔫 _ m').regularFields_subset hBa hmem.1), hdata⟩
    rw [hS.a₀v_eq, hS.L_eq]
    exact ha₀

variable {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ} {Q : LocalisedBackgroundConstants}
  {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The action does not increase along the stages of the label at a real pair** (Core,
`prop:lumped-real`, "The local part", (1): `A_X(c^{(0)}) ≥ A_X(c^{(N)})`), under the hypotheses of
`lem:label-data-real` (`HasSupportMovedMinimiser.exists_isRegularData_realLabelData`), for the
configurations formed from the data `W = 𝖵^{(N)}_X` of the last stage. -/
theorem HasSupportMovedMinimiser.exists_action_realLabelConfig_le (hK : K.IsMinimalOrbit hr hG)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧
      0 < cX ∧ ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F B' B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F.toComplex ∧
        ∀ m m', m ≤ m' → P.oldOrder n + m' ≤ n →
          (hX.realLabelConfig hL 𝔫 W B m').action ≤ (hX.realLabelConfig hL 𝔫 W B m).action := by
  obtain ⟨a₀, δ, ha₀, hδ, H⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  obtain ⟨c, hc₀, Hact⟩ := Label.IsSmallOld.exists_action_realLabelConfig_le hr L
  have ha₁v := K.a₁v_pos
  have ha₀v := K.a₀v_pos
  obtain ⟨a₁, ha₁, h₁, h₂, h₃⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
    (eventually_const_mul_le_nhdsGT_zero 2 ha₁v).and <|
    (eventually_const_mul_le_nhdsGT_zero (K.B₃ * 2) hc₀).and
      (eventually_const_mul_le_nhdsGT_zero ((L : ℝ) ^ 3 * (K.B₃ * 2)) ha₀v)).exists
  refine ⟨min a₀ a₁, δ, lt_min ha₀ ha₁, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨haa₀, haa₁⟩ := le_min_iff.1 haa
  obtain ⟨c₁₀', cX, hc₁₀', hle, hcX, H⟩ := H a ha haa₀
  refine ⟨c₁₀', min cX c, hc₁₀', hle, lt_min hcX hc₀, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F B' B hF
  obtain ⟨hsX, hsc⟩ := le_min_iff.1 hsize
  obtain ⟨W, hW, hreg⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsX R V F B' B hF
  have hB₃ := K.B₃_nonneg
  rw [hPa] at hreg
  refine ⟨W, hW, fun m m' hmm' hm' ↦ Hact h𝔫 hX hL (by positivity)
    ((mul_le_mul_of_nonneg_left haa₁ two_pos.le).trans h₁) ?_ ?_ hreg
    (fun m hm ↦ (hF.norm_coord_le m hm).trans
      ((Label.le_of_labelDataSize_le hε.le hsc).2.2 _ (Nat.le_add_right _ _) hm)) hmm' hm'⟩
  · exact le_trans (by rw [mul_assoc]; gcongr) h₂
  · exact le_trans (by rw [mul_assoc, mul_assoc K.B₃]; gcongr) h₃

end CoreLean.WilsonLoop
