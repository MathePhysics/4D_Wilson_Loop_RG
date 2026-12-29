module

public import CoreLean.WilsonLoop.Core.LabelDataAverages
public import CoreLean.WilsonLoop.Core.LabelDataCentre
public import CoreLean.WilsonLoop.Core.StageAction

/-!
# The action of the configurations of the label along the stages

Step (1) of "The local part" in the proof of `prop:lumped-real` (Core, `BALABAN_CORE.tex`): `A_X(c^{(0)}) ≥ A_X(c^{(N)})` for the configurations `c^{(m)}_X` of `def:label-data`. The configuration of the stage `m` has the data of the stage `m + 1`
(`Label.IsSmallOld.exists_realLabelConfig_mem_fieldsWithData`) and is regular for its sequence, so the minimal configuration of the stage `m + 1` has at most its action.

* `Label.IsSmallOld.exists_action_realLabelConfig_le`: the action does not increase along the stages.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The action of the configurations of the label does not increase along the stages** (Core, the proof of `prop:lumped-real`, "The local part", (1), by `lem:stage-action`): there is `c > 0`, depending on `G`, `r_G`, and `L` only, such that
`A_X(c^{(m')}_X) ≤ A_X(c^{(m)}_X)` for `m ≤ m'`, `h + m' ≤ n`, if the data of every stage are regular on `X` with a constant `0 ≤ a ≤ a^v_1`, `B₃ a ≤ c`, `L³ B₃ a ≤ a^v_0`, and `‖B_j‖_∞ ≤ c`. -/
theorem exists_action_realLabelConfig_le (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {hG : G.LieInput} {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {V : Data G C.toScales} {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG} {a : ℝ}, 0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ c → (C.L : ℝ) ^ 3 * (K.B₃ * a) ≤ 𝔫.cubeTest.a₀v →
      (∀ m, P.oldOrder n + m ≤ n → IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) (hX.realLabelData hL 𝔫 V B m) a) →
      (∀ m hm, ‖B.toForms m hm‖ ≤ c) → ∀ {m m' : ℕ}, m ≤ m' → P.oldOrder n + m' ≤ n → (hX.realLabelConfig hL 𝔫 V B m').action ≤ (hX.realLabelConfig hL 𝔫 V B m).action := by
  obtain ⟨c, hc, H⟩ := exists_realLabelConfig_mem_fieldsWithData hr L
  refine ⟨c, hc, ?_⟩
  intro hG K eMc C 𝔫 hS n ℓ P X hX hL V B a ha haK hac haa hV hB m m' hmm' hm'
  induction m', hmm' using Nat.le_induction with
  | base => exact le_rfl
  | succ m' _ ih =>
    refine le_trans ?_ (ih (by omega))
    -- the configuration of the stage `m'` competes at the stage `m' + 1`
    have hreg := (hX.isGrowthAt_stageLocalSeqOn hL 𝔫 _ m').regularFields_subset (mul_nonneg K.B₃_pos.le ha) (hS.realLabelConfig_mem_regularFields ha haK (hV m' (by omega)))
    have hdata := H hS hX hL ha haK hac hV hB m'.le_succ hm'
    have hmin := (hS.minimiserHyp_stageLocalSeq hX hL (m' + 1)).toMinimiserUniquenessHyp.isMinimal_axialMinimiser 𝔫.𝔱 ((hV (m' + 1) hm').mono (haK.trans hS.a₁v_eq.ge))
    rw [← (hS.minimiserHyp_stageLocalSeq hX hL (m' + 1)).toMinimiserUniquenessHyp.measurableAxialMinimiser_eq] at hmin
    exact hmin.2 ⟨regularFields_mono haa hreg, hdata⟩

end CoreLean.WilsonLoop.Label.IsSmallOld

end
