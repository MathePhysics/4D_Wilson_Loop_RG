module

public import CoreLean.WilsonLoop.Core.FluctuationCubes
public import CoreLean.WilsonLoop.Core.TreatedMeasure
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceOpNorm

/-!
# The mass of the measure of a treated component

The mass `m_X` of the factor in `(B', (B_j), (A'_j))` of the measure `μ_X^r` with the weight `exp(-(γ₀/8) ∑_j ∑_b tr A'_j(b)²)` (Core, `BALABAN_CORE.tex`, `prop:lumped-real` and the proof of `lem:component-cost`, "The mass `m_X`"). The fluctuation
field of the box and the coordinates of the stages have at most the mass one if the thresholds are at most `1/2`, and the outer variables contribute a Gaussian integral.

* `Label.stageVariableMeasure_univ_le_one`: the coordinates of a stage.
* `Label.IsSmallOld.lintegral_exp_fluctVariableMeasure_le`: the bound of `m_X`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop.Label

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}

/-- **The mass of the coordinates of a stage is at most one** if the threshold `δ'_j` is at most `1/2` (Core, the proof of `lem:component-cost`). -/
theorem stageVariableMeasure_univ_le_one {j : ℕ} {hj : j < n} (hg : 0 < 𝔫.g j) (hδ : P.δ' j ≤ 1 / 2) : ℓ.stageVariableMeasure P X 𝔫 j hj Set.univ ≤ 1 := by
  rw [stageVariableMeasure_univ hg]
  refine pow_le_one₀ zero_le ((measure_mono fun Y hY ↦ ?_).trans (InnerProductSpace.volume_ball_le_one (0 : LieSpace 𝔫.cubeTest.hG) hδ))
  exact mem_ball_zero_iff.2 ((LieSpace.norm_le_norm_val Y).trans_lt hY)

variable [CompactSpace G.carrier]

/-- **The mass `m_X`** (Core, the proof of `lem:component-cost`): the integral of the weight of the outer variables against the measure of `(B', (B_j), (A'_j))` is at most the product of the Gaussian integrals over the outer variables. -/
theorem IsSmallOld.lintegral_exp_fluctVariableMeasure_le (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (t : ℕ → ℝ≥0∞) (R : SignedPerm (Fin 4)) (hg : ∀ m < P.depth, 0 < 𝔫.g (P.oldOrder n + m))
    (hδ : ∀ m < P.depth, P.δ' (P.oldOrder n + m) ≤ 1 / 2) {γ : ℝ} (hγ : 0 < γ) :
    ∫⁻ f, ENNReal.ofReal (Real.exp (-(γ / 8) * ∑ m, ∑ b, ‖f.2.2 m b‖ ^ 2)) ∂hX.fluctVariableMeasure hL 𝔫 t R ≤
      ENNReal.ofReal (∏ m : Fin P.depth, Real.sqrt (8 * Real.pi / γ) ^ (Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG) * #(ℓ.componentOuterBonds X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)))) := by
  -- the weight is a product over the stages
  obtain ⟨w, hw⟩ : ∃ w : ∀ m : Fin P.depth, (ℓ.componentOuterBonds X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG) → ℝ≥0∞, w = fun m A ↦ ENNReal.ofReal (Real.exp (-(γ / 8) * ∑ b, ‖A b‖ ^ 2)) := ⟨_, rfl⟩
  have hwm : ∀ m, Measurable (w m) := fun m ↦ by
    rw [hw]
    fun_prop
  have hprod : ∀ f : hX.FluctVariables hL 𝔫 R, ENNReal.ofReal (Real.exp (-(γ / 8) * ∑ m, ∑ b, ‖f.2.2 m b‖ ^ 2)) = ∏ m, w m (f.2.2 m) := fun f ↦ by
    rw [hw, mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  have hPm : Measurable fun A : ∀ m : Fin P.depth, ℓ.componentOuterBonds X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG ↦ ∏ m, w m (A m) :=
    Finset.measurable_fun_prod _ fun m _ ↦ (hwm m).comp (measurable_pi_apply m)
  rw [lintegral_congr hprod, fluctVariableMeasure]
  refine (lintegral_prod (fun f : hX.FluctVariables hL 𝔫 R ↦ ∏ m, w m (f.2.2 m)) (hPm.comp (measurable_snd.comp measurable_snd)).aemeasurable).trans_le ?_
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ A, ∏ m, w m (A m) ∂Measure.pi fun m : Fin P.depth ↦ ℓ.cplVariableMeasure X 𝔫 (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2) (t (P.oldOrder n + m)) := ⟨_, rfl⟩
  refine (lintegral_mono (g := fun _ ↦ I) fun B ↦ ?_).trans ?_
  · refine (lintegral_prod (fun q : (∀ m : Fin P.depth, ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG) ×
      (∀ m : Fin P.depth, ℓ.componentOuterBonds X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG) ↦ ∏ m, w m (q.2 m)) (hPm.comp measurable_snd).aemeasurable).trans_le ?_
    refine (lintegral_mono (g := fun _ ↦ I) fun _ ↦ hI.ge).trans ((lintegral_const I).trans_le ?_)
    rw [Measure.pi_univ]
    exact mul_le_of_le_one_right' (prod_le_one₀ (fun _ _ ↦ zero_le) fun m _ ↦ stageVariableMeasure_univ_le_one (hg m m.2) (hδ m m.2))
  rw [lintegral_const]
  refine (mul_le_of_le_one_right' (hX.boxVariableMeasure_univ_le_one hL _ R)).trans ?_
  rw [hI, lintegral_fintype_prod_eq_prod (fun m ↦ hwm m), ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
  refine prod_le_prod fun m _ ↦ (lintegral_mono' (cplVariableMeasure_le _) le_rfl).trans ?_
  rw [hw, LieSpace.lintegral_exp_neg_sum_sq hγ, Fintype.card_coe]

end CoreLean.WilsonLoop.Label

end
