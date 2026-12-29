module

public import CoreLean.RAF5
public import CoreLean.WilsonLoop.Core.StepCriticalScale

/-!
# The real block data of a step without large fields

## Main statements

* `IsLocalisationSetting.blockField_eq_move` reads the block field on the full layer.
* `IsLocalisationSetting.isRegularData_blockData` gives the plaquette bound for
  the moved data.
* `IsLocalisationSetting.isMinimal_blockBackground` identifies the selected
  minimiser at those data.

## References

* Core `prop:action-fluctuation`, `eq:coordinates-constant`, `thm:minimiser`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge
  RetainedUnit RetainedVariational SupportField

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} {σ : ℓ.StepChoice hk} {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {K : MinimiserConstants G r L} {eMc : ℕ}
  {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ}
  {κ c ε₁ a₈ : ℝ} {P : RetainedSmallField.BlockSizeData}
  {B : Form1 N (C.cellNum n)}

local notation "E" => C.stepBonds hk σ.region
local notation "T" => ℓ.toDomainSeq.toSeqDom

/-- At order `n` the full old sequence is the torus sequence. -/
theorem Label.NoLargeFields.toDomainSeq_eq_torus (h : ℓ.NoLargeFields) :
    ℓ.toDomainSeq = DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 n ℓ.ord_le := by
  apply DomainSeq.ext
  funext j
  rw [DomainSeq.torus_Ω]
  split_ifs with hj
  · exact h.Ω_eq_univ hj
  · exact ℓ.Ω_of_lt _ (by omega)

namespace HistoryTests.BoundaryChangeStep.IsLocalisationSetting

variable (h : S.IsLocalisationSetting K hr hG eMc P c κ ε₁)

include h

/-- The averages of the background are the evaluation field on the old layer,
and have plaquette deviations at most `2 B₃ ε₁` (Core `prop:regular-averages`). -/
theorem old_averages (hn : 1 ≤ n) :
    layerData T (S.background.toConfig.cast ℓ.toDomainSeq.size_eq_N0) =
      (Data.ofLayer n S.evaluationField).toLayer ℓ.toDomainSeq ∧
    IsRegularData hr ℓ.toDomainSeq Finset.univ (Data.ofLayer n S.evaluationField)
      (2 * (K.B₃ * ε₁)) := by
  have fit := h.minimiserSetting.fits h.minimiserSetting.eMc_le_eM (by decide) ℓ.toDomainSeq
  have hε := h.isStepSetting.le_a₁v_of_one_le K.one_le_B₃
  rw [h.minimiserSetting.a₁v_eq] at hε
  have hc := (K.B₃_mul_lt_a₀v hε).le.trans fit.a₀v_le_regAvgSmallConst
  have hα := mul_nonneg K.B₃_nonneg h.isStepSetting.nonneg
  have hreg : restrict Finset.univ S.background ∈
      regularFields ℓ.toDomainSeq Finset.univ hG (K.B₃ * ε₁) :=
    (restrict_univ_mem_regularFields_iff hG hα _).2 (h.old_regular_critical hn le_rfl).1
  have he : S.evaluationField = fieldAverage C.toScales hr n hk.le S.background := by
    rw [S.evaluationField_eq, h.minimiserSetting.cubeTest_eq]
    rfl
  rw [he]
  constructor
  · apply ((restrict_univ_mem_constraintSet_iff hr fit.two_mul_L_le hG hα hc S.background).1
      ⟨hreg, ?_⟩).1.2
    rw [h.noLargeFields.toDomainSeq_eq_torus]
    exact DomainSeq.restrict_univ_mem_fieldsWithData_torus_ofLayer hr hk.le _
  · rw [h.noLargeFields.toDomainSeq_eq_torus] at hreg ⊢
    exact DomainSeq.isRegularData_torus_ofLayer_fieldAverage hk.le hα hc hreg

/-- The block field is obtained by moving the old averages on the step bonds
and leaving all other bonds fixed (Core `prop:action-fluctuation`). -/
theorem blockField_eq_move (hB : ∀ μ x, B μ x ∈ G.lie) :
    (S.blockField B hB).toConfig = AverageHolo.moveC S.evaluationField.toConfig
      (fun μ x ↦ if (μ, x) ∈ E then B μ x else 0) := by
  funext μ x
  by_cases hb : (μ, x) ∈ E
  · simp only [GField.toConfig, S.blockField_apply_of_mem hb, AverageHolo.moveC, ite_eq_left hb]
    rfl
  · simp only [GField.toConfig, S.blockField_apply_of_notMem hb, AverageHolo.moveC, ite_eq_right hb,
      S.evaluationField_apply_of_notMem h.minimiserSetting h.noLargeFields h.isStepSetting hb]
    ext1
    simp

/-- The block data are regular on the real ball of Core `eq:coordinates-constant`.
With the normalised Hilbert–Schmidt norm the move costs at most `8 ‖B‖`. -/
theorem isRegularData_blockData (hn : 1 ≤ n) (hε : 4 * (K.B₃ * ε₁) ≤ K.a₁v)
    (ha : 16 * a₈ ≤ K.a₁v) (hl : a₈ ≤ Real.log 2)
    (hB : ∀ μ x, B μ x ∈ G.lie) (hb : ‖B‖ < a₈) :
    IsRegularData hr ℓ.toDomainSeq Finset.univ (S.blockData B hB) K.a₁v := by
  have hreg := (h.old_averages hn).2
  rw [h.noLargeFields.toDomainSeq_eq_torus, DomainSeq.torus_isRegularData_univ_iff,
    Data.ofLayer_same] at hreg
  rw [h.noLargeFields.toDomainSeq_eq_torus, DomainSeq.torus_isRegularData_univ_iff,
    S.blockData_self]
  rintro ⟨x, μ, ν⟩ hμ
  specialize hreg (x, μ, ν) hμ
  rw [coe_plaqDev] at hreg ⊢
  rw [h.blockField_eq_move]
  let A : Form1 N (C.cellNum n) := fun μ x ↦ if (μ, x) ∈ E then B μ x else 0
  have hA : ∀ μ x, A μ x ∈ G.lie := by
    intro μ x
    unfold A
    split
    · exact hB _ _
    · exact G.zero_mem_lie
  have hδ := hs_plaq_moved_le S.evaluationField.toConfig A μ ν x (by
    intro W hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl <;> exact S.evaluationField.isGField_toConfig _ _) hA
    (b := ‖B‖) (by
      intro ρ z
      unfold A
      split
      · exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)
      · simp)
    (hb.le.trans (hl.trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])))
  refine le_trans ?_ (show 2 * (K.B₃ * ε₁) + 8 * ‖B‖ ≤ K.a₁v by linarith)
  refine le_trans ?_ (add_le_add hreg hδ)
  exact le_of_eq_of_le (congrArg hs (by abel)) (hs_add_le _ _)

/-- On the full torus the block background at positive order is the selected
minimal field for regular block data (Core `thm:minimiser`(i)). -/
theorem isMinimal_blockBackground (hn : 1 ≤ n) {hB : ∀ μ x, B μ x ∈ G.lie}
    (hv : IsRegularData hr ℓ.toDomainSeq Finset.univ (S.blockData B hB) K.a₁v) :
    IsMinimal hr ℓ.toDomainSeq Finset.univ hG K.a₀v (S.blockData B hB)
      (restrict Finset.univ (S.blockBackground B hB)) := by
  have fit := h.minimiserSetting.fits h.minimiserSetting.eMc_le_eM (by decide) ℓ.toDomainSeq
  have Hmin := h.minimiserSetting.isMinimalOrbit.minimalOrbit_univ fit
  have hw : ℓ.supportPlus = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    exact (mem_bondsIn.mp (ℓ.containsΩOneBonds_supportPlus (0, x)
      (Or.inl (show x ∈ ℓ.Ω 1 by rw [h.noLargeFields.Ω_eq_univ hn]; exact Finset.mem_univ _)))).1
  have hl := ℓ.toDomainSeq.containsLayerBlocks_univ
  have hΩ := ℓ.toDomainSeq.containsΩOneBonds_univ
  rw [blockBackground, Label.backgroundField, Label.background_of_ord_ne_zero _ _ (by omega),
    hw, restrict_extend, h.minimiserSetting.cubeTest_eq]
  change IsMinimal _ _ _ _ _ _ (measurableAxialMinimiser hr _ _ hG H.𝔱 K.a₀v K.a₁v _)
  rw [measurableAxialMinimiser_eq_of_le fit.two_mul_L_le hl hΩ Hmin K.a₁v_pos.le K.a₀v_pos.le
      fit.a₀v_le_regAvgSmallConst]
  exact isMinimal_axialMinimiser fit.two_mul_L_le hl hΩ Hmin K.a₁v_pos.le hv

end HistoryTests.BoundaryChangeStep.IsLocalisationSetting

end CoreLean.WilsonLoop
