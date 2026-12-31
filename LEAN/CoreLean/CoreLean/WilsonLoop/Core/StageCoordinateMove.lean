module

public import CoreLean.SchwarzCauchy
public import CoreLean.WilsonLoop.Core.LabelDataStageResponse
public import CoreLean.WilsonLoop.Core.LabelDataComplexAnalytic
public import CoreLean.WilsonLoop.Core.StageOuterAverages

/-!
# The data of a component as functions of the coordinates

Core, `prop:third-configuration`, `def:label-data`(iii): the data `𝖵^{(m)}_X[𝐔]` at a pair depend on the coordinates `g_jB_j` of the stages.  They are holomorphic on a polydisc whose radius `y` is a fixed number over a power of the logarithm, and the coordinates are at most `δ`, a power of the coupling.  So by Schwarz's
lemma along the segment to the coordinates zero the data are a move of the data at the coordinates zero by at most a multiple of `δ/y`, and those are the averages of the configuration of the last stage.

* `GaugeGroup.IsMoveOn.of_norm_le`: a move is at most twice the distance of the quotient from `1`.
* `HasSupportMovedMinimiser.exists_isMoveOn_pairLabelData_zero`: **the data against the data at the coordinates zero**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label RetainedVariational SequenceIndex Metric

variable {N : ℕ} {G : GaugeGroup N}

/-- **The size of a move from the distance of the quotient from `1`**: if `W` is a move of `V` by at most `1/2`, and `W V⁻¹` is within `ε` of `1`, then `W` is a move of `V` by at most `2ε`. -/
theorem _root_.CoreLean.GaugeGroup.IsMoveOn.of_norm_le {n : ℕ} {T : Finset (Fin 4 × Site n)} {V W : Config N n} {t ε : ℝ} (h : G.IsMoveOn T V t W) (ht : t ≤ 1 / 2)
    (hε : ∀ b ∈ T, ‖((W b.1 b.2 * (V b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε) : G.IsMoveOn T V (2 * ε) W := fun b hb ↦ by
  obtain ⟨B, hB, hBn, e⟩ := h b hb
  refine ⟨B, hB, ?_, e⟩
  have h₁ := hε b hb
  rw [e, mul_inv_cancel_right] at h₁
  have h₂ : ‖((expU (Complex.I • B) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 - Complex.I • B‖ ≤ ‖B‖ ^ 2 := by
    have := _root_.CoreLean.norm_exp_sub_one_sub_le (Complex.I • B) (by rw [norm_smul, Complex.norm_I, one_mul]; linarith only [hBn, ht])
    rwa [norm_smul, Complex.norm_I, one_mul] at this
  have h₃ : ‖B‖ ≤ ε + ‖B‖ ^ 2 := by
    calc ‖B‖ = ‖Complex.I • B‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ _ := by
        have := norm_sub_le (((expU (Complex.I • B) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) (((expU (Complex.I • B) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 - Complex.I • B)
        rw [sub_sub_cancel] at this
        exact this.trans (add_le_add h₁ h₂)
  have h₄ : ‖B‖ ^ 2 ≤ 1 / 2 * ‖B‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hBn.trans ht) (norm_nonneg B)
  linarith only [h₃, h₄]

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {eMc : ℕ}

/-- **The data of a stage are holomorphic in the coordinates** (Core, `def:label-data`(iii), the remark after `def:chain-pair`): for a family of coordinates which is holomorphic at a point where the objects of `def:label-data` are defined, at fixed data of the last stage. -/
theorem Label.IsSmallOld.IsLabelDataDefined.analyticAt_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {W : ComplexData N C.toScales} {A : E → Label.StageForms N C n P} {e₀ : E} (h : hX.IsLabelDataDefined hL 𝔫 Z W (A e₀)) (hA : ∀ m hm, AnalyticAt ℂ (fun e ↦ A e m hm) e₀) {m : ℕ} (hm : m ≤ P.depth) :
    ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi, AnalyticAt ℂ (fun e ↦ (hX.pairLabelData hL 𝔫 Z W (A e) m i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀ := by
  have hdep : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  induction hm using Nat.decreasingInduction with
  | self =>
    intro i hi b _
    simp only [fun e ↦ hX.pairLabelData_of_not_lt hL 𝔫 Z (W := W) (A := A e) (m := P.depth) (by omega)]
    exact analyticAt_const
  | of_succ m hm ih => exact fun i hi b hb ↦ h.analyticAt_pairLabelData_of_lt (W := fun _ ↦ W) (by omega) (hA m (by omega)) ih hi hb

/-- **The data of a component against the data at the coordinates zero** (Core, `prop:third-configuration`, `def:label-data`(iii)): there are `K_⋄ ≥ 1` and `c₀ > 0`, and for every `a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let the
regular data of the component be regular with the constant `2a` at every stage and let its coordinates vanish, let the data `W` of the last stage be a move of the regular data by at most `y`, `K_⋄^N y ≤ c_⋄`, and let the coordinates `A` at the pair be in `𝔤^c` and at most `δ`, `2δ ≤ y`.  Then the data of each stage at the
coordinates `A` are a move of those at the coordinates zero by at most `δ/y`. -/
theorem HasSupportMovedMinimiser.exists_isMoveOn_pairLabelData_zero (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
        {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → (∀ m hm, Z.coord.toForms m hm = 0) → ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → ∀ {W : ComplexData N C.toScales},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) y (W i)) → ∀ {A : Label.StageForms N C n P} {δ : ℝ}, 0 ≤ δ → 2 * δ ≤ y → (∀ m hm μ x, A m hm μ x ∈ G.lieC) → (∀ m hm, ‖A m hm‖ ≤ δ) →
      ∀ m ≤ P.depth, ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) (hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m i) (δ / y) (hX.pairLabelData hL 𝔫 Z W A m i) := by
  obtain ⟨Kc, Cgm, c₀, hKc, -, hc₀, H⟩ := hS.exists_isMovedStage
  replace H := @H eMc hMc
  refine ⟨Kc, c₀, hKc, hc₀, fun a ha hac ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H a ha hac
  refine ⟨min c (1 / 64), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 n ℓ P X hX Z hZ hZ₀ y hy hyc W hW A δ hδ hδy hA hAδ m hm i hi
  obtain ⟨hyc, hyc'⟩ := le_min_iff.1 hyc
  -- the stages on the polydisc
  have key (z : ℂ) (hz : ‖z‖ * δ ≤ y) := H h𝔫 (hX := hX) (hL := hL) hZ (fun m hm ↦ by rw [hZ₀, norm_zero]; exact hc₀.le) hy hyc hW (A := fun m hm ↦ z • A m hm) (fun m hm μ x ↦ (G.lieCSubmodule hG).smul_mem z (hA m hm μ x)) fun m hm ↦ by
    rw [hZ₀, sub_zero, norm_smul]
    exact (mul_le_mul_of_nonneg_left (hAδ m hm) (norm_nonneg z)).trans hz
  have ht : Kc ^ (P.depth - m) * y ≤ 1 / 64 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKc (Nat.sub_le _ _)) hy.le).trans hyc'
  have hmove (z : ℂ) (hz : ‖z‖ * δ ≤ y) : G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) (hX.pairLabelData hL 𝔫 Z W (fun m hm ↦ (0 : ℂ) • A m hm) m i) (3 / 64) (hX.pairLabelData hL 𝔫 Z W (fun m hm ↦ z • A m hm) m i) :=
    (GaugeGroup.IsMoveOn.of_common hG ((((key z hz).2 m hm).isMoveOn i hi).mono subset_rfl ht) ((((key 0 (by rw [norm_zero, zero_mul]; exact hy.le)).2 m hm).isMoveOn i hi).mono subset_rfl ht) (by norm_num)).mono subset_rfl (by norm_num)
  have e₀ : (fun m hm ↦ (0 : ℂ) • A m hm : Label.StageForms N C n P) = fun _ _ ↦ 0 := funext₂ fun _ _ ↦ zero_smul ℂ _
  have e₁ : (fun m hm ↦ (1 : ℂ) • A m hm : Label.StageForms N C n P) = A := funext₂ fun _ _ ↦ one_smul ℂ _
  have h1 := hmove 1 (by rw [norm_one, one_mul]; linarith)
  rw [e₀] at hmove
  rw [e₀, e₁] at h1
  refine (h1.of_norm_le (ε := δ / (2 * y)) (by norm_num) fun b hb ↦ ?_).mono subset_rfl (le_of_eq (by field_simp))
  -- Schwarz's lemma on the disc of the radius `y/δ`
  rcases hδ.eq_or_lt with rfl | hδ₀
  · have hA₀ : A = fun _ _ ↦ 0 := funext₂ fun m hm ↦ norm_le_zero_iff.1 (hAδ m hm)
    rw [hA₀, mul_inv_cancel, Units.val_one, sub_self, norm_zero, zero_div]
  have hball {z : ℂ} (hz : z ∈ ball (0 : ℂ) (y / δ)) : ‖z‖ * δ ≤ y := by
    rw [mem_ball_zero_iff, lt_div_iff₀ hδ₀] at hz
    exact hz.le
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (hX.pairLabelData hL 𝔫 Z W (fun m hm ↦ z • A m hm) m i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) * (((hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m i b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (ball 0 (y / δ)) := fun z hz ↦
    (((key z (hball hz)).1.analyticAt_coord (A := fun z : ℂ ↦ fun m hm ↦ z • A m hm) (fun m hm ↦ analyticAt_id.smul analyticAt_const) hm i hi b hb).mul analyticAt_const).differentiableAt.differentiableWithinAt
  have hS₁ := SchwarzCauchy.schwarz_one hdiff (K := 1 / 2) (fun z hz ↦ by
    simp only [zero_smul]
    rw [Units.mul_inv]
    have := (hmove z (hball hz)).norm_mul_inv_sub_one_le (by norm_num) hb
    rw [Units.val_mul] at this
    linarith only [this]) (z := 1) (by rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hδ₀]; linarith)
  simp only [zero_smul, one_smul, sub_zero, norm_one, mul_one] at hS₁
  rw [Units.mul_inv] at hS₁
  rw [Units.val_mul]
  exact hS₁.trans (le_of_eq (by field_simp))

end CoreLean.WilsonLoop

end
