module

public import CoreLean.WilsonLoop.Core.LabelDataOrdersSum
public import CoreLean.WilsonLoop.Core.StageComponentIntegralMass
public import CoreLean.WilsonLoop.Core.StepRelativeCosts

/-!
# The volume of the coordinates of the stages

Core (`BALABAN_CORE.tex`), the proof of `lem:component-cost`, the stages and the mass `m_X`: the density of the coordinates `B_j` of a stage has the factor `g_j^{𝖽#D*_j}`, and its other factors are at most a constant per bond; the coordinates lie in
balls of the radius `a_8/g_j`, so that the powers of `g_j` cancel. The bonds of the stage `j` number at most `16 (100 L M R_{j+1})⁴`.

* `Label.IsSmallOld.card_stageStarBonds_le`, `Label.IsSmallOld.card_stageCoarseBonds_le'`: the numbers of the bonds.
* `stageBondConst`: the constant per bond.
* `MinimiserConstants.IsStageNumbers.exists_stageChainWeight_mul_volume_le`: the bound of the density times the volume.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-! ### The numbers of the bonds -/

namespace Label.IsSmallOld

variable {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The bonds of a scale `i ≤ j + 1` which meet `D_j` number at most `8 (100 L^{j+1-i} M R_{j+1})⁴`. -/
theorem card_bondsMeeting_stageDomain_le (hX : ℓ.IsSmallOld P X) {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) {i : ℕ} (hi : i ≤ C.k) (hij : i ≤ j + 1) :
    #(C.bondsMeeting i hi (ℓ.stageDomain P X j)) ≤ 8 * (100 ^ 4 * (C.L ^ (j + 1 - i) * (C.M * C.R (j + 1))) ^ 4) := by
  obtain ⟨hk, c, hc⟩ := hX.inCube_inter (j + 1) (by omega) hjn
  rw [hX.Z_inter j hj hjn] at hc
  refine (Scales.card_bondsMeeting_le hi _).trans (Nat.mul_le_mul_left _ ?_)
  refine (card_le_card (pointsIn_mono ((hX.stageDomain_subset_oldNbhd j).trans ((oldNbhd_mono (by norm_num)).trans hc)))).trans ?_
  rw [CoreTerm.card_pointsIn_rUnion hi hij]
  exact Nat.mul_le_mul_right _ (by simpa using card_box_le c fun _ ↦ 100)

/-- **The number of the coordinates of a stage** (Core, the proof of `lem:component-cost`). -/
theorem card_stageStarBonds_le (hX : ℓ.IsSmallOld P X) {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    #(ℓ.stageStarBonds P X j hjn) ≤ 8 * (100 ^ 4 * (C.L * (C.M * C.R (j + 1))) ^ 4) := by
  refine (card_le_card ((stageStarBonds_subset j hjn).trans sdiff_subset)).trans ((hX.card_bondsMeeting_stageDomain_le hj hjn (hjn.trans_le ℓ.ord_le).le j.le_succ).trans_eq ?_)
  rw [Nat.add_sub_cancel_left, pow_one]

/-- **The number of the averages of a stage** (Core, the proof of `lem:component-cost`). -/
theorem card_stageCoarseBonds_le' (hX : ℓ.IsSmallOld P X) {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    #(ℓ.stageCoarseBonds P X j hjn) ≤ 8 * (100 ^ 4 * (C.L * (C.M * C.R (j + 1))) ^ 4) := by
  refine (card_le_card sdiff_subset).trans ((hX.card_bondsMeeting_stageDomain_le hj hjn (hjn.trans_le ℓ.ord_le) le_rfl).trans ?_)
  rw [Nat.sub_self, pow_zero, one_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ C.L_pos) 4))

end Label.IsSmallOld

/-! ### The constant per bond -/

variable [CompactSpace G.carrier]

/-- **The constant per bond of a stage** (Core, the proof of `lem:component-cost`): the supremum of the density of the Haar measure on the ball of the radius `a_8`, times the volume of this ball, and `L^{3𝖽} e^{𝖽/3}` for a central bond. -/
def stageBondConst (hG : G.LieInput) (r : ℝ) (L : ℕ) : ℝ :=
  max 1 (haarDensitySup hG (fluctCoordRadius r L) * fluctCoordRadius r L ^ Module.finrank ℝ (LieSpace hG) * (volume (Metric.ball (0 : LieSpace hG) 1)).toReal) *
    max 1 ((L : ℝ) ^ (3 * Module.finrank ℝ (LieSpace hG)) * Real.exp (Module.finrank ℝ (LieSpace hG) / 3))

theorem one_le_stageBondConst (hG : G.LieInput) (r : ℝ) (L : ℕ) : 1 ≤ stageBondConst hG r L :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)

/-- The volume of the coordinates of one bond. -/
theorem volume_opClosedBall_div_le {hG : G.LieInput} {a g : ℝ} (ha : 0 < a) (hg : 0 < g) :
    volume (opClosedBall hG (a / |g|)) ≤ ENNReal.ofReal ((a / g) ^ Module.finrank ℝ (LieSpace hG) * (volume (Metric.ball (0 : LieSpace hG) 1)).toReal) := by
  rw [abs_of_pos hg]
  refine (measure_mono (opClosedBall_subset_closedBall _)).trans_eq ?_
  rw [Measure.addHaar_closedBall _ _ (div_pos ha hg).le, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-! ### The density times the volume -/

namespace Label

variable {j : ℕ} {ℓ : Label C (j + 1)} {P : ROperationParams} {X : Finset (C.pi (j + 1) ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}

/-- The volume of the box of the other variables is the product of those of the balls of the coordinates `B_i(b)`. -/
theorem stageOtherMeasure_stageOtherBox_eq :
    ℓ.stageOtherMeasure P X 𝔫.cubeTest.hG (ℓ.stageOtherBox P X 𝔫) =
      ∏ i ∈ range (j + 1), volume (opClosedBall 𝔫.cubeTest.hG (fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g i|)) ^
        #(ℓ.stageChainStars P.toOperationParams X (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) i) := by
  obtain ⟨F, hF⟩ : ∃ F : C.toScales.Bond ⊕ C.toScales.Bond → ℝ≥0∞, F = fun i ↦ fieldOrCoordMeasure G 𝔫.cubeTest.hG C.toScales.Bond i
      (fieldOrCoordBall G 𝔫.cubeTest.hG (fun b ↦ fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g b.1|) i) := ⟨_, rfl⟩
  have hFl : ∀ b, F (.inl b) = 1 := fun b ↦ by
    rw [hF]
    exact measure_univ (μ := haar G)
  have hFr : ∀ b, F (.inr b) = volume (opClosedBall 𝔫.cubeTest.hG (fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g b.1|)) := fun b ↦ by rw [hF]; rfl
  rw [stageOtherBox, Measure.pi_pi]
  have h1 : ∏ i : ↥(ℓ.stageChainIndex P.toOperationParams X (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) \ ℓ.slabIndex P X), F i.1 =
      ∏ i ∈ ℓ.stageChainIndex P.toOperationParams X (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))), F i := by
    rw [prod_coe_sort _ F]
    refine prod_subset sdiff_subset fun i hi hi' ↦ ?_
    have h2 : i ∈ ℓ.slabIndex P X := by_contra fun h ↦ hi' (mem_sdiff.2 ⟨hi, h⟩)
    obtain ⟨b, -, rfl⟩ := mem_map.1 h2
    exact hFl b
  rw [hF] at h1
  refine h1.trans ?_
  rw [← hF, stageChainIndex, prod_disjSum, prod_congr rfl fun b _ ↦ hFl b, prod_const_one, one_mul, prod_sigma]
  refine prod_congr rfl fun i _ ↦ (prod_congr rfl fun b _ ↦ hFr ⟨i, b⟩).trans ?_
  dsimp only
  rw [prod_const]

end Label

namespace MinimiserConstants

open Label

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ} {𝔫 : StageNumbers C G} {j : ℕ} {ℓ : Label C (j + 1)} {P : ROperationParams}
  {X : Finset (C.pi (j + 1) ℓ.ord_le).Idx}

/-- **The density of the stages times the volume of their coordinates** (Core, the proof of `lem:component-cost`, the stages and the mass `m_X`): a constant per bond, whose number for the stage `i` is at most `8 (100 L M R_{i+1})⁴`. -/
theorem IsStageNumbers.exists_stageChainWeight_mul_volume_le (hN : K.IsStageNumbers hr hG eMc c 𝔫 P (j + 1)) (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) :
    ∃ M : ℝ≥0∞, (∀ V₀ x, hX.stageChainWeight hL 𝔫 V₀ x ≤ M) ∧ M * ℓ.stageOtherMeasure P X 𝔫.cubeTest.hG (ℓ.stageOtherBox P X 𝔫) ≤
      ∏ i ∈ Ico (P.oldOrder (j + 1)) (j + 1), ENNReal.ofReal (stageBondConst 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L) ^ (8 * (100 ^ 4 * (C.L * (C.M * C.R (i + 1))) ^ 4)) := by
  obtain ⟨h, hh⟩ : ∃ h, h = P.oldOrder (j + 1) := ⟨_, rfl⟩
  have hhn : h < j + 1 := hh ▸ hX.oldOrder_lt
  obtain ⟨d, hd⟩ : ∃ d, d = Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = fluctCoordRadius 𝔫.cubeTest.r C.L := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ fluctCoordRadius_pos 𝔫.cubeTest.hr.pos C.L_pos
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = haarDensitySup 𝔫.cubeTest.hG a := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := hσ ▸ haarDensitySup_nonneg _ _
  obtain ⟨ω, hω⟩ : ∃ ω, ω = (volume (Metric.ball (0 : LieSpace 𝔫.cubeTest.hG) 1)).toReal := ⟨_, rfl⟩
  have hω0 : 0 ≤ ω := hω ▸ ENNReal.toReal_nonneg
  obtain ⟨J, hJ⟩ : ∃ J, J = (C.L : ℝ) ^ (3 * d) * Real.exp (d / 3) := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := hJ ▸ by positivity
  -- the bound of the density of a stage
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, m = fun k ↦ if hk : h + k < j + 1 then 𝔫.g (h + k) ^ (#(ℓ.stageStarBonds P.toOperationParams X (h + k) hk) * d) *
      (σ ^ #(ℓ.stageStarBonds P.toOperationParams X (h + k) hk) * J ^ #(ℓ.stageCoarseBonds P.toOperationParams X (h + k) hk)) else 0 := ⟨_, rfl⟩
  subst hh
  have hstep : ∀ k V₀ y, hX.stageStepWeight hL 𝔫 V₀ k y ≤ ENNReal.ofReal (m k) := fun k V₀ y ↦ by
    by_cases hk : P.oldOrder (j + 1) + k < j + 1
    · rw [hX.stageStepWeight_of_lt hL 𝔫 V₀ hk, Function.comp_apply]
      simp only [Function.uncurry, IsSmallOld.stageStepDensity, Function.curry_apply, Set.piecewise]
      split_ifs with hdom
      · refine ENNReal.ofReal_le_ofReal ((hN.stageDensity_le hc hX hL hk hdom).trans_eq ?_)
        rw [hm]
        dsimp only
        rw [dite_eq_left hk, hσ, hJ, ha, hd]
        rfl
      · exact zero_le
    · simp [IsSmallOld.stageStepWeight, hk]
  refine ⟨∏ k ∈ range (j + 1 - P.oldOrder (j + 1)), ENNReal.ofReal (m k), fun V₀ x ↦ prod_le_prod fun k _ ↦ hstep k V₀ _, ?_⟩
  -- the volume, over the stages
  have hvol : ℓ.stageOtherMeasure P X 𝔫.cubeTest.hG (ℓ.stageOtherBox P X 𝔫) =
      ∏ k ∈ range (j + 1 - P.oldOrder (j + 1)), volume (opClosedBall 𝔫.cubeTest.hG (a / |𝔫.g (P.oldOrder (j + 1) + k)|)) ^
        #(ℓ.stageChainStars P.toOperationParams X (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) (P.oldOrder (j + 1) + k)) := by
    rw [stageOtherMeasure_stageOtherBox_eq, ← ha]
    obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ≥0∞, v = fun i ↦ volume (opClosedBall 𝔫.cubeTest.hG (a / |𝔫.g i|)) ^
        #(ℓ.stageChainStars P.toOperationParams X (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) i) := ⟨_, rfl⟩
    have h1 : ∏ i ∈ range (j + 1), v i = ∏ k ∈ range (j + 1 - P.oldOrder (j + 1)), v (P.oldOrder (j + 1) + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hhn.le, prod_range_add]
      rw [prod_eq_one, one_mul]
      intro i hi
      have h2 : ℓ.stageChainStars P.toOperationParams X (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) i = ∅ := by
        have := mem_range.1 hi
        rw [stageChainStars, dite_eq_right (by omega)]
      rw [hv]
      dsimp only
      rw [h2, card_empty, pow_zero]
    rw [hv] at h1
    exact h1
  rw [hvol, ← prod_mul_distrib, prod_Ico_eq_prod_range]
  refine prod_le_prod fun k hk ↦ ?_
  have hk' : P.oldOrder (j + 1) + k < j + 1 := by have := mem_range.1 hk; omega
  have hg := hN.g_pos hk'
  have hst : ℓ.stageChainStars P.toOperationParams X (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) (P.oldOrder (j + 1) + k) = ℓ.stageStarBonds P.toOperationParams X (P.oldOrder (j + 1) + k) hk' := by
    rw [stageChainStars, dite_eq_left ⟨Nat.le_add_right _ _, by omega, hk'⟩]
  have hs := hX.card_stageStarBonds_le (Nat.le_add_right _ k) hk'
  have ht := hX.card_stageCoarseBonds_le' (Nat.le_add_right _ k) hk'
  rw [hst, hm]
  dsimp only
  rw [dite_eq_left hk']
  obtain ⟨s, hs'⟩ : ∃ s, s = #(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder (j + 1) + k) hk') := ⟨_, rfl⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = #(ℓ.stageCoarseBonds P.toOperationParams X (P.oldOrder (j + 1) + k) hk') := ⟨_, rfl⟩
  obtain ⟨g, hg'⟩ : ∃ g, g = 𝔫.g (P.oldOrder (j + 1) + k) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 8 * (100 ^ 4 * (C.L * (C.M * C.R (P.oldOrder (j + 1) + k + 1))) ^ 4) := ⟨_, rfl⟩
  rw [← hs', ← ht', ← hg', ← hq]
  rw [← hs', ← hq] at hs
  rw [← ht', ← hq] at ht
  rw [← hg'] at hg
  refine (mul_le_mul' le_rfl (pow_le_pow_left' (volume_opClosedBall_div_le ha0 hg) s)).trans ?_
  have h3 : (0 : ℝ) ≤ (a / g) ^ d * ω := mul_nonneg (pow_nonneg (div_pos ha0 hg).le _) hω0
  rw [← hd, ← hω, ← ENNReal.ofReal_pow h3, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hg.le _) (mul_nonneg (pow_nonneg hσ0 _) (pow_nonneg hJ0 _))),
    ← ENNReal.ofReal_pow (zero_le_one.trans (one_le_stageBondConst _ _ _))]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the powers of the coupling cancel
  have h4 : g ^ (s * d) * (σ ^ s * J ^ t) * ((a / g) ^ d * ω) ^ s = (σ * a ^ d * ω) ^ s * J ^ t := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, div_pow, ← pow_mul g, mul_comm d s]
    field_simp
  rw [h4, stageBondConst, ← ha, ← hσ, ← hd, ← hω, ← hJ, mul_pow (max 1 (σ * a ^ d * ω))]
  have h5 : 0 ≤ σ * a ^ d * ω := mul_nonneg (mul_nonneg hσ0 (pow_nonneg ha0.le _)) hω0
  exact mul_le_mul ((pow_le_pow_left₀ h5 (le_max_right _ _) s).trans (pow_le_pow_right₀ (le_max_left _ _) hs)) ((pow_le_pow_left₀ hJ0 (le_max_right _ _) t).trans (pow_le_pow_right₀ (le_max_left _ _) ht))
    (pow_nonneg hJ0 _) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

end MinimiserConstants

end CoreLean.WilsonLoop

end
