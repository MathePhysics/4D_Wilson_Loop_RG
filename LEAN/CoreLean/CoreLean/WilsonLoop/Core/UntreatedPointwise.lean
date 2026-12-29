module

public import CoreLean.WilsonLoop.Core.OperationAverageFailure
public import CoreLean.WilsonLoop.Core.OperationFactorLocality
public import CoreLean.WilsonLoop.Core.UntreatedChain

/-!
# The failure of the operation against the weights of the steps

The Lean form of steps (3) and (4) of the proof of `lem:untreated-factor` (Core, `BALABAN_CORE.tex`): at every field, `1 - P_X` with the factor `e^{-x}` of the action outside the old region and with the weights of the steps of the
orders `h + 1, …, n` is at most a multiple of `e^{-T}`.

* `Label.IsSmallOld.stageRestWeight_stageData`: the gauge fixing of a step reads the data `V^{(m)}` as those of the label.
* `Label.IsSmallOld.one_sub_stageOuterTest_mul_le`: the failure of a test of the outer variable is paid by its Gaussian factor.
* `Label.IsSmallOld.one_sub_operationAverageProduct_mul_chainWeight_le`: the bound.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

namespace Label.IsSmallOld

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) {𝔫 : StageNumbers C G}
include hX

omit [NeZero N] in
/-- **The data `V^{(m)}` of the order `h + m` are those of the label off the old region** `W_{h+m}`: the stages before have changed them in the blocks near `W_{h+m-1}` only. -/
theorem stageData_apply_eq_of_notMem_oldNbhd {r : ℝ} (hr : G.IsLogRadius r) (V : Data G C.toScales) {m : ℕ} (hm : P.oldOrder n + m < n) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (h1 : (C.cells _ (hm.le.trans ℓ.ord_le)).centre b.2 ∉ ℓ.oldNbhd X (P.oldOrder n + m) 0) :
    ℓ.stageData P.toOperationParams X hr V m (P.oldOrder n + m) b.1 b.2 = V (P.oldOrder n + m) b.1 b.2 := by
  rcases m with - | m
  · rfl
  have hm' : P.oldOrder n + m < n := by omega
  have e1 : ℓ.stageData P.toOperationParams X hr V m (P.oldOrder n + m + 1) = V (P.oldOrder n + m + 1) := by
    clear h1 hm hm'
    have key : ∀ (m' i : ℕ), P.oldOrder n + m' < i → ℓ.stageData P.toOperationParams X hr V m' i = V i := fun m' ↦ by
      induction m' with
      | zero => exact fun i _ ↦ rfl
      | succ m' ih =>
        intro i hi
        by_cases h : P.oldOrder n + m' < n
        · rw [stageData_succ h, stageNext_of_ne _ (by omega), ih i (by omega)]
        · rw [stageData_succ_of_not_lt h, ih i (by omega)]
    exact key m _ (by omega)
  rw [stageData_succ hm']
  refine (stageNext_of_notMem _ fun hb ↦ h1 ?_).trans (congrFun (congrFun e1 _) _)
  have h2 := Scales.bondsMeeting_mono (hX.stageDomain_subset_oldNbhd _) (mem_sdiff.1 hb).1
  have h3 := (Scales.mem_bondsWithin.1 (bondsMeeting_oldNbhd_subset_bondsWithin (hm'.trans_le ℓ.ord_le) le_rfl 8 h2)).1
  exact hX.oldNbhd_subset_oldNbhd_succ (Nat.le_add_right _ _) hm (by norm_num) h3

/-- **The gauge fixing of a step at the points of `D_j` outside `𝖯_j` reads the data `V^{(m)}` as those of the label.** -/
theorem stageRestWeight_stageData {r : ℝ} (hr : G.IsLogRadius r) (V : Data G C.toScales) {m : ℕ} (hm : P.oldOrder n + m < n) :
    ℓ.stageRestWeight P X 𝔫 m hm (ℓ.stageData P.toOperationParams X hr V m (P.oldOrder n + m)) = ℓ.stageRestWeight P X 𝔫 m hm (V (P.oldOrder n + m)) := by
  have hk : P.oldOrder n + m + 1 ≤ C.k := hm.trans_le ℓ.ord_le
  have hdvd := Scales.cells_side_dvd_cells (S := C.toScales) (by omega) hk (P.oldOrder n + m).le_succ
  have h5 := (isUnion_oldNbhd (ℓ := ℓ) (X := X) hm 5).of_dvd (C.cells_side_dvd_r hk)
  have h : ∀ z ∈ C.offCentrePoints _ hk (ℓ.stageRestPoints P X m hm),
      𝔫.𝔱.transport _ hk (ℓ.stageData P.toOperationParams X hr V m (P.oldOrder n + m)) z = 𝔫.𝔱.transport _ hk (V (P.oldOrder n + m)) z := fun z hz ↦ by
    refine 𝔫.𝔱.transport_congr _ hk _ _ z ((Scales.eqOnBlock_iff hk).2 fun μ w hw _ ↦ hX.stageData_apply_eq_of_notMem_oldNbhd hr V hm (b := (μ, w)) fun hw0 ↦ ?_)
    have hy := (mem_sdiff.1 (mem_pointsIn.1 (hX.stageRestPoints_subset m hm (Scales.mem_offCentrePoints.1 hz).1))).2
    exact hy (hw ▸ (h5.centre_mem_iff_centre_parent_mem hdvd w).1 (oldNbhd_mono (Nat.zero_le 5) hw0))
  rw [stageRestWeight, stageRestWeight, 𝔫.𝔱.axialCutoff_congr _ _ h, 𝔫.𝔱.gaugeFixingFunction_congr _ h]

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The bonds of the tests of the outer variable lie in the component.** -/
theorem mem_bondsWithin_of_mem_deviationBonds {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n) {c : (C.s (j + 1) (hj.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (j + 1) (hj.trans_le ℓ.ord_le)).inner ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.Ω (j + 1) \ (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1)))
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ deviationBonds j (hj.trans_le ℓ.ord_le) c) : b ∈ C.bondsWithin j (hj.le.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X) := by
  have hk : j + 1 ≤ C.k := hj.trans_le ℓ.ord_le
  obtain ⟨hcX, hcΩ⟩ := mem_inter.1 (mem_inner.1 hc (centre_mem_sites c))
  have hside : (C.r (j + 1) hk).side ≤ (C.r n ℓ.ord_le).side := Nat.le_of_dvd (C.r n ℓ.ord_le).side_pos (C.r_side_dvd_r_of_le hj ℓ.ord_le)
  -- a site of `X` outside `Ω_{j+1}` near the cube
  obtain ⟨z, hz, hzn⟩ : ∃ z ∉ ℓ.Ω (j + 1), Near 1 ((C.r (j + 1) hk).cubeOf ((C.s (j + 1) hk).centre c)) ((C.r (j + 1) hk).cubeOf z) := by
    by_contra! h
    refine (mem_sdiff.1 hcΩ).2 (mem_unionSites.2 (mem_shrink.2 fun d hd ↦ mem_inner.2 fun z hz ↦ ?_))
    by_contra hz'
    refine absurd ?_ (h z hz').not_ge
    rw [mem_sites.1 hz]
    exact hd
  have hzX : z ∈ (C.pi n ℓ.ord_le).unionSites X := by
    refine hX.mem_of_dinf_le hcX (ℓ.Z_mono hj (ℓ.compl_Ω_subset_Z _ (mem_compl.2 hz))) ((dinf_le_of_near hzn).trans ?_)
    exact (Nat.mul_le_mul_left _ hside).trans (Nat.mul_le_mul_right _ (by omega))
  have hz8 : z ∈ ℓ.oldNbhd X j 8 := hX.sdiff_Ω j hhj hj ▸ mem_sdiff.2 ⟨hzX, hz⟩
  have key {y : Site C.size} (hy : y ∈ cubeSupport C (j + 1) hk c 4) : y ∈ (C.pi n ℓ.ord_le).unionSites X := by
    have hy' := CubeSystem.mem_cubeSupport_iff.1 hy
    have hs := C.mul_s_side_le_r_side hk
    have hm := C.s_side_eq_mul_m_side hk
    have hs₃ := Nat.mul_le_mul_right (C.s (j + 1) hk).side C.three_le_L
    have hm₃ := Nat.mul_le_mul_right (C.m (j + 1) hk).side C.three_le_L
    have hny : Near 1 ((C.r (j + 1) hk).cubeOf ((C.s (j + 1) hk).centre c)) ((C.r (j + 1) hk).cubeOf y) := near_of_dinf_le (by rw [dinf_comm]; omega)
    refine hX.oldNbhd_subset_unionSites hhj hj le_rfl ?_
    rw [oldNbhd_of_lt hj] at hz8 ⊢
    obtain ⟨d, hd, hdz⟩ := mem_enlargeIter.1 (mem_unionSites.1 hz8)
    exact mem_unionSites.2 (mem_enlargeIter.2 ⟨d, hd, (hdz.trans hzn.symm).trans hny⟩)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (deviationBonds_subset_bondsWithin c hb)
  exact Scales.mem_bondsWithin.2 ⟨key h₁, key h₂⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The failure of a test of the outer variable is paid by its Gaussian factor** (Core, the proof of `lem:untreated-factor`, step (4), the second term). -/
theorem one_sub_stageOuterTest_mul_le {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n) (hg : 0 < 𝔫.g j) {κ T : ℝ} (hκ : 0 ≤ κ) (hT : T ≤ κ * ((𝔫.ϑ j).toReal / 𝔫.g j) ^ 2) (A : Form1 N (C.cellNum j)) :
    (1 - ℓ.stageOuterTest X 𝔫 j hj A) * Real.exp (-κ * ∑ b ∈ C.bondsWithin j (hj.le.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X), ‖A b.1 b.2‖ ^ 2) ≤ Real.exp (-T) := by
  classical
  have h0 := stageOuterTest_mem_Icc (ℓ := ℓ) (X := X) (𝔫 := 𝔫) j hj A
  by_cases h : ∀ c ∈ (C.s (j + 1) (hj.trans_le ℓ.ord_le)).inner ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.Ω (j + 1) \ (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1)),
      ∀ b ∈ deviationBonds j (hj.trans_le ℓ.ord_le) c ∩ C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1)), ENNReal.ofReal (𝔫.g j * ‖A b.1 b.2‖) < 𝔫.ϑ j
  · rw [stageOuterTest, prod_eq_one fun c hc ↦ ite_eq_left (h c hc), sub_self, zero_mul]
    exact (Real.exp_pos _).le
  push Not at h
  obtain ⟨c, hc, b, hb, hbϑ⟩ := h
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbϑ
  rw [ENNReal.toReal_ofReal (by positivity)] at h1
  have h2 : (𝔫.ϑ j).toReal / 𝔫.g j ≤ ‖A b.1 b.2‖ := (div_le_iff₀' hg).2 h1
  have h3 := single_le_sum (f := fun b ↦ ‖A b.1 b.2‖ ^ 2) (fun _ _ ↦ by positivity) (hX.mem_bondsWithin_of_mem_deviationBonds hhj hj hc (mem_inter.1 hb).1)
  have h4 := pow_le_pow_left₀ (div_nonneg ENNReal.toReal_nonneg hg.le) h2 2
  refine (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [h0.1])).trans (Real.exp_le_exp.2 ?_)
  have h5 := mul_le_mul_of_nonneg_left (h4.trans h3) hκ
  linarith only [h5, hT]

/-- **The failure of the operation against the weights of the steps** (Core, the proof of `lem:untreated-factor`, steps (3), (4)): let `T ≤ x + G` hold where a factor of the operation fails first, at all data which arise from `V`
by transformations of the stages, and let `T ≤ γ(ϑ_j/g_j)²/(8N)` for the orders `h ≤ j < n`. Then `(1 - P_X) e^{-x}` with the weights of the steps is at most a multiple of `e^{-T}`. -/
theorem one_sub_operationAverageProduct_mul_chainWeight_le {hL : 28 ≤ C.L} {B₃ : ℝ} (H : hX.StagesMinimal hL 𝔫 B₃) {R : SignedPerm (Fin 4)} {s T x γ : ℝ} (hx : 0 ≤ x) (hγ : 0 ≤ γ)
    (hε : ∀ m, P.oldOrder n + m < n → 0 < (𝔫.ε (P.oldOrder n + m)).toReal) (hg : ∀ m, P.oldOrder n + m < n → 0 < 𝔫.g (P.oldOrder n + m))
    (hϑ : ∀ m, P.oldOrder n + m < n → T ≤ γ / (8 * N) * ((𝔫.ϑ (P.oldOrder n + m)).toReal / 𝔫.g (P.oldOrder n + m)) ^ 2) (V : Data G C.toScales) (F : ScaleForms N C.size)
    (hT : ∀ V' Gj, ℓ.StageOrbit P X V P.depth V' → hX.FailsFirst hL 𝔫 R s V' Gj → T ≤ x + Gj) :
    ENNReal.ofReal (1 - hX.operationAverageProduct hL 𝔫 R s V (C.latticeForm F)) * ENNReal.ofReal (Real.exp (-x)) * ℓ.chainWeight X 𝔫.toHistoryTests 𝔫.g γ (P.oldOrder n) n V F ≤
      ENNReal.ofReal ((∏ m : Fin P.depth, (gaugeNormalisation G (𝔫.g (P.oldOrder n + m)) (𝔫.ε (P.oldOrder n + m)).toReal ^ ((C.L ^ 4 - 1) * #(ℓ.stepGaugePoints X (hX.isActive.oldOrder_add_lt m.2))))⁻¹) *
        (3 + ∑ m : Fin P.depth, (2 + ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)))) * ENNReal.ofReal (Real.exp (-T)) := by
  have hlt : ∀ m : Fin P.depth, P.oldOrder n + m < n := fun m ↦ hX.isActive.oldOrder_add_lt m.2
  obtain ⟨W, hW⟩ : ∃ W : Fin P.depth → ℝ, W = fun m ↦ 𝔫.𝔱.gaugeFixingWeight _ ((hlt m).trans_le ℓ.ord_le) (𝔫.g (P.oldOrder n + m)) (𝔫.ε (P.oldOrder n + m)).toReal (ℓ.stepGaugePoints X (hlt m)) (V (P.oldOrder n + m)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Fin P.depth → ℝ, E = fun m : Fin P.depth ↦
      Real.exp (-(γ / (8 * N)) * ∑ b ∈ C.bondsWithin _ ((hlt m).le.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X), ‖C.latticeForm F (P.oldOrder n + m) b.1 b.2‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin P.depth → ℝ, z = fun m : Fin P.depth ↦ (gaugeNormalisation G (𝔫.g (P.oldOrder n + m)) (𝔫.ε (P.oldOrder n + m)).toReal ^ ((C.L ^ 4 - 1) * #(ℓ.stepGaugePoints X (hlt m))))⁻¹ := ⟨_, rfl⟩
  obtain ⟨Fr, hFr⟩ : ∃ Fr : Fin P.depth → ℝ, Fr = fun m : Fin P.depth ↦ ℓ.stageRestWeight P X 𝔫 m (hlt m) (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m (P.oldOrder n + m)) := ⟨_, rfl⟩
  have hz0 : ∀ m, 0 ≤ z m := fun m ↦ hz ▸ inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G _ _) _)
  have hE0 : ∀ m, 0 ≤ E m := fun m ↦ hE ▸ (Real.exp_pos _).le
  have hE1 : ∀ m, E m ≤ 1 := fun m ↦ by
    rw [hE]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (sum_nonneg fun _ _ ↦ by positivity))
  have hFr1 : ∀ m, Fr m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ hFr ▸ stageRestWeight_mem_Icc _ (hlt m) _
  have hWz : ∀ m, W m ≤ z m * Fr m := fun m ↦ by
    rw [hW, hz, hFr]
    exact (hX.gaugeFixingWeight_le_stageRestWeight 𝔫 m (hlt m) _).trans_eq (congrArg (_ * ·) (hX.stageRestWeight_stageData 𝔫.cubeTest.hr V (hlt m)).symm)
  -- the weights of the steps as a product over the stages
  have hchain : ℓ.chainWeight X 𝔫.toHistoryTests 𝔫.g γ (P.oldOrder n) n V F = ∏ m, ENNReal.ofReal (W m) * ENNReal.ofReal (E m) := by
    rw [chainWeight, ← prod_filter]
    refine (prod_bij (fun (m : Fin P.depth) _ ↦ (⟨P.oldOrder n + m, hlt m⟩ : Fin n)) (fun m _ ↦ mem_filter.2 ⟨mem_univ _, Nat.le_add_right _ _, hlt m⟩) (fun m _ m' _ h ↦ ?_) (fun q hq ↦ ?_) fun m _ ↦ ?_).symm
    · have := Fin.mk.inj_iff.1 h
      exact Fin.ext (by omega)
    · have h1 := (mem_filter.1 hq).2.1
      have h2 := hX.oldOrder_add_depth
      exact ⟨⟨q - P.oldOrder n, by omega⟩, mem_univ _, Fin.ext (by simp only; omega)⟩
    · rw [chainFactor, hW, hE]
      simp only [Scales.latticeForm_apply ((hlt m).le.trans ℓ.ord_le)]
  have hP := hX.operationAverageProduct_mem_Icc hL 𝔫 R s V (C.latticeForm F)
  have hmain := hX.one_sub_operationAverageProduct_mul_le (A := C.latticeForm F) H (R := R) (s := s) hx hε hT
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - hX.operationAverageProduct hL 𝔫 R s V (C.latticeForm F) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; linarith only [hP.2]
  rw [← hp] at hmain ⊢
  obtain ⟨Bd, hBd⟩ : ∃ Bd : Fin P.depth → ℝ, Bd = fun m : Fin P.depth ↦ ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + m) (hlt m) := ⟨_, rfl⟩
  obtain ⟨ct, hct⟩ : ∃ ct : Fin P.depth → ℝ, ct = fun m : Fin P.depth ↦ ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) (hlt m) (C.latticeForm F (P.oldOrder n + m)) := ⟨_, rfl⟩
  have hBd0 : ∀ m, 0 ≤ Bd m := fun m ↦ hBd ▸ stageGaugeFixingBound_nonneg _ (hlt m)
  have hct1 : ∀ m, ct m ≤ 1 := fun m ↦ hct ▸ (stageOuterTest_mem_Icc _ (hlt m) _).2
  have hcE : ∀ m, (1 - ct m) * E m ≤ Real.exp (-T) := fun m ↦ by
    rw [hct, hE]
    exact hX.one_sub_stageOuterTest_mul_le (Nat.le_add_right _ _) (hlt m) (hg m (hlt m)) (by positivity) (hϑ m (hlt m)) _
  have hmain' : p * (Real.exp (-x) * ∏ m, Fr m) ≤ 3 * Real.exp (-T) + ∑ m, ((1 + Bd m) * Real.exp (-T) + (1 - ct m)) := by
    rw [hFr, hBd, hct]
    exact hmain
  have hPE0 : 0 ≤ ∏ m, E m := prod_nonneg fun m _ ↦ hE0 m
  have hPE1 : ∏ m, E m ≤ 1 := prod_le_one₀ (fun m _ ↦ hE0 m) fun m _ ↦ hE1 m
  have hPEm : ∀ m, ∏ i, E i ≤ E m := fun m ↦ (mul_prod_erase univ E (mem_univ m)).symm.trans_le
    (mul_le_of_le_one_right (hE0 m) (prod_le_one₀ (fun i _ ↦ hE0 i) fun i _ ↦ hE1 i))
  have eT := (Real.exp_pos (-T)).le
  have hreal : p * Real.exp (-x) * ∏ m, z m * Fr m * E m ≤ (∏ m, z m) * (3 + ∑ m, (2 + Bd m)) * Real.exp (-T) := by
    calc p * Real.exp (-x) * ∏ m, z m * Fr m * E m = (∏ m, z m) * (p * (Real.exp (-x) * ∏ m, Fr m) * ∏ m, E m) := by
          rw [prod_mul_distrib, prod_mul_distrib]
          ring
      _ ≤ (∏ m, z m) * ((3 + ∑ m, (2 + Bd m)) * Real.exp (-T)) := by
          refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hmain' hPE0).trans ?_) (prod_nonneg fun m _ ↦ hz0 m)
          rw [add_mul, add_mul, sum_mul, sum_mul]
          refine add_le_add (mul_le_of_le_one_right (by positivity) hPE1) (sum_le_sum fun m _ ↦ ?_)
          have h1 := mul_le_of_le_one_right (mul_nonneg (add_nonneg zero_le_one (hBd0 m)) eT) hPE1
          have h2 := (mul_le_mul_of_nonneg_left (hPEm m) (sub_nonneg.2 (hct1 m))).trans (hcE m)
          linarith only [h1, h2]
      _ = _ := by ring
  rw [hchain]
  calc ENNReal.ofReal p * ENNReal.ofReal (Real.exp (-x)) * ∏ m, ENNReal.ofReal (W m) * ENNReal.ofReal (E m)
      ≤ ENNReal.ofReal p * ENNReal.ofReal (Real.exp (-x)) * ∏ m, ENNReal.ofReal (z m * Fr m * E m) := by
        refine mul_le_mul' le_rfl (prod_le_prod' fun m _ ↦ ?_)
        rw [ENNReal.ofReal_mul (mul_nonneg (hz0 m) (hFr1 m).1)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hWz m)) le_rfl
    _ = ENNReal.ofReal (p * Real.exp (-x) * ∏ m, z m * Fr m * E m) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hp0 (Real.exp_pos _).le), ENNReal.ofReal_mul hp0, ENNReal.ofReal_prod_of_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (hz0 m) (hFr1 m).1) (hE0 m)]
    _ ≤ _ := by
        refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (prod_nonneg fun m _ ↦ hz0 m) (add_nonneg (by norm_num) (sum_nonneg fun m _ ↦ add_nonneg (by norm_num) (hBd0 m)))), hz, hBd]

end Label.IsSmallOld

end CoreLean.WilsonLoop

end
