module

public import CoreLean.WilsonLoop.Core.AveragedData
public import CoreLean.WilsonLoop.Core.ConstructionCredit
public import CoreLean.WilsonLoop.Core.StageZeroRegular
public import CoreLean.WilsonLoop.Core.StepBoxTests
public import CoreLean.WilsonLoop.Core.UntreatedChain

/-!
# The data of a component at which its density does not vanish

Core (`BALABAN_CORE.tex`), the proof of `lem:untreated-factor`, step (1), with `prop:operation-failures`: let the density of a small and old component `X` of a term of a fresh density not vanish at a field. Then the data of the
label are regular on `X ∩ W⁺`, in the layers `j ≤ n` by the function `𝟏_reg` of the last step and in the layer `n + 1` by the tests of the cubes in `Ω_{n+1}` near `X`; and the tests of the cubes in `X ∩ Ω_{n+1}^{∼4}` do not vanish,
in `Ω_{n+1}` by these factors and off it by the factor `ζ(Ω^c_{n+1})` of the last step (`lem:box-tests`).

* `StepFrame.StepTermData.isRegularData_of_bareDensity_ne_zero`, `StepFrame.StepTermData.testProduct_ne_zero_of_bareDensity_ne_zero`.
* `StepFrame.Run.hasAveragedData_after`: the data of the terms of a sequence of densities are averages off the domains.
* `Label.StageOrbit.isRegularData_stageLocalData_zero_iff`: the regularity at the transformed data.
* `Label.IsNested.le_invCouplingSq`: the lower bound of the coupling function.
* `Label.IsSmallOld.card_stepGaugePoints_le`: the number of the points of the gauge fixing of a step in a component.
* `ParameterSystem.isDepth_stepNumbers`: the depth of the system of parameters is that of its numbers.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G}

/-! ### The coupling function, the points of the gauge fixing, and the depth -/

namespace Label

variable {n : ℕ} {ℓ : Label C n}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **A lower bound of the numbers `g_i⁻²` is one of the coupling function** of a nested label (Core, `eq:coupling-function`): at most one of the cut-off functions is neither zero nor one at a point. -/
theorem IsNested.le_invCouplingSq (h : ℓ.IsNested) {φ : ℕ → Site C.size → ℝ} (hφ : ℓ.AreCutoffs φ) {g : ℕ → ℝ} {c : ℝ} (x : Site C.size) {m : ℕ} (hm : m ≤ n) (hc : ∀ i ≤ m, c ≤ (g i ^ 2)⁻¹) :
    c ≤ invCouplingSq g φ m x := by
  have hn := ℓ.ord_le
  induction m with
  | zero => exact hc 0 le_rfl
  | succ m ih =>
    have hcut := hφ (m + 1) (by omega) (by omega) hm
    rw [invCouplingSq_succ]
    by_cases hx : x ∈ ℓ.Λ (m + 1)
    · rw [invCouplingSq_of_forall_eq_one _ _ _ fun i hi ↦ (hφ (i + 1) (by have := mem_range.1 hi; omega) (by omega) (by have := mem_range.1 hi; omega)).eq_one x
        (h (i + 1) (by have := mem_range.1 hi; omega) (ℓ.toDomainSeq.Ω_anti (by have := mem_range.1 hi; omega) (ℓ.Λ_subset_Ω _ hx)))]
      have h1 := mul_le_mul_of_nonneg_right (hc m (Nat.le_succ m)) (sub_nonneg.2 (hcut.le_one x))
      have h2 := mul_le_mul_of_nonneg_right (hc (m + 1) le_rfl) (hcut.nonneg x)
      linarith only [h1, h2]
    · rw [hcut.eq_zero x hx, mul_zero, sub_zero]
      exact ih (by omega) fun i hi ↦ hc i (hi.trans (Nat.le_succ m))

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The number of the points of the gauge fixing of a step in an old component** (Core, `cor:label-data-orders`(iii) for the points of the step). -/
theorem IsSmallOld.card_stepGaugePoints_le {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {j : ℕ} (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    #(ℓ.stepGaugePoints X hjn) ≤ (100 * (C.M * C.R j)) ^ 4 := by
  obtain ⟨hk, c, hc⟩ := hX.inCube_inter (j + 1) (by omega) hjn
  rw [hX.Z_inter j hj hjn] at hc
  have hquot : (C.r (j + 1) hk).side / (C.cells (j + 1) hk).side = C.M * C.R (j + 1) := by
    refine Nat.div_eq_of_eq_mul_left (C.cells (j + 1) hk).side_pos ?_
    rw [C.r_side, Scales.cells_side]
  have hR : C.R (j + 1) ≤ C.R j := Nat.pow_le_pow_right C.L_pos (C.eR_succ_le j hk)
  calc _ ≤ #((C.cells (j + 1) hk).pointsIn ((C.r (j + 1) hk).unionSites (box c fun _ ↦ 100))) := card_le_card fun z hz ↦ mem_pointsIn.2
        (hc (oldNbhd_mono (by norm_num) (mem_sdiff.1 (mem_pointsIn.1 hz)).1))
    _ = #(box c fun _ ↦ 100) * (C.M * C.R (j + 1)) ^ 4 := by rw [card_pointsIn_unionSites (C.cells_side_dvd_r hk), hquot]
    _ ≤ _ := by
        rw [mul_pow 100]
        gcongr
        simpa using card_box_le c fun _ ↦ 100

omit [NeZero N] in
/-- **The regularity of the data of the first stage is that at the transformed data** (Core, the proof of `lem:stage-invariance`(iii)). -/
theorem StageOrbit.isRegularData_stageLocalData_zero_iff {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {V V' : Data G C.toScales} {k : ℕ} (h : ℓ.StageOrbit P X V k V') (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (ε : ℝ) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 0 V') ε ↔
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 0 V) ε :=
  iff_of_eq (h.apply_eq (F := fun W ↦ IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 0 W) ε) fun _ _ _ u W ↦
    propext (hX.isRegularData_stageLocalData_gauge_iff hL 𝔫 𝔫.two_mul_L_le_mul_pow_eMc 0 (fun _ hx ↦ IsSmallOld.stageBlockGauge_centre_of_notMem hX u hx) W ε))

end Label

/-- **The depth of an admissible system is that of its numbers** (Core, the remark after `def:admissible`), at an order at which there is a start of the depth. -/
theorem ParameterSystem.isDepth_stepNumbers {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ} {j N₀ : ℕ} (h : S.toCubeSystem.IsDepthStart j N₀) (hx : 0 < Real.log (ĝ j ^ (-2 : ℤ))) :
    (S.stepNumbers ĝ).IsDepth a.thresholdData S.toCubeSystem j (S.depthStart j) (S.depth a ĝ j) := by
  have hiff : ∀ e : ℕ, ((S.L : ℝ) ^ e)⁻¹ ≤ logInv (ĝ j) ^ (-a.thresholdData.ν) ↔ (S.L : ℝ) ^ (-(e : ℤ)) ≤ Real.log (ĝ j ^ (-2 : ℤ)) ^ (-a.depthExponent) := fun e ↦ by
    rw [logInv_eq_log_zpow, zpow_neg (S.L : ℝ), zpow_natCast]
    rfl
  have hex : ∃ e : ℕ, (S.L : ℝ) ^ (-(e : ℤ)) ≤ Real.log (ĝ j ^ (-2 : ℤ)) ^ (-a.depthExponent) := by
    obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (Real.rpow_pos_of_pos hx (-a.depthExponent)) (inv_lt_one_of_one_lt₀ (by exact_mod_cast S.one_lt_L : (1 : ℝ) < S.L))
    refine ⟨e, le_trans (le_of_eq ?_) he.le⟩
    rw [zpow_neg, zpow_natCast, inv_pow]
  exact ⟨⟨Nat.sInf_mem ⟨N₀, h⟩, fun N hN ↦ Nat.sInf_le hN⟩, S.depthPrime a ĝ j, ⟨(hiff _).2 (CubeSystem.zpow_neg_depthPrime_le hex), fun e he ↦ CubeSystem.depthPrime_le ((hiff e).1 he)⟩, rfl⟩

namespace StepFrame

/-! ### Averaged data -/

/-- The new term of a step has averaged data if the old one has. -/
theorem StepTermData.hasAveragedData_formed {n : ℕ} {hk : n < C.k} {K : StepConsts G} {D : DensityCouplings N C} {t : FormedTerm C G n} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D t p)
    (h : t.1.HasAveragedData Φ.c.cubeTest.hr) (a : ℝ) : (d.formed a).1.HasAveragedData Φ.c.cubeTest.hr := by
  refine ⟨fun y ↦ ?_, fun y ↦ Data.withStep_succ⟩
  refine (h.hasAveragedData _).stepNewData Φ.c.historyTests d.T.hLR (.ofCascade p.region p.R p.newΛ) _ fun b hb ↦ ?_
  have hb' : b ∉ t.1.haarBonds := fun h' ↦ hb (t.1.haarBonds_subset_innerBonds h')
  refine Eq.trans ?_ (congrFun₂ (h.data_self _) b.1 b.2).symm
  rw [t.2.toBlock_fibrePoint, GField.glue_of_notMem hb']
  exact GField.glue_of_notMem fun h' ↦ hb' (mem_sdiff.1 h').1

/-- The new term of an operation has averaged data if the old one has. -/
theorem IsOperationTermOf.hasAveragedData {n : ℕ} {hL : 28 ≤ C.L} {K : StepConsts G} {op : ℕ → ROperationParams} {s : LumpedNumbers} {D₀ : DensityCouplings N C} {t u : FormedTerm C G n} {r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4)} {ρ : t.1.label.RChoice}
    (hρ : ρ.TreatsSmallOld (op n).toOperationParams) (h : Φ.IsOperationTermOf hL K op s D₀ t r ρ u) (ht : t.1.HasAveragedData Φ.c.cubeTest.hr) : u.1.HasAveragedData Φ.c.cubeTest.hr := by
  obtain ⟨D, w, F, hF, 𝒜, S, hS, -, -, -, rfl⟩ := h
  refine ⟨fun x ↦ (ht.hasAveragedData _).newData ρ (C.lt_L_mul_R_of_le_L hL n) _, fun x ↦ ?_⟩
  exact (congrFun (D.data_rNewTerm ..) n).trans <| Label.RChoice.newData_self_eq fun b hb ↦
    (congrFun₂ (ht.data_self _) b.1 b.2).trans (D.toBlock_basePoint_eq_of_notMem_region x hρ hb)

namespace Run

variable {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hn : n ≤ C.k}

/-- **The data of the terms of a sequence of densities are averages off the domains** (Core, `def:step-regions`, `lem:step-term`, `thm:r-operation`). -/
theorem hasAveragedData_after (𝓡 : Φ.Run op hL s₀ K n hn) : ∀ j (hj : j ≤ n) (i : (𝓡.after j hj).density.Index), ((𝓡.after j hj).density.term i).HasAveragedData Φ.c.cubeTest.hr
  | 0, hj, i => by
    have h : ∀ ϱ : Density C G 0, ϱ = Density.initial Φ.s.g → ∀ i, (ϱ.term i).HasAveragedData Φ.c.cubeTest.hr := by
      rintro _ rfl i
      exact Density.hasAveragedData_initial _ _ i
    exact h _ 𝓡.zero i
  | j + 1, hj, i => by
    obtain ⟨p, -, -, hp⟩ := (𝓡.isOperationOf j hj).exists_part i
    obtain ⟨π, hπ, -⟩ := (𝓡.isStepOf j hj).exists_index
    refine hp.hasAveragedData p.2.2.treatsSmallOld ?_
    obtain ⟨d, hd⟩ := hπ p.1
    rw [hd]
    exact d.hasAveragedData_formed (hasAveragedData_after 𝓡 j (Nat.le_of_succ_le hj) _) _

end Run

/-! ### The factors of the last step -/

namespace StepTermData

variable {n : ℕ} {hk : n < C.k} {K : StepConsts G} {D : DensityCouplings N C} {t : FormedTerm C G n} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D t p) {a : ℝ}
  {X : (d.formed a).1.label.largeComponents} {y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ}
include d

/-- **The factors of the density of a component** which does not vanish at a field: the tests of the cubes in `Ω_{n+1}` near `X`, the factor of `ζ(Ω^c_{n+1})`, and `𝟏_reg`. -/
theorem factors_of_bareDensity_ne_zero (h : (d.formed a).1.bareDensity Φ.c Φ.Sp (d.formed a).2 X y (((d.formed a).2.split y).2 X) ≠ 0) :
    Φ.c.historyTests.regionTest (n + 1) hk ((stepLabel d.T p.region p.R p.newΛ).densityTestRegion ∩ (stepLabel d.T p.region p.R p.newΛ).testNbhd X.1) (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y) ≠ 0 ∧
      0 < zetaVal d.T p.R p.newΛ X.1 (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y) ∧
        IsLowerRegular d.T (stepTermFibre y) (stepTermVout y) ((C.pi (n + 1) (stepLabel d.T p.region p.R p.newΛ).ord_le).unionSites X.1) := by
  have := d.isWide
  have hy : (d.formed a).2.replace X y (((d.formed a).2.split y).2 X) = y := (d.formed a).2.replace_self X y
  unfold bareDensity at h
  rw [hy] at h
  obtain ⟨h1, h2⟩ := ite_ne_left_iff.1 h
  have h3 : ((d.formed a).2.weight X ((d.formed a).1.toBlock y) (((d.formed a).2.split y).2 X) : ℝ≥0∞) ≠ 0 := left_ne_zero_of_mul fun h0 ↦ h2 h0.symm
  refine ⟨h1, (factors_ne_zero_of_stepLocalWeights d.A₀ d.γr_nonneg d.innerSet_subset d.m (WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM) d.M_le d.isRegionStep.newΛ_eq d.isRegionStep.stateLocal d.t' X _ _ _ _ ?_).2⟩
  exact fun h0 ↦ h3 (ENNReal.coe_eq_zero.2 ((toStepWeights_weight_split (hΛ := d.isRegionStep.newΛ_eq) _ X _ y).trans h0))

/-- **The data of the label are regular on `X ∩ W⁺`** where the density of `X` does not vanish: by `𝟏_reg` in the layers `j ≤ n`, and by the tests of the cubes in the layer `n + 1` (Core, the proof of `lem:untreated-factor`, step (1)). -/
theorem isRegularData_of_bareDensity_ne_zero (h : (d.formed a).1.bareDensity Φ.c Φ.Sp (d.formed a).2 X y (((d.formed a).2.split y).2 X) ≠ 0) :
    IsRegularData Φ.c.cubeTest.hr (d.formed a).1.label.toDomainSeq ((d.formed a).1.label.componentSupport X.1) ((d.formed a).1.data y)
      (max (Φ.c.historyTests.newDataConstant d.T.ε) (2 * ((1 + Φ.c.historyTests.κs) * (Φ.c.historyTests.ε (n + 1)).toReal))) := by
  obtain ⟨hχ, -, hreg⟩ := d.factors_of_bareDensity_ne_zero h
  have hseq : (stepLabel d.T p.region p.R p.newΛ).toDomainSeq = t.1.label.stepSeq d.T.hLR p.region := Label.toDomainSeq_step _
  show IsRegularData Φ.c.historyTests.cubeTest.hr (stepLabel d.T p.region p.R p.newΛ).toDomainSeq ((stepLabel d.T p.region p.R p.newΛ).componentSupport X.1) (t.1.stepTermData Φ.c t.2 d.T p.region p.R p.newΛ y) _
  rw [hseq]
  intro j hj q hq hqX
  obtain ⟨hq0, ⟨x, hx, hxΩ⟩, -⟩ := (t.1.label.stepSeq d.T.hLR p.region).mem_layerPlaquettes.1 hq
  rcases Nat.lt_trichotomy j (n + 1) with hjn | rfl | hjn
  · have hjn := Nat.lt_succ_iff.1 hjn
    refine le_trans (le_of_eq_of_le ?_ (hreg j hjn q hq (fun x hx ↦ d.isRegionStep.support (mem_componentSupport.1 (hqX hx)).2) fun x hx ↦ (mem_componentSupport.1 (hqX hx)).1)) (le_max_left _ _)
    refine congrArg (fun F ↦ (plaqDev F q : ℝ)) (dataPlaqField_congr_seq _ rfl fun i hi ↦ ?_)
    unfold lowerData
    rcases (hi.trans hjn).eq_or_lt with rfl | hin
    · rw [stepTermData_self, Function.update_self]
    · rw [stepTermData_of_lt _ hin, Function.update_of_ne hin.ne]
  · refine le_trans (le_of_eq_of_le (congrArg (fun F ↦ (plaqDev F q : ℝ)) Φ.c.historyTests.dataPlaqField_stepNewData_top) ?_) (le_max_right _ _)
    have hmin := d.T.minimiserSetting.minimiserHyp d.T.minimiserSetting.eMc_le_eM _ (d.T.support (.ofCascade p.region ∅ ∅))
    have hM₁ : Φ.c.historyTests.cubeTest.M₁ ≤ C.L ^ Φ.c.historyTests.cubeTest.eMc := by
      rw [d.T.minimiserSetting.cubeTest_eq]
      exact (Nat.le_mul_of_pos_left _ Φ.c.minimiser.R₂_pos).trans d.T.minimiserSetting.R₂_mul_M₁_le
    have hnum := d.T.hyp.numbers
    have hR := hnum.fifty_le_R
    have hε0 : Φ.c.historyTests.ε (n + 1) ≠ 0 := fun h0 ↦ by
      have h2 := hnum.ε_le_two_mul_succ
      rw [h0, mul_zero] at h2
      exact absurd hnum.ε_pos h2.not_gt
    rw [HistoryTests.regionTest_of_ne_zero _ n.succ_ne_zero] at hχ
    have hc : (C.s (n + 1) hk).cubeOf x ∈ (C.s (n + 1) hk).inner ((stepLabel d.T p.region p.R p.newΛ).densityTestRegion ∩ (stepLabel d.T p.region p.R p.newΛ).testNbhd X.1) := by
      refine mem_inner.2 fun z hz ↦ mem_inter.2 ⟨?_, mem_testNbhd.2 ⟨x, (mem_componentSupport.1 (hqX hx)).1, ?_⟩⟩
      · rw [Label.densityTestRegion_step]
        rw [Label.stepSeq_Ω_succ] at hxΩ
        exact (isUnion_unionSites _).of_dvd (C.s_side_dvd_r hk) x hxΩ hz
      · have h1 : dinf z x ≤ (0 + 1) * (C.s (n + 1) hk).side := dinf_le_of_near (by
          rw [mem_sites.1 hz]
          exact near_refl 0 _)
        rw [zero_add, one_mul] at h1
        exact (Nat.mul_le_mul_left 2 h1).trans ((Nat.mul_le_mul_right _ ((by norm_num : 2 ≤ 3).trans C.three_le_L)).trans (C.mul_s_side_le_r_side hk))
    exact plaqDev_le_of_cubeTest_le hnum.eMc_le_eM₂ hM₁ ((by norm_num : 20 ≤ 50).trans hR) (mul_nonneg (by linarith only [hnum.κs_pos]) ENNReal.toReal_nonneg) hmin.a₀v_nonneg hmin.a₀v_le
      ((CubeTestParams.test_lt_of_testProduct_ne_zero hnum.κs_pos hε0 hnum.ε_succ_ne_top hχ hc).le.trans_eq (ofReal_softThreshold hnum.κs_pos.le hnum.ε_succ_ne_top).symm)
      (plaqCornerSites_subset_cubeSupport (by omega) (ne_of_lt hq0) hx)
  · rw [Label.stepSeq_Ω_of_ne _ hjn.ne', t.1.label.Ω_of_lt j (by omega)] at hxΩ
    exact absurd hxΩ (notMem_empty x)

/-- **The tests of the cubes in `X ∩ Ω_{n+1}^{∼4}` do not vanish** where the density of the small and old component `X` does not (Core, `lem:box-tests`): those of the cubes in `Ω_{n+1}` are factors of the density, and no test of
the last step has failed in `X`, so that `ζ(Ω^c_{n+1})` contains those of the other cubes. -/
theorem testProduct_ne_zero_of_bareDensity_ne_zero {P : OperationParams} (hX : (d.formed a).1.label.IsSmallOld P X.1) (h : (d.formed a).1.bareDensity Φ.c Φ.Sp (d.formed a).2 X y (((d.formed a).2.split y).2 X) ≠ 0) :
    Φ.c.historyTests.cubeTest.testProduct (n + 1) hk Φ.c.historyTests.κs (Φ.c.historyTests.ε (n + 1)) ((C.pi (n + 1) hk).unionSites X.1 ∩ (C.r (n + 1) hk).unionSites
      (enlargeIter 4 ((C.r (n + 1) hk).inner ((d.formed a).1.label.Ω (n + 1))))) ((d.formed a).1.toBlock y) ≠ 0 := by
  obtain ⟨hχ, hζ, -⟩ := d.factors_of_bareDensity_ne_zero h
  have hX' : (stepLabel d.T p.region p.R p.newΛ).IsSmallOld P X.1 := hX
  have hXm : X.1 ∈ (stepLabel d.T p.region p.R p.newΛ).largeComponents := X.2
  have hext : (stepLabel d.T p.region p.R p.newΛ).ExtendsIn (stepLabel d.T p.region p.R p.newΛ) ((C.pi (n + 1) (stepLabel d.T p.region p.R p.newΛ).ord_le).unionSites X.1) :=
    ⟨le_rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ ↦ Iff.rfl⟩
  have hhn : P.oldOrder (n + 1) ≤ n := Nat.lt_succ_iff.1 hX.oldOrder_lt
  have hXZ : (C.pi (n + 1) (stepLabel d.T p.region p.R p.newΛ).ord_le).unionSites X.1 =
      (stepLabel d.T p.region p.R p.newΛ).Z (n + 1) ∩ (C.pi (n + 1) (stepLabel d.T p.region p.R p.newΛ).ord_le).unionSites X.1 := (inter_eq_right.2 (Label.unionSites_subset_Z_of_mem_largeComponents hXm)).symm
  obtain ⟨-, -, -, -, hcubes, -⟩ := hX'.exists_oldIn d.isRegionStep.newΛ_eq hhn (Nat.lt_succ_self n) hext ⟨X.1, hXm⟩ hXZ
  rw [HistoryTests.regionTest_of_ne_zero _ n.succ_ne_zero] at hχ
  -- the only pair of sets of failed tests in `X` is `(∅, ∅)`
  obtain ⟨⟨P', Q'⟩, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero hζ.ne'
  have hp' := hp
  rw [hcubes] at hp'
  obtain ⟨rfl, rfl⟩ : P' = ∅ ∧ Q' = ∅ := Prod.mk.inj (hX'.eq_empty_of_mem_zetaPairs hext hhn hp')
  have hsoft := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
  refine prod_ne_zero_iff.2 fun c hc ↦ ?_
  have hcX := inner_mono hX'.inter_enlargeIter_Ω_subset hc
  by_cases hcΩ : c ∈ (C.s (n + 1) hk).inner (stepLabel d.T p.region p.R p.newΛ).densityTestRegion
  · refine prod_ne_zero_iff.1 hχ c (mem_inner.2 fun z hz ↦ mem_inter.2 ⟨mem_inner.1 hcΩ hz, mem_testNbhd.2 ⟨z, (mem_sdiff.1 (mem_inner.1 hcX hz)).1, ?_⟩⟩)
    rw [dinf_self]
    exact Nat.zero_le _
  · obtain ⟨P₁, -, Q₁, -, hPQ⟩ := t.1.label.mem_newRegions.1 p.region.2
    have hcD := (Label.mem_refine_D₁_of_mem_freshTestCubes_step (.ofCascade p.region p.R p.newΛ) d.T.hLR P (Label.mem_freshTestCubes.2 ⟨⟨X.1, Label.mem_smallOldComponents.2 hX', hcX⟩, hcΩ⟩) hPQ).1
    refine prod_ne_zero_iff.1 hsoft c (mem_sdiff.2 ⟨mem_filter.2 ⟨hcD, ?_⟩, by simp⟩)
    rw [sCube, ← cubeOf_centre_eq_parent (C.s_side_dvd_r hk) c, ← mem_unionSites, Label.unionSites_compCubes hXm]
    exact (mem_sdiff.1 (mem_inner.1 hcX (centre_mem_sites c))).1

end StepTermData

/-- **The data of a term of a fresh density where the density of a small and old component does not vanish** (Core, the proof of `lem:untreated-factor`, step (1)): the data of the label are regular on `X ∩ W⁺`, and the tests of the cubes
in `X ∩ Ω_{n+1}^{∼4}` do not vanish. -/
theorem IsStepTermOf.data_of_bareDensity_ne_zero {n : ℕ} {hk : n < C.k} {K : StepConsts G} {D : DensityCouplings N C} {a : ℝ} {t : FormedTerm C G n} {p : t.1.label.StepTermIndex hk} {u : FormedTerm C G (n + 1)}
    (hu : Φ.IsStepTermOf hk K D a t p u) {P : OperationParams} (X : u.1.label.largeComponents) (hX : u.1.label.IsSmallOld P X.1) (y : u.1.Field)
    (h : u.1.bareDensity Φ.c Φ.Sp u.2 X y ((u.2.split y).2 X) ≠ 0) :
    (∃ ε : ℝ, Φ.c.historyTests.newDataConstant ε ≤ Φ.δd n ∧
      IsRegularData Φ.c.cubeTest.hr u.1.label.toDomainSeq (u.1.label.componentSupport X.1) (u.1.data y) (max (Φ.c.historyTests.newDataConstant ε) (2 * ((1 + Φ.c.historyTests.κs) * (Φ.c.historyTests.ε (n + 1)).toReal)))) ∧
      Φ.c.historyTests.cubeTest.testProduct (n + 1) hk Φ.c.historyTests.κs (Φ.c.historyTests.ε (n + 1)) ((C.pi (n + 1) hk).unionSites X.1 ∩ (C.r (n + 1) hk).unionSites
        (enlargeIter 4 ((C.r (n + 1) hk).inner (u.1.label.Ω (n + 1))))) (u.1.toBlock y) ≠ 0 := by
  obtain ⟨d, rfl⟩ := hu
  exact ⟨⟨d.T.ε, d.data_le, d.isRegularData_of_bareDensity_ne_zero h⟩, d.testProduct_ne_zero_of_bareDensity_ne_zero hX h⟩

end StepFrame

end CoreLean.WilsonLoop

end
