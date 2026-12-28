module

public import CoreLean.WilsonLoop.Core.StepChangeOfVariables
public import CoreLean.WilsonLoop.Core.StepChart
public import CoreLean.WilsonLoop.Core.StepGaugeFixing
public import CoreLean.WilsonLoop.Core.StepGrouping
public import CoreLean.WilsonLoop.Core.StepMoveField
public import CoreLean.WilsonLoop.Core.StepRegionWeight
public import CoreLean.WilsonLoop.Core.StepTermSum
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic
public import CoreLean.WilsonLoop.Lattice.GlueIntegral

@[expose] public section

/-!
# The identity of the step — `thm:step-identity`

## Main statements

* `IsCoordinateSetting.fluctJacobian_zero`: `𝒥(V, 0) = σ₀^{#𝖻'^*} z(V)`.
* `HistoryTests.StepIdentitySetting.exists_fluctCoord_eq_of_stepTestsPass`: where the tests of the
  step pass, the field is in the image of the coordinates of the fluctuation, with `W ∈ 𝒲` and
  `‖B̃‖_∞ ≤ (π/2) C₁₂ ε_n`.
* `HistoryTests.StepIdentitySetting.sum_stepFluctWeight_eq`: the sum over the sets `𝖱` of the
  weights of the fluctuation is `χ'_n(Ω_{n+1})`.
* `HistoryTests.integral_labelTest_eq_sum_step`: `thm:step-identity`.

## References

* Core, `thm:step-identity` and its proof.
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The coordinates and the Jacobian at `B̃ = 0` -/

section Zero

variable {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {S : CoordinateSets L m} {F V : GField G (L * m)}

/-- **`Ψ(V, 0) = V`** (Core, `thm:fluctuation-coordinates`): `B'` vanishes at `B̃ = 0`. -/
theorem IsCoordinateSetting.fluctCoord_zero (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (hS : IsCoordinateSetting G r S F.toConfig V.toConfig) :
    fluctCoord hG r L S V 0 = GField.restrict S.fine V := by
  have hpos := (unitFixedRadius_pos hr.pos hL.pos).le
  have h0 : ‖lieForm hG S.starBonds 0‖ ≤ 0 := by rw [map_zero, norm_zero]
  have hC := (hS.norm_unitProj_le_unitFixedRadius_div_two hr hL hm (by rwa [mul_zero]) h0).trans
    (half_le_self hpos)
  have h1 := hS.norm_linearisedForm_le_mul hr hL hm hC
  rw [← (IsRealCoordinateSetting.of_gField hS).lieForm_linearisedField hr hL hm hC, map_zero,
    norm_zero, mul_zero] at h1
  funext b
  have h2 : linearisedField hG r L S V.toConfig 0 b = 0 := val_injective <| by
    rw [map_zero]
    exact norm_le_zero_iff.1 ((norm_val_le_norm_lieForm _ b).trans h1)
  rw [fluctCoord_apply, h2, expChart_zero, one_mul, GField.restrict_apply]

/-- **`𝒥(V, 0) = σ₀^{#𝖻'^*} z(V)`** (Core, the proof of `thm:step-identity`), for a reference field
`V` which is the fixed field off `𝖻'`. -/
theorem IsCoordinateSetting.fluctJacobian_zero [CompactSpace G.carrier] (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 3 ≤ m) (hS : IsCoordinateSetting G r S F.toConfig V.toConfig)
    (hV : GField.glue S.fine (GField.restrict S.fine V) F = V) :
    fluctJacobian hG r L S V.toConfig 0 =
      haarDensityZero hG ^ #S.starBonds * centralFactor hG r L V.toConfig S.coarse := by
  rw [hS.fluctJacobian_eq_mul_centralFactor (a₈ := 0) hr hL hm
      (by rw [mul_zero]; exact (unitFixedRadius_pos hr.pos hL.pos).le)
      (by rw [map_zero, norm_zero]), hS.fluctCoord_zero hr hL (by omega), hV]
  simp only [Pi.zero_apply, prod_const, card_univ, Fintype.card_coe, haarDensityZero_def]

end Zero

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-! ### The tests of the step pass -/

/-- **The tests of the step pass where the factors of a region do not vanish** (Core, the proof of
`thm:step-identity`, "The grouping by the new region"): if `χ_{n+1}(Ω) ζ(Ω^c)` and `χ'_n(Ω)` do not
vanish at `V_n`, then `StepTestsPass`. -/
theorem stepTestsPass_of_ne_zero (σ : ℓ.StepChoice hk) {g : ℝ} {Vn : GField G (C.cellNum n)}
    (hζ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
        (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
      H.stepZeta ℓ hk g σ.region Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn) ≠ 0)
    (hD : H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites σ.region) Vn ≠ 0) :
    H.StepTestsPass ℓ σ Vn := by
  refine ⟨mt (H.regionTest_mul_stepZeta_eq_zero ℓ σ.region g) hζ,
    H.deviationTestProduct_ne_zero_iff.2 fun c hc ↦ ?_⟩
  rw [Label.stepTestRegion, inner_unionSites_of_dvd (C.s_side_dvd_r hk), mem_refine] at hc
  by_cases h : parent (C.s (n + 1) hk) (C.r (n + 1) hk) c ∈ (σ.region : Finset _)
  · refine H.deviationTestProduct_ne_zero_iff.1 hD c ?_
    rwa [inner_unionSites_of_dvd (C.s_side_dvd_r hk), mem_refine]
  · refine H.deviationTestProduct_ne_zero_iff.1 (mt
      (H.stepZeta_eq_zero_of_deviationTestProduct_eq_zero ℓ _ g _) (right_ne_zero_of_mul hζ)) c ?_
    rw [inner_unionSites_of_dvd (C.s_side_dvd_r hk), mem_refine]
    exact mem_sdiff.2 ⟨hc, h⟩

namespace StepIdentitySetting

variable [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **The image of the coordinates** (Core, the proof of `thm:step-identity`, "The change of
variables", with `thm:fluctuation-coordinates`(ii)): where the tests of the step pass and the data
of the label with `V_n` are regular, the averages `W` of `V_n` on `𝖼(Ω_{n+1})` lie in `𝒲` and
`V_n = Ψ(W, B̃)` on `𝖻(Ω_{n+1})` for some `B̃` with `‖B̃‖_∞ ≤ (π/2) C₁₂ ε_n`. -/
theorem exists_fluctCoord_eq_of_stepTestsPass (σ : ℓ.StepChoice hk)
    (Vout : ℓ.stepOutBonds σ.region → G.carrier)
    (Vj : (ℓ.stepCoordinateSets T.hLR σ.region).fine → G.carrier)
    (hT : H.StepTestsPass ℓ σ (T.fineField σ.region Vj (T.outField σ.region Vout)))
    (hreg : IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites
      (Function.update T.V n (T.fineField σ.region Vj (T.outField σ.region Vout)))
      (H.newDataConstant T.ε)) :
    ∃ w ∈ T.regularSet σ.region Vout,
      ∃ B : (ℓ.stepCoordinateSets T.hLR σ.region).starBonds → LieSpace H.cubeTest.hG,
        ‖lieForm H.cubeTest.hG _ B‖ ≤ H.stepRadius O n ∧
        fluctCoord H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR σ.region)
          (H.stepReference ℓ T.hLR σ.region (T.W σ.region).sites T.V w
            (T.outField σ.region Vout)) B = Vj := by
  have hext := T.fineField_mem_extensions σ.region Vj (T.outField σ.region Vout)
  have hM := T.stepAverage_fineField σ.region Vj (T.outField σ.region Vout)
  set Vo := T.outField σ.region Vout
  set V := T.fineField σ.region Vj Vo
  set w := coarseAverage H.cubeTest.hr (ℓ.stepCoordinateSets T.hLR σ.region)
    (GField.glue (ℓ.stepCoordinateSets T.hLR σ.region).fine Vj
      (Vo.cast (C.L_mul_cellNum_succ (by omega)).symm)) with hw
  have hold := T.oldTestsRegular σ hreg
  -- `W ∈ 𝒲`
  have hmem : w ∈ T.regularSet σ.region Vout := by
    have h1 := T.holds.isRegularData n hk ℓ σ T.hLR V T.V T.minimiserSetting.eM₁_le (T.support σ)
      T.ε T.hyp.numbers hT.1 hold
    rw [support_sites, Label.toDomainSeq_step, Data.afterStep, hM,
      ← H.stepNewField_congr hext] at h1
    exact (H.isRegularData_stepNewData_iff hext).1 h1
  -- the deviation from `V^{(n)}_W`
  have hev : H.stepEvaluationField ℓ σ T.hLR (T.support σ).sites T.V V =
      H.stepEvaluationFieldAt ℓ T.hLR σ.region (T.W σ.region).sites T.V w Vo := by
    rw [support_sites, ← H.stepEvaluationFieldAt_restrict_stepAverage, hM, stepNewField,
      GField.restrict_glue, H.stepEvaluationFieldAt_congr (T.W σ.region) K.R₂_pos hext]
  have hdev := T.holds.bondDeviation_le n hk ℓ σ T.hLR V T.V T.minimiserSetting.eM₁_le
    (T.support σ) T.ε T.hyp.numbers hT hold
  rw [hev] at hdev
  set Vr := H.stepReference ℓ T.hLR σ.region (T.W σ.region).sites T.V w Vo with hVr
  -- the exponents
  have hX : ∀ b : (ℓ.stepCoordinateSets T.hLR σ.region).fine, ∃ X : LieSpace H.cubeTest.hG,
      ‖val X‖ ≤ H.stepRadius O n ∧ Vj b = expChart X * Vr b.1.1 b.1.2 := by
    intro b
    have hb : (C.unitBond n hk).symm b.1 ∈ C.stepBonds hk σ.region :=
      (ℓ.unitBond_mem_fine_stepCoordinateSets_iff T.hLR σ.region).1
        (by rw [Equiv.apply_symm_apply]; exact b.2)
    have h1 := hdev _ hb
    have h2 : H.stepEvaluationFieldAt ℓ T.hLR σ.region (T.W σ.region).sites T.V w Vo
        ((C.unitBond n hk).symm b.1).1 ((C.unitBond n hk).symm b.1).2 = Vr b.1.1 b.1.2 := by
      rw [hVr, H.stepReference_apply_of_mem_fine b.2, GField.cast_apply_eq]
      rfl
    have h0 : V ((C.unitBond n hk).symm b.1).1 ((C.unitBond n hk).symm b.1).2 = Vj b :=
      T.fineField_apply σ.region Vj Vo b
    rw [bondDeviation, h0, h2] at h1
    have h3 : ‖(((Vj b * (Vr b.1.1 b.1.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ O.C₁₂ * (H.ε n).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        T.hyp.numbers.ε_ne_top) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal O.C₁₂_nonneg, ENNReal.coe_toReal,
        coe_nnNorm] at this
    have h4 : O.C₁₂ * (H.ε n).toReal ≤ H.cubeTest.r := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top T.hyp.C₁₂_mul_ε_le_radius
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal O.C₁₂_nonneg,
        ENNReal.toReal_ofReal H.cubeTest.hr.pos.le] at this
    refine ⟨logChart H.cubeTest.hG (Vj b * (Vr b.1.1 b.1.2)⁻¹), ?_, ?_⟩
    · rw [val_logChart_eq_smul_logM H.cubeTest.hr (h3.trans h4)]
      exact (H.cubeTest.hr.norm_smul_logM_le (Subtype.prop _) (h3.trans h4)).trans
        (mul_le_mul_of_nonneg_left h3 (by positivity))
    · rw [expChart_logChart H.cubeTest.hG H.cubeTest.hr (h3.trans h4), inv_mul_cancel_right]
  -- the coordinates, first in a larger ball
  have hc : 0 < 2 + 4 * (C.L : ℝ) ^ 3 * unitConst H.cubeTest.r C.L := by
    have := unitConst_pos H.cubeTest.hr.pos C.L_pos
    positivity
  have ha₇ := unitFixedRadius_pos H.cubeTest.hr.pos C.L_pos
  set a := unitFixedRadius H.cubeTest.r C.L / (2 + 4 * (C.L : ℝ) ^ 3 * unitConst H.cubeTest.r C.L)
  have ha : 0 < a := div_pos ha₇ hc
  have ha' : (2 + 4 * (C.L : ℝ) ^ 3 * unitConst H.cubeTest.r C.L) * a ≤
      unitFixedRadius H.cubeTest.r C.L := (mul_div_cancel₀ _ hc.ne').le
  have hrad : H.stepRadius O n ≤ a / 4 := by
    have h1 : T.a₈ ≤ a := (le_div_iff₀' hc).2 T.hyp.a₈_le
    have h2 : O.C₁₂ * (H.ε n).toReal ≤ a / 8 :=
      T.hyp.C₁₂_mul_toReal_ε_le.trans (max_le (by linarith) (by positivity))
    have h3 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    calc H.stepRadius O n ≤ 2 * (a / 8) := mul_le_mul h3 h2
          (mul_nonneg O.C₁₂_nonneg ENNReal.toReal_nonneg) zero_le_two
      _ = a / 4 := by ring
  obtain ⟨B, hB, hBV⟩ := exists_fluctCoord_eq (hG := H.cubeTest.hG) C.odd_L
    (C.three_le_cellNum_succ hk) (T.isStepReferenceFamily σ.region Vout) ha ha' (Vj := Vj) hmem
    fun b ↦ (hX b).imp fun X h ↦ ⟨h.1.trans hrad, h.2⟩
  refine ⟨w, hmem, B, (norm_lieForm_le_iff (H.stepRadius_nonneg O n)).2 fun b ↦ ?_, hBV⟩
  -- on the bonds which are not central, `B̃` is the exponent
  have hbf := (ℓ.stepCoordinateSets T.hLR σ.region).starBonds_subset b.2
  obtain ⟨X, hXn, hXe⟩ := hX ⟨b.1, hbf⟩
  have h5 := congrFun hBV ⟨b.1, hbf⟩
  rw [fluctCoord_apply_of_mem_starBonds _ _ _ b.2, hXe] at h5
  have ha1 : a < Real.pi := by
    have h6 := unitFixedRadius_le_one_div_192 (r := H.cubeTest.r) H.cubeTest.hr.pos C.L_pos
    have h7 : 2 * a ≤ unitFixedRadius H.cubeTest.r C.L := le_trans (mul_le_mul_of_nonneg_right
      (by have := unitConst_pos H.cubeTest.hr.pos C.L_pos
          exact le_add_of_nonneg_right (by positivity)) ha.le) ha'
    linarith [Real.pi_gt_three]
  have h8 : B b = X := injOn_expChart (((norm_val_le_norm_lieForm B b).trans hB).trans_lt ha1)
    ((hXn.trans hrad).trans_lt (by linarith)) (mul_right_cancel h5)
  exact h8 ▸ hXn

/-- **The sum over the sets `𝖱`** (Core, the proof of `thm:step-identity`, "The tests of the
fluctuation", with `lem:old-tests`(iii)): at the field `eq:step-field`, where the plaquette tests of
`Ω^{∼2}_{n+1}` pass, the weights `χ^{(n)}(Ω^{∼-1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1})` add up to
`χ'_n(Ω_{n+1})`: the cubes of `Ω^{∼-1} \ 𝖱` have `f' ≤ 2ϑ_n`, so that
`χ'_n(S_{n+1}) = χ'_n(Ω_{n+1})`, and the sum is the decomposition of unity. -/
theorem sum_stepFluctWeight_eq (Ω : ℓ.newRegions hk) {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) ≠ 0) :
    ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset,
        H.stepFluctWeight Ω R (fluctMagnitude T.g (ℓ.regionFluct Ω A))
          (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) =
      H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω)
        (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) := by
  have hA' := T.norm_lieForm_stepScaledFluct_le Ω hA
  rw [← one_mul (H.deviationTestProduct _ _ _ _),
    ← sum_powerset_fluctPassProduct_mul_fluctFailProduct (H.ϑ n)
      (fluctMagnitude T.g (ℓ.regionFluct Ω A)) (ℓ.regionInnerCubes Ω), sum_mul]
  refine sum_congr rfl fun R hR ↦ ?_
  let σ : ℓ.StepChoice hk := ⟨Ω, R, mem_powerset.1 hR, ∅⟩
  change fluctPassProduct hk (H.ϑ n) _ (ℓ.regionInnerCubes Ω \ R) * _ *
    H.deviationTestProduct n hk σ.newS _ = _
  by_cases hp : fluctPassProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct Ω A))
      (ℓ.regionInnerCubes Ω \ R) = 0
  · rw [hp]
    simp only [zero_mul]
  refine congrArg _ ?_
  rw [deviationTestProduct, deviationTestProduct, σ.inner_newS,
    inner_unionSites_of_dvd (C.s_side_dvd_r hk)]
  refine prod_subset (union_subset (fun c hc ↦ mem_refine.2 (mem_sdiff.1 (mem_refine.1 hc)).1)
    fun c hc ↦ mem_refine.2 (shrink_subset 1 _ (mem_refine.1 (mem_powerset.1 hR hc)))) ?_
  intro c hc hc'
  rw [mem_union, not_or] at hc'
  have hci : c ∈ ℓ.regionInnerCubes Ω := mem_refine.2 <| by
    by_contra h
    exact hc'.1 (mem_refine.2 (mem_sdiff.2 ⟨mem_refine.1 hc, h⟩))
  have hb : ∀ b ∈ deviationBonds n hk c,
      bondDeviation (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))
          (H.stepEvaluationField ℓ σ T.hLR (T.support σ).sites T.V
            (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))) b ≤
        fluctMagnitude T.g (ℓ.regionFluct Ω A) b := fun b hb ↦ by
    rw [support_sites, H.stepEvaluationField_stepField σ (T.W Ω) K.R₂_pos
      (T.isStepCoordinatePoint_stepRadius hw) hA']
    exact H.bondDeviation_stepField_le T.hyp.g_pos.le
      (CubeSystem.deviationBonds_subset_fluctTestBonds hci hb)
  have hf := sharpProduct_ne_zero_iff.1 hp c (mem_sdiff.2 ⟨hci, hc'.2⟩)
  have hdev : H.deviation n hk c
      (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) ≤ 2 * H.ϑ n :=
    T.holds.deviation_le_two_mul (σ := σ) T.hyp.numbers hP (T.oldTestsNewRegular_stepField σ hw hA)
      hci hb hf
  exact softChi_eq_one T.hyp.numbers.κs_pos (ENNReal.div_le_of_le_mul (by rwa [one_mul]))

include T in
/-- **The axial cutoff goes** (Core, the proof of `thm:step-identity`, "The old test functions", with
`lem:old-tests`(i)): where the tests of the step pass, `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` at the points of
the blocks of `Ω^{(n+1)}_{n+1}`, so that `χ_Ax = 1` there. -/
theorem axialCutoff_eq_one (σ : ℓ.StepChoice hk) {Vn : GField G (C.cellNum n)}
    (hT : H.StepTestsPass ℓ σ Vn) :
    H.𝔱.axialCutoff n hk (H.ε n).toReal
      ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites σ.region)) Vn = 1 := by
  refine prod_eq_one fun z hz ↦ ?_
  have h1 := T.holds.transport_lt n hk ℓ σ Vn T.hyp.numbers hT z
    (unionSites_mono (subset_enlarge _) (mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1))
  have h2 := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top T.hyp.numbers.ε_ne_top).2 h1
  rw [ENNReal.coe_toReal, coe_nnNorm] at h2
  exact Set.indicator_of_mem h2 _

include T in
/-- **The old test functions and the axial cutoff go** (Core, the proof of `thm:step-identity`, "The
old test functions"): times `χ_{n+1}(Ω) ζ(Ω^c) χ'_n(Ω)`, the product `χ_Ax χ_n(Ω_n)` is
`χ_n(Ω_n \ Ω^∼_{n+1})`, at every field `V_n`. -/
theorem mul_axialCutoff_mul_labelTest (Ω : ℓ.newRegions hk) (g : ℝ) (Vn : GField G (C.cellNum n)) :
    H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
          (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
        H.stepZeta ℓ hk g Ω Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
        H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn *
        (H.𝔱.axialCutoff n hk (H.ε n).toReal
          ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω)) Vn * H.labelTest ℓ Vn) =
      H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
          (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
        H.stepZeta ℓ hk g Ω Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
        H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn *
        H.regionTest n hk.le (ℓ.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge ↑Ω)) Vn := by
  by_cases h : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (stepAverage C.toScales H.cubeTest.hr n hk Vn) *
    H.stepZeta ℓ hk g Ω Vn (stepAverage C.toScales H.cubeTest.hr n hk Vn) = 0
  · simp only [h, zero_mul]
  by_cases hD : H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) Vn = 0
  · simp only [hD, mul_zero, zero_mul]
  have hT := stepTestsPass_of_ne_zero (H := H) ⟨Ω, ∅, empty_subset _, ∅⟩ h hD
  rw [T.axialCutoff_eq_one _ hT, one_mul, T.holds.labelTest_eq_regionTest_sdiff T.hyp.numbers hT]

/-- **The constants of the step** (Core, the proof of `thm:step-identity`, "The change of
variables", `eq:step-constant`): `e^{E₀} z^{(n)} = g_n^{dim 𝔤 · #𝖻^*} z_n^{-(L⁴-1)#Ω^{(n+1)}}
𝒥|_{A=0}`, by `𝒥|_{A=0} = σ₀^{#𝖻^*} z^{(n)}`. -/
theorem exp_stepConstant_mul_centralFactor (Ω : ℓ.newRegions hk)
    {Vout : ℓ.stepOutBonds Ω → G.carrier} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) :
    Real.exp (stepConstant H.cubeTest.hG C.toScales n hk T.g (H.ε n).toReal
        ((C.r (n + 1) hk).unionSites Ω)) *
      centralFactor H.cubeTest.hG H.cubeTest.r C.L
        (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
        (ℓ.stepCoordinateSets T.hLR Ω).coarse =
      T.g ^ (#(ℓ.regionUnitBonds Ω) * Module.finrank ℝ (LieSpace H.cubeTest.hG)) *
        (gaugeNormalisation G T.g (H.ε n).toReal ^ ((C.L ^ 4 - 1) *
          #((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω))))⁻¹ *
        fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
          (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig 0 := by
  have hε : 0 < (H.ε n).toReal := ENNReal.toReal_pos T.hyp.numbers.ε_pos.ne' T.hyp.numbers.ε_ne_top
  have hz := gaugeNormalisation_pos (G := G) T.g hε
  have hσ := haarDensityZero_pos H.cubeTest.hG
  have hJ := (T.isStepCoordinatePoint_stepRadius hw).isCoordinateSetting.fluctJacobian_zero
    (hG := H.cubeTest.hG) H.cubeTest.hr C.odd_L (C.three_le_cellNum_succ hk)
    (by rw [restrict_fine_stepReference, stepReference])
  have hcard : #(ℓ.regionUnitBonds Ω) = #(C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) :=
    card_map _
  rw [hJ, ℓ.starBonds_stepCoordinateSets T.hLR Ω, hcard, stepConstant, Real.exp_sub,
    Real.exp_nat_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_log T.hyp.g_pos, Real.exp_log hσ,
    ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log hz, mul_pow, ← pow_mul, div_eq_mul_inv,
    mul_comm (Module.finrank ℝ _)]
  ring

/-- **The integrand of a region after the change of variables is the sum over `𝖱` of the integrands
of `eq:step-identity`** (Core, the proof of `thm:step-identity`, "The old test functions", "The
change of variables", and "The tests of the fluctuation"), at `W ∈ 𝒲` and a fluctuation `A` of the
domain. -/
theorem sum_outerFactor_smul_fluctIntegrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : ℓ.newRegions hk) {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (f : GField G (C.cellNum (n + 1)) → ℝ) (Φ : GField G (C.cellNum n) → E) :
    ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset, T.outerFactor Ω f w Vout •
        T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout) =
      (f (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) *
        T.g ^ (#(ℓ.regionUnitBonds Ω) * Module.finrank ℝ (LieSpace H.cubeTest.hG))) •
        fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
            (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
            (H.stepScaledFluct ℓ T.hLR Ω T.g A) •
          (H.groupedWeight ℓ hk T.g Ω
              (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))
              (stepAverage C.toScales H.cubeTest.hr n hk
                (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))) *
            H.labelTest ℓ
              (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))) •
            Φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) := by
  have hp := T.isStepCoordinatePoint_stepRadius hw
  have hM := H.stepAverage_stepField hp (T.norm_lieForm_stepScaledFluct_le Ω hA)
  have hsum := T.sum_stepFluctWeight_eq Ω hw hA
  have hconst := T.exp_stepConstant_mul_centralFactor Ω hw
  have hJ0 := hp.isCoordinateSetting.fluctJacobian_pos (hG := H.cubeTest.hG) H.cubeTest.hr C.odd_L
    (C.three_le_cellNum_succ hk) hp.a₈_le (B := 0)
    (by rw [map_zero, norm_zero]; exact H.stepRadius_nonneg O n)
  have h2 := T.mul_axialCutoff_mul_labelTest Ω T.g
    (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))
  have h1 : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
          (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) *
        H.stepZeta ℓ hk T.g Ω (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))
          (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) = 0 ∨
      ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset,
        H.stepFluctWeight Ω R (fluctMagnitude T.g (ℓ.regionFluct Ω A))
          (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) =
      H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω)
        (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) := by
    refine or_iff_not_imp_left.2 fun h ↦ hsum fun hP ↦ h ?_
    have := H.regionTest_mul_stepZeta_eq_zero ℓ Ω T.g hP
    rwa [hM] at this
  rw [hM] at h2
  simp only [outerFactor, stepOuterFactor, stepOuterWeight, fluctIntegrand, stepFluctIntegrand,
    stepFluctFactor, stepFieldWeight, stepJacobianRatio, groupedWeight,
    TransportRule.gaugeFixingWeight, hM, smul_smul, ← sum_smul]
  rw [← mul_sum, ← sum_mul]
  -- the identity of the scalar factors
  have key : ∀ f χ E zc SW ζ rt e J J₀ gk D zi ax lt : ℝ, (χ * ζ = 0 ∨ SW = D) →
      χ * ζ * D * (ax * lt) = χ * ζ * D * rt → E * zc = gk * zi * J₀ → J₀ ≠ 0 →
      f * (χ * E * zc) * (SW * (ζ * rt * e * (J / J₀))) =
        f * gk * (J * (χ * D * (zi * (ax * e)) * ζ * lt)) := by
    intro f χ E zc SW ζ rt e J J₀ gk D zi ax lt h₁ h₂ h₃ h₄
    have h₅ := div_mul_cancel₀ J h₄
    rcases h₁ with h | rfl
    · linear_combination (f * E * zc * SW * rt * e * (J / J₀) -
        f * gk * J * D * zi * ax * e * lt) * h
    · linear_combination (f * χ * ζ * SW * rt * e * (J / J₀)) * h₃ +
        (f * χ * ζ * SW * rt * e * gk * zi) * h₅ - (f * gk * J * zi * e) * h₂
  exact congrArg (· • _) (key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hconst hJ0.ne')

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The integral of a region is the sum of its terms** (Core, the proof of `thm:step-identity`,
from "The old test functions" on): the integral with the factors `groupedWeight` of a region
`Ω_{n+1}` is the sum over the sets `𝖱` of the terms of `eq:step-identity`. -/
theorem integral_groupedWeight_eq_sum_term {Φ : GField G (C.cellNum n) → E}
    (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    (hreg : ∀ (σ : ℓ.StepChoice hk) (Vj : ℓ.haarBonds → G.carrier),
      H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F) • Φ (GField.glue ℓ.haarBonds Vj T.F) ≠ 0 →
        H.StepTestsPass ℓ σ (GField.glue ℓ.haarBonds Vj T.F) → IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites
          (Function.update T.V n (GField.glue ℓ.haarBonds Vj T.F)) (H.newDataConstant T.ε))
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c)
    (Ω : ℓ.newRegions hk) :
    ∫ Vj : ℓ.haarBonds → G.carrier,
        H.groupedWeight ℓ hk T.g Ω (GField.glue ℓ.haarBonds Vj T.F)
            (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) •
          ((f (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) *
            H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F)) • Φ (GField.glue ℓ.haarBonds Vj T.F))
        ∂(Measure.pi fun _ ↦ haar G) =
      ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset, T.term Ω R f Φ := by
  have hM := measurable_stepAverage (G := G) C.toScales H.cubeTest.hr n hk
  let Ψ : GField G (C.cellNum n) → E := fun V ↦
    (H.groupedWeight ℓ hk T.g Ω V (stepAverage C.toScales H.cubeTest.hr n hk V) *
      H.labelTest ℓ V) • Φ V
  have hgm := (H.measurable_groupedWeight ℓ hk T.minimiserSetting T.g Ω).comp
    (measurable_id'.prodMk hM)
  have hΨm : StronglyMeasurable Ψ :=
    (hgm.mul (H.measurable_labelTest ℓ)).stronglyMeasurable.smul hΦ
  have hΨb : ∃ c, ∀ V, ‖Ψ V‖ ≤ c := by
    obtain ⟨cΦ, hcΦ⟩ := hΦb
    obtain ⟨B, hB⟩ := H.exists_groupedWeight_le ℓ hk T.g
    refine ⟨B * cΦ, fun V ↦ ?_⟩
    have h1 := H.labelTest_mem_Icc ℓ V
    have h2 := H.groupedWeight_nonneg ℓ hk T.g Ω V (stepAverage C.toScales H.cubeTest.hr n hk V)
    have h3 := hB Ω V (stepAverage C.toScales H.cubeTest.hr n hk V)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg h2 h1.1)]
    exact mul_le_mul ((mul_le_of_le_one_right h2 h1.2).trans h3) (hcΦ V) (norm_nonneg _)
      (h2.trans h3)
  -- `Ψ` vanishes off the image of the coordinates
  have hΨ0 : ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (Vj : (ℓ.stepCoordinateSets T.hLR Ω).fine → G.carrier),
      Ψ (T.fineField Ω Vj (T.outField Ω Vout)) ≠ 0 → ∃ w ∈ T.regularSet Ω Vout,
        ∃ B : (ℓ.stepCoordinateSets T.hLR Ω).starBonds → LieSpace H.cubeTest.hG,
          ‖lieForm H.cubeTest.hG _ B‖ ≤ H.stepRadius O n ∧
          fluctCoord H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
            (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)) B = Vj := by
    intro Vout Vj h
    obtain ⟨hs, hΦ0⟩ := smul_ne_zero_iff.1 h
    obtain ⟨hgw, hlt⟩ := mul_ne_zero_iff.1 hs
    rw [groupedWeight, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at hgw
    have hT := stepTestsPass_of_ne_zero (H := H) ⟨Ω, ∅, empty_subset _, ∅⟩
      (mul_ne_zero hgw.1.1.1 hgw.2) hgw.1.1.2
    refine T.exists_fluctCoord_eq_of_stepTestsPass ⟨Ω, ∅, empty_subset _, ∅⟩ Vout Vj hT ?_
    have hext : T.fineField Ω Vj (T.outField Ω Vout) ∈ GField.extensions ℓ.haarBonds T.F :=
      fun b hb ↦ (T.fineField_mem_extensions Ω Vj _ b
        fun hb' ↦ hb (ℓ.stepBonds_subset_haarBonds Ω hb')).trans
          (GField.glue_of_notMem fun hb' ↦ hb (ℓ.mem_stepOutBonds.1 hb').1)
    have h4 := hreg ⟨Ω, ∅, empty_subset _, ∅⟩
      (GField.restrict ℓ.haarBonds (T.fineField Ω Vj (T.outField Ω Vout)))
    rw [GField.glue_restrict_of_mem_extensions hext] at h4
    exact h4 (smul_ne_zero hlt hΦ0) hT
  have h1 := T.integral_smul_eq_integral_stepField Ω hf hfb hΨm hΨb hΨ0
  refine Eq.trans (integral_congr_ae (.of_forall fun Vj ↦ ?_)) (h1.trans ?_)
  · simp only [Ψ, smul_smul]
    exact congrArg (· • _) (by ring)
  -- the integrand is the sum over `𝖱`
  have hint : ∀ R ∈ (ℓ.regionInnerCubes Ω).powerset, IntegrableOn
      (fun p : (ℓ.stepOutBonds Ω → G.carrier) ×
          ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) ↦
        T.integrand Ω R f Φ p.2 (T.outField Ω p.1)) (T.outerDomain Ω)
      ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun _ ↦ haar G)) := by
    intro R _
    obtain ⟨cO, hcO⟩ := T.exists_forall_abs_outerFactor_le hfb Ω
    obtain ⟨cI, hcI⟩ := T.exists_forall_norm_fluctIntegrand_le hΦb Ω R
    refine IntegrableOn.of_bound (measure_lt_top _ _)
      (T.aestronglyMeasurable_integrand_comp hf hΦ Ω R (T.measurableSet_outerDomain Ω)
        (ψ := fun p ↦ p) measurable_id' fun _ hp ↦ hp)
      (cO * (cI * volume.real (fluctDomain (β := ℓ.regionUnitBonds Ω) H.cubeTest.hG T.g
        (H.stepRadius O n)))) ((ae_restrict_iff' (T.measurableSet_outerDomain Ω)).2
        (.of_forall fun p hp ↦ ?_))
    rw [integrand_outField, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hcO p.1 p.2 hp) (norm_setIntegral_le_of_norm_le_const
      (isCompact_fluctDomain T.hyp.g_pos _).measure_lt_top (hcI p.1 p.2 hp)) (norm_nonneg _)
      ((abs_nonneg _).trans (hcO p.1 p.2 hp))
  refine Eq.trans (integral_congr_ae (.of_forall fun Vout ↦ setIntegral_congr_fun
    (measurable_prodMk_left (T.measurableSet_outerDomain Ω)) fun w hw ↦ ?_))
    (integral_setIntegral_finsetSum _ (T.measurableSet_outerDomain Ω)
      (f := fun R p ↦ T.integrand Ω R f Φ p.2 (T.outField Ω p.1)) hint)
  simp only [integrand_outField]
  rw [smul_smul, ← integral_smul]
  simp only [← integral_smul]
  exact (setIntegral_congr_fun (measurableSet_fluctDomain _ _) fun A hA ↦
    (T.sum_outerFactor_smul_fluctIntegrand Ω hw hA f Φ).symm).trans
    (integral_finsetSum _ (f := fun R A ↦ T.outerFactor Ω f w Vout •
      T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout)) fun R _ ↦
        (T.integrableOn_fluctIntegrand hΦ hΦb Ω R Vout hw).integrable.smul _)

end StepIdentitySetting

/-! ### The theorem -/

/-- **The identity of the step** (Core, `thm:step-identity`, `eq:step-identity`).  In the setting
of the theorem (`StepIdentitySetting`: the setting of `thm:minimiser`, the numbers of
`lem:old-tests`, the hypotheses on the parameters, the supports of the new sequences, the data of
the label, the fixed field `F`, and the case of a step of `thm:fluctuation-coordinates`), let `Φ`
be a bounded Borel function of the gauge fields of `T^{(n)}`, with values in a real normed space,
invariant under the gauge transformations of `Label.IsStepGaugeInvariant` on the extensions of `F`
into the Haar distributed bonds, such that at every field `V_n` at which `χ_n(Ω_n) Φ(V_n) ≠ 0` the
data of the label with `V_n` satisfy the hypothesis of `lem:old-tests` on their regularity (they
are regular with the constant `ε' = 2 L² (1 + κ_s) ε̂` on the support of the region of every
choice of the step; with the hypotheses on the parameters of the setting, this is
`OldTestsRegular`, `StepIdentitySetting.oldTestsRegular`), and `f` a bounded Borel function of the
gauge fields of `T^{(n+1)}`.  Then

`∫ f(M(V_n)) χ_n(Ω_n) Φ(V_n) dV_n = Σ_{Ω_{n+1}} Σ_𝖱 stepTerm`,

with `χ_n(Ω_n)` and the factor `χ_n(Ω_n \ Ω^∼_{n+1})` below both with the convention of
`def:density` (`Label.densityTestRegion`: the cubes of `𝗌_n` in the sets `Y^{∼-6}` of the relic
regions `(Y, n)` are omitted),

the sums over the regions `Label.newRegions` and over the sets `𝖱` of cubes of `𝗌_{n+1}` in
`Ω^{∼-1}_{n+1}`, the term (`StepIdentitySetting.term`) being the integral over `V^{out}_n`,
`W ∈ 𝒲` and the fluctuations `A` on `𝖻^*(Ω_{n+1})` with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` of

`f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1}) ·
  ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)} · (𝒥 / 𝒥|_{A=0}) Φ(V_n)`

at the field `V_n` of `eq:step-field` (`stepField`).

The proof (Core) inserts the decompositions of unity of the plaquette tests, the gauge fixing and
the decomposition of the deviation tests, groups the terms by the region, removes the old test
functions by `lem:old-tests`(i), changes the variables on `𝖻(Ω_{n+1})`
(`integral_eq_integral_fluctCoord`), and inserts the decomposition of the tests of the
fluctuation with `lem:old-tests`(iii). -/
theorem integral_labelTest_eq_sum_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NeZero N] {O : OldTestsConstants}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
    {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    (hΦu : ℓ.IsStepGaugeInvariant hk T.F Φ)
    (hreg : ∀ (σ : ℓ.StepChoice hk) (Vj : ℓ.haarBonds → G.carrier),
      H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F) • Φ (GField.glue ℓ.haarBonds Vj T.F) ≠ 0 →
        H.StepTestsPass ℓ σ (GField.glue ℓ.haarBonds Vj T.F) → IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites
          (Function.update T.V n (GField.glue ℓ.haarBonds Vj T.F)) (H.newDataConstant T.ε))
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c) :
    ∫ Vj : ℓ.haarBonds → G.carrier,
        (f (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) *
          H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F)) • Φ (GField.glue ℓ.haarBonds Vj T.F)
        ∂(Measure.pi fun _ ↦ haar G) =
      ∑ Ω : ℓ.newRegions hk,
        ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset,
          T.term Ω R f Φ := by
  rw [T.integral_labelTest_eq_sum_grouped hΦ hΦb hΦu hf hfb]
  exact sum_congr rfl fun Ω _ ↦ T.integral_groupedWeight_eq_sum_term hΦ hΦb hreg hf hfb Ω

end HistoryTests

end WilsonLoop

end CoreLean
