module

public import CoreLean.WilsonLoop.Core.OldDataRegular
public import CoreLean.WilsonLoop.Core.StepFibreFactors
public import CoreLean.WilsonLoop.Core.ChangeTerms
public import CoreLean.WilsonLoop.Core.InnerCutoff
public import CoreLean.WilsonLoop.Core.StepTermExponent

@[expose] public section

/-!
# The domain of the outer variable by a local bound

The domain `𝒜'` of `prop:boundary-change` reads the boundary field, hence the background. Where the other factors of the operation of the step do not
vanish it can be replaced by the bound `g_n ‖A'(b)‖ ≤ ½ a_8` at every bond, which is a product of functions of the fields in the single components
(`def:step-operation`, `lem:step-term`, with the repair `FINDINGS.md`, F633).

* `HistoryTests.StepIdentitySetting.change_mem_fluctDomain_stepRadius`: with this bound, `Ψ_{n+1}(A')` satisfies `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, by
  `lem:old-tests`(i), (ii).
* `HistoryTests.StepIdentitySetting.norm_le_of_change_mem_fluctDomain`: the converse, on `𝒜'`.
-/

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The weight of a region at an outer variable extended by zero** (Core, the remark after `def:step-operation`): the tests of the cubes of `Λ` pass, since the
variable is below the threshold of the region at the bonds of `𝖻^∂(Λ)`. -/
theorem HistoryTests.BoundaryChangeStep.regionChangeWeight_outer {H : HistoryTests C G} {eM₁ R₂ n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
    (S : H.BoundaryChangeStep eM₁ R₂ σ) {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) {t t' : ℝ≥0∞} (ht : 0 < t) (ht' : t' ≤ t)
    {X : Finset (C.s (n + 1) hk).Idx} (hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ X) (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.regionChangeWeight t t' X σ.R Λ (S.fluct (σ.innerOuterFluct S.P.hG Λ 0 Aout)) =
      S.regionChangeWeight t t' (X \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) σ.R Λ (C.fluctOnBonds n hk _ Aout) := by
  rw [regionChangeWeight, regionChangeWeight, S.fluct_innerOuterFluct, CubeSystem.regionIndicator_innerOuterFluct,
    CubeSystem.fluctPassProduct_innerOuterFluct_eq_mul _ _ _ _ hX, CubeSystem.fluctFailProduct_innerOuterFluct _ _ _ _ hΛ,
    show localDeviationProduct hk H.κs (H.ϑ n) S.g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk S.P.hG _ _ 0 Aout)) S.localisedField S.referenceField
      S.testCubes = _ from σ.localDeviationProduct_innerOuterFluct hΛ 0 Aout ..]
  rcases eq_or_ne (C.regionIndicator hk σ.region σ.R t' Λ (fluctMagnitude S.g (C.fluctOnBonds n hk _ Aout))) 0 with hi | hi
  · rw [hi, zero_mul, zero_mul]
  · have h1 := CubeSystem.regionIndicator_ne_zero_iff.1 hi
    have h2 : ∀ b ∈ C.bondsAtBoundary hk σ.region Λ, fluctMagnitude S.g (C.fluctOnBonds n hk _ Aout) b < t := fun b hb =>
      (CubeSystem.lt_of_mem_bondsAtBoundary_cascadeRegion (hk := hk) (Ω := σ.region) (R := σ.R)
        (a := fluctMagnitude S.g (C.fluctOnBonds n hk _ Aout)) (t := t') (by rw [h1]; exact hb)).trans_le ht'
    have h3 : fluctPassProduct hk t (fluctMagnitude S.g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk S.P.hG _ _ 0 Aout)))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) = 1 := by
      refine (CubeSystem.fluctPassProduct_inner_eq 0 Aout ht h2).trans (prod_eq_one fun b _ => ite_eq_left ?_)
      unfold fluctMagnitude
      simpa using ht
    rw [h3, mul_one]

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k} {T : H.StepIdentitySetting O K hr hG eMc ℓ hk} {σ : ℓ.StepChoice hk}
  {Vout : ℓ.stepOutBonds σ.region → G.carrier} {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}

theorem a₈_pos (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) : 0 < T.a₈ := by
  by_contra h
  have h1 := T.hyp.C₁₂_mul_toReal_ε_le
  rw [max_eq_right (by linarith only [h])] at h1
  have h2 : H.stepRadius O n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
  rw [ENNReal.ofReal_eq_zero.2 h2] at hϑ
  exact absurd T.hyp.numbers.ϑ_pos hϑ.not_gt

/-- `(π/2) C₁₂ ε_n ≤ a_8/5`, by `C₁₂ ε_n ≤ a_8/8`. -/
theorem five_mul_stepRadius_le (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) (ha : 0 < T.a₈) : 5 * H.stepRadius O n ≤ T.a₈ := by
  have h1 := T.hyp.C₁₂_mul_toReal_ε_le
  rw [max_eq_left (by positivity)] at h1
  have h2 : H.stepRadius O n ≤ Real.pi / 2 * (T.a₈ / 8) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : Real.pi / 2 * (T.a₈ / 8) ≤ 3.15 / 2 * (T.a₈ / 8) := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_d2]) (by positivity)
  linarith only [h2, h3, ha]

theorem a₈_le' (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) : T.a₈ ≤ 1 / 384 :=
  ((le_unitFixedRadius_div_two_of_mul_le H.cubeTest.hr.pos C.L_pos T.hyp.a₈_le).trans
    (div_le_div_of_nonneg_right (unitFixedRadius_le_one_div_192 H.cubeTest.hr.pos C.L_pos) zero_le_two)).trans_eq (by norm_num)

/-- **The change of variables moves a field by at most `a_8/20`.** -/
theorem norm_change_sub_le {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hS : (T.fibreStep σ w Vout).Hyp B O)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {A' : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG} {u : ℓ.regionUnitBonds σ.region}
    (hu : T.g * ‖val (A' u)‖ ≤ 1 / 64) : T.g * ‖val ((T.fibreStep σ w Vout).change A' u) - val (A' u)‖ ≤ T.a₈ / 20 := by
  have ha := T.a₈_pos hϑ
  have h := T.boundaryChangeHolds hB
  set S := T.fibreStep σ w Vout with hSdef
  have hch : S.change = boundaryChange S.g (H.ϑ n).toReal (C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds)
    (C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region)) (fun b => S.boundaryField (C.bondOfUnitBond n hk S.unitBonds b)) := rfl
  by_cases hb : u ∈ C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds
  · have h1 := h.norm_boundaryField_le S hS hb
    have h2 : (H.ϑ n).toReal ≤ H.stepRadius O n :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hϑ).trans_eq (ENNReal.toReal_ofReal (H.stepRadius_nonneg O n))
    have h3 := T.five_mul_stepRadius_le ha
    have h4 := hS.twentyFour_mul_fieldBound_le
    have h5 := mul_norm_val_boundaryChange_sub_le_five_mul (ϑ := (H.ϑ n).toReal) (Sb := C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds)
      (Tb := C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region)) (H := fun b => S.boundaryField (C.bondOfUnitBond n hk S.unitBonds b))
      T.hyp.g_pos hu (h1.trans hS.fieldBound_le)
    refine h5.trans ?_
    linarith only [h1, h2, h3, h4, ha]
  · rw [hch, boundaryChange_apply_of_notMem hb, sub_self, norm_zero, mul_zero]
    positivity

/-- **On `𝒜'` the bound `g_n ‖Ψ_{n+1}(A')‖_∞ ≤ (π/2) C₁₂ ε_n` gives the local bound.** -/
theorem norm_le_of_change_mem_fluctDomain {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hS : (T.fibreStep σ w Vout).Hyp B O)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {A' : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA' : A' ∈ (T.fibreStep σ w Vout).preDomain) (hA : (T.fibreStep σ w Vout).change A' ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    A' ∈ fluctDomain H.cubeTest.hG T.g (T.a₈ / 2) := fun u => by
  have h1 := norm_change_sub_le hB hS hϑ (hA'.1 u).le
  have h2 := T.five_mul_stepRadius_le (T.a₈_pos hϑ)
  have h3 := hA u
  have h4 : ‖val (A' u)‖ ≤ ‖val ((T.fibreStep σ w Vout).change A' u)‖ + ‖val ((T.fibreStep σ w Vout).change A' u) - val (A' u)‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_add_norm_sub' _ _
  have h5 := mul_le_mul_of_nonneg_left h4 T.hyp.g_pos.le
  rw [mul_add] at h5
  linarith only [h1, h2, h3, h5, T.a₈_pos hϑ]

/-- **The local bound gives the domain `𝒜'`.** -/
theorem mem_preDomain_of_norm_le {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hS : (T.fibreStep σ w Vout).Hyp B O)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {A' : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA' : A' ∈ fluctDomain H.cubeTest.hG T.g (T.a₈ / 2)) :
    A' ∈ (T.fibreStep σ w Vout).preDomain ∧ (T.fibreStep σ w Vout).change A' ∈ fluctDomain H.cubeTest.hG T.g T.a₈ := by
  have h8 := T.a₈_le'
  have h0 := T.a₈_pos hϑ
  have h1 : (T.fibreStep σ w Vout).change A' ∈ fluctDomain H.cubeTest.hG T.g T.a₈ := fun u => by
    have h2 := hA' u
    have h3 := norm_change_sub_le hB hS hϑ (h2.trans (by linarith only [h8] : T.a₈ / 2 ≤ 1 / 64))
    have h4 := mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' (val ((T.fibreStep σ w Vout).change A' u)) (val (A' u))) T.hyp.g_pos.le
    rw [mul_add] at h4
    linarith only [h2, h3, h4, h0]
  exact ⟨⟨fun u => (hA' u).trans_lt (by linarith only [h8] : T.a₈ / 2 < 1 / 64), fun u => (h1 u).trans_lt (by linarith only [h8] : T.a₈ < 1 / 160)⟩, h1⟩

/-- **The tests give the domain of the outer variable** (Core, `lem:old-tests`(i), (ii); `lem:step-term` with `FINDINGS.md`, F633): at a field `W ∈ 𝒲` at
which `χ_{n+1}(Ω_{n+1}) ≠ 0`, a variable `A'` with `g_n ‖A'(b)‖ ≤ ½ a_8` at which the tests of the step do not vanish has `g_n ‖Ψ_{n+1}(A')‖_∞ ≤ (π/2) C₁₂ ε_n`. -/
theorem change_mem_fluctDomain_stepRadius {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hS : (T.fibreStep σ w Vout).Hyp B O) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) (hw : w ∈ T.regularSet σ.region Vout)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region) (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) ≠ 0)
    {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx} {A' : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA' : A' ∈ fluctDomain H.cubeTest.hG T.g (T.a₈ / 2))
    (hne : (T.fibreStep σ w Vout).regionChangeWeight (H.ϑ n) t' (ℓ.stepInnerCubes σ \ σ.R) σ.R Λ ((T.fibreStep σ w Vout).fluct A') ≠ 0)
    (hz : T.zetaTestWeight σ w Vout ((T.fibreStep σ w Vout).change A') ≠ 0) :
    (T.fibreStep σ w Vout).change A' ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) := by
  have h := T.boundaryChangeHolds hB
  have ha₀ := T.a₈_pos hϑ
  obtain ⟨hpre, hA⟩ := mem_preDomain_of_norm_le hB hS hϑ hA'
  obtain ⟨A, hAA⟩ : ∃ A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG, (T.fibreStep σ w Vout).change A' = A := ⟨_, rfl⟩
  have hp : H.IsStepCoordinatePoint ℓ T.hLR σ.region (T.W σ.region).sites T.V T.ε T.a₈ w (T.outField σ.region Vout) :=
    ⟨T.isStepReferenceFamily σ.region Vout, hw, T.hyp.a₈_le⟩
  have hAn : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ T.hLR σ.region T.g A)‖ ≤ T.a₈ :=
    H.norm_lieForm_stepScaledFluct_le ℓ T.hLR σ.region T.hyp.g_pos.le ha₀.le (hAA ▸ hA)
  have hV' : H.IsStepField ℓ σ T.hLR (T.W σ.region).sites T.V (T.fibreField σ.region w (T.outField σ.region Vout)) T.g (ℓ.regionFluct σ.region A)
      (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout)) :=
    H.stepField_isStepField σ (T.W σ.region) K.R₂_pos hp
      (H.norm_lieForm_stepScaledFluct_le ℓ T.hLR σ.region T.hyp.g_pos.le ha₀.le (zero_mem_fluctDomain ha₀.le)) hAn
  -- the tests of the fluctuation and of the deviation at `A`
  have e₁ : fluctPassProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct σ.region A)) (ℓ.stepInnerCubes σ \ σ.R) =
      fluctPassProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct σ.region A')) (ℓ.stepInnerCubes σ \ σ.R) := by
    rw [← hAA]
    exact h.fluctPassProduct_stepChange hS hpre le_rfl sdiff_subset
  have e₂ : fluctFailProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct σ.region A)) σ.R =
      fluctFailProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct σ.region A')) σ.R := by
    rw [← hAA]
    exact h.fluctFailProduct_stepChange hS hpre le_rfl σ.R_subset
  have e₃ : H.deviationTestProduct n hk σ.newS (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout)) =
      localDeviationProduct hk H.κs (H.ϑ n) T.g (ℓ.regionFluct σ.region A') (T.fibreStep σ w Vout).localisedField (T.fibreStep σ w Vout).referenceField
        (T.fibreStep σ w Vout).testCubes := by
    subst hAA
    exact h.deviationTestProduct_eq hS hpre hV'
  have hweight : H.stepFluctWeight σ.region σ.R (fluctMagnitude T.g (ℓ.regionFluct σ.region A))
      (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout)) ≠ 0 := by
    change fluctPassProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct σ.region A)) (ℓ.stepInnerCubes σ \ σ.R) *
      fluctFailProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct σ.region A)) σ.R *
      H.deviationTestProduct n hk σ.newS (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout)) ≠ 0
    rw [e₁, e₂, e₃]
    exact right_ne_zero_of_mul hne
  -- the tests of the step pass at `V_n(A)`
  have hζ := left_ne_zero_of_mul hz
  rw [hAA, T.stepField_fibreStep hw] at hζ
  have hM := H.stepAverage_stepField hp hAn
  have hev := H.stepEvaluationField_stepField σ (T.W σ.region) K.R₂_pos hp hAn
  have hnew : H.OldTestsNewRegular O ℓ σ T.hLR (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout)) T.V (T.support σ)
      T.ε :=
    { T.oldTestsParams σ with
      isRegularData := by
        rw [support_sites, Label.toDomainSeq_step]
        exact H.isRegularData_afterStep_stepField hp hAn }
  rw [← hM] at hχ hζ
  have hT := T.holds.stepTestsPass T.hyp.numbers hnew (mul_ne_zero hχ hζ) hweight fun c hc b hb => by
    rw [support_sites, hev]
    exact H.bondDeviation_stepField_le T.hyp.g_pos.le (CubeSystem.deviationBonds_subset_fluctTestBonds (mem_sdiff.1 hc).1 hb)
  -- the data of the label with `V_n(A)` are regular
  have hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc := by
    rw [T.minimiserSetting.cubeTest_eq]
    exact (Nat.le_mul_of_pos_left _ K.R₂_pos).trans T.minimiserSetting.R₂_mul_M₁_le
  have hmin := T.minimiserSetting.minimiserHyp T.minimiserSetting.eMc_le_eM _ (T.support σ)
  have hold := T.holds.oldTestsRegular_of_new T.hyp.numbers hT hnew hM₁ hmin.a₀v_nonneg hmin.a₀v_le
  have hdev := T.holds.bondDeviation_le n hk ℓ σ T.hLR _ T.V T.minimiserSetting.eM₁_le (T.support σ) T.ε T.hyp.numbers hT hold
  rw [support_sites, hev] at hdev
  -- the exponents
  rw [hAA]
  intro u
  obtain ⟨b, hb⟩ : ∃ b, C.unitBond n hk b = u.1 := ⟨(C.unitBond n hk).symm u.1, Equiv.apply_symm_apply _ _⟩
  have hbu : C.unitBond n hk b ∈ ℓ.regionUnitBonds σ.region := hb ▸ u.2
  have hu : (⟨_, hbu⟩ : ℓ.regionUnitBonds σ.region) = u := Subtype.ext hb
  have h1 := hdev b (C.mem_stepBonds.2 (Scales.mem_bondsMeeting.1 (C.stepStarBonds_subset _ _ _ (Scales.mem_unitStarBonds.1 hbu))))
  rw [bondDeviation, H.stepField_apply_of_mem_regionUnitBonds hbu, hu, mul_inv_cancel_right] at h1
  have h3 : ‖(((expChart (T.g • A u) : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ O.C₁₂ * (H.ε n).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top T.hyp.numbers.ε_ne_top) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal O.C₁₂_nonneg, ENNReal.coe_toReal, coe_nnNorm] at this
  have h4 : O.C₁₂ * (H.ε n).toReal ≤ H.cubeTest.r := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top T.hyp.C₁₂_mul_ε_le_radius
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal O.C₁₂_nonneg, ENNReal.toReal_ofReal H.cubeTest.hr.pos.le] at this
  have h5 : ‖val (T.g • A u)‖ = T.g * ‖val (A u)‖ := by rw [map_smul, norm_smul, Real.norm_of_nonneg T.hyp.g_pos.le]
  have h6 : ‖val (T.g • A u)‖ < Real.pi := by
    have h7 : T.g * ‖val (A u)‖ ≤ T.a₈ := (hAA ▸ hA) u
    linarith only [h5, h7, T.a₈_le', Real.pi_gt_three]
  rw [← h5, ← logChart_expChart (hG := H.cubeTest.hG) h6, val_logChart_eq_smul_logM H.cubeTest.hr (h3.trans h4)]
  exact (H.cubeTest.hr.norm_smul_logM_le (Subtype.prop _) (h3.trans h4)).trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- **The domain of the outer variable by the local bound** (`FINDINGS.md`, F633): with the factors of the tests, the restriction to `𝒜'_out` and to
`g_n ‖Ψ_{n+1}(A')‖_∞ ≤ (π/2) C₁₂ ε_n` is the restriction to `g_n ‖A'(b)‖ ≤ ½ a_8`. -/
theorem indicator_outerTests_mul_eq {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hS : (T.fibreStep σ w Vout).Hyp B O) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) (hw : w ∈ T.regularSet σ.region Vout)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region) (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) ≠ 0)
    {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n) {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    (Aout : σ.outerBonds Λ → LieSpace H.cubeTest.hG) :
    ((T.fibreStep σ w Vout).outerPreDomain Λ).indicator (fun Aout => (T.fibreStep σ w Vout).outerTests Λ (H.ϑ n) t' (ℓ.stepInnerCubes σ \ σ.R) σ.R
        (H.stepRadius O n) Aout * T.zetaTestWeight σ w Vout (σ.innerOuterFluct H.cubeTest.hG Λ 0 ((T.fibreStep σ w Vout).outerField Λ Aout))) Aout =
      (T.fibreStep σ w Vout).regionChangeWeight (H.ϑ n) t' ((ℓ.stepInnerCubes σ \ σ.R) \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) σ.R Λ
          (C.fluctOnBonds n hk _ Aout) * (fluctDomain H.cubeTest.hG T.g (T.a₈ / 2)).indicator 1 Aout *
        T.zetaTestWeight σ w Vout (σ.innerOuterFluct H.cubeTest.hG Λ 0 ((T.fibreStep σ w Vout).outerField Λ Aout)) := by
  set S := T.fibreStep σ w Vout with hSdef
  have hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ ℓ.stepInnerCubes σ \ σ.R := CubeSystem.refine_subset_innerCubes_sdiff hΛ
  have h1 := S.regionChangeWeight_outer hΛ T.hyp.numbers.ϑ_pos ht' hX Aout
  have hch : S.change (σ.innerOuterFluct S.P.hG Λ 0 Aout) = σ.innerOuterFluct S.P.hG Λ 0 (S.outerField Λ Aout) := S.change_innerOuterFluct hΛ 0 Aout
  have h0 : (0 : σ.innerBonds Λ → LieSpace S.P.hG) ∈ fluctDomain S.P.hG T.g (H.stepRadius O n) := zero_mem_fluctDomain (H.stepRadius_nonneg O n)
  have h0' : (0 : σ.innerBonds Λ → LieSpace S.P.hG) ∈ fluctDomain S.P.hG T.g (T.a₈ / 2) := zero_mem_fluctDomain (half_pos (T.a₈_pos hϑ)).le
  have hpre : Aout ∈ S.outerPreDomain Λ ↔ σ.innerOuterFluct S.P.hG Λ 0 Aout ∈ S.preDomain := by
    rw [σ.innerOuterFluct_zero_left]
    exact Iff.rfl
  have hdom : S.outerField Λ Aout ∈ fluctDomain S.P.hG T.g (H.stepRadius O n) ↔
      S.change (σ.innerOuterFluct S.P.hG Λ 0 Aout) ∈ fluctDomain S.P.hG T.g (H.stepRadius O n) := by
    rw [hch, σ.innerOuterFluct_mem_fluctDomain_iff]
    exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩
  have hbd : Aout ∈ fluctDomain S.P.hG T.g (T.a₈ / 2) ↔ σ.innerOuterFluct S.P.hG Λ 0 Aout ∈ fluctDomain S.P.hG T.g (T.a₈ / 2) := by
    rw [σ.innerOuterFluct_mem_fluctDomain_iff]
    exact ⟨fun h => ⟨h0', h⟩, fun h => h.2⟩
  set ρ := S.regionChangeWeight (H.ϑ n) t' ((ℓ.stepInnerCubes σ \ σ.R) \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) σ.R Λ (C.fluctOnBonds n hk _ Aout) with hρ
  set z := T.zetaTestWeight σ w Vout (σ.innerOuterFluct H.cubeTest.hG Λ 0 (S.outerField Λ Aout)) with hz
  have hL : (S.outerPreDomain Λ).indicator (fun Aout => S.outerTests Λ (H.ϑ n) t' (ℓ.stepInnerCubes σ \ σ.R) σ.R (H.stepRadius O n) Aout *
      T.zetaTestWeight σ w Vout (σ.innerOuterFluct H.cubeTest.hG Λ 0 (S.outerField Λ Aout))) Aout =
        (S.outerPreDomain Λ).indicator (1 : (σ.outerBonds Λ → LieSpace S.P.hG) → ℝ) Aout *
          (ρ * (fluctDomain S.P.hG T.g (H.stepRadius O n)).indicator (1 : (σ.outerBonds Λ → LieSpace S.P.hG) → ℝ) (S.outerField Λ Aout) * z) := by
    by_cases h : Aout ∈ S.outerPreDomain Λ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, one_mul]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  rw [hL]
  by_cases hρ0 : ρ = 0
  · rw [hρ0]; ring
  by_cases hz0 : z = 0
  · rw [hz0]; ring
  have key : Aout ∈ fluctDomain S.P.hG T.g (T.a₈ / 2) ↔ Aout ∈ S.outerPreDomain Λ ∧ S.outerField Λ Aout ∈ fluctDomain S.P.hG T.g (H.stepRadius O n) := by
    rw [hbd, hpre, hdom]
    refine ⟨fun h => ⟨(mem_preDomain_of_norm_le hB hS hϑ h).1, ?_⟩, fun h => norm_le_of_change_mem_fluctDomain hB hS hϑ h.1 h.2⟩
    exact change_mem_fluctDomain_stepRadius hB hS hϑ hw hχ h (ne_of_eq_of_ne h1 hρ0) (ne_of_eq_of_ne (congrArg (T.zetaTestWeight σ w Vout) hch) hz0)
  by_cases h : Aout ∈ fluctDomain S.P.hG T.g (T.a₈ / 2)
  · obtain ⟨h2, h3⟩ := key.1 h
    have h4 : (fluctDomain H.cubeTest.hG T.g (T.a₈ / 2)).indicator (1 : (σ.outerBonds Λ → LieSpace S.P.hG) → ℝ) Aout = 1 := Set.indicator_of_mem h _
    rw [Set.indicator_of_mem h2, Set.indicator_of_mem h3, Pi.one_apply, Pi.one_apply, one_mul, h4]
  · have h2 : (S.outerPreDomain Λ).indicator (1 : (σ.outerBonds Λ → LieSpace S.P.hG) → ℝ) Aout *
        (fluctDomain S.P.hG T.g (H.stepRadius O n)).indicator (1 : (σ.outerBonds Λ → LieSpace S.P.hG) → ℝ) (S.outerField Λ Aout) = 0 := by
      by_contra h3
      exact h (key.2 ⟨Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul h3), Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h3)⟩)
    have h3 : (fluctDomain H.cubeTest.hG T.g (T.a₈ / 2)).indicator (1 : (σ.outerBonds Λ → LieSpace S.P.hG) → ℝ) Aout = 0 := Set.indicator_of_notMem h _
    rw [h3]
    linear_combination ρ * z * h2

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean

end
