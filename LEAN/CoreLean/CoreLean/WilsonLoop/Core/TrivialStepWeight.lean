module

public import CoreLean.WilsonLoop.Core.AxialMinimiserCovariance
public import CoreLean.WilsonLoop.Core.CascadeComponents
public import CoreLean.WilsonLoop.Core.LabelNoLargeFields
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.StepIdentityProof
public import CoreLean.WilsonLoop.Core.StepTermExchange

@[expose] public section

/-!
# The weight of a step without large fields

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii). For the region `Ω_{n+1} = Λ_{n+1} = 𝕋` of a label without large-field regions the
sharp tests of the fluctuation are a function of the field `V_n` alone: `V_n = e^{i g_n A} V^{(n)}` on the bonds of the tests, `V^{(n)}` the field of the
minimal configuration for `V_{n+1} = M(V_n)` and the sequence `Ω_1 = ⋯ = Ω_{n+1} = 𝕋`, so that `g_n ‖A(b)‖ = 2 arcsin(½ ‖V_n(b) V^{(n)}(b)⁻¹ - 1‖)`.

* `HistoryTests.torusReference`: the field `V^{(n)}`;
* `HistoryTests.torusFluct`: the magnitudes `g_n ‖A(b)‖` as a function of `V_n`;
* `HistoryTests.torusPass`: the product of the tests of the fluctuation;
* `StepIdentitySetting.term_univ_eq_integral`: the term of `eq:step-identity` with `Ω_{n+1} = 𝕋`, `𝖱 = ∅` is an integral over `V_n` with this product.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace SupportField

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The field `M^n(U)` of the minimal configuration of the torus reads the data at the last order only.** -/
theorem DomainSeq.evaluationField_torus_congr {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {p : ℕ} {hp : p ≤ S.k} {r : ℝ} (hr : G.IsLogRadius r)
    {D : DomainSeq S e he R} (hD : D = torus S e he R p hp) {W : Finset (Site S.size)} (hW : W = univ) (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ)
    (n : ℕ) (hn : n + 1 ≤ S.k) {V V' : Data G S} (hV : V p = V' p) :
    evaluationField hr D W hG 𝔱 a₀v a₁v n hn V = evaluationField hr (torus S e he R p hp) univ hG 𝔱 a₀v a₁v n hn V' := by
  subst hD hW
  have hext : ∀ (U : SupportField G (univ : Finset (Site S.size))) (B B' : GField G S.size), U.extend B = U.extend B' := fun U B B' =>
    extend_congr_background (fun b hb => absurd (mem_bondsIn.2 ⟨mem_univ _, mem_univ _⟩) hb) U
  have h := axialMinimiser_congr_of_fieldsWithData_eq (hr := hr) (D := torus S e he R p hp) (W := univ) (hG := hG) (𝔱 := 𝔱) (a₀v := a₀v) (a₁v := a₁v)
    (V := V) (V' := V') (by rw [torus_isRegularData_univ_iff, torus_isRegularData_univ_iff, hV])
    (Set.ext fun U => by rw [torus_mem_fieldsWithData_univ_iff, torus_mem_fieldsWithData_univ_iff, hV, hext U _ V'.background])
    fun U => by unfold IsAxialGaugeOn; rw [hext U _ V'.background]
  unfold evaluationField stepBackgroundField
  rw [h, hext _ _ V'.background]

/-- **The angle `2 arcsin(½ ‖U V⁻¹ - 1‖)`** of two elements of `G`: the norm of `X` for `U V⁻¹ = e^{iX}`, `X ∈ 𝔤`, `‖X‖ ≤ π`. -/
def bondAngle (U V : G.carrier) : ℝ :=
  2 * Real.arcsin (‖(((U * V⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ / 2)

omit [CompactSpace G.carrier] in
theorem continuous_bondAngle : Continuous fun p : G.carrier × G.carrier => bondAngle p.1 p.2 := by
  have h : Continuous fun p : G.carrier × G.carrier => ((p.1 * p.2⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by fun_prop
  exact continuous_const.mul (Real.continuous_arcsin.comp ((((Units.continuous_val.comp h).sub continuous_const).norm).div_const 2))

omit [CompactSpace G.carrier] in
/-- `‖X‖` is the angle of `e^{iX} V` and `V`, for `‖X‖ ≤ π`. -/
theorem bondAngle_expChart_mul {hG : G.LieInput} (X : LieSpace hG) (hX : ‖val X‖ ≤ Real.pi) (V : G.carrier) : bondAngle (expChart X * V) V = ‖val X‖ := by
  have h1 : IsSelfAdjoint (val X) := isHermitian_val X
  have h2 : 0 ≤ ‖val X‖ := norm_nonneg _
  unfold bondAngle
  rw [mul_inv_cancel_right, coe_expChart, expU_val, h1.norm_exp_I_smul_sub_one hX, mul_div_cancel_left₀ _ two_ne_zero,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith), mul_div_cancel₀ _ two_ne_zero]

namespace HistoryTests

variable {C : CubeSystem} (H : HistoryTests C G) {n : ℕ} (hk : n < C.k)

/-- **The field `V^{(n)}` of a field `V_{n+1}` for the sequence `Ω_1 = ⋯ = Ω_{n+1} = 𝕋`** (Core, `eq:evaluation-field`). -/
def torusReference (V' : GField G (C.cellNum (n + 1))) : GField G (C.cellNum n) :=
  evaluationField H.cubeTest.hr (DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 (n + 1) hk) univ H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v n hk
    (Function.update (1 : Data G C.toScales) (n + 1) V')

/-- **The magnitude `g_n ‖A(b)‖` of the fluctuation of `V_n`** at a bond, `V_n = e^{i g_n A} V^{(n)}`: `2 arcsin(½ ‖V_n V^{(n)-1} - 1‖)`. -/
def torusFluct (V : GField G (C.cellNum n)) (b : Fin 4 × Site (C.cellNum n)) : ℝ≥0∞ :=
  ENNReal.ofReal (bondAngle (V b.1 b.2) (H.torusReference hk (stepAverage C.toScales H.cubeTest.hr n hk V) b.1 b.2))

/-- **The product of the sharp tests of the fluctuation over the torus** as a function of `V_n` (Core, `def:step-weights`(ii)). -/
def torusPass (V : GField G (C.cellNum n)) : ℝ :=
  fluctPassProduct hk (H.ϑ n) (H.torusFluct hk V) univ

variable {H hk}

theorem torusPass_mem (V : GField G (C.cellNum n)) : H.torusPass hk V = 0 ∨ H.torusPass hk V = 1 := by
  unfold torusPass fluctPassProduct sharpProduct
  by_cases h : ∀ c ∈ (univ : Finset (C.s (n + 1) hk).Idx), fluctuationTest hk (H.torusFluct hk V) c < H.ϑ n
  · exact Or.inr (prod_eq_one fun c hc => ite_eq_left (h c hc))
  · push Not at h
    obtain ⟨c, hc, h⟩ := h
    exact Or.inl (prod_eq_zero hc (ite_eq_right (not_lt.2 h)))

theorem abs_torusPass_le (V : GField G (C.cellNum n)) : |H.torusPass hk V| ≤ 1 := by
  rcases H.torusPass_mem (hk := hk) V with h | h <;> rw [h] <;> norm_num

variable [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}

/-- The product of the tests is a Borel function of `V_n`. -/
theorem measurable_torusPass (hS : H.MinimiserSetting K hr hG eMc) {heM₁ : K.eM₁ ≤ C.mT + C.k} : Measurable (H.torusPass hk) := by
  have h1 : Measurable (H.torusReference hk) :=
    (hS.measurable_evaluationField (DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 (n + 1) hk) (DomainSeq.Support.univ _ K.eM₁ heM₁ K.R₂) n hk).comp
      (measurable_update (1 : Data G C.toScales))
  have h2 : Measurable fun V : GField G (C.cellNum n) => H.torusReference hk (stepAverage C.toScales H.cubeTest.hr n hk V) :=
    h1.comp (measurable_stepAverage _ _ _ _)
  have h3 : ∀ f : GField G (C.cellNum n) → GField G (C.cellNum n), Measurable f → ∀ b : Fin 4 × Site (C.cellNum n),
      Measurable fun V => ENNReal.ofReal (bondAngle (V b.1 b.2) (f V b.1 b.2)) := fun f hf b => by
    have h4 : Measurable fun V : GField G (C.cellNum n) => V b.1 b.2 := by fun_prop
    have h5 := h4.prodMk (h4.comp hf)
    have h6 := ENNReal.measurable_ofReal.comp ((continuous_bondAngle (G := G)).measurable.comp h5)
    exact h6
  exact measurable_fluctPassProduct (h3 _ h2) _ _

/-! ### The step to the full region -/

theorem sharpProduct_eq_one_of_forall {ι : Type*} [DecidableEq ι] {t : ℝ≥0∞} {f : ι → ℝ≥0∞} {s : Finset ι} (h : ∀ i ∈ s, f i < t) : sharpProduct t f s = 1 :=
  prod_eq_one fun i hi => ite_eq_left (h i hi)

namespace StepIdentitySetting

variable {ℓ : Label C n} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) {Ω : ℓ.newRegions hk} {Vout : ℓ.stepOutBonds Ω → G.carrier}
  {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG} (h0 : ℓ.NoLargeFields) (hΩ : Ω.1 = univ)

include h0 hΩ in
omit [NeZero N] in
theorem _root_.CoreLean.WilsonLoop.Label.NoLargeFields.stepSeq_eq {hLR : 27 < 8 * C.L * C.R (n + 1)} :
    ℓ.stepSeq hLR Ω = DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 (n + 1) hk := by
  refine DomainSeq.ext (funext fun j => ?_)
  rcases eq_or_ne j (n + 1) with rfl | hj
  · rw [Label.stepSeq_Ω_succ, hΩ, unionSites_univ, DomainSeq.torus_Ω_of_le le_rfl]
  · rw [Label.stepSeq_Ω_of_ne Ω hj]
    rcases le_or_gt j n with h | h
    · rw [h0.Ω_eq_univ h, DomainSeq.torus_Ω_of_le (by omega)]
    · rw [ℓ.Ω_of_lt j h, DomainSeq.torus_Ω_of_lt (by omega)]

include h0 hΩ in
theorem sites_eq_univ : (T.W Ω).sites = univ := by
  refine eq_univ_of_forall fun x => (T.W Ω).mem_of_dinf_le x x ?_ (by rw [Blocks.dinf_self]; exact Nat.zero_le _)
  rw [h0.stepSeq_eq hΩ, DomainSeq.torus_Ω_of_le (by omega)]
  exact mem_univ x

include h0 hΩ in
/-- The reference field of the step is `torusReference`. -/
theorem stepEvaluationFieldAt_eq (Vo : GField G (C.cellNum n)) :
    H.stepEvaluationFieldAt ℓ T.hLR Ω (T.W Ω).sites T.V w Vo = H.torusReference hk (H.stepNewField ℓ T.hLR Ω w Vo) :=
  DomainSeq.evaluationField_torus_congr H.cubeTest.hr (h0.stepSeq_eq hΩ) (T.sites_eq_univ h0 hΩ) _ _ _ _ n hk
    (Eq.trans (Data.withStep_succ) (Eq.symm (Function.update_self (n + 1) (H.stepNewField ℓ T.hLR Ω w Vo) (1 : Data G C.toScales))))

omit [NeZero N] in
include hΩ in
/-- The bonds of the tests are bonds of the fluctuation. -/
theorem _root_.CoreLean.WilsonLoop.Label.unitBond_mem_regionUnitBonds (c : (C.s (n + 1) hk).Idx) {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) :
    C.unitBond n hk b ∈ ℓ.regionUnitBonds Ω := by
  have hc : c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (shrink 1 Ω.1) := by
    rw [mem_refine, mem_shrink, hΩ]
    exact fun _ _ => mem_univ _
  exact Scales.mem_unitStarBonds.2 (CubeSystem.fluctTestBonds_subset_stepStarBonds (CubeSystem.deviationBonds_subset_fluctTestBonds hc hb))

include h0 hΩ in
/-- **The magnitudes of the fluctuation as a function of the field `V_n` of the step.** -/
theorem torusFluct_stepField (hw : w ∈ T.regularSet Ω Vout) (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) {b : Fin 4 × Site (C.cellNum n)}
    (hb : C.unitBond n hk b ∈ ℓ.regionUnitBonds Ω) :
    H.torusFluct hk (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) b = fluctMagnitude T.g (ℓ.regionFluct Ω A) b := by
  have h1 := H.stepAverage_stepField (T.isStepCoordinatePoint_stepRadius hw) (T.norm_lieForm_stepScaledFluct_le Ω hA)
  have h2 : ‖val (T.g • A ⟨_, hb⟩)‖ = T.g * ‖val (A ⟨_, hb⟩)‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg T.hyp.g_pos.le]
  have h3 : O.C₁₂ * (H.ε n).toReal ≤ H.cubeTest.r := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top T.hyp.C₁₂_mul_ε_le_radius
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal O.C₁₂_nonneg, ENNReal.toReal_ofReal H.cubeTest.hr.pos.le] at this
  have h4 : ‖val (T.g • A ⟨_, hb⟩)‖ ≤ Real.pi := by
    rw [h2]
    refine (mem_fluctDomain.1 hA _).trans ?_
    have h5 := mul_le_mul_of_nonneg_left (h3.trans H.cubeTest.hr.lt_one.le) (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    unfold stepRadius
    linarith only [h5, Real.pi_pos]
  have h5 : ℓ.regionFluct Ω A b = A ⟨_, hb⟩ := Scales.fluctOnBonds_of_mem A hb
  unfold torusFluct fluctMagnitude
  rw [h1, ← T.stepEvaluationFieldAt_eq h0 hΩ, HistoryTests.stepField_apply_of_mem_regionUnitBonds H hb, bondAngle_expChart_mul _ h4, h2, h5]

include h0 hΩ in
theorem torusPass_stepField (hw : w ∈ T.regularSet Ω Vout) (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    H.torusPass hk (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = fluctPassProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct Ω A)) univ :=
  fluctPassProduct_congr fun c _ b hb => by rw [T.torusFluct_stepField h0 hΩ hw hA (ℓ.unitBond_mem_regionUnitBonds hΩ c hb)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NeZero N] in
/-- A real factor of `Φ` is a factor of the integrand over `A`, at the field of the step. -/
theorem _root_.CoreLean.WilsonLoop.HistoryTests.stepFluctIntegrand_smul {hLR : 27 < 8 * C.L * C.R (n + 1)} (W : Finset (Site C.size)) (V : Data G C.toScales) (g : ℝ)
    (R : Finset (C.s (n + 1) hk).Idx) (p : GField G (C.cellNum n) → ℝ) (Φ : GField G (C.cellNum n) → E) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)
    (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) :
    H.stepFluctIntegrand ℓ hLR Ω W V g R (fun V' => p V' • Φ V') A w Vo = p (H.stepField ℓ hLR Ω W V g A w Vo) • H.stepFluctIntegrand ℓ hLR Ω W V g R Φ A w Vo := by
  unfold stepFluctIntegrand stepFluctFactor
  rw [smul_comm (p _), smul_comm (p _)]

include h0 hΩ in
/-- The integrand over `A` for `𝖱 = ∅` contains the product of all tests of the fluctuation. -/
theorem fluctIntegrand_empty_torusPass (Φ : GField G (C.cellNum n) → E) (hw : w ∈ T.regularSet Ω Vout) (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    T.fluctIntegrand Ω ∅ (fun V => H.torusPass hk V • Φ V) A w (T.outField Ω Vout) = T.fluctIntegrand Ω ∅ Φ A w (T.outField Ω Vout) := by
  refine (H.stepFluctIntegrand_smul _ _ _ _ _ _ _ _ _).trans ?_
  rw [T.torusPass_stepField h0 hΩ hw hA]
  have h1 : refine (C.s (n + 1) hk) (C.r (n + 1) hk) (shrink 1 Ω.1) \ ∅ = univ := by
    refine eq_univ_of_forall fun c => mem_sdiff.2 ⟨?_, notMem_empty _⟩
    rw [mem_refine, mem_shrink, hΩ]
    exact fun _ _ => mem_univ _
  rcases H.torusPass_mem (hk := hk) (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) with h3 | h3 <;> rw [T.torusPass_stepField h0 hΩ hw hA] at h3 <;> rw [h3]
  · have h4 : H.stepFluctWeight Ω.1 ∅ (fluctMagnitude T.g (ℓ.regionFluct Ω A)) (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = 0 := by
      unfold stepFluctWeight
      rw [h1, h3, zero_mul, zero_mul]
    exact (zero_smul ℝ _).trans (smul_eq_zero_of_left h4 _).symm
  · exact one_smul ℝ _

include h0 hΩ in
/-- The integrand over `A` with the product of all tests vanishes for `𝖱 ≠ ∅`. -/
theorem fluctIntegrand_nonempty_torusPass (Φ : GField G (C.cellNum n) → E) {R : Finset (C.s (n + 1) hk).Idx} (hR : R.Nonempty) (hw : w ∈ T.regularSet Ω Vout)
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) : T.fluctIntegrand Ω R (fun V => H.torusPass hk V • Φ V) A w (T.outField Ω Vout) = 0 := by
  refine (H.stepFluctIntegrand_smul _ _ _ _ _ _ _ _ _).trans ?_
  rw [T.torusPass_stepField h0 hΩ hw hA]
  obtain ⟨c, hc⟩ := hR
  rcases lt_or_ge (fluctuationTest hk (fluctMagnitude T.g (ℓ.regionFluct Ω A)) c) (H.ϑ n) with h | h
  · have h3 : fluctFailProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct Ω A)) R = 0 := prod_eq_zero hc (ite_eq_right (not_le.2 h))
    have h4 : H.stepFluctWeight Ω.1 R (fluctMagnitude T.g (ℓ.regionFluct Ω A)) (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) = 0 := by
      unfold stepFluctWeight
      rw [h3, mul_zero, zero_mul]
    exact smul_eq_zero_of_right _ (smul_eq_zero_of_left h4 _)
  · have h3 : fluctPassProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct Ω A)) univ = 0 := prod_eq_zero (mem_univ c) (ite_eq_right (not_lt.2 h))
    exact smul_eq_zero_of_left h3 _

/-- The cascade which starts at the torus does not remove a cube. -/
theorem _root_.CoreLean.WilsonLoop.CubeSystem.cascadeRegion_univ (F : Finset (Fin 4 × Site (C.cellNum n))) : C.cascadeRegion hk univ ∅ F = univ := by
  refine CubeSystem.cascadeRegion_eq_iff_components.2 ⟨fun c _ => ?_, fun X hX => ?_⟩
  · rw [CubeSystem.cascadeStart, meet_empty, enlarge_empty, sdiff_empty, mem_shrink]
    exact fun _ _ => mem_univ _
  · obtain ⟨c, hc, -⟩ := mem_touchComponents.1 hX
    exact absurd (mem_univ c) (mem_compl.1 hc)

include hΩ in
theorem regionFluctIntegral_univ (t' : ℝ≥0∞) (Φ : GField G (C.cellNum n) → E) :
    T.regionFluctIntegral Ω ∅ t' univ Φ w Vout = ∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n), T.fluctIntegrand Ω ∅ Φ A w (T.outField Ω Vout) := by
  unfold regionFluctIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  have h : ∀ a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞, C.regionIndicator hk Ω ∅ t' univ a = 1 := fun a => by
    rw [CubeSystem.regionIndicator, hΩ]
    exact ite_eq_left (CubeSystem.cascadeRegion_univ _)
  change C.regionIndicator hk Ω ∅ t' univ _ • _ = _
  rw [h, one_smul]

include h0 hΩ in
/-- **The term of the full region is an integral over `V_n`** (Core, `eq:step-identity`, read for the function `Φ` times the product of all tests of the
fluctuation, of which the terms with `𝖱 ≠ ∅` vanish). -/
theorem term_univ_eq_integral {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    (hreg : ∀ (σ : ℓ.StepChoice hk) (Vj : ℓ.haarBonds → G.carrier),
      H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F) • Φ (GField.glue ℓ.haarBonds Vj T.F) ≠ 0 →
        H.StepTestsPass ℓ σ (GField.glue ℓ.haarBonds Vj T.F) → IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites
          (Function.update T.V n (GField.glue ℓ.haarBonds Vj T.F)) (H.newDataConstant T.ε))
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c) (t' : ℝ≥0∞) :
    ∫ Vout : ℓ.stepOutBonds Ω → G.carrier, ∫ w in T.regularSet Ω Vout, T.outerFactor Ω f w Vout • T.regionFluctIntegral Ω ∅ t' univ Φ w Vout
        ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) =
      ∫ Vj : ℓ.haarBonds → G.carrier,
        H.groupedWeight ℓ hk T.g Ω (GField.glue ℓ.haarBonds Vj T.F) (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) •
          ((f (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) * H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F)) •
            (H.torusPass hk (GField.glue ℓ.haarBonds Vj T.F) • Φ (GField.glue ℓ.haarBonds Vj T.F)))
        ∂(Measure.pi fun _ ↦ haar G) := by
  obtain ⟨cΦ, hcΦ⟩ := hΦb
  have hp : Measurable (H.torusPass hk) := H.measurable_torusPass T.minimiserSetting (heM₁ := T.minimiserSetting.eM₁_le)
  have h1 := T.integral_groupedWeight_eq_sum_term (Φ := fun V => H.torusPass hk V • Φ V) (hp.stronglyMeasurable.smul hΦ)
    ⟨cΦ, fun V => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (H.abs_torusPass_le V)).trans (hcΦ V)⟩
    (fun σ Vj hne => hreg σ Vj fun h => hne (by
      change _ • (_ • Φ _) = 0
      rw [smul_comm, h, smul_zero])) hf hfb Ω
  refine Eq.trans ?_ h1.symm
  rw [sum_eq_single ∅ (fun R _ hR => ?_) fun h => absurd (empty_mem_powerset _) h]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun Vout => setIntegral_congr_fun (IsReferenceFamily.measurableSet (T.isStepReferenceFamily Ω Vout)) fun w hw => ?_)
    change T.outerFactor Ω f w Vout • T.regionFluctIntegral Ω ∅ t' univ Φ w Vout = T.outerFactor Ω f w Vout • ∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n), _
    rw [T.regionFluctIntegral_univ hΩ t' Φ]
    congr 1
    exact setIntegral_congr_fun (measurableSet_fluctDomain _ _) fun A hA => (T.fluctIntegrand_empty_torusPass h0 hΩ Φ hw hA).symm
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun Vout => setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_)
    change T.outerFactor Ω f w Vout • ∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n), _ = 0
    rw [setIntegral_eq_zero_of_forall_eq_zero fun A hA => T.fluctIntegrand_nonempty_torusPass h0 hΩ Φ (nonempty_iff_ne_empty.2 hR) hw hA, smul_zero]

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
