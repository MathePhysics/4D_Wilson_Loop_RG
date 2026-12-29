module

public import CoreLean.WilsonLoop.Core.ComponentClock
public import CoreLean.WilsonLoop.Core.StepComponentBound

/-!
# The factor of a component after a step of the construction

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:step-component-factor`: for a component `𝒳` of the region of large
fields of a term of `Tϱ_n` the factor `𝔗_{n+1}(𝒳)` is at most the product of the factors `𝔗_n(Z)` of the components of `Z_n`
in `𝒳`, of `(8π/γ)^{dN_𝒳/2} 4^{S_𝒳}`, and of `e^{-g_n f_𝒳}`, with the number `f_𝒳` of the failed tests of `𝒳`. The factors
`(L^{3d} e^{d/3})^{B_𝒳}` and `(1 + 8(LMR_{n+1})⁴)^{Q_𝒳}` of the core are at least one and are not needed: the normalisation of the
outer integral is not a part of the density here, and the bound of the Gaussian weight is pointwise.

## Main definitions

* `CoreLean.WilsonLoop.stepFactorConst`: the number `c_f`.
* `CoreLean.WilsonLoop.stepGain`: the number `g_n`.

## Main statements

* `CoreLean.WilsonLoop.StepFrame.StepTermData.componentMass_formed_le`: `lem:step-component-factor`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests CoreTerm Label DensityTerm.ComponentForm

/-- **The number `c_f`** (Core, `lem:step-component-factor`), with `K₁ = 1/K_m` and the numbers `γ₀` of the action of a failed test of the deviation and `γ` of the
Gaussian weight. -/
def stepFactorConst (N : ℕ) (A₀ A₁ B₃ γ₀ γ K₁ : ℝ) : ℝ :=
  min (min (A₀ ^ 2 / (9 ^ 4 * 32 * A₁ ^ 2 * B₃ ^ 2)) (γ₀ / (9 ^ 4 * 16 * N))) (γ * K₁ ^ 2 / (64 * N))

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The number `g_n`** (Core, `lem:step-component-factor`): the gain `c_f (ϑ_n/g_n)²` of a cube with a failed test, less the cost of the points at which the gauge is
not fixed. -/
def stepGain (C : CubeSystem) (hG : G.LieInput) (cf g ε ϑ : ℝ) (n : ℕ) : ℝ :=
  cf * (ϑ / g) ^ 2 - ((C.L ^ 4 - 1 : ℕ) : ℝ) * ((5 * (C.M * C.R (n + 1))) ^ 4 : ℕ) * Real.log (gaugeCost hG g ε)

/-- The gain of a cube is at most that of the action at a failed test, less the cost of the gauge fixing. -/
theorem stepGain_add_le [CompactSpace G.carrier] {C : CubeSystem} {κ : DensityConstants C G} {A₀ A₁ γ₀ γ K₁ g ϑ : ℝ} {n : ℕ} (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hB₃ : 0 < κ.minimiser.B₃)
    (hg : 0 < g) (hgε : g ≤ (κ.ε n).toReal) (hϑc : (κ.ϑ n).toReal = ϑ) (hϑ : ϑ = A₁ / A₀ * (κ.ε n).toReal) (hε : (κ.ε n).toReal / 2 ≤ (κ.ε (n + 1)).toReal) (hG : G.LieInput) :
    stepGain C hG (stepFactorConst N A₀ A₁ κ.minimiser.B₃ γ₀ γ K₁) g (κ.ε n).toReal ϑ n +
        ((C.L ^ 4 - 1 : ℕ) : ℝ) * ((3 * (C.M * C.R (n + 1))) ^ 4 : ℕ) * Real.log (gaugeCost hG g (κ.ε n).toReal) ≤
      (g ^ 2)⁻¹ * (failedTestAction κ γ₀ n / 9 ^ 4) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hlog := Real.log_nonneg (one_le_gaugeCost (hG := hG) hg hgε)
  have hε0 : 0 ≤ (κ.ε n).toReal := ENNReal.toReal_nonneg
  set cf := stepFactorConst N A₀ A₁ κ.minimiser.B₃ γ₀ γ K₁ with hcf
  -- the cost with the larger number of points
  have h1 : ((C.L ^ 4 - 1 : ℕ) : ℝ) * ((3 * (C.M * C.R (n + 1))) ^ 4 : ℕ) * Real.log (gaugeCost hG g (κ.ε n).toReal) ≤
      ((C.L ^ 4 - 1 : ℕ) : ℝ) * ((5 * (C.M * C.R (n + 1))) ^ 4 : ℕ) * Real.log (gaugeCost hG g (κ.ε n).toReal) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.2 (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by norm_num)) 4)) (Nat.cast_nonneg _)) hlog
  -- the gain
  have h2 : cf * ϑ ^ 2 ≤ failedTestAction κ γ₀ n / 9 ^ 4 := by
    unfold failedTestAction
    rw [le_div_iff₀ (by norm_num)]
    refine le_min ?_ ?_
    · have h3 : cf ≤ A₀ ^ 2 / (9 ^ 4 * 32 * A₁ ^ 2 * κ.minimiser.B₃ ^ 2) := (min_le_left _ _).trans (min_le_left _ _)
      have h4 : (κ.ε n).toReal ^ 2 / 4 ≤ (κ.ε (n + 1)).toReal ^ 2 := by
        have h5 := pow_le_pow_left₀ (div_nonneg hε0 zero_le_two) hε 2
        rw [div_pow] at h5
        linarith only [h5]
      calc cf * ϑ ^ 2 * 9 ^ 4 ≤ A₀ ^ 2 / (9 ^ 4 * 32 * A₁ ^ 2 * κ.minimiser.B₃ ^ 2) * ϑ ^ 2 * 9 ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) (by norm_num)
        _ = ((κ.ε n).toReal ^ 2 / 4) / (8 * κ.minimiser.B₃ ^ 2) := by
            rw [hϑ]
            field_simp
            ring
        _ ≤ _ := div_le_div_of_nonneg_right h4 (by positivity)
    · have h3 : cf ≤ γ₀ / (9 ^ 4 * 16 * N) := (min_le_left _ _).trans (min_le_right _ _)
      rw [hϑc]
      calc cf * ϑ ^ 2 * 9 ^ 4 ≤ γ₀ / (9 ^ 4 * 16 * N) * ϑ ^ 2 * 9 ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) (by norm_num)
        _ = _ := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (sq_nonneg g))
  have h4 : cf * (ϑ / g) ^ 2 = (g ^ 2)⁻¹ * (cf * ϑ ^ 2) := by
    rw [div_pow]
    ring
  unfold stepGain
  rw [h4]
  linarith only [h1, h3]

/-- The gain of a cube is at most that of the Gaussian weight at a large outer variable. -/
theorem stepGain_le_gauss {C : CubeSystem} {A₀ A₁ B₃ γ₀ γ K₁ g ε ϑ : ℝ} {n : ℕ} (hg : 0 < g) (hgε : g ≤ ε) (hG : G.LieInput) :
    stepGain C hG (stepFactorConst N A₀ A₁ B₃ γ₀ γ K₁) g ε ϑ n ≤ γ * (K₁ * ϑ / (2 * g)) ^ 2 / (16 * N) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 : 0 ≤ ((C.L ^ 4 - 1 : ℕ) : ℝ) * ((5 * (C.M * C.R (n + 1))) ^ 4 : ℕ) * Real.log (gaugeCost hG g ε) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_nonneg (one_le_gaugeCost hg hgε))
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (min (A₀ ^ 2 / (9 ^ 4 * 32 * A₁ ^ 2 * B₃ ^ 2)) (γ₀ / (9 ^ 4 * 16 * N))) (γ * K₁ ^ 2 / (64 * N)))
    (sq_nonneg (ϑ / g))
  have h3 : γ * (K₁ * ϑ / (2 * g)) ^ 2 / (16 * N) = γ * K₁ ^ 2 / (64 * N) * (ϑ / g) ^ 2 := by ring
  rw [h3]
  unfold stepGain stepFactorConst
  linarith only [h1, h2]

namespace StepFrame.StepTermData

variable [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {hk : n < C.k} {K : StepConsts G} {D : DensityCouplings N C} {t : FormedTerm C G n}
  {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D t p)

/-- **The number `f_𝒳` is at most the number of the cubes of a pair and of the cubes with a large outer variable**, at each field and each pair at which the density
does not vanish. -/
theorem failures_le (hg : 0 < Φ.s.g n) (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ)
    {q : Finset (C.s (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx}
    (hq : q ∈ t.1.label.zetaPairs hk p.region (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1))
    (hw : d.weights.weight X (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y) ((stepSplit t.2 d.T d.isRegionStep.newΛ_eq y).2 X) ≠ 0)
    (hz : t.1.label.zetaPart hk p.region Φ.c.historyTests.κs (Φ.c.historyTests.ε (n + 1)) (2 * Φ.c.historyTests.ϑ n)
      (fun e ↦ Φ.c.historyTests.cubeTest.test (n + 1) hk e (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y))
      (compDeviation d.T p.R p.newΛ X.1 (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y))
      (Φ.c.historyTests.gaugeFactor hk d.T.g (stepTermOutField y)) (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) q.1 q.2 ≠ 0) :
    d.failures X ≤ #((q.1 ∪ q.2).image (sCube hk)) + #(outerCubes d.T p.region p.R p.newΛ (Φ.K₁ * Φ.s.ϑ n / (2 * Φ.s.g n)) X.1 (stepTermAout y)) := by
  classical
  have h1 : d.failures X ≤ #(d.failedCubes X.1 q y) := Nat.sInf_le (Set.mem_insert_of_mem _ ⟨y, q, hq, hw, hz, rfl⟩)
  refine h1.trans ((card_le_card fun Q hQ ↦ ?_).trans (card_union_le _ _))
  obtain ⟨hQX, hQ⟩ := mem_filter.1 hQ
  rcases hQ with ⟨e, he, rfl⟩ | ⟨e, he, hA, hends⟩
  · exact mem_union_left _ (mem_image_of_mem _ he)
  · refine mem_union_right _ (mem_filter.2 ⟨hQX, e, he, ?_, hends⟩)
    rw [d.threshold_eq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two] at hA
    rcases (ENNReal.ofReal_le_ofReal_iff'.1 hA) with h | h
    · rw [div_le_iff₀ (mul_pos zero_lt_two hg)]
      linarith only [h]
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (mul_pos zero_lt_two hg).le).trans (norm_nonneg _)

variable {Q : LocalisedBackgroundConstants} {c₀ Cα δ γ₀ C₄ a η A₀ A₁ rσ : ℝ} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k}

open Classical in
/-- **The factor of a component after a step** (Core, `lem:step-component-factor`). -/
theorem componentMass_formed_le [ConnectedSpace G.carrier] (num : FailedTestNumbers Φ.c Q c₀ Cα δ γ₀ C₄ a η n) (hγ₀ : 0 ≤ γ₀)
    (hη : Φ.c.historyTests.newDataConstant d.T.ε ≤ η) (hg : ∀ j < n + 1, (Φ.s.g (j + 1) ^ 2)⁻¹ ≤ (Φ.s.g j ^ 2)⁻¹) (hL : 28 ≤ C.L)
    (ht : t.1.IsDensityTerm Φ.c D Φ.Sp) (hrσ : IsHaarDensityRadius Φ.c.historyTests.cubeTest.hG rσ) (hg0 : 0 < Φ.s.g n) (hgε : Φ.s.g n ≤ (Φ.c.ε n).toReal)
    (hε : (Φ.c.ε n).toReal ≤ min Φ.c.r (2 * rσ / Real.pi)) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hB₃ : 0 < Φ.c.minimiser.B₃) (hK₁ : 0 ≤ Φ.K₁)
    (hϑ0 : 0 ≤ Φ.s.ϑ n) (hϑc : (Φ.c.ϑ n).toReal = Φ.s.ϑ n) (hϑ : Φ.s.ϑ n = A₁ / A₀ * (Φ.c.ε n).toReal) (hε2 : (Φ.c.ε n).toReal / 2 ≤ (Φ.c.ε (n + 1)).toReal)
    (hγ : 0 < WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM)
    (hgain : 0 ≤ stepGain C Φ.c.historyTests.cubeTest.hG
      (stepFactorConst N A₀ A₁ Φ.c.minimiser.B₃ γ₀ (WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM) Φ.K₁) (Φ.s.g n) (Φ.c.ε n).toReal (Φ.s.ϑ n) n)
    (P P' : ROperationParams) (b : ℝ) (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) :
    (d.formed b).1.componentMass Φ.c Φ.Sp (d.formed b).2 P heM₁ (2 * a) Φ.s.g X ≤
      (∏ Z : OldIn d.T p.region p.R p.newΛ X.1, t.1.componentMass Φ.c Φ.Sp t.2 P' heM₁ (2 * a) Φ.s.g Z.1) *
        4 ^ #(univ.filter fun e : (C.s (n + 1) hk).Idx ↦ sCube hk e ∈ compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) *
        ENNReal.ofReal (Real.sqrt (8 * Real.pi / WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM) ^
          (Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG) * Fintype.card (OuterIn d.T p.region p.R p.newΛ X.1))) *
        ENNReal.ofReal (Real.exp (-(stepGain C Φ.c.historyTests.cubeTest.hG
          (stepFactorConst N A₀ A₁ Φ.c.minimiser.B₃ γ₀ (WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM) Φ.K₁) (Φ.s.g n) (Φ.c.ε n).toReal (Φ.s.ϑ n) n *
            d.failures X))) := by
  haveI := d.isWide
  obtain ⟨φ, Rn, Bn, e, hφ, h𝒜⟩ := d.action_eq
  exact componentMass_stepNewTerm_le (hΛ := d.isRegionStep.newΛ_eq) (A₀ := d.A₀) (hγr := d.γr_nonneg) (hSb := d.innerSet_subset) (m := d.m) (hM := d.M_le)
    (hf := d.isRegionStep.stateLocal) (t' := d.t') (hF := d.measurable_F) (hS := d.measurableSet_S) num hγ₀ hη hg hφ hL ht (by rw [h𝒜]; rfl)
    (by rw [h𝒜]; rfl) d.history_old X hrσ d.isRegionStep.g_eq hg0 hgε hε hγ
    (div_nonneg (mul_nonneg hK₁ hϑ0) (mul_pos zero_lt_two hg0).le) hgain (stepGain_le_gauss hg0 hgε _)
    (stepGain_add_le hA₀ hA₁ hB₃ hg0 hgε hϑc hϑ hε2 _) (fun y q hq hw hz ↦ d.failures_le hg0 X y hq hw hz) P P'

end StepFrame.StepTermData

end CoreLean.WilsonLoop

end

end
