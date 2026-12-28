module

public import CoreLean.WilsonLoop.Core.StepJacobianBound
public import CoreLean.WilsonLoop.Core.StepTermDensity

@[expose] public section

/-!
# The integrand of the new term is nonnegative

Core, the proof of `thm:step-density`: the new term is a positive measure. The exponential `Φ = e^{𝒲(U_n) − E}` of the old term is real and nonnegative at every field, since the old term is a positive
measure and `Φ` vanishes off its history, and all other factors of the integrand of the new term are real and nonnegative. The logarithm of the integrand is therefore given by the real part of the exponent.

* `CoreTerm.expExponent_eq_ofReal`: `Φ` of a positive term is real and nonnegative.
* `HistoryTests.StepIdentitySetting.stepTermIntegrand_eq_ofReal`: the integrand at a real nonnegative `Φ` is real and nonnegative.
* `CoreTerm.stepTermIntegrand_eq_ofReal`: **the integrand of the new term is real and nonnegative.**
* `CoreTerm.smul_exp_eq_smul_exp_re`: a real nonnegative number `w e^z`, `w ≥ 0`, is `w e^{Re z}`.
-/

open Finset MeasureTheory

open scoped Classical ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx}

/-- The function under the operation of a step at a real nonnegative function is real and nonnegative. -/
theorem stepTermIntegrand_eq_ofReal {Φ : GField G (C.cellNum n) → ℂ} (hΦ : ∀ V, ∃ q : ℝ, 0 ≤ q ∧ Φ V = q) (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) : ∃ q : ℝ, 0 ≤ q ∧ T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = q := by
  choose φ hφ hφ' using hΦ
  unfold stepTermIntegrand
  split_ifs with h
  swap
  · exact ⟨0, le_rfl, Complex.ofReal_zero.symm⟩
  -- the factors in the integral over the inner variable
  have h1 : ∀ A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG, ∃ q : ℝ, 0 ≤ q ∧
      (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) A = (q : ℂ) := fun A => by
    by_cases hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)
    · rw [Set.indicator_of_mem hA]
      refine ⟨H.stepFieldWeight ℓ Ω T.g (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) *
        H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout) * φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)), mul_nonneg (mul_nonneg (stepFieldWeight_nonneg ..) (T.stepJacobianRatio_pos Ω h.1 hA).le) (hφ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))), ?_⟩
      unfold fluctFactor stepFluctFactor
      rw [hφ', Complex.real_smul, ← Complex.ofReal_mul]
    · exact ⟨0, le_rfl, (Set.indicator_of_notMem hA _).trans Complex.ofReal_zero.symm⟩
  choose F hF hF' using h1
  set S := T.fibreStep (.ofCascade Ω R Λ) w Vout with hS
  have h2 : 0 ≤ H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) := stepOuterWeight_nonneg ..
  have h3 := S.regionOuterFactor_nonneg (Λ := Λ) (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout
  refine ⟨_, mul_nonneg (mul_nonneg h2 h3) (integral_nonneg (μ := volume) (f := fun Ain => fluctPassProduct hk (H.ϑ n)
    (fluctMagnitude S.g (S.fluct ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct S.P.hG Λ Ain Aout))) (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) *
      F ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout))) fun Ain => mul_nonneg (fluctPassProduct_mem_Icc ..).1 (hF _)), ?_⟩
  unfold BoundaryChangeStep.regionInnerIntegral
  refine (Complex.real_smul ..).trans ((congrArg₂ (fun a b : ℂ => a * b) rfl ?_).trans (Complex.ofReal_mul ..).symm)
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Ain => ?_)
  exact (congrArg (fun z : ℂ => _ • z) (hF' _)).trans ((Complex.real_smul ..).trans (Complex.ofReal_mul ..).symm)

end HistoryTests.StepIdentitySetting

namespace CoreTerm

variable {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {S : DensitySpaces N C}

/-- **The exponential `Φ` of a positive term is real and nonnegative.** -/
theorem expExponent_eq_ofReal (ht : t.IsDensityTerm c D S) (hp : t.IsPositive) (x : t.Field) : ∃ q : ℝ, 0 ≤ q ∧ t.expExponent c D x = q := by
  by_cases hx : x ∈ t.history ∧ t.testFunction c x ≠ 0
  · rw [expExponent_of_mem hx.1 hx.2]
    have h1 := hp x
    rw [ht.integrand_eq_of_mem hx.1, coreIntegrand, Complex.le_def] at h1
    have hχ : 0 < t.testFunction c x := lt_of_le_of_ne (t.testFunction_nonneg c x) hx.2.symm
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1
    exact ⟨_, nonneg_of_mul_nonneg_right h1.1 hχ, Complex.ext rfl ((mul_eq_zero.1 h1.2.symm).resolve_left hχ.ne')⟩
  · exact ⟨0, le_rfl, (Set.indicator_of_notMem hx _).trans Complex.ofReal_zero.symm⟩

/-- **The integrand of the new term is real and nonnegative** at every field. -/
theorem stepTermIntegrand_eq_ofReal {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
    {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} (hT : T.HasReferenceFamilies) {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx}
    (ht : t.IsDensityTerm c D S) (hp : t.IsPositive) (y : t.stepTermField c f T Ω R Λ) : ∃ q : ℝ, 0 ≤ q ∧ t.stepTermIntegrand c D f T hT Ω R t' Λ y = q := by
  refine HistoryTests.StepIdentitySetting.stepTermIntegrand_eq_ofReal _ (fun V => ?_) _ _ _
  obtain ⟨q, hq, e⟩ := expExponent_eq_ofReal ht hp (f.fibrePoint (stepTermFibre y) (GField.restrict t.haarBonds V))
  refine ⟨_, mul_nonneg (NNReal.coe_nonneg (f.totalWeight (stepTermFibre y) (GField.glue t.haarBonds (GField.restrict t.haarBonds V) (f.rest (stepTermFibre y))))) hq, ?_⟩
  unfold DensityTerm.ComponentForm.fibreExpExponent DensityTerm.ComponentForm.fibreTermExp
  rw [e, NNReal.smul_def, Complex.real_smul, ← Complex.ofReal_mul]

omit [NeZero N] [CompactSpace G.carrier] in
/-- An exponential with a real weight whose product with it is a real nonnegative number is that of the real part of the exponent. -/
theorem smul_exp_eq_smul_exp_re {w q : ℝ} {z : ℂ} (hw : 0 ≤ w) (hq : 0 ≤ q) (h : (q : ℂ) = w • Complex.exp z) : (q : ℂ) = w • Complex.exp (z.re : ℂ) := by
  have h1 := congrArg norm h
  rw [norm_smul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hq, Real.norm_of_nonneg hw] at h1
  rw [h1, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp]

end CoreTerm

end WilsonLoop

end CoreLean

end
