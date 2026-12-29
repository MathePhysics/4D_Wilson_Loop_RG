module

public import CoreLean.WilsonLoop.Core.StepTermIntegrable

@[expose] public section

/-!
# The integrand of the new term is nonnegative

Core, the proof of `thm:step-density`: the new term is a positive measure. The exponential `Φ = e^{𝒲(U_n) − E}` of the old term is real and nonnegative at every field, since the old term is a positive
measure and `Φ` vanishes off its history, and all other factors of the integrand of the new term are real and nonnegative. The logarithm of the integrand is therefore given by the real part of the exponent.

* `CoreTerm.expExponent_eq_ofReal`: `Φ` of a positive term is real and nonnegative.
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

namespace CoreTerm

variable {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {S : DensitySpaces N C}

open scoped ComplexOrder in
/-- **The exponential `Φ` of a positive term is real and nonnegative**: on a term of a density it is
the reduced integrand (`IsDensityTerm.reducedIntegrand_eq`), which is nonnegative
(`reducedIntegrand_nonneg`). -/
theorem expExponent_eq_ofReal (ht : t.IsDensityTerm c D S) (hp : t.IsPositive) (x : t.Field) : ∃ q : ℝ, 0 ≤ q ∧ t.expExponent c D x = q := by
  obtain ⟨q, hq, e⟩ := RCLike.nonneg_iff_exists_ofReal.1 (reducedIntegrand_nonneg (c := c) hp x)
  exact ⟨q, hq, by rw [← ht.reducedIntegrand_eq, ← e]; rfl⟩

open scoped ComplexOrder in
/-- **The integrand of the new term is real and nonnegative** at every field: the reduced integrand
of a positive term is nonnegative (`reducedIntegrand_nonneg`), hence so is the reduced integrand on
the fibres, and so is the function under the operation of the step at it
(`HistoryTests.StepIdentitySetting.stepTermIntegrand_nonneg_of_complex`). -/
theorem stepTermIntegrand_eq_ofReal {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
    {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} (hT : T.HasReferenceFamilies) {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx}
    (hp : t.IsPositive) (y : t.stepTermField c f T Ω R Λ) : ∃ q : ℝ, 0 ≤ q ∧ t.stepTermIntegrand c f
        T hT Ω R t' Λ y = q := by
  have hΦ (V : GField G (C.cellNum n)) : 0 ≤ f.fibreReducedIntegrand c (stepTermFibre y) V := by
    rw [DensityTerm.ComponentForm.fibreReducedIntegrand, NNReal.smul_def]
    exact smul_nonneg NNReal.zero_le_coe (reducedIntegrand_nonneg hp _)
  obtain ⟨q, hq, e⟩ := RCLike.nonneg_iff_exists_ofReal.1
    (HistoryTests.StepIdentitySetting.stepTermIntegrand_nonneg_of_complex _ _ _ _ _ hΦ _ _ _ :
      0 ≤ t.stepTermIntegrand c f T hT Ω R t' Λ y)
  exact ⟨q, hq, e.symm⟩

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
