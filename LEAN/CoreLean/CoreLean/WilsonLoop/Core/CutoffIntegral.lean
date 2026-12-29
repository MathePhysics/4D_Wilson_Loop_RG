module

public import CoreLean.WilsonLoop.Core.FluctuationIntegral
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The fluctuation integral with the cut-off of a step and one potential

The fluctuation integral of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:small-field-step`(iii), `eq:step-torus-identity`) is

`∫ ∏_b χ(g ‖A(b)‖) e^{X(A)} dμ_Q(A)`,

an integral over the functions `A` on a finite set of bonds with values in `𝔤`, against the
Gaussian measure of a quadratic form `Q`, with a cut-off `χ` of the fluctuation and the exponent
`X(A) = Σ_Y 𝐕(Y; A)`.  This file defines it for every finite set of bonds, every form and every
exponent, and gives what does not read the lattice of the step: the relation to the integral of
`eq:data-integral`, the constants of the exponent, the form with the Lebesgue measure and the
positivity.  The measurability, the bounds and the analyticity are in
`Core/CutoffIntegralBound.lean`.

## Main definitions

* `CoreLean.WilsonLoop.IsStepCutoff χ t`: the cut-off functions of Core `thm:small-field-step`;
  `isStepCutoff_indicator`, `isStepCutoff_indicator_of_le`: the sharp cut-off `1[s < ϑ]` is one,
  of every threshold `t ∈ [ϑ, 2ϑ)`.
* `CoreLean.WilsonLoop.fluctCutoff`: the cut-off `∏_b χ(g ‖A(b)‖)` of a fluctuation.
* `CoreLean.WilsonLoop.fluctIntegrand`, `fluctIntegral`: the integrand and the integral.
* `CoreLean.WilsonLoop.fluctData`: the data of `def:fluctuation-data` of the integral.

## Main statements

* `CoreLean.WilsonLoop.ofReal_fluctIntegral`: the integral is the one of `eq:data-integral`
  (`FluctuationData.integral`) of its data.
* `CoreLean.WilsonLoop.fluctIntegral_sub_const`: a constant of the exponent is a factor.
* `CoreLean.WilsonLoop.integral_exp_mul_fluctIntegral`: the integral times `∫ e^{-Q/2} dA` is one
  integral against the Lebesgue measure.
* `CoreLean.WilsonLoop.fluctIntegral_pos`: the integral is positive when it converges.

## References

* Core `thm:small-field-step`, `eq:step-torus-identity`, `eq:localised-action`,
  `def:fluctuation-data`, `eq:data-integral`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The cut-offs -/

/-- **The cut-off of the fluctuation of a step** (Core, `thm:small-field-step`): a Borel function
`χ` on `[0, ∞)` with values in `[0, 1]` which equals one on `[0, t/2]` and vanishes on `[t, ∞)`,
`t = ε^f` the threshold of the fluctuation.  It is read at `g ‖A(b)‖`. -/
structure IsStepCutoff (χ : ℝ → ℝ) (t : ℝ) : Prop where
  /-- The threshold is positive. -/
  pos : 0 < t
  /-- The cut-off is Borel. -/
  measurable : Measurable χ
  /-- The cut-off takes values in `[0, 1]` on `[0, ∞)`. -/
  mem_Icc : ∀ s, 0 ≤ s → χ s ∈ Set.Icc 0 1
  /-- The cut-off equals one on `[0, t/2]`. -/
  eq_one : ∀ s, 0 ≤ s → s ≤ t / 2 → χ s = 1
  /-- The cut-off vanishes on `[t, ∞)`. -/
  eq_zero : ∀ s, t ≤ s → χ s = 0

/-- **The sharp cut-off** `1[s < t]` is a cut-off of the threshold `t > 0` (Core,
`thm:small-field-step`(vi)). -/
theorem isStepCutoff_indicator {t : ℝ} (ht : 0 < t) :
    IsStepCutoff (Set.indicator (Set.Iio t) 1) t where
  pos := ht
  measurable := measurable_one.indicator measurableSet_Iio
  mem_Icc s _ := by
    by_cases hs : s < t <;> simp [Set.indicator, hs]
  eq_one s _ hs := by simp [Set.indicator, show s < t by linarith]
  eq_zero s hs := by simp [Set.indicator, not_lt.2 hs]

/-- **The sharp cut-off** `1[s < ϑ]` is a cut-off of every threshold `t` with `ϑ ≤ t < 2ϑ`: it
vanishes on `[t, ∞)` and equals one on `[0, t/2]`. -/
theorem isStepCutoff_indicator_of_le {ϑ t : ℝ} (hϑt : ϑ ≤ t) (ht : t < 2 * ϑ) :
    IsStepCutoff (Set.indicator (Set.Iio ϑ) 1) t where
  pos := by linarith
  measurable := measurable_one.indicator measurableSet_Iio
  mem_Icc s _ := by
    by_cases hs : s < ϑ <;> simp [Set.indicator, hs]
  eq_one s _ hs := by simp [Set.indicator, show s < ϑ by linarith]
  eq_zero s hs := by simp [Set.indicator, not_lt.2 (hϑt.trans hs)]

/-- **The cut-off `∏_b χ(g ‖A(b)‖)`** of a fluctuation `A` (Core, `thm:small-field-step`(iii)), a
function on a finite set of bonds with values in `𝔤`, the norm being the operator norm of the
matrix `A(b)`. -/
def fluctCutoff {G : GaugeGroup N} (hG : G.LieInput) {β : Type*} [Fintype β] (χ : ℝ → ℝ) (g : ℝ)
    (A : β → LieSpace hG) : ℝ :=
  ∏ b, χ (g * ‖LieSpace.val (A b)‖)

variable {G : GaugeGroup N} {hG : G.LieInput} {β : Type*} [Fintype β] {χ : ℝ → ℝ} {t g : ℝ}

/-- The cut-off of a fluctuation is nonnegative for `g ≥ 0`. -/
theorem fluctCutoff_nonneg (hχ : IsStepCutoff χ t) (hg : 0 ≤ g) (A : β → LieSpace hG) :
    0 ≤ fluctCutoff hG χ g A :=
  Finset.prod_nonneg fun _ _ ↦ (hχ.mem_Icc _ (by positivity)).1

/-- The cut-off of a fluctuation is at most one for `g ≥ 0`. -/
theorem fluctCutoff_le_one (hχ : IsStepCutoff χ t) (hg : 0 ≤ g) (A : β → LieSpace hG) :
    fluctCutoff hG χ g A ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ (hχ.mem_Icc _ (by positivity)).1)
    fun _ _ ↦ (hχ.mem_Icc _ (by positivity)).2

/-- The cut-off of a fluctuation equals one where `g ‖A(b)‖ ≤ t/2` at every bond. -/
theorem fluctCutoff_eq_one (hχ : IsStepCutoff χ t) (hg : 0 ≤ g) {A : β → LieSpace hG}
    (hA : ∀ b, g * ‖LieSpace.val (A b)‖ ≤ t / 2) : fluctCutoff hG χ g A = 1 :=
  Finset.prod_eq_one fun b _ ↦ hχ.eq_one _ (by positivity) (hA b)

/-- The cut-off of a fluctuation is Borel, the cut-off `χ` being Borel. -/
theorem measurable_fluctCutoff (hχ : IsStepCutoff χ t) (g : ℝ) :
    Measurable (fluctCutoff hG (β := β) χ g) :=
  Finset.measurable_prod _ fun _ _ ↦ hχ.measurable.comp (by fun_prop)

/-! ### The integrand and the integral -/

/-- **The integrand `∏_b χ(g ‖A(b)‖) e^{X(A)}` of the fluctuation integral** with the exponent `X`
(Core, `eq:step-torus-identity`). -/
def fluctIntegrand (χ : ℝ → ℝ) (g : ℝ) (X : (β → LieSpace hG) → ℝ) (A : β → LieSpace hG) : ℝ :=
  fluctCutoff hG χ g A * Real.exp (X A)

/-- **The fluctuation integral `∫ ∏_b χ(g ‖A(b)‖) e^{X(A)} dμ_Q(A)`** with the exponent `X` (Core,
`eq:step-torus-identity`), against the Gaussian measure of the form `Q` (`gaussianOfForm`). -/
def fluctIntegral (Q : QuadraticForm ℝ (β → LieSpace hG)) (χ : ℝ → ℝ) (g : ℝ)
    (X : (β → LieSpace hG) → ℝ) : ℝ :=
  ∫ A, fluctIntegrand χ g X A ∂gaussianOfForm Q

/-- **The data of the fluctuation integral** (Core, `def:fluctuation-data`): the cut-offs
`χ(g ‖A(b)‖)` of the bonds, one potential `X`, no parameters and no marked factors. -/
def fluctData (χ : ℝ → ℝ) (g : ℝ) (X : (β → LieSpace hG) → ℝ) :
    FluctuationData β (LieSpace hG) Unit Unit Empty fun _ ↦ ℂ where
  cutoff _ Y := χ (g * ‖LieSpace.val Y‖)
  potential _ _ A := X A
  markedBonds _ := ∅
  marked G := G.elim

/-- **The fluctuation integral is the integral of `eq:data-integral`** of its data
(`FluctuationData.integral`), with the empty product `𝒳 = 1` of the marked factors. -/
theorem ofReal_fluctIntegral (Q : QuadraticForm ℝ (β → LieSpace hG)) (χ : ℝ → ℝ) (g : ℝ)
    (X : (β → LieSpace hG) → ℝ) :
    (fluctIntegral Q χ g X : ℂ) = (fluctData χ g X).integral
      (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Empty ↦ ℂ) (1 : ℂ)) Q () := by
  rw [fluctIntegral, ← integral_complex_ofReal, FluctuationData.integral]
  refine integral_congr_ae (.of_forall fun A ↦ ?_)
  simp [FluctuationData.integrand, fluctData, fluctIntegrand, fluctCutoff, Complex.ofReal_exp]

/-- **A constant of the exponent is a factor of the fluctuation integral.** -/
theorem fluctIntegral_sub_const (Q : QuadraticForm ℝ (β → LieSpace hG)) (χ : ℝ → ℝ) (g : ℝ)
    (X : (β → LieSpace hG) → ℝ) (c : ℝ) :
    fluctIntegral Q χ g (fun A ↦ X A - c) = Real.exp (-c) * fluctIntegral Q χ g X := by
  rw [fluctIntegral, fluctIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun A ↦ ?_)
  simp only [fluctIntegrand, sub_eq_add_neg, Real.exp_add]
  ring

/-- **The fluctuation integral against the Lebesgue measure** (Core, `eq:step-torus-identity`):
the product of `∫ e^{-Q/2} dA` and the fluctuation integral is
`∫ ∏_b χ(g ‖A(b)‖) e^{-Q(A)/2 + X(A)} dA`, the normalisation of the Gaussian measure cancelling
(`integral_gaussianOfForm`). -/
theorem integral_exp_mul_fluctIntegral {Q : QuadraticForm ℝ (β → LieSpace hG)}
    (hQ : ∫ A, Real.exp (-Q A / 2) ≠ 0) (χ : ℝ → ℝ) (g : ℝ) (X : (β → LieSpace hG) → ℝ) :
    (∫ A, Real.exp (-Q A / 2)) * fluctIntegral Q χ g X =
      ∫ A, fluctCutoff hG χ g A * Real.exp (-Q A / 2 + X A) := by
  rw [fluctIntegral, integral_gaussianOfForm]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div, fluctIntegrand, Real.exp_add]
  rw [mul_div_cancel₀ _ hQ]
  exact integral_congr_ae (.of_forall fun A ↦ by ring)

/-- The integrand of the fluctuation integral is nonnegative for `g ≥ 0`. -/
theorem fluctIntegrand_nonneg (hχ : IsStepCutoff χ t) (hg : 0 ≤ g) (X : (β → LieSpace hG) → ℝ)
    (A : β → LieSpace hG) : 0 ≤ fluctIntegrand χ g X A :=
  mul_nonneg (fluctCutoff_nonneg hχ hg A) (Real.exp_pos _).le

/-- **The fluctuation integral is positive when it converges** (Core, `thm:small-field-step`(iii):
the right side of `eq:step-torus-identity` is positive): the integrand is nonnegative and positive
on the open set of the fields with `g ‖A(b)‖ < t/2`, which contains `0` and has positive measure
for the Gaussian measure of a positive definite form. -/
theorem fluctIntegral_pos {Q : QuadraticForm ℝ (β → LieSpace hG)} (hQ : Q.PosDef)
    (hχ : IsStepCutoff χ t) (hg : 0 ≤ g) {X : (β → LieSpace hG) → ℝ}
    (hX : Integrable (fluctIntegrand χ g X) (gaussianOfForm Q)) : 0 < fluctIntegral Q χ g X := by
  have hμ : (volume : Measure (β → LieSpace hG)) ≪ gaussianOfForm Q := by
    simpa only [gaussianOfForm_def, neg_div] using absolutelyContinuous_tilted
      (by simpa only [neg_div] using integrable_exp_neg_half_of_posDef hQ volume)
  -- the open set of the fields with `g ‖A(b)‖ < t/2` lies in the support of the integrand
  set O : Set (β → LieSpace hG) := {A | ∀ b, g * ‖LieSpace.val (A b)‖ < t / 2}
  have hO : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun b ↦ isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : β → LieSpace hG) ∈ O := fun b ↦ by
    simpa [LieSpace.val] using div_pos hχ.pos two_pos
  have hsupp : O ⊆ Function.support (fluctIntegrand χ g X) := fun A hA ↦ by
    rw [Function.mem_support, fluctIntegrand, fluctCutoff_eq_one hχ hg fun b ↦ (hA b).le, one_mul]
    exact (Real.exp_pos _).ne'
  have hvol : volume O ≠ 0 := (hO.measure_pos volume ⟨0, h0⟩).ne'
  refine (integral_pos_iff_support_of_nonneg (fluctIntegrand_nonneg hχ hg X) hX).2 ?_
  exact pos_iff_ne_zero.2 fun h ↦ hvol (hμ (measure_mono_null hsupp h))

end CoreLean.WilsonLoop
