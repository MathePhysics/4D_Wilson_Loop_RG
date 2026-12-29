module

public import CoreLean.WilsonLoop.Core.CutoffIntegral
public import CoreLean.WilsonLoop.Core.FluctuationDomain
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormMeasurable

/-!
# Measurability, bounds and analyticity of the fluctuation integral with a cut-off

The cut-off `∏_b χ(g ‖A(b)‖)` of the fluctuation integral of a step (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:small-field-step`(iii), `eq:step-torus-identity`;
`fluctIntegral`, `Core/CutoffIntegral.lean`) vanishes off the set `g ‖A(b)‖ ≤ t` (`fluctDomain`),
which is compact for `g > 0`.  So the integral reads its exponent `X` on this set only: it is
Borel, bounded or analytic in a parameter as soon as the exponent is on this set.  The statements
hold for every finite set of bonds, every form and every exponent.

## Main statements

* `CoreLean.WilsonLoop.support_fluctCutoff_subset`: the support of the cut-off.
* `CoreLean.WilsonLoop.integrable_fluctIntegrand_of_bddAbove`: the integrand is integrable against
  a finite measure when the exponent is Borel and bounded above on `g ‖A(b)‖ ≤ t`;
  `integrable_fluctIntegrand_of_continuousOn`: when it is continuous there.
* `CoreLean.WilsonLoop.integral_exp_mul_fluctIntegral_le`: the integral times `∫ e^{-Q/2} dA` is at
  most `e^C |{g ‖A(b)‖ ≤ t}|`, `C` a bound of `X - Q/2`.
* `CoreLean.WilsonLoop.measurable_fluctIntegral`, `CoreLean.WilsonLoop.analyticAt_fluctIntegral`:
  the integral is Borel, or real analytic, in a parameter of the form and of the exponent (Core,
  `thm:fluctuation-integral`(ii)).

## References

* Core `thm:small-field-step`(i), (iii), `thm:fluctuation-integral`, `eq:step-torus-identity`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*} [Fintype β] {χ : ℝ → ℝ} {t g : ℝ}

/-! ### The support of the cut-off -/

/-- **The cut-off vanishes off the set `g ‖A(b)‖ ≤ t`** (`fluctDomain`): it vanishes as soon as
`g ‖A(b)‖ ≥ t` at one bond. -/
theorem support_fluctCutoff_subset (hχ : IsStepCutoff χ t) :
    support (fluctCutoff hG (β := β) χ g) ⊆ fluctDomain hG g t := fun A hA b ↦ by
  by_contra h
  exact hA (Finset.prod_eq_zero (Finset.mem_univ b) (hχ.eq_zero _ (not_le.1 h).le))

/-- The integrand of the fluctuation integral vanishes off the set `g ‖A(b)‖ ≤ t`. -/
theorem fluctIntegrand_eq_zero_of_notMem (hχ : IsStepCutoff χ t) (X : (β → LieSpace hG) → ℝ)
    {A : β → LieSpace hG} (hA : A ∉ fluctDomain hG g t) : fluctIntegrand χ g X A = 0 := by
  rw [fluctIntegrand, notMem_support.1 (mt (support_fluctCutoff_subset hχ ·) hA), zero_mul]

/-- The cut-off is integrable against the Lebesgue measure for `g > 0`: it is at most one and
supported in a compact set. -/
theorem integrable_fluctCutoff (hχ : IsStepCutoff χ t) (hg : 0 < g) :
    Integrable (fluctCutoff hG (β := β) χ g) := by
  refine (integrableOn_iff_integrable_of_support_subset (support_fluctCutoff_subset hχ)).1 ?_
  refine .of_bound (isCompact_fluctDomain hg t).measure_lt_top
    (measurable_fluctCutoff hχ g).aestronglyMeasurable 1 (.of_forall fun A ↦ ?_)
  rw [Real.norm_of_nonneg (fluctCutoff_nonneg hχ hg.le A)]
  exact fluctCutoff_le_one hχ hg.le A

/-! ### Measurability -/

/-- **The cut-off times the exponential of a function is Borel** where the function is Borel on the
points whose fluctuation `k(p)` lies in the set `g ‖A(b)‖ ≤ t` which carries the cut-off: elsewhere
the product vanishes. -/
theorem measurable_fluctCutoff_mul_exp (hχ : IsStepCutoff χ t) {α : Type*} [MeasurableSpace α]
    {k : α → β → LieSpace hG} (hk : Measurable k) {X : α → ℝ}
    (hX : Measurable ((k ⁻¹' fluctDomain hG g t).domRestrict X)) :
    Measurable fun p ↦ fluctCutoff hG χ g (k p) * Real.exp (X p) := by
  refine measurable_of_restrict_of_restrict_compl (hk (measurableSet_fluctDomain g t))
    (((measurable_fluctCutoff hχ g).comp (hk.comp measurable_subtype_coe)).mul
      (Real.measurable_exp.comp hX)) ?_
  have h0 : (k ⁻¹' fluctDomain hG g t)ᶜ.domRestrict
      (fun p ↦ fluctCutoff hG χ g (k p) * Real.exp (X p)) = 0 :=
    funext fun p ↦ fluctIntegrand_eq_zero_of_notMem hχ (fun _ ↦ X p) p.2
  rw [h0]
  exact measurable_const

/-- **The integrand is Borel** where the exponent is Borel on the set `g ‖A(b)‖ ≤ t` which carries
the cut-off. -/
theorem measurable_fluctIntegrand (hχ : IsStepCutoff χ t) {X : (β → LieSpace hG) → ℝ}
    (hX : Measurable ((fluctDomain hG g t).domRestrict X)) :
    Measurable (fluctIntegrand χ g X) :=
  measurable_fluctCutoff_mul_exp hχ measurable_id hX

/-- **The fluctuation integral is Borel in a parameter** of the form and of the exponent, when the
form is Borel and the exponent is Borel on the set `g ‖A(b)‖ ≤ t` which carries the cut-off, jointly
in the parameter and the fluctuation. -/
theorem measurable_fluctIntegral (hχ : IsStepCutoff χ t) {α : Type*} [MeasurableSpace α]
    {Q : α → QuadraticForm ℝ (β → LieSpace hG)}
    (hQ : Measurable fun p : α × (β → LieSpace hG) ↦ Q p.1 p.2) {X : α → (β → LieSpace hG) → ℝ}
    (hX : Measurable ((Prod.snd ⁻¹' fluctDomain hG g t).domRestrict fun p ↦ X p.1 p.2)) :
    Measurable fun x ↦ fluctIntegral (Q x) χ g (X x) :=
  hQ.integral_gaussianOfForm (measurable_fluctCutoff_mul_exp hχ measurable_snd hX)

/-! ### Bounds and integrability -/

/-- **The integrand is at most `e^C`** where the exponent is at most `C` on the set
`g ‖A(b)‖ ≤ t` which carries the cut-off. -/
theorem fluctIntegrand_le (hχ : IsStepCutoff χ t) (hg : 0 ≤ g) {X : (β → LieSpace hG) → ℝ} {C : ℝ}
    (hC : ∀ A ∈ fluctDomain hG g t, X A ≤ C) (A : β → LieSpace hG) :
    fluctIntegrand χ g X A ≤ Real.exp C := by
  by_cases hA : A ∈ fluctDomain hG g t
  · exact (mul_le_of_le_one_left (Real.exp_pos _).le (fluctCutoff_le_one hχ hg A)).trans
      (Real.exp_le_exp.2 (hC A hA))
  · rw [fluctIntegrand_eq_zero_of_notMem hχ X hA]
    positivity

/-- **The integrand of the fluctuation integral is integrable** (Core,
`thm:fluctuation-integral`, `thm:small-field-step`(iii)) against a finite measure, such as the
Gaussian measure of a form, as soon as the exponent is Borel on the set `g ‖A(b)‖ ≤ t` which
carries the cut-off and bounded above there. -/
theorem integrable_fluctIntegrand_of_bddAbove (hχ : IsStepCutoff χ t) (hg : 0 ≤ g)
    {μ : Measure (β → LieSpace hG)} [IsFiniteMeasure μ] {X : (β → LieSpace hG) → ℝ}
    (hX : Measurable ((fluctDomain hG g t).domRestrict X))
    (hb : BddAbove (X '' fluctDomain hG g t)) : Integrable (fluctIntegrand χ g X) μ := by
  obtain ⟨C, hC⟩ := hb
  refine .of_bound (measurable_fluctIntegrand hχ hX).aestronglyMeasurable (Real.exp C)
    (.of_forall fun A ↦ ?_)
  rw [Real.norm_of_nonneg (fluctIntegrand_nonneg hχ hg X A)]
  exact fluctIntegrand_le hχ hg (fun A hA ↦ hC (Set.mem_image_of_mem _ hA)) A

/-- **The integrand is integrable when its exponent is continuous on the set `g ‖A(b)‖ ≤ t`**, a
compact set for `g > 0`. -/
theorem integrable_fluctIntegrand_of_continuousOn (hχ : IsStepCutoff χ t) (hg : 0 < g)
    {μ : Measure (β → LieSpace hG)} [IsFiniteMeasure μ] {X : (β → LieSpace hG) → ℝ}
    (hX : ContinuousOn X (fluctDomain hG g t)) : Integrable (fluctIntegrand χ g X) μ :=
  integrable_fluctIntegrand_of_bddAbove hχ hg.le hX.domRestrict.measurable
    ((isCompact_fluctDomain hg t).bddAbove_image hX)

/-- **The product of `∫ e^{-Q/2} dA` and the fluctuation integral is at most `e^C |𝒜|`**, `C` a
bound of `X - Q/2` on the set `𝒜 = {g ‖A(b)‖ ≤ t}`: the density `e^{-Q/2}` of the Gaussian measure
cancels its normalisation (`integral_exp_mul_fluctIntegral`). -/
theorem integral_exp_mul_fluctIntegral_le (hχ : IsStepCutoff χ t) (hg : 0 < g)
    {Q : QuadraticForm ℝ (β → LieSpace hG)} {X : (β → LieSpace hG) → ℝ} {C : ℝ}
    (hC : ∀ A ∈ fluctDomain hG g t, X A - Q A / 2 ≤ C) :
    (∫ A, Real.exp (-Q A / 2)) * fluctIntegral Q χ g X ≤
      Real.exp C * volume.real (fluctDomain hG (β := β) g t) := by
  by_cases hQ : ∫ A, Real.exp (-Q A / 2) = 0
  · rw [hQ, zero_mul]
    positivity
  have hD := measurableSet_fluctDomain (hG := hG) (β := β) g t
  have hC' : ∀ A ∈ fluctDomain hG g t, -Q A / 2 + X A ≤ C := fun A hA ↦ by linarith [hC A hA]
  rw [integral_exp_mul_fluctIntegral hQ, mul_comm (Real.exp C), ← smul_eq_mul,
    ← integral_indicator_const _ hD]
  change ∫ A, fluctIntegrand χ g (fun A ↦ -Q A / 2 + X A) A ≤ _
  refine integral_mono_of_nonneg (.of_forall (fluctIntegrand_nonneg hχ hg.le _))
    ((integrable_indicator_iff hD).2 (integrableOn_const
      (isCompact_fluctDomain hg t).measure_lt_top.ne)) (.of_forall fun A ↦ ?_)
  by_cases hA : A ∈ fluctDomain hG g t
  · rw [Set.indicator_of_mem hA]
    exact fluctIntegrand_le hχ hg.le hC' A
  · rw [Set.indicator_of_notMem hA]
    exact (fluctIntegrand_eq_zero_of_notMem hχ _ hA).le

/-! ### Analyticity -/

/-- **The fluctuation integral is real analytic in a parameter** of the form and of the exponent
(Core, `thm:fluctuation-integral`(ii)): when the form is analytic at `p₀` and positive definite
there, and the exponent is jointly analytic in the parameter and the fluctuation at the points
`(p₀, A)` of the compact set `g ‖A(b)‖ ≤ t` which carries the cut-off
(`analyticAt_integral_smul_gaussianOfForm`). -/
theorem analyticAt_fluctIntegral (hχ : IsStepCutoff χ t) (hg : 0 < g) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : E → QuadraticForm ℝ (β → LieSpace hG)} {p₀ : E}
    (hQ : ∀ A, AnalyticAt ℝ (fun p ↦ Q p A) p₀) (hQ₀ : (Q p₀).PosDef)
    {X : E → (β → LieSpace hG) → ℝ}
    (hX : ∀ A ∈ fluctDomain hG g t, AnalyticAt ℝ (fun q : E × (β → LieSpace hG) ↦ X q.1 q.2)
      (p₀, A)) :
    AnalyticAt ℝ (fun p ↦ fluctIntegral (Q p) χ g (X p)) p₀ :=
  analyticAt_integral_smul_gaussianOfForm hQ hQ₀ (isCompact_fluctDomain hg t)
    (F := fun p A ↦ Real.exp (X p A)) (fun A hA ↦ (hX A hA).rexp) (integrable_fluctCutoff hχ hg)
    (support_fluctCutoff_subset hχ)

end CoreLean.WilsonLoop
