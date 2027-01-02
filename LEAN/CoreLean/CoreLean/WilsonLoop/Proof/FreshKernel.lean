module

public import CoreLean.WilsonLoop.Proof.HistoryJointLaw
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral
public import CoreLean.WilsonLoop.Proof.StepPreimageWeight
import CoreLean.WilsonLoop.Core.StepTermAEEq
import CoreLean.WilsonLoop.Lattice.ActionBound

/-!
# The step as a kernel on one term of the density — Core `thm:step-density`, `lem:step-term`

The step of the Core carries a factor `W` of a term `t` of `ϱ_n` to the factor `⟨F⟩` of each new
term `(Ω_{n+1}, 𝖱, Λ_{n+1})` above `t` ([WL] `eq:carried-step`; `Density.stepFactor`). This file
states that the new terms above `t`, tested against a function `g` of their fields `φ`, `V^{out}_n`
and `W`, integrate to `∫ Φ_g W dμ_t`, with a kernel `Φ_g` which does not depend on the factor.

The kernel is explicit: the sum over `(Ω_{n+1}, 𝖱, Λ_{n+1})` of the weight of the region at the
block field `V_n` of a field of `t` (`StepIdentitySetting.stepPreimageWeight`), times `g` at the
coordinates `φ`, `V^{out}_n = V_n` and `W = M(V_n)` of that field.

## Main definitions

* `CoreTerm.StepRecord`, `CoreTerm.stepTermRecord`, `CoreTerm.stepRecordAt`: the fields `φ`,
  `V^{out}_n` and `W` of a new term, and the same coordinates of a field of the old term.
* `CoreTerm.stepKernel`, `Density.stepKernel`: the kernel `Φ_g`.
* `CoreTerm.stepRecordObservation`: the block field and the background of a new term.

## Main statements

* `CoreTerm.measurable_stepKernel`, `CoreTerm.exists_norm_stepKernel_le`: the kernel is Borel, and
  bounded by the tests.
* `CoreTerm.StepFactorHyp.integral_mul_stepTermIntegrand`: the kernel identity of one new term.
* `CoreTerm.StepFactorHyp.sum_integral_newStepIntegrandMul`: the kernel identity of one term.
* `Density.sum_integral_stepFactor_mul`, `Density.sum_integral_stepFactor_mulFactor`: the same for
  the terms of `T ϱ` and of `F_{n+1} T ϱ` above a term of `ϱ`.
* `ParameterConstants.TubeSetting.sum_integral_stepFactor_historyDensity`: along the run of a
  history.

## Implementation notes

* The integrand of the term must be carried by its history set and the support of `χ_n(Ω_n)`
  (`CoreTerm.HasHistorySupport`, a part of `def:density`). The step reads the reduced integrand, the
  quotient of the integrand by `χ_n(Ω_n)`, which is `0` where `χ_n(Ω_n)` vanishes (in Lean
  `x / 0 = 0`): a part of the integrand there is lost by the step, and the identity fails.
* Neither the invariance of `W`, `g` or `Φ` under gauge transformations nor the regularity of the
  data is asked. The kernel of `g = 1` is not one at each field: the gauge fixing weight is one only
  after integration over the gauge orbits.
* The test `g` does not read the outer variable `A'^{out}`. The block field and the background of
  `CoreTerm.newStepTerm` do not read it, as in `lem:step-term` (`blockBackground_newStepTerm`, the
  only statement here on the state of a new term).

## References

* Core `thm:step-density`, `lem:step-term`, `thm:step-identity`, `def:density`.
* [WL] `prop:step-identity`, `eq:carried-step`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The integral of a complex function against `F τ`** is that of the function times `F` against
`τ`, for a positive term (Core `def:density`; `IsPositive.integral_weighted`). -/
theorem ExpansionTerm.IsPositive.integral_weighted_eq_integral_mul {V : Type*} [MeasurableSpace V]
    {t : ExpansionTerm V} (h : t.IsPositive) (G : t.Field → ℂ) :
    ∫ x, G x ∂t.weighted = ∫ x, G x * t.integrand x ∂t.measure := by
  rw [h.integral_weighted]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (t.integrand x).re • G x = G x * t.integrand x
  rw [← h.coe_posPart, h.posPart_eq, Complex.ofReal_re, Complex.real_smul, mul_comm]

omit [CompactSpace G.carrier] in
/-- **The integral of a complex function against a positive term multiplied by the factor of a
history** is that of the factor times the function against the term (Core `thm:step-density`; [WL]
`eq:history-factor`). -/
theorem CoreTerm.integral_weighted_mulFactor {n : ℕ} {t : CoreTerm C G n} (ht : t.IsPositive)
    (a : ℝ) (F : t.Field → ℂ) :
    ∫ y, F y ∂(t.mulFactor a).weighted = ∫ y, t.historyFactor a y * F y ∂t.weighted := by
  rw [ht.integral_weighted_eq_integral_mul]
  refine ((isPositive_mulFactor ht a).integral_weighted_eq_integral_mul F).trans
    (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  change F y * (t.integrand y * t.historyFactor a y) = t.historyFactor a y * F y * t.integrand y
  ring

/-! ### The kernel of one term -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)
  (f : t.ComponentForm) {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  (hT : T.HasReferenceFamilies) (t' : ℝ≥0∞)

/-- **The fields `(φ, V^{out}_n, W)` of a new term of the region `Ω_{n+1}`** (Core
`def:step-operation`), without the outer variable `A'^{out}`. -/
abbrev StepRecord (Ω : t.label.newRegions hk) : Type :=
  f.Fields × ((t.label.stepOutBonds Ω → G.carrier) ×
    ((t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier))

/-- The fields `(φ, V^{out}_n, W)` of a field of a new term (Core `def:step-operation`). -/
def stepTermRecord (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) (y : t.stepTermField c f T Ω R Λ) : t.StepRecord c f T Ω :=
  (stepTermFibre y, stepTermVout y, stepTermW y)

/-- **The coordinates `(φ, V^{out}_n, W)` of a field of the old term** at the region `Ω_{n+1}`: its
fields in the components, its block field `V_n` on the bonds with no end in `Ω_{n+1}`, and the
averages `M(V_n)` on `𝖼(Ω_{n+1})` (Core `thm:step-identity`). -/
def stepRecordAt (Ω : t.label.newRegions hk) (x : t.Field) : t.StepRecord c f T Ω :=
  ((f.split x).2, GField.restrict _ (t.toBlock x), T.stepCoarseAt Ω (t.toBlock x))

/-- **The kernel `Φ_g` of the step at one term** (Core `lem:step-term`): for tests `g` of the fields
`(φ, V^{out}_n, W)` of the new terms, the sum over `(Ω_{n+1}, 𝖱, Λ_{n+1})` of the weight of the
region at the field (`StepIdentitySetting.stepPreimageWeight`, at the setting of its fibre) times
`g` at the coordinates of the field. -/
def stepKernel (g : ∀ q : t.label.StepTermIndex hk, t.StepRecord c f T q.region → ℂ)
    (x : t.Field) : ℂ :=
  ∑ q, ((T.componentFibre hT f (f.split x).2).stepPreimageWeight q.region q.R t' q.newΛ
    (t.toBlock x) : ℂ) * g q (t.stepRecordAt c f T q.region x)

variable {t c f T t'}

/-- The coordinates `(φ, V^{out}_n, W)` of a field of the old term are Borel (Core, implicit in
`lem:step-term`). -/
theorem measurable_stepRecordAt (Ω : t.label.newRegions hk) :
    Measurable (t.stepRecordAt c f T Ω) :=
  (measurable_snd.comp f.split.measurable).prodMk
    (((GField.measurable_restrict _).comp t.measurable_toBlock).prodMk
      (T.measurable_stepCoarseAt Ω t.measurable_toBlock))

/-- The fields `(φ, V^{out}_n, W)` of a new term are Borel (Core `def:step-operation`). -/
theorem measurable_stepTermRecord (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) : Measurable (t.stepTermRecord c f T Ω R Λ) :=
  measurable_stepTermFibre.prodMk (measurable_stepTermVout.prodMk measurable_stepTermW)

/-- The weight of `(Ω_{n+1}, 𝖱, Λ_{n+1})` at the fields of a term, at the setting of their fibre, is
Borel (Core, implicit in `lem:step-term`). -/
theorem measurable_stepPreimageWeight_toBlock (Ω : t.label.newRegions hk)
    (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx) :
    Measurable fun x : t.Field ↦
      (T.componentFibre hT f (f.split x).2).stepPreimageWeight Ω R t' Λ (t.toBlock x) :=
  have hφ : Measurable fun x : t.Field ↦ (f.split x).2 := measurable_snd.comp f.split.measurable
  T.measurable_stepPreimageWeight_withData Ω (fun x ↦ hT (f.fibreData (f.split x).2) _)
    (f.measurable_fibreData.comp hφ) (f.measurable_rest.comp hφ) t.measurable_toBlock R t' Λ

variable (t T) in
/-- **One number bounds the weights of `(Ω_{n+1}, 𝖱, Λ_{n+1})` at all the fibres of a term** (Core
`lem:step-term`; `StepIdentitySetting.stepPreimageWeight_le`). -/
theorem exists_norm_stepPreimageWeight_le (Ω : t.label.newRegions hk) :
    ∃ b : ℝ, ∀ R ⊆ t.label.regionInnerCubes Ω, ∀ (t' : ℝ≥0∞) Λ (φ : f.Fields) Vn,
      ‖((T.componentFibre hT f φ).stepPreimageWeight Ω R t' Λ Vn : ℂ)‖ ≤ b := by
  obtain ⟨b, hb⟩ := c.historyTests.exists_forall_abs_stepRegionWeight_le t.label Ω.1 T.g
  refine ⟨b, fun R hR t' Λ φ Vn ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (StepIdentitySetting.stepPreimageWeight_nonneg ..)]
  exact ((T.componentFibre hT f φ).stepPreimageWeight_le Ω hR t' Λ Vn).trans
    ((le_abs_self _).trans (hb Vn))

/-- **The kernel of the step is Borel**, for Borel tests (Core, implicit in `lem:step-term`). -/
theorem measurable_stepKernel {g : ∀ q : t.label.StepTermIndex hk, t.StepRecord c f T q.region → ℂ}
    (hg : ∀ q, Measurable (g q)) : Measurable (t.stepKernel c f T hT t' g) :=
  Finset.measurable_sum _ fun q _ ↦
    (Complex.measurable_ofReal.comp
      (measurable_stepPreimageWeight_toBlock hT q.region q.R q.newΛ)).mul
      ((hg q).comp (measurable_stepRecordAt q.region))

/-- **The kernel of the step is bounded by the tests**: one number `B`, which depends neither on the
field nor on the tests, with `|Φ_g| ≤ B sup |g|` (Core `lem:step-term`). -/
theorem exists_norm_stepKernel_le :
    ∃ B : ℝ, ∀ (g : ∀ q : t.label.StepTermIndex hk, t.StepRecord c f T q.region → ℂ) (b : ℝ),
      (∀ q p, ‖g q p‖ ≤ b) → ∀ x, ‖t.stepKernel c f T hT t' g x‖ ≤ B * b := by
  choose b hb using exists_norm_stepPreimageWeight_le t (c := c) (f := f) T hT
  refine ⟨∑ q : t.label.StepTermIndex hk, b q.region, fun g B hg x ↦ ?_⟩
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ ↦ ?_)
  rw [norm_mul]
  have h := hb q.region q.R q.R_subset t' q.newΛ (f.split x).2 (t.toBlock x)
  exact mul_le_mul h (hg q _) (norm_nonneg _) ((norm_nonneg _).trans h)

/-- **The kernel identity of one new term** (Core `lem:step-term`, "The change of variables"): the
integral of a bounded Borel test `g` of the fields `(φ, V^{out}_n, W)` against the integrand of the
new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})` is the integral, against the integrand of the old term, of the
weight of `(Ω_{n+1}, 𝖱, Λ_{n+1})` times `g` at the coordinates of the field. -/
theorem StepFactorHyp.integral_mul_stepTermIntegrand (h : t.StepFactorHyp c T)
    (hs : t.HasHistorySupport c) (hint : Integrable t.integrand t.measure)
    (ht' : t' ≤ c.historyTests.ϑ n) (Ω : t.label.newRegions hk)
    {R : Finset (C.s (n + 1) hk).Idx} (hR : R ⊆ t.label.regionInnerCubes Ω)
    (Λ : Finset (C.r (n + 1) hk).Idx) {g : t.StepRecord c f T Ω → ℂ} (hg : Measurable g)
    (hgb : ∃ b, ∀ p, ‖g p‖ ≤ b) :
    ∫ y, g (t.stepTermRecord c f T Ω R Λ y) * t.stepTermIntegrand c f T hT Ω R t' Λ y
        ∂(t.stepTermMeasure c f T Ω R Λ) =
      ∫ x, ((T.componentFibre hT f (f.split x).2).stepPreimageWeight Ω R t' Λ (t.toBlock x) : ℂ) *
        g (t.stepRecordAt c f T Ω x) * t.integrand x ∂t.measure := by
  obtain ⟨B, hB, hN⟩ := h.boundaryChange
  obtain ⟨b, hb⟩ := hgb
  obtain ⟨bW, hbW⟩ := exists_norm_stepPreimageWeight_le t (c := c) (f := f) T hT Ω
  have hL : Integrable (fun y ↦ g (t.stepTermRecord c f T Ω R Λ y) *
      t.stepTermIntegrand c f T hT Ω R t' Λ y) (t.stepTermMeasure c f T Ω R Λ) :=
    (integrable_stepTermIntegrand hint h.bounded T hT hB hN (h.boundaryHull_subset Ω) h.ϑ_le ht' hR
      Λ).bdd_mul (hg.comp (measurable_stepTermRecord Ω R Λ)).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ hb _)
  have hr : Integrable (fun x ↦
      ((T.componentFibre hT f (f.split x).2).stepPreimageWeight Ω R t' Λ (t.toBlock x) : ℂ) *
        g (t.stepRecordAt c f T Ω x) * t.integrand x) t.measure := by
    refine hint.bdd_mul (c := bW * b) ((Complex.measurable_ofReal.comp
      (measurable_stepPreimageWeight_toBlock hT Ω R Λ)).mul
        (hg.comp (measurable_stepRecordAt Ω))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h := hbW R hR t' Λ (f.split x).2 (t.toBlock x)
    rw [norm_mul]
    exact mul_le_mul h (hb _) (norm_nonneg _) ((norm_nonneg _).trans h)
  rw [f.integral_eq_integral_fibrePoint hr]
  refine (integral_prod _ hL).trans (integral_congr_ae ?_)
  filter_upwards [hL.prod_right_ae] with φ hφ
  have key := (T.componentFibre hT f φ).integral_stepTermIntegrand_eq_integral_stepPreimageWeight Ω
    hB hN (h.boundaryHull_subset Ω) hR ht' Λ h.ϑ_le (f.measurable_fibreReducedIntegrand_right c φ)
    (f.exists_norm_fibreReducedIntegrand_le h.bounded φ) (g := fun p ↦ g (φ, p))
    (hg.comp measurable_prodMk_left) ⟨b, fun _ ↦ hb _⟩
  refine Eq.trans ?_ (key.trans ?_)
  · refine (integral_prod _ hφ).trans (integral_congr_ae ?_)
    filter_upwards [hφ.prod_right_ae] with Vout hV
    exact integral_prod _ hV
  · refine integral_congr_ae (ae_of_all _ fun Vj ↦ ?_)
    have e := hs.integrand_fibrePoint f φ Vj
    simp only [NNReal.smul_def, Complex.real_smul] at e
    simp only [stepRecordAt, split_fibrePoint, toBlock_fibrePoint, NNReal.smul_def,
      Complex.real_smul]
    exact (congrArg (_ * ·) e.symm).trans (mul_left_comm _ _ _)

omit hT in
/-- The hypotheses with which the step carries a factor hold for the term with a bounded factor in
its integrand ([WL] `prop:step-identity`; the clause on `Φ` of `StepTermHyp.mulIntegrand`). -/
theorem StepFactorHyp.mulIntegrand (h : t.StepFactorHyp c T) {W : t.Field → ℂ}
    (hW : Measurable W) (hWb : ∃ b, ∀ x, ‖W x‖ ≤ b) :
    (t.mulIntegrand W hW).StepFactorHyp c T := by
  refine h.withIntegrand (t.measurable_integrand.mul hW) ?_
  obtain ⟨b, hb⟩ := hWb
  obtain ⟨M, hM⟩ := h.bounded
  refine ⟨M * b, fun x ↦ ?_⟩
  refine (congrArg norm (reducedIntegrand_mulIntegrand W hW x)).trans_le ?_
  rw [norm_mul]
  exact mul_le_mul (hM x) (hb x) (norm_nonneg _) ((norm_nonneg _).trans (hM x))

/-- **The kernel identity of the step at one term** (Core `lem:step-term`; [WL] `eq:carried-step`):
for a bounded Borel factor `W` and bounded Borel tests `g` of the fields `(φ, V^{out}_n, W)`,

`Σ_{(Ω_{n+1}, 𝖱, Λ_{n+1})} ∫ g · (integrand of the new term of W t) = ∫ Φ_g W (integrand of t)`,

under the hypotheses with which the step carries a factor, for a term carried by its history set and
the support of `χ_n(Ω_n)` (`HasHistorySupport`), with an integrable integrand, and a threshold
`t' ≤ ϑ_n` of the regions. -/
theorem StepFactorHyp.sum_integral_newStepIntegrandMul (h : t.StepFactorHyp c T)
    (hs : t.HasHistorySupport c)
    (hint : Integrable t.integrand t.measure) (ht' : t' ≤ c.historyTests.ϑ n)
    {W : t.Field → ℂ} (hW : Measurable W) (hWb : ∃ b, ∀ x, ‖W x‖ ≤ b)
    {g : ∀ q : t.label.StepTermIndex hk, t.StepRecord c f T q.region → ℂ}
    (hg : ∀ q, Measurable (g q)) (hgb : ∃ b, ∀ q p, ‖g q p‖ ≤ b) :
    ∑ q : t.label.StepTermIndex hk, ∫ y, g q (t.stepTermRecord c f T q.region q.R q.newΛ y) *
        t.newStepIntegrandMul c f T hT q.region q.R t' q.newΛ W y
        ∂(t.stepTermMeasure c f T q.region q.R q.newΛ) =
      ∫ x, t.stepKernel c f T hT t' g x * (t.integrand x * W x) ∂t.measure := by
  have hW' := h.mulIntegrand hW hWb
  have hintW : Integrable (t.mulIntegrand W hW).integrand t.measure := by
    obtain ⟨b, hb⟩ := hWb
    exact hint.mul_bdd hW.aestronglyMeasurable (ae_of_all _ hb)
  obtain ⟨b, hb⟩ := hgb
  simp only [stepKernel, sum_mul]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun q _ ↦ ?_
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
      (hW'.integral_mul_stepTermIntegrand (f := f.mulIntegrand W hW) hT (hs.mulIntegrand W hW)
        hintW ht' q.region q.R_subset q.newΛ (hg q) ⟨b, hb q⟩)
    refine congrArg _ ?_
    rw [← t.integrand_newStepTerm_mulIntegrand c f T hT q.region q.R t' q.newΛ W hW y]
    exact (integrand_newStepTerm (t.mulIntegrand W hW) c (f.mulIntegrand W hW) T hT q.region
      q.R t' q.newΛ y).trans
      (ite_eq_left (hW'.measurable hT q.region q.R q.newΛ))
  · intro q _
    obtain ⟨bW, hbW⟩ := exists_norm_stepPreimageWeight_le t (c := c) (f := f) T hT q.region
    refine hintW.bdd_mul (c := bW * b) ((Complex.measurable_ofReal.comp
      (measurable_stepPreimageWeight_toBlock hT q.region q.R q.newΛ)).mul
        ((hg q).comp (measurable_stepRecordAt q.region))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
    have h := hbW q.R q.R_subset t' q.newΛ (f.split x).2 (t.toBlock x)
    rw [norm_mul]
    exact mul_le_mul h (hb q _) (norm_nonneg _) ((norm_nonneg _).trans h)

/-! ### The block field and the background of a new term -/

variable (t c f T)

/-- **The block field and the background of a new term as functions of `(φ, V^{out}_n, W)`** (Core
`lem:step-term`): the field `(W, M(V^{out}_n))` and the background of the new label at the data of
the new sequence, continued off its support by the datum of the layer `0`. -/
def stepRecordObservation (q : t.label.StepTermIndex hk) (p : t.StepRecord c f T q.region) :
    GField G (C.cellNum (n + 1)) × GField G C.size :=
  (c.historyTests.stepNewField t.label T.hLR q.region p.2.2 (GField.glue _ p.2.1 (f.rest p.1)),
    (t.label.step q.choice T.hLR).backgroundField c.cubeTest c.historyTests.𝔱
      (c.historyTests.stepNewData t.label T.hLR q.region (f.fibreData p.1) p.2.2
        (GField.glue _ p.2.1 (f.rest p.1))))

/-- The block field and the background of a new term are Borel in `(φ, V^{out}_n, W)` (Core
`lem:step-term`). -/
theorem measurable_stepRecordObservation (q : t.label.StepTermIndex hk) :
    Measurable (t.stepRecordObservation c f T q) := by
  have hφ : Measurable fun p : t.StepRecord c f T q.region ↦ p.1 := measurable_fst
  have hw : Measurable fun p : t.StepRecord c f T q.region ↦ p.2.2 :=
    measurable_snd.comp measurable_snd
  have hV : Measurable fun p : t.StepRecord c f T q.region ↦
      GField.glue (t.label.stepOutBonds q.region) p.2.1 (f.rest p.1) :=
    (GField.measurable_glue _).comp
      ((measurable_fst.comp measurable_snd).prodMk (f.measurable_rest.comp hφ))
  exact ((c.historyTests.measurable_stepNewField t.label T.hLR q.region).comp
    (hw.prodMk hV)).prodMk ((Label.measurable_backgroundField _ _ _).comp
      (c.historyTests.measurable_stepNewData_comp (f.measurable_fibreData.comp hφ) hw hV))

/-- **The block field and the background of a new term read its fields `φ`, `V^{out}_n` and `W`
only** (Core `lem:step-term`), not the outer variable `A'^{out}`. -/
theorem blockBackground_newStepTerm (q : t.label.StepTermIndex hk)
    (y : t.stepTermField c f T q.region q.R q.newΛ) :
    (t.newStepTerm c f T hT q.region q.R t' q.newΛ).blockBackground y =
      t.stepRecordObservation c f T q (t.stepTermRecord c f T q.region q.R q.newΛ y) :=
  rfl

/-- **The test of `(φ, V^{out}_n, W)` of a test `h` of the block field and the background** of the
terms of `F_{n+1} T ϱ`: `h` times the factor `exp(a A(φ_{n+1}, U_{n+1}))` of Core
`thm:step-density`, which reads the background and the label of the new term. -/
def stepObservationTest (a : ℝ)
    (h : t.label.StepTermIndex hk → GField G (C.cellNum (n + 1)) × GField G C.size → ℂ)
    (q : t.label.StepTermIndex hk) (p : t.StepRecord c f T q.region) : ℂ :=
  Complex.exp (a * weightedAction ((t.label.step q.choice T.hLR).cutoff (n + 1))
      (t.stepRecordObservation c f T q p).2.toConfig) *
    h q (t.stepRecordObservation c f T q p)

variable {h : t.label.StepTermIndex hk → GField G (C.cellNum (n + 1)) × GField G C.size → ℂ}

/-- The test of a Borel test of the block field and the background is Borel (Core
`thm:step-density`). -/
theorem measurable_stepObservationTest (a : ℝ) (hh : ∀ q, Measurable (h q))
    (q : t.label.StepTermIndex hk) : Measurable (t.stepObservationTest c f T a h q) :=
  have ho := t.measurable_stepRecordObservation c f T q
  (Complex.measurable_exp.comp (measurable_const.mul
    (((continuous_weightedAction _).comp GField.continuous_toConfig).measurable.comp
      (measurable_snd.comp ho)))).mul ((hh q).comp ho)

/-- **The test of a test `h` is the factor of the new term times `h`** at the block field and the
background of the new term (Core `thm:step-density`; `historyFactor_newStepTerm`). -/
theorem stepObservationTest_stepTermRecord (a : ℝ) (q : t.label.StepTermIndex hk)
    (y : t.stepTermField c f T q.region q.R q.newΛ) :
    t.stepObservationTest c f T a h q (t.stepTermRecord c f T q.region q.R q.newΛ y) =
      (t.newStepTerm c f T hT q.region q.R t' q.newΛ).historyFactor a y *
        h q ((t.newStepTerm c f T hT q.region q.R t' q.newΛ).blockBackground y) :=
  congrArg (· * _) (historyFactor_newStepTerm t c f T hT q.region q.R t' q.newΛ a y).symm

/-- The tests of bounded tests of the block field and the background are bounded (Core
`thm:step-density`). For each region the factor has norm at most
`exp (|a| · 12 ∑ x, |φ_{n+1}(x)|)` by the weighted action bound. -/
theorem exists_norm_stepObservationTest_le (a : ℝ) (hhb : ∀ q, ∃ b, ∀ o, ‖h q o‖ ≤ b) :
    ∃ b, ∀ q p, ‖t.stepObservationTest c f T a h q p‖ ≤ b := by
  let B (q : t.label.StepTermIndex hk) :=
    Real.exp (|a| * (12 * ∑ x, |(t.label.step q.choice T.hLR).cutoff (n + 1) x|))
  choose b hb using hhb
  refine ⟨∑ q, B q * |b q|, fun q p ↦ ?_⟩
  refine le_trans ?_ (single_le_sum (f := fun q ↦ B q * |b q|) (fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (mem_univ q))
  rw [stepObservationTest, norm_mul, Complex.norm_exp]
  refine mul_le_mul ?_ ((hb q _).trans (le_abs_self _)) (norm_nonneg _) (Real.exp_pos _).le
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_weightedAction_le _
    (t.stepRecordObservation c f T q p).2.isGaugeField_toConfig) (abs_nonneg _)

end CoreTerm

/-! ### The kernel of a density -/

namespace Density

variable [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The kernel of the step at the term `i` of a density** (Core `lem:step-term`;
`CoreTerm.stepKernel`), for the step data `σ`. -/
def stepKernel (σ : ϱ.StepData c hk) (i : ϱ.Index)
    (g : ∀ q : (ϱ.term i).label.StepTermIndex hk,
      (ϱ.term i).StepRecord c (σ.componentForm i) (σ.setting i) q.region → ℂ) :
    (ϱ.term i).Field → ℂ :=
  (ϱ.term i).stepKernel c (σ.componentForm i) (σ.setting i) (σ.hasReferenceFamilies i) σ.threshold g

/-- **The kernel identity of the step at one term of a positive density** (Core `thm:step-density`,
`lem:step-term`; [WL] `eq:carried-step`): the terms of `T ϱ` above the term `i`, with the factor
which the step carries (`Density.stepFactor`) and against tests `g` of their fields
`(φ, V^{out}_n, W)`, integrate to the kernel of `g` times the factor `W` on the term `i`, for a term
carried by its history set and the support of `χ_n(Ω_n)`, with an integrable integrand. -/
theorem sum_integral_stepFactor_mul {σ : ϱ.StepData c hk} (h : σ.FactorHyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) (i : ϱ.Index)
    (hs : (ϱ.term i).HasHistorySupport c)
    (hint : Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    {W : ∀ i, (ϱ.term i).Field → ℂ} (hW : Measurable (W i)) (hWb : ∃ b, ∀ x, ‖W i x‖ ≤ b)
    {g : ∀ q : (ϱ.term i).label.StepTermIndex hk,
      (ϱ.term i).StepRecord c (σ.componentForm i) (σ.setting i) q.region → ℂ}
    (hg : ∀ q, Measurable (g q)) (hgb : ∃ b, ∀ q p, ‖g q p‖ ≤ b) :
    ∑ q : (ϱ.term i).label.StepTermIndex hk,
        ∫ y, g q ((ϱ.term i).stepTermRecord c (σ.componentForm i) (σ.setting i) q.region q.R
            q.newΛ y) * stepFactor W σ ⟨i, q⟩ y ∂((ϱ.step σ).term ⟨i, q⟩).weighted =
      ∫ x, stepKernel σ i g x * W i x ∂(ϱ.term i).weighted := by
  refine Eq.trans ?_ ((hpos i).integral_weighted_eq_integral_mul _).symm
  refine (sum_congr rfl fun q _ ↦ ?_).trans (((h i).sum_integral_newStepIntegrandMul
    (f := σ.componentForm i) (σ.hasReferenceFamilies i) hs hint σ.threshold_le hW hWb hg
      hgb).trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_)))
  · refine ((Density.isPositive_step σ hpos ⟨i, q⟩).integral_weighted_eq_integral_mul _).trans
      (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    refine (mul_assoc _ _ _).trans (congrArg (_ * ·) ((mul_comm _ _).trans ?_))
    exact ExpansionTerm.integrand_mul_divIntegrand_eq (fun _ hy ↦
      (h i).newStepIntegrandMul_eq_zero (σ.hasReferenceFamilies i) (hpos i) hWb _ _ _ hy) y
  · change stepKernel σ i g x * ((ϱ.term i).integrand x * W i x) =
      stepKernel σ i g x * W i x * (ϱ.term i).integrand x
    ring

/-- **The kernel identity for the terms of `F_{n+1} T ϱ` and tests of the block field and the
background** (Core `thm:step-density`; [WL] `eq:history-factor`, `eq:carried-step`): the terms above
the term `i`, with the factor which the step carries and against tests `h` of the pair
`(V_{n+1}, U_{n+1})` (`CoreTerm.blockBackground`), integrate to the kernel of
`CoreTerm.stepObservationTest` times `W` on the term `i`, for a term carried by its history set and
the support of `χ_n(Ω_n)`, with an integrable integrand. -/
theorem sum_integral_stepFactor_mulFactor {σ : ϱ.StepData c hk} (hσ : σ.FactorHyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) (a : ℝ) (i : ϱ.Index)
    (hs : (ϱ.term i).HasHistorySupport c)
    (hint : Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    {W : ∀ i, (ϱ.term i).Field → ℂ} (hW : Measurable (W i)) (hWb : ∃ b, ∀ x, ‖W i x‖ ≤ b)
    {h : (ϱ.term i).label.StepTermIndex hk →
      GField G (C.cellNum (n + 1)) × GField G C.size → ℂ}
    (hh : ∀ q, Measurable (h q)) (hhb : ∀ q, ∃ b, ∀ o, ‖h q o‖ ≤ b) :
    ∑ q : (ϱ.term i).label.StepTermIndex hk,
        ∫ y, h q ((((ϱ.step σ).mulFactor a).term ⟨i, q⟩).blockBackground y) *
          stepFactor W σ ⟨i, q⟩ y ∂(((ϱ.step σ).mulFactor a).term ⟨i, q⟩).weighted =
      ∫ x, stepKernel σ i ((ϱ.term i).stepObservationTest c (σ.componentForm i) (σ.setting i) a h)
        x * W i x ∂(ϱ.term i).weighted := by
  refine Eq.trans (sum_congr rfl fun q _ ↦ ?_) (sum_integral_stepFactor_mul hσ hpos i hs hint hW
    hWb (fun q ↦ (ϱ.term i).measurable_stepObservationTest c _ _ a hh q)
    ((ϱ.term i).exists_norm_stepObservationTest_le c _ _ a hhb))
  refine (CoreTerm.integral_weighted_mulFactor (Density.isPositive_step σ hpos ⟨i, q⟩) a _).trans
    (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * _)
    ((ϱ.term i).stepObservationTest_stepTermRecord c (σ.componentForm i) (σ.setting i)
      (σ.hasReferenceFamilies i) (t' := σ.threshold) (h := h) a q y).symm)

end Density

/-! ### The run of a history -/

namespace ParameterConstants.TubeSetting

variable [NeZero N] {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)
  (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The kernel identity of the step along the run of a history** (Core `thm:step-density`,
`lem:step-term`): at every order `n < k`, for the step data `σ` of the run
(`exists_isConstruction_historyDensity` gives them), the terms of `F_{n+1} T ϱ^h_n` above a term `i`
of `ϱ^h_n` (`RunData.fresh_of_stepData_eq_some`), if the numbers of the steps up to `n` satisfy the
hypotheses of the Core. -/
theorem sum_integral_stepFactor_historyDensity (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {σ : (S.historyDensity 𝔇 β x n hn.le).StepData 𝔇.c hn}
    (hσ : σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn)
    (i : (S.historyDensity 𝔇 β x n hn.le).Index)
    {W : ∀ i, ((S.historyDensity 𝔇 β x n hn.le).term i).Field → ℂ} (hW : Measurable (W i))
    (hWb : ∃ b, ∀ x, ‖W i x‖ ≤ b)
    {h : ((S.historyDensity 𝔇 β x n hn.le).term i).label.StepTermIndex hn →
      GField G (S.cubeSystem.cellNum (n + 1)) × GField G S.cubeSystem.size → ℂ}
    (hh : ∀ q, Measurable (h q)) (hhb : ∀ q, ∃ b, ∀ o, ‖h q o‖ ≤ b) :
    ∑ q : ((S.historyDensity 𝔇 β x n hn.le).term i).label.StepTermIndex hn,
        ∫ y, h q (((((S.historyDensity 𝔇 β x n hn.le).step σ).mulFactor
            (historyCoeff β x n)).term ⟨i, q⟩).blockBackground y) *
          Density.stepFactor W σ ⟨i, q⟩ y
          ∂((((S.historyDensity 𝔇 β x n hn.le).step σ).mulFactor
            (historyCoeff β x n)).term ⟨i, q⟩).weighted =
      ∫ y, Density.stepKernel σ i (((S.historyDensity 𝔇 β x n hn.le).term i).stepObservationTest
          𝔇.c (σ.componentForm i) (σ.setting i) (historyCoeff β x n) h) y * W i y
        ∂((S.historyDensity 𝔇 β x n hn.le).term i).weighted :=
  Density.sum_integral_stepFactor_mulFactor
    (S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum σ hσ)
    (S.isPositive_historyDensity 𝔇 β x n hn.le) _ i
    (S.hasHistorySupport_historyDensity 𝔇 β x hR hop hx hn.le (fun j hj ↦ hnum j hj.le) i)
    (S.integrable_historyDensity 𝔇 β x hR hop hx hn.le (fun j hj ↦ hnum j hj.le) i) hW hWb hh hhb

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
