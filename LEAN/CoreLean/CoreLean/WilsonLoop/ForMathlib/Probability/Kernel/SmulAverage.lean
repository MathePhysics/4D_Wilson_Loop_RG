module

public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging a measure or a kernel over an action

For a measure `γ` on a type `M` acting measurably on `β`, the *average* of a measure `μ` on `β`
over `γ` is the image of `μ ⊗ γ` under `(b, g) ↦ g • b`: draw `b` from `μ` and move it by `g` drawn
from `γ`.  The average of a kernel `κ : Kernel α β` is the kernel of the averages of its measures.

## Main definitions

* `MeasureTheory.Measure.smulAverage μ γ`: the measure `(μ.prod γ).map (fun p ↦ p.2 • p.1)`.
* `ProbabilityTheory.Kernel.smulAverage κ γ`: the kernel `a ↦ (κ a).smulAverage γ`.

## Main statements

* `Measure.smulAverage_apply`, `Measure.lintegral_smulAverage`: the measure of a set and the
  integrals against the average; `Measure.smulAverage_smul_left`: it is homogeneous in `μ`.
* `Measure.integral_map_prod_of_ae_comp_eq`: the image of `μ ⊗ γ` under a map `F` gives a
  function invariant under `F(·, g)`, for `γ`-almost every `g`, the integral that `μ` gives it.
* `Measure.integral_smulAverage`, `Measure.lintegral_smulAverage_of_invariant`: averaging does
  not change the integral of a function which is invariant under `γ`-almost every element;
  `Measure.integral_compProd_smulAverage`: nor, for a composition product, that of a function
  invariant in its second variable.
* `Measure.compProd_smulAverage`: `μ ⊗ₘ (κ.smulAverage γ)` is the image of `(μ ⊗ₘ κ) ⊗ γ` under the
  action on the second variable.
* The instances `SFinite`, `IsFiniteMeasure`, `IsProbabilityMeasure` and `IsSFiniteKernel`,
  `IsFiniteKernel`, `IsMarkovKernel`.

## Implementation notes

The Wilson-loop formalisation uses the average of the resampled values of a gauge field over the
gauge transformations of a set of points (the measure `ν̄_X` of the Balaban Core,
`def:box-weight`(iii)).  Mathlib candidate: the definitions and the lemmas here use only
`MeasurableSMul₂`.
-/

@[expose] public section

open MeasureTheory Set

open scoped ENNReal

variable {α β M : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace M] [SMul M β]
  [MeasurableSMul₂ M β]

/-- The action `(b, g) ↦ g • b`, with the point first, is measurable. -/
theorem measurable_snd_smul_fst : Measurable fun p : β × M ↦ p.2 • p.1 :=
  measurable_snd.smul measurable_fst

namespace MeasureTheory.Measure

/-- **The average of a measure over an action**: the image of `μ ⊗ γ` under `(b, g) ↦ g • b`, which
moves the point drawn from `μ` by an element drawn from `γ`. -/
noncomputable def smulAverage (μ : Measure β) (γ : Measure M) : Measure β :=
  (μ.prod γ).map fun p ↦ p.2 • p.1

variable (μ : Measure β) (γ : Measure M)

/-- The average gives a set the `μ`-mean of the `γ`-measure of the elements moving a point into
it. -/
theorem smulAverage_apply [SFinite γ] {s : Set β} (hs : MeasurableSet s) :
    μ.smulAverage γ s = ∫⁻ b, γ {g | g • b ∈ s} ∂μ := by
  rw [smulAverage, map_apply measurable_snd_smul_fst hs, prod_apply (measurable_snd_smul_fst hs)]
  rfl

/-- The integral against the average is the `μ`-mean of the `γ`-mean of the moved values. -/
theorem lintegral_smulAverage [SFinite γ] {f : β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ b, f b ∂μ.smulAverage γ = ∫⁻ b, ∫⁻ g, f (g • b) ∂γ ∂μ := by
  rw [smulAverage, lintegral_map hf measurable_snd_smul_fst,
    lintegral_prod (fun p : β × M ↦ f (p.2 • p.1)) (hf.comp measurable_snd_smul_fst).aemeasurable]

@[simp]
theorem smulAverage_apply_univ [SFinite γ] : μ.smulAverage γ univ = μ univ * γ univ := by
  rw [smulAverage, map_apply measurable_snd_smul_fst MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, prod_prod]

/-- The average is homogeneous in the measure. -/
theorem smulAverage_smul_left [SFinite γ] (c : ℝ≥0∞) :
    (c • μ).smulAverage γ = c • μ.smulAverage γ := by
  rw [smulAverage, smulAverage, prod_smul_left, Measure.map_smul]
  exact measurable_snd_smul_fst.aemeasurable

instance [SFinite μ] [SFinite γ] : SFinite (μ.smulAverage γ) := by
  unfold smulAverage; infer_instance

instance [IsFiniteMeasure μ] [IsFiniteMeasure γ] : IsFiniteMeasure (μ.smulAverage γ) := by
  unfold smulAverage; infer_instance

instance [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (μ.smulAverage γ) := by
  unfold smulAverage
  exact (isProbabilityMeasure_map_iff measurable_snd_smul_fst.aemeasurable).2 inferInstance

omit [SMul M β] [MeasurableSMul₂ M β] in
/-- **Moving the points by a probability measure does not change the integral of an invariant
function**: for `F : β × M → β` and a function `f` with `f (F (b, g)) = f b` for `γ`-almost every
`g`, the image of `μ ⊗ γ` under `F` gives `f` the integral that `μ` gives it. -/
theorem integral_map_prod_of_ae_comp_eq [IsProbabilityMeasure γ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : β × M → β} (hF : Measurable F) {f : β → E}
    (hf : StronglyMeasurable f) (hfγ : ∀ᵐ g ∂γ, ∀ b, f (F (b, g)) = f b) :
    ∫ b, f b ∂(μ.prod γ).map F = ∫ b, f b ∂μ := by
  rw [integral_map hF.aemeasurable hf.aestronglyMeasurable]
  have hae : (fun p ↦ f (F p)) =ᵐ[μ.prod γ] fun p ↦ f p.1 := by
    refine (ae_of_ae_map (μ := μ.prod γ) measurable_snd.aemeasurable
      (p := fun g ↦ ∀ b, f (F (b, g)) = f b) ?_).mono fun p hp ↦ hp p.1
    rw [map_snd_prod]
    exact ae_smul_measure hfγ _
  rw [integral_congr_ae hae, ← integral_map measurable_fst.aemeasurable
    (by rw [map_fst_prod]; exact hf.aestronglyMeasurable), map_fst_prod, measure_univ, one_smul]

/-- **Averaging over a probability measure does not change the integral of an invariant
function**: of a function `f` with `f (g • b) = f b` for `γ`-almost every `g`. -/
theorem integral_smulAverage [IsProbabilityMeasure γ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : β → E} (hf : StronglyMeasurable f)
    (hfγ : ∀ᵐ g ∂γ, ∀ b, f (g • b) = f b) : ∫ b, f b ∂μ.smulAverage γ = ∫ b, f b ∂μ :=
  integral_map_prod_of_ae_comp_eq μ γ measurable_snd_smul_fst hf hfγ

/-- **Averaging over a probability measure does not change the lower integral of an invariant
function**: of a function `f` with `f (g • b) = f b` for `γ`-almost every `g`. -/
theorem lintegral_smulAverage_of_invariant [IsProbabilityMeasure γ] {f : β → ℝ≥0∞}
    (hf : Measurable f) (hfγ : ∀ᵐ g ∂γ, ∀ b, f (g • b) = f b) :
    ∫⁻ b, f b ∂μ.smulAverage γ = ∫⁻ b, f b ∂μ := by
  rw [lintegral_smulAverage μ γ hf]
  refine lintegral_congr fun b ↦ ?_
  rw [lintegral_congr_ae (hfγ.mono fun g hg ↦ hg b), lintegral_const, measure_univ, mul_one]

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

/-- **The average of a kernel over an action**: the kernel `a ↦ (κ a).smulAverage γ`
(`smulAverage_apply`), which moves the point drawn from `κ a` by an element drawn from `γ`. -/
noncomputable def smulAverage (κ : Kernel α β) (γ : Measure M) : Kernel α β :=
  (κ ×ₖ Kernel.const α γ).map fun p ↦ p.2 • p.1

variable (κ : Kernel α β) (γ : Measure M)

/-- The measures of the average of a kernel are the averages of its measures. -/
@[simp]
theorem smulAverage_apply [IsSFiniteKernel κ] [SFinite γ] (a : α) :
    smulAverage κ γ a = (κ a).smulAverage γ := by
  rw [smulAverage, map_apply _ measurable_snd_smul_fst, prod_apply, const_apply]
  rfl

/-- Averaging commutes with the composition on the right by a measurable map. -/
@[simp]
theorem comap_smulAverage [IsSFiniteKernel κ] [SFinite γ] {α' : Type*} [MeasurableSpace α']
    {f : α' → α} (hf : Measurable f) :
    (smulAverage κ γ).comap f hf = smulAverage (κ.comap f hf) γ := by
  ext a : 1
  rw [comap_apply, smulAverage_apply, smulAverage_apply, comap_apply]

instance : IsSFiniteKernel (smulAverage κ γ) := by
  unfold smulAverage; infer_instance

instance [IsFiniteKernel κ] [IsFiniteMeasure γ] : IsFiniteKernel (smulAverage κ γ) := by
  unfold smulAverage; infer_instance

instance [IsMarkovKernel κ] [IsProbabilityMeasure γ] : IsMarkovKernel (smulAverage κ γ) := by
  unfold smulAverage; exact IsMarkovKernel.map _ measurable_snd_smul_fst

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

open ProbabilityTheory

variable (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ] (γ : Measure M)
  [SFinite γ]

/-- **The composition product with an averaged kernel**: `μ ⊗ₘ (κ.smulAverage γ)` is the image of
`(μ ⊗ₘ κ) ⊗ γ` under the action on the second variable, `((a, b), g) ↦ (a, g • b)`. -/
theorem compProd_smulAverage :
    μ ⊗ₘ κ.smulAverage γ = ((μ ⊗ₘ κ).prod γ).map fun p ↦ (p.1.1, p.2 • p.1.2) := by
  have hm : Measurable fun p : (α × β) × M ↦ (p.1.1, p.2 • p.1.2) :=
    measurable_fst.fst.prodMk (measurable_snd.smul measurable_fst.snd)
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf hm, lintegral_prod (fun p : (α × β) × M ↦ f (p.1.1, p.2 • p.1.2))
    (hf.comp hm).aemeasurable, lintegral_compProd hf, lintegral_compProd]
  · refine lintegral_congr fun a ↦ ?_
    rw [Kernel.smulAverage_apply,
      lintegral_smulAverage _ _ (f := fun b ↦ f (a, b)) (hf.comp measurable_prodMk_left)]
  · exact (hf.comp hm).lintegral_prod_right'

/-- **Averaging the kernel of a composition product does not change the integral of a function
invariant in the second variable**, for a probability measure `γ`. -/
theorem integral_compProd_smulAverage [IsProbabilityMeasure γ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : α × β → E} (hf : StronglyMeasurable f)
    (hfγ : ∀ᵐ g ∂γ, ∀ a b, f (a, g • b) = f (a, b)) :
    ∫ p, f p ∂μ ⊗ₘ κ.smulAverage γ = ∫ p, f p ∂μ ⊗ₘ κ := by
  rw [compProd_smulAverage]
  exact integral_map_prod_of_ae_comp_eq _ γ
    (measurable_fst.fst.prodMk (measurable_snd.smul measurable_fst.snd)) hf
    (hfγ.mono fun g hg p ↦ hg p.1 p.2)

end MeasureTheory.Measure
