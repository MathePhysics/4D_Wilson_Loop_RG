module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The first marginal of a composition product

Mathlib's `Measure.fst_compProd` states `(μ ⊗ₘ κ).fst = μ` for a Markov kernel `κ`.  The kernels of
the Wilson-loop formalisation are probability measures only almost everywhere (the measures `ν_X`
of the Balaban Core are probability measures where their normalisations do not vanish), so this
file states the first marginal, and the integrals of functions of the first variable, for a kernel
with `κ a univ = 1` for `μ`-almost every `a`; and, for a finite kernel, the bound of the first
marginal and the integrability of functions of the first variable.

## Main statements

* `MeasureTheory.Measure.fst_compProd_of_ae`: `(μ ⊗ₘ κ).fst = μ`.
* `MeasureTheory.Measure.integral_compProd_comp_fst`: `∫ p, f p.1 ∂(μ ⊗ₘ κ) = ∫ a, f a ∂μ`;
  `MeasureTheory.Measure.integral_compProd_comp_fst_of_support_subset`: the same where `κ a` is a
  probability measure only for almost every `a` in a measurable set carrying the support of `f`.
* `MeasureTheory.Measure.compProd_restrict_left`: `μ.restrict S ⊗ₘ κ` is `μ ⊗ₘ κ` restricted to
  `S ×ˢ univ`, the measure form of `ProbabilityTheory.Kernel.compProd_restrict_left`.
* `MeasureTheory.Measure.fst_compProd_le`: `(μ ⊗ₘ κ).fst ≤ κ.bound • μ` for a finite kernel.
* `MeasureTheory.Measure.quasiMeasurePreserving_fst_compProd`: the first projection is quasi
  measure preserving from `μ ⊗ₘ κ` to `μ`, so almost everywhere statements lift to `μ ⊗ₘ κ`.
* `MeasureTheory.Integrable.comp_fst_compProd`: a function integrable against `μ` is, as a
  function of the first variable, integrable against `μ ⊗ₘ κ` for a finite kernel.

Mathlib candidates: `Measure.fst_compProd_of_ae` and `Measure.integral_compProd_comp_fst`
generalise `Measure.fst_compProd` from Markov kernels, and
`Measure.integral_compProd_comp_fst_of_support_subset` further to kernels Markov on a set carrying
the support; `Measure.compProd_restrict_left` is the measure form of
`Kernel.compProd_restrict_left`.
-/

@[expose] public section

open ProbabilityTheory Set

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [SFinite μ]
  {κ : Kernel α β} [IsSFiniteKernel κ]

/-- **The first marginal of `μ ⊗ₘ κ` is `μ`** where `κ a` is a probability measure for
`μ`-almost every `a`. -/
theorem fst_compProd_of_ae (h : ∀ᵐ a ∂μ, κ a univ = 1) : (μ ⊗ₘ κ).fst = μ := by
  ext s hs
  rw [fst_apply hs, ← prod_univ, compProd_apply_prod hs .univ,
    setLIntegral_congr_fun_ae hs (h.mono fun a ha _ ↦ ha), setLIntegral_one]

/-- **The integral of a function of the first variable against `μ ⊗ₘ κ`** is its integral
against `μ`, where `κ a` is a probability measure for `μ`-almost every `a`. -/
theorem integral_compProd_comp_fst (h : ∀ᵐ a ∂μ, κ a univ = 1) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ∫ p, f p.1 ∂(μ ⊗ₘ κ) = ∫ a, f a ∂μ := by
  rw [← integral_map measurable_fst.aemeasurable (by rwa [← fst, fst_compProd_of_ae h]), ← fst,
    fst_compProd_of_ae h]

/-- **`μ.restrict S ⊗ₘ κ` is the restriction of `μ ⊗ₘ κ` to `S ×ˢ univ`**: the measure form of
`ProbabilityTheory.Kernel.compProd_restrict_left`. -/
theorem compProd_restrict_left {S : Set α} (hS : MeasurableSet S) :
    μ.restrict S ⊗ₘ κ = (μ ⊗ₘ κ).restrict (S ×ˢ (univ : Set β)) := by
  rw [Measure.compProd, Measure.compProd, ← Kernel.restrict_const, Kernel.compProd_restrict_left hS,
    Kernel.restrict_apply]
  exact hS

/-- **The integral of a function of the first variable against `μ ⊗ₘ κ`** is its integral
against `μ`, where `κ a` is a probability measure for `μ`-almost every `a` in a measurable set `S`
which carries the support of the function. -/
theorem integral_compProd_comp_fst_of_support_subset {S : Set α} (hS : MeasurableSet S)
    (h : ∀ᵐ a ∂μ, a ∈ S → κ a univ = 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → E} (hf : AEStronglyMeasurable f μ) (hfS : Function.support f ⊆ S) :
    ∫ p, f p.1 ∂(μ ⊗ₘ κ) = ∫ a, f a ∂μ := by
  have hf0 (a : α) (ha : a ∉ S) : f a = 0 := Function.notMem_support.1 fun h ↦ ha (hfS h)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S ×ˢ (univ : Set β))
      fun p hp ↦ hf0 p.1 (by simpa using hp),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hf0, ← compProd_restrict_left hS]
  exact integral_compProd_comp_fst ((ae_restrict_iff' hS).2 h) hf.restrict

/-- **The first marginal of `μ ⊗ₘ κ` is at most `κ.bound • μ`.** -/
theorem fst_compProd_le : (μ ⊗ₘ κ).fst ≤ κ.bound • μ := by
  refine le_iff.2 fun s hs ↦ ?_
  rw [fst_apply hs, ← prod_univ, compProd_apply_prod hs .univ, smul_apply, smul_eq_mul,
    ← setLIntegral_const]
  exact lintegral_mono fun a ↦ κ.measure_le_bound a univ

omit [SFinite μ] [IsSFiniteKernel κ] in
/-- **The projection to the first variable is quasi measure preserving from `μ ⊗ₘ κ` to `μ`**,
for every measure and kernel: a `μ`-null set has a `μ ⊗ₘ κ`-null preimage.  So what holds for
`μ`-almost every `a` holds for `μ ⊗ₘ κ`-almost every `(a, b)`, with no measurability
(`QuasiMeasurePreserving.ae`; `Measure.ae_compProd_of_ae_fst` asks for a measurable set). -/
theorem quasiMeasurePreserving_fst_compProd :
    QuasiMeasurePreserving Prod.fst (μ ⊗ₘ κ) μ := by
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  by_cases hμ : SFinite μ
  swap; · simp [compProd_of_not_sfinite _ _ hμ]
  by_cases hκ : IsSFiniteKernel κ
  swap; · simp [compProd_of_not_isSFiniteKernel _ _ hκ]
  refine .mk fun s hs hμs ↦ ?_
  rw [map_apply measurable_fst hs, ← prod_univ, compProd_apply_prod hs .univ,
    setLIntegral_measure_zero _ _ hμs]

end MeasureTheory.Measure

/-- **A function of the first variable is integrable against `μ ⊗ₘ κ`** if it is integrable
against `μ` and `κ` is a finite kernel. -/
theorem MeasureTheory.Integrable.comp_fst_compProd {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] {μ : Measure α} [SFinite μ] {κ : Kernel α β}
    [IsFiniteKernel κ] {f : α → E} (hf : Integrable f μ) : Integrable (fun p ↦ f p.1) (μ ⊗ₘ κ) :=
  have h := (hf.smul_measure κ.bound_ne_top).mono_measure Measure.fst_compProd_le
  (integrable_map_measure h.1 measurable_fst.aemeasurable).1 h
