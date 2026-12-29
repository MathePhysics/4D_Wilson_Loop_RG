module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiWithDensity
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.WithDensityMap

/-!
# Changes of variables with a density

A map `φ : α → β` is a *change of variables* from the measure `μ` with the density `d` to the
measure `ν` if it carries `d μ` to `ν`:

`(μ.withDensity d).map φ = ν`,

so that `∫ g dν = ∫ d (g ∘ φ) dμ`.  For `d = 1` and a measurable `φ` it is `MeasurePreserving`.  The
map need only be almost everywhere measurable: a chart is often continuous on its domain only, and
`μ` is then restricted to that domain.  Mathlib states the case of a differentiable map of a vector
space with its Jacobian as an identity of measures
(`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar`); here the density may come from
anywhere, for instance from charts of a Lie group.

Changes of variables compose (`IsChangeOfVariables.comp`), with the product of the densities; they
push forward (`IsChangeOfVariables.map`) and carry a density of the target
(`IsChangeOfVariables.withDensity`); they restrict to a preimage
(`IsChangeOfVariables.restrict_preimage`); they form products of two and of finitely many
(`IsChangeOfVariables.prod`, `IsChangeOfVariables.pi`); and a family of them, measurable in a
parameter, is one on the product with the parameter (`isChangeOfVariables_skewProduct`, the analogue
of `MeasurePreserving.skew_product`, and `isChangeOfVariables_prodMk` onto a restriction).  An
invertible linear map of a finite-dimensional real vector space is one for an additive Haar measure,
with the density `|det f|` (`isChangeOfVariables_linearMap`).

## Main definitions

* `MeasureTheory.Measure.IsChangeOfVariables φ μ d ν`: `φ` carries `μ` with the density `d` to `ν`.

## Main statements

* `MeasureTheory.Measure.IsChangeOfVariables.lintegral_comp`,
  `MeasureTheory.Measure.IsChangeOfVariables.integral_comp`: the formulas of the change of
  variables; `MeasureTheory.Measure.IsChangeOfVariables.integral_comp_of_measurableEmbedding`,
  `MeasureTheory.Measure.IsChangeOfVariables.integrableOn_comp_iff_of_measurableEmbedding`: the
  same with no measurability of the integrand, for a map which is a measurable embedding on a set
  which carries `μ`.
* `MeasureTheory.Measure.IsChangeOfVariables.comp`: the composition.
* `MeasureTheory.Measure.IsChangeOfVariables.prod`, `MeasureTheory.Measure.IsChangeOfVariables.pi`:
  products.
* `MeasureTheory.Measure.isChangeOfVariables_skewProduct`,
  `MeasureTheory.Measure.isChangeOfVariables_prodMk`: a measurable family of changes of variables.
* `MeasureTheory.Measure.isChangeOfVariables_linearMap`,
  `MeasureTheory.Measure.isChangeOfVariables_const_smul`: linear maps and the scaling of a vector
  space.

Mathlib candidate, for a new file `Mathlib/MeasureTheory/Measure/ChangeOfVariables.lean`.
-/

@[expose] public section

open Function

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- **A change of variables with a density**: `φ` carries the measure `μ` with the density `d` to
the measure `ν`, `(μ.withDensity d).map φ = ν`, so that `∫ g dν = ∫ d (g ∘ φ) dμ`
(`IsChangeOfVariables.integral_comp`).  The map need only be almost everywhere measurable for
`d μ`. -/
structure IsChangeOfVariables (φ : α → β) (μ : Measure α) (d : α → ℝ≥0∞) (ν : Measure β) :
    Prop where
  /-- `φ` is almost everywhere measurable for `d μ`. -/
  aemeasurable : AEMeasurable φ (μ.withDensity d)
  /-- `φ` carries `d μ` to `ν`. -/
  map_withDensity : (μ.withDensity d).map φ = ν

variable {φ φ' : α → β} {ψ : β → γ} {μ : Measure α} {d d' : α → ℝ≥0∞} {ν : Measure β}
  {e : β → ℝ≥0∞} {ρ : Measure γ}

/-- A measure-preserving map from `d μ` is a change of variables with the density `d`. -/
theorem _root_.MeasureTheory.MeasurePreserving.isChangeOfVariables_withDensity
    (h : MeasurePreserving φ (μ.withDensity d) ν) : IsChangeOfVariables φ μ d ν :=
  ⟨h.measurable.aemeasurable, h.map_eq⟩

/-- A measure-preserving map is a change of variables with the density `1`. -/
theorem _root_.MeasureTheory.MeasurePreserving.isChangeOfVariables (h : MeasurePreserving φ μ ν) :
    IsChangeOfVariables φ μ 1 ν :=
  MeasurePreserving.isChangeOfVariables_withDensity (by rwa [withDensity_one])

/-- **The image of a restricted measure, through the subtype**: if `φ` is measurable on the
measurable set `s`, the image of `μ.restrict s` under `φ` is the image under `s.domRestrict φ` of
the measure which `μ` induces on `s`. -/
theorem map_restrict_eq_map_domRestrict_comap {s : Set α}
    (hs : MeasurableSet s) (hφ : Measurable (s.domRestrict φ)) (μ : Measure α) :
    (μ.restrict s).map φ = (μ.comap ((↑) : s → α)).map (s.domRestrict φ) := by
  have hφm : AEMeasurable φ (μ.restrict s) := aemeasurable_restrict_of_measurable_subtype hs hφ
  rw [← map_comap_subtype_coe hs] at hφm ⊢
  exact AEMeasurable.map_map_of_aemeasurable hφm measurable_subtype_coe.aemeasurable

namespace IsChangeOfVariables

/-- A measurable change of variables preserves the measure with the density. -/
theorem measurePreserving (h : IsChangeOfVariables φ μ d ν) (hφ : Measurable φ) :
    MeasurePreserving φ (μ.withDensity d) ν :=
  ⟨hφ, h.map_withDensity⟩

/-- The identity carries `μ` to itself, with the density `1`. -/
protected theorem id (μ : Measure α) : IsChangeOfVariables id μ 1 μ :=
  (MeasurePreserving.id μ).isChangeOfVariables

/-- The density matters almost everywhere only. -/
theorem congr_density (h : IsChangeOfVariables φ μ d ν) (hd : d =ᵐ[μ] d') :
    IsChangeOfVariables φ μ d' ν :=
  ⟨withDensity_congr_ae hd ▸ h.aemeasurable, withDensity_congr_ae hd ▸ h.map_withDensity⟩

/-- The map matters almost everywhere only. -/
theorem congr_map (h : IsChangeOfVariables φ μ d ν) (hφ : φ =ᵐ[μ.withDensity d] φ') :
    IsChangeOfVariables φ' μ d ν :=
  ⟨h.aemeasurable.congr hφ, by rw [← map_congr hφ, h.map_withDensity]⟩

/-- **The change of variables for lower integrals**: `∫⁻ d (g ∘ φ) dμ = ∫⁻ g dν`. -/
theorem lintegral_comp (h : IsChangeOfVariables φ μ d ν) (hd : AEMeasurable d μ)
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    ∫⁻ x, d x * g (φ x) ∂μ = ∫⁻ y, g y ∂ν := by
  rw [← h.map_withDensity] at hg ⊢
  rw [lintegral_map' hg h.aemeasurable]
  exact (lintegral_withDensity_eq_lintegral_mul₀' hd (hg.comp_aemeasurable h.aemeasurable)).symm

/-- **The change of variables for integrals**: `∫ d • (g ∘ φ) dμ = ∫ g dν`, for a function `g`
with values in a real normed space and an almost everywhere finite density. -/
theorem integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsChangeOfVariables φ μ d ν) (hd : AEMeasurable d μ) (hd' : ∀ᵐ x ∂μ, d x < ∞)
    {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ x, (d x).toReal • g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_withDensity] at hg ⊢
  rw [integral_map h.aemeasurable hg, integral_withDensity_eq_integral_toReal_smul₀ hd hd']

/-- **The image of a change of variables**: if `φ` carries `d μ` to `ν`, then `ψ ∘ φ` carries `d μ`
to the image of `ν` under `ψ`. -/
protected theorem map (h : IsChangeOfVariables φ μ d ν) (hψ : AEMeasurable ψ ν) :
    IsChangeOfVariables (ψ ∘ φ) μ d (ν.map ψ) := by
  have hψ' : AEMeasurable ψ ((μ.withDensity d).map φ) := h.map_withDensity ▸ hψ
  exact ⟨hψ'.comp_aemeasurable h.aemeasurable, by
    rw [← AEMeasurable.map_map_of_aemeasurable hψ' h.aemeasurable, h.map_withDensity]⟩

/-- **A density of the target**: if `φ` carries `d μ` to `ν`, it carries `d (e ∘ φ) μ` to `e ν`. -/
protected theorem withDensity (h : IsChangeOfVariables φ μ d ν) (hd : AEMeasurable d μ)
    (he : AEMeasurable e ν) : IsChangeOfVariables φ μ (d * e ∘ φ) (ν.withDensity e) := by
  have he' : AEMeasurable e ((μ.withDensity d).map φ) := h.map_withDensity ▸ he
  have hmul := withDensity_mul₀' hd (he'.comp_aemeasurable h.aemeasurable)
  refine ⟨hmul ▸ h.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _), ?_⟩
  rw [hmul, map_withDensity_comp₀ _ h.aemeasurable he', h.map_withDensity]

/-- **The composition of changes of variables**: if `φ` carries `d μ` to `ν` and `ψ` carries
`e ν` to `ρ`, then `ψ ∘ φ` carries `d (e ∘ φ) μ` to `ρ`. -/
theorem comp (hψ : IsChangeOfVariables ψ ν e ρ) (hφ : IsChangeOfVariables φ μ d ν)
    (hd : AEMeasurable d μ) (he : AEMeasurable e ν) :
    IsChangeOfVariables (ψ ∘ φ) μ (d * e ∘ φ) ρ :=
  hψ.map_withDensity ▸ (hφ.withDensity hd he).map hψ.aemeasurable

/-- **A change of variables restricts to a preimage**: if `φ` carries `d μ` to `ν`, it carries
`d μ` on `φ⁻¹(s)` to `ν` on `s`. -/
theorem restrict_preimage [SFinite μ] (h : IsChangeOfVariables φ μ d ν) {s : Set β}
    (hs : MeasurableSet s) :
    IsChangeOfVariables φ (μ.restrict (φ ⁻¹' s)) d (ν.restrict s) where
  aemeasurable := by rw [← restrict_withDensity']; exact h.aemeasurable.restrict
  map_withDensity := by
    rw [← restrict_withDensity', ← restrict_map_of_aemeasurable h.aemeasurable hs,
      h.map_withDensity]

/-- **The product of two changes of variables** is a change of variables with the product of the
densities. -/
protected theorem prod {α' β' : Type*} [MeasurableSpace α'] [MeasurableSpace β'] {φ' : α' → β'}
    {μ' : Measure α'} [SFinite μ'] {d' : α' → ℝ≥0∞} {ν' : Measure β'}
    (h : IsChangeOfVariables φ μ d ν) (h' : IsChangeOfVariables φ' μ' d' ν')
    (hd : AEMeasurable d μ) (hd' : AEMeasurable d' μ') :
    IsChangeOfVariables (Prod.map φ φ') (μ.prod μ') (fun p ↦ d p.1 * d' p.2) (ν.prod ν') := by
  refine ⟨?_, ?_⟩ <;> rw [← prod_withDensity₀ hd hd']
  · exact h.aemeasurable.prodMap h'.aemeasurable
  · rw [← map_prod_map_of_aemeasurable _ _ h.aemeasurable h'.aemeasurable, h.map_withDensity,
      h'.map_withDensity]

/-- **The product of finitely many changes of variables** is a change of variables with the product
of the densities. -/
protected theorem pi {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] {φ : ∀ i, α i → β i} {μ : ∀ i, Measure (α i)}
    [∀ i, SigmaFinite (μ i)] {d : ∀ i, α i → ℝ≥0∞} {ν : ∀ i, Measure (β i)}
    [∀ i, SigmaFinite (ν i)] (h : ∀ i, IsChangeOfVariables (φ i) (μ i) (d i) (ν i))
    (hd : ∀ i, Measurable (d i)) :
    IsChangeOfVariables (fun x i ↦ φ i (x i)) (Measure.pi μ) (fun x ↦ ∏ i, d i (x i))
      (Measure.pi ν) := by
  have hmap (i : ι) : SigmaFinite (((μ i).withDensity (d i)).map (φ i)) := by
    rw [(h i).map_withDensity]; infer_instance
  have (i : ι) : SigmaFinite ((μ i).withDensity (d i)) := (hmap i).of_map _ (h i).aemeasurable
  refine ⟨?_, ?_⟩ <;> rw [← pi_withDensity hd]
  · exact .of_eval fun i ↦ (h i).aemeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_eval _ i)
  · rw [pi_map_pi fun i ↦ (h i).aemeasurable]
    exact congrArg _ (funext fun i ↦ (h i).map_withDensity)

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set α}

/-- **Integrability under a change of variables which is an embedding**: if `φ` carries `d μ` on
the measurable set `s` to `ν` and is a measurable embedding on `s`, then `g` is integrable for `ν`
if and only if `d • (g ∘ φ)` is integrable on `s`.  No measurability of `g` is assumed. -/
theorem integrableOn_comp_iff_of_measurableEmbedding
    (h : IsChangeOfVariables φ (μ.restrict s) d ν) (hs : MeasurableSet s)
    (hφ : MeasurableEmbedding (s.domRestrict φ)) (hd : AEMeasurable d (μ.restrict s))
    (hd' : ∀ᵐ x ∂μ.restrict s, d x < ∞) (g : β → E) :
    IntegrableOn (fun x ↦ (d x).toReal • g (φ x)) s μ ↔ Integrable g ν := by
  rw [← h.map_withDensity, ← restrict_withDensity hs,
    map_restrict_eq_map_domRestrict_comap hs hφ.measurable, hφ.integrable_map_iff,
    show g ∘ s.domRestrict φ = (g ∘ φ) ∘ ((↑) : s → α) from rfl,
    ← (MeasurableEmbedding.subtype_coe hs).integrable_map_iff, map_comap_subtype_coe hs,
    restrict_withDensity hs, integrable_withDensity_iff_integrable_smul₀' hd hd']
  rfl

/-- **The change of variables by an embedding**: if `φ` carries `d μ` on the measurable set `s` to
`ν` and is a measurable embedding on `s`, then `∫ x in s, d x • g (φ x) ∂μ = ∫ g dν` for every
function `g`. -/
theorem integral_comp_of_measurableEmbedding (h : IsChangeOfVariables φ (μ.restrict s) d ν)
    (hs : MeasurableSet s) (hφ : MeasurableEmbedding (s.domRestrict φ))
    (hd : AEMeasurable d (μ.restrict s)) (hd' : ∀ᵐ x ∂μ.restrict s, d x < ∞) (g : β → E) :
    ∫ x in s, (d x).toReal • g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_withDensity, ← restrict_withDensity hs,
    map_restrict_eq_map_domRestrict_comap hs hφ.measurable, hφ.integral_map,
    show (fun x ↦ g (s.domRestrict φ x)) = fun x : s ↦ (g ∘ φ) x from rfl,
    ← (MeasurableEmbedding.subtype_coe hs).integral_map, map_comap_subtype_coe hs,
    restrict_withDensity hs, integral_withDensity_eq_integral_toReal_smul₀ hd hd']
  rfl

end Embedding

end IsChangeOfVariables

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set α} {d : α → ℝ}

/-- An identity of measures which makes `φ`, measurable on the measurable set `s`, a change of
variables from `d μ` on `s` to `ν` on `φ '' s`. -/
theorem isChangeOfVariables_of_map_withDensity (hs : MeasurableSet s)
    (hφ : Measurable (s.domRestrict φ))
    (h : ((μ.restrict s).withDensity fun x ↦ ENNReal.ofReal (d x)).map φ = ν.restrict (φ '' s)) :
    IsChangeOfVariables φ (μ.restrict s) (fun x ↦ ENNReal.ofReal (d x)) (ν.restrict (φ '' s)) :=
  ⟨(aemeasurable_restrict_of_measurable_subtype hs hφ).mono_ac
    (withDensity_absolutelyContinuous _ _), h⟩

/-- **Integrability on an image, from an identity of measures**: if `φ` is a measurable embedding
on the measurable set `s` and the image under `φ` of the measure `d μ` on `s` is `ν` restricted to
`φ '' s`, then `g` is integrable on `φ '' s` if and only if `x ↦ d x • g (φ x)` is integrable on
`s` (`IsChangeOfVariables.integrableOn_comp_iff_of_measurableEmbedding`). -/
theorem _root_.MeasureTheory.integrableOn_image_iff_integrableOn_smul_of_map_withDensity
    (hs : MeasurableSet s) (hφ : MeasurableEmbedding (s.domRestrict φ))
    (hd : AEMeasurable (fun x ↦ ENNReal.ofReal (d x)) (μ.restrict s)) (hd0 : ∀ x ∈ s, 0 ≤ d x)
    (h : ((μ.restrict s).withDensity fun x ↦ ENNReal.ofReal (d x)).map φ = ν.restrict (φ '' s))
    (g : β → E) :
    IntegrableOn g (φ '' s) ν ↔ IntegrableOn (fun x ↦ d x • g (φ x)) s μ := by
  have hc := isChangeOfVariables_of_map_withDensity hs hφ.measurable h
  rw [IntegrableOn, ← hc.integrableOn_comp_iff_of_measurableEmbedding hs hφ hd
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrableOn_congr_fun
    (fun x hx ↦ by simp only [ENNReal.toReal_ofReal (hd0 x hx)]) hs

/-- **Change of variables on an image, from an identity of measures**: if `φ` is a measurable
embedding on the measurable set `s` and the image under `φ` of the measure `d μ` on `s` is `ν`
restricted to `φ '' s`, then `∫ y in φ '' s, g y ∂ν = ∫ x in s, d x • g (φ x) ∂μ` for every
function `g` (`IsChangeOfVariables.integral_comp_of_measurableEmbedding`). -/
theorem _root_.MeasureTheory.integral_image_eq_integral_smul_of_map_withDensity
    (hs : MeasurableSet s) (hφ : MeasurableEmbedding (s.domRestrict φ))
    (hd : AEMeasurable (fun x ↦ ENNReal.ofReal (d x)) (μ.restrict s)) (hd0 : ∀ x ∈ s, 0 ≤ d x)
    (h : ((μ.restrict s).withDensity fun x ↦ ENNReal.ofReal (d x)).map φ = ν.restrict (φ '' s))
    (g : β → E) :
    ∫ y in φ '' s, g y ∂ν = ∫ x in s, d x • g (φ x) ∂μ := by
  have hc := isChangeOfVariables_of_map_withDensity hs hφ.measurable h
  rw [← hc.integral_comp_of_measurableEmbedding hs hφ hd (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun hs fun x hx ↦ by simp only [ENNReal.toReal_ofReal (hd0 x hx)]

end Embedding

/-- **A measurable family of changes of variables onto the sections of a set** is a change of
variables on the product with the parameter onto the set: if for almost every `p` the map `φ p`
carries `d p μ` to `ν` restricted to the section of `T` at `p`, then `(p, x) ↦ (p, φ p x)` carries
`d(p, x) κ(dp) μ(dx)` to `κ ⊗ ν` restricted to `T`.  With `T` the whole space this is
`isChangeOfVariables_skewProduct`. -/
theorem isChangeOfVariables_prodMk {κ : Measure γ} [SFinite κ] [SFinite μ] [SFinite ν]
    {φ : γ → α → β} {d : γ → α → ℝ≥0∞} {T : Set (γ × β)} (hφ : Measurable (uncurry φ))
    (hd : Measurable (uncurry d)) (hT : MeasurableSet T)
    (h : ∀ᵐ p ∂κ, IsChangeOfVariables (φ p) μ (d p) (ν.restrict (Prod.mk p ⁻¹' T))) :
    IsChangeOfVariables (fun q ↦ (q.1, φ q.1 q.2)) (κ.prod μ) (uncurry d)
      ((κ.prod ν).restrict T) := by
  have hΦ : Measurable fun q : γ × α ↦ (q.1, φ q.1 q.2) := measurable_fst.prodMk hφ
  refine ⟨hΦ.aemeasurable, ?_⟩
  ext A hA
  rw [map_apply hΦ hA, withDensity_apply _ (hΦ hA), restrict_apply hA, prod_apply (hA.inter hT),
    ← lintegral_indicator (hΦ hA), lintegral_prod _ (hd.indicator (hΦ hA)).aemeasurable]
  refine lintegral_congr_ae (h.mono fun p hp ↦ ?_)
  have hA' : MeasurableSet (φ p ⁻¹' (Prod.mk p ⁻¹' A)) := (hΦ hA).preimage measurable_prodMk_left
  have := congrArg (· (Prod.mk p ⁻¹' A)) hp.map_withDensity
  rw [map_apply_of_aemeasurable hp.aemeasurable (measurable_prodMk_left hA),
    withDensity_apply _ hA', restrict_apply (measurable_prodMk_left hA),
    ← lintegral_indicator hA'] at this
  exact this

/-- **A measurable family of changes of variables** is a change of variables on the product with
the parameter (the analogue of `MeasureTheory.MeasurePreserving.skew_product`): if for almost
every `p` the map `φ p` carries `d p μ` to `ν`, then `(p, x) ↦ (p, φ p x)` carries
`d(p, x) κ(dp) μ(dx)` to `κ ⊗ ν`. -/
theorem isChangeOfVariables_skewProduct {κ : Measure γ} [SFinite κ] [SFinite μ] [SFinite ν]
    {φ : γ → α → β} {d : γ → α → ℝ≥0∞} (hφ : Measurable (uncurry φ))
    (hd : Measurable (uncurry d)) (h : ∀ᵐ p ∂κ, IsChangeOfVariables (φ p) μ (d p) ν) :
    IsChangeOfVariables (fun q ↦ (q.1, φ q.1 q.2)) (κ.prod μ) (uncurry d) (κ.prod ν) := by
  simpa only [Set.preimage_univ, restrict_univ] using
    isChangeOfVariables_prodMk hφ hd MeasurableSet.univ (ν := ν) (T := Set.univ)
      (by simpa only [Set.preimage_univ, restrict_univ] using h)

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **An invertible linear map is a change of variables**: for an additive Haar measure `μ` on a
finite-dimensional real vector space and a linear map `f` with `det f ≠ 0`, `f` carries
`|det f| μ` to `μ`. -/
theorem isChangeOfVariables_linearMap {f : E →ₗ[ℝ] E} (hf : LinearMap.det f ≠ 0) :
    IsChangeOfVariables f μ (fun _ ↦ ENNReal.ofReal |LinearMap.det f|) μ := by
  have hm : Measurable f := f.continuous_of_finiteDimensional.measurable
  refine ⟨hm.aemeasurable, ?_⟩
  rw [withDensity_const, Measure.map_smul, map_linearMap_addHaar_eq_smul_addHaar μ hf, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hf, abs_one,
    ENNReal.ofReal_one, one_smul]
  exact hm.aemeasurable

/-- **The scaling of a vector space is a change of variables**: for an additive Haar measure `μ`
on a finite-dimensional real vector space `E` and `r ≠ 0`, `x ↦ r x` carries `|r|^{dim E} μ` to
`μ`. -/
theorem isChangeOfVariables_const_smul {r : ℝ} (hr : r ≠ 0) :
    IsChangeOfVariables (r • ·) μ (fun _ ↦ ENNReal.ofReal |r ^ Module.finrank ℝ E|) μ := by
  have h := isChangeOfVariables_linearMap μ (f := r • LinearMap.id)
    (by simpa [LinearMap.det_smul] using pow_ne_zero _ hr)
  rwa [LinearMap.det_smul, LinearMap.det_id, mul_one] at h

end Linear

end MeasureTheory.Measure
