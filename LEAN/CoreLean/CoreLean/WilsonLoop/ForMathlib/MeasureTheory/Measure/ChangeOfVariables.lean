module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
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
restrict to a preimage (`IsChangeOfVariables.restrict_preimage`); and a family of them, measurable
in a parameter, is one on the product with the parameter
(`MeasureTheory.Measure.isChangeOfVariables_prodMk`).  The scaling of a finite-dimensional real
vector space by `r ≠ 0` is one for an additive Haar measure (`isChangeOfVariables_const_smul`).

## Main definitions

* `MeasureTheory.Measure.IsChangeOfVariables φ μ d ν`: `φ` carries `μ` with the density `d` to `ν`.

## Main statements

* `MeasureTheory.Measure.IsChangeOfVariables.lintegral_comp`,
  `MeasureTheory.Measure.IsChangeOfVariables.integral_comp`: the formulas of the change of
  variables.
* `MeasureTheory.Measure.IsChangeOfVariables.comp`: the composition.
* `MeasureTheory.Measure.isChangeOfVariables_prodMk`: a measurable family of changes of variables.
* `MeasureTheory.Measure.isChangeOfVariables_const_smul`: the scaling of a vector space.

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

namespace IsChangeOfVariables

/-- A measurable change of variables preserves the measure with the density. -/
theorem measurePreserving (h : IsChangeOfVariables φ μ d ν) (hφ : Measurable φ) :
    MeasurePreserving φ (μ.withDensity d) ν :=
  ⟨hφ, h.map_withDensity⟩

/-- The density matters almost everywhere only. -/
theorem congr_density (h : IsChangeOfVariables φ μ d ν) (hd : d =ᵐ[μ] d') :
    IsChangeOfVariables φ μ d' ν :=
  ⟨withDensity_congr_ae hd ▸ h.aemeasurable, withDensity_congr_ae hd ▸ h.map_withDensity⟩

/-- The map matters almost everywhere only. -/
theorem congr_map (h : IsChangeOfVariables φ μ d ν) (hφ : φ =ᵐ[μ.withDensity d] φ') :
    IsChangeOfVariables φ' μ d ν :=
  ⟨h.aemeasurable.congr hφ, by rw [← map_congr hφ, h.map_withDensity]⟩

/-- **The change of variables for lower integrals**: `∫⁻ g dν = ∫⁻ d (g ∘ φ) dμ`. -/
theorem lintegral_comp (h : IsChangeOfVariables φ μ d ν) (hd : AEMeasurable d μ)
    {g : β → ℝ≥0∞} (hg : AEMeasurable g ν) :
    ∫⁻ y, g y ∂ν = ∫⁻ x, d x * g (φ x) ∂μ := by
  rw [← h.map_withDensity] at hg ⊢
  rw [lintegral_map' hg h.aemeasurable]
  exact lintegral_withDensity_eq_lintegral_mul₀' hd (hg.comp_aemeasurable h.aemeasurable)

/-- **The change of variables for integrals**: `∫ g dν = ∫ d • (g ∘ φ) dμ`, for a function `g`
with values in a real normed space and an almost everywhere finite density. -/
theorem integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsChangeOfVariables φ μ d ν) (hd : AEMeasurable d μ) (hd' : ∀ᵐ x ∂μ, d x < ∞)
    {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ y, g y ∂ν = ∫ x, (d x).toReal • g (φ x) ∂μ := by
  rw [← h.map_withDensity] at hg ⊢
  rw [integral_map h.aemeasurable hg, integral_withDensity_eq_integral_toReal_smul₀ hd hd']

/-- **The composition of changes of variables**: if `φ` carries `d μ` to `ν` and `ψ` carries
`e ν` to `ρ`, then `ψ ∘ φ` carries `d (e ∘ φ) μ` to `ρ`. -/
theorem comp (hψ : IsChangeOfVariables ψ ν e ρ) (hφ : IsChangeOfVariables φ μ d ν)
    (hd : AEMeasurable d μ) (he : AEMeasurable e ν) :
    IsChangeOfVariables (ψ ∘ φ) μ (d * e ∘ φ) ρ := by
  have he' : AEMeasurable e ((μ.withDensity d).map φ) := hφ.map_withDensity ▸ he
  have hmap : ((μ.withDensity d).withDensity (e ∘ φ)).map φ = ν.withDensity e := by
    rw [map_withDensity_comp₀ _ hφ.aemeasurable he', hφ.map_withDensity]
  have hφ' : AEMeasurable φ ((μ.withDensity d).withDensity (e ∘ φ)) :=
    hφ.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hψ' : AEMeasurable ψ (((μ.withDensity d).withDensity (e ∘ φ)).map φ) :=
    hmap ▸ hψ.aemeasurable
  have hmul := withDensity_mul₀' hd (he'.comp_aemeasurable hφ.aemeasurable)
  refine ⟨hmul ▸ hψ'.comp_aemeasurable hφ', ?_⟩
  rw [hmul, ← AEMeasurable.map_map_of_aemeasurable hψ' hφ', hmap, hψ.map_withDensity]

/-- **A change of variables restricts to a preimage**: if `φ` carries `d μ` to `ν`, it carries
`d μ` on `φ⁻¹(s)` to `ν` on `s`. -/
theorem restrict_preimage [SFinite μ] (h : IsChangeOfVariables φ μ d ν) {s : Set β}
    (hs : MeasurableSet s) :
    IsChangeOfVariables φ (μ.restrict (φ ⁻¹' s)) d (ν.restrict s) where
  aemeasurable := by rw [← restrict_withDensity']; exact h.aemeasurable.restrict
  map_withDensity := by
    rw [← restrict_withDensity', ← restrict_map_of_aemeasurable h.aemeasurable hs,
      h.map_withDensity]

end IsChangeOfVariables

/-- **A measurable family of changes of variables** is a change of variables on the product with
the parameter: if for almost every `p` the map `φ p` carries `d p μ` to `ν` restricted to the
section of `T` at `p`, then `(p, x) ↦ (p, φ p x)` carries `d(p, x) κ(dp) μ(dx)` to `κ ⊗ ν`
restricted to `T`. -/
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

/-- **The scaling of a vector space is a change of variables**: for an additive Haar measure `μ`
on a finite-dimensional real vector space `E` and `r ≠ 0`, `x ↦ r x` carries `|r|^{dim E} μ` to
`μ`. -/
theorem isChangeOfVariables_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {r : ℝ} (hr : r ≠ 0) :
    IsChangeOfVariables (r • ·) μ (fun _ ↦ ENNReal.ofReal |r ^ Module.finrank ℝ E|) μ := by
  refine ⟨(measurable_const_smul r).aemeasurable, ?_⟩
  rw [withDensity_const, Measure.map_smul _ (measurable_const_smul r).aemeasurable,
    map_addHaar_smul μ hr, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
    mul_inv_cancel₀ (pow_ne_zero _ hr), abs_one, ENNReal.ofReal_one, one_smul]

end MeasureTheory.Measure
