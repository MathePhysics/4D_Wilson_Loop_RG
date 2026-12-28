module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section

/-! # The density of an invariant measure

BALABAN_CORE.tex, proof of `lem:collected-terms`(iii): if a measure `p ν` and the reference measure `ν` are invariant under a
homeomorphism `T`, then `p ∘ T = p` at the points of every open set which `T` maps into itself and on which `p` is
continuous, provided that `ν` is positive on the open sets. -/

open MeasureTheory Set

namespace CoreLean

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}

/-- **The density of an invariant measure is invariant at the points of continuity.** -/
theorem density_comp_eqOn [SigmaFinite ν] [ν.IsOpenPosMeasure] (T : X ≃ₜ X) (hT : MeasurePreserving T ν ν)
    {p : X → ℝ} (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hinv : (ν.withDensity fun x => ENNReal.ofReal (p x)).map T = ν.withDensity fun x => ENNReal.ofReal (p x))
    {U : Set X} (hU : IsOpen U) (hpU : ContinuousOn p U) (hTU : MapsTo T U U) :
    EqOn (p ∘ T) p U := by
  have hf : Measurable fun x => ENNReal.ofReal (p x) := hp.ennreal_ofReal
  have key : (ν.withDensity fun x => ENNReal.ofReal (p (T x))) = ν.withDensity fun x => ENNReal.ofReal (p x) := by
    refine Measure.ext fun A hA => ?_
    have hs : MeasurableSet (T '' A) := T.measurableEmbedding.measurableSet_image.2 hA
    have e : T ⁻¹' (T '' A) = A := preimage_image_eq A T.injective
    have h1 := hT.setLIntegral_comp_preimage hs hf
    have h2 := congrArg (fun μ : Measure X => μ (T '' A)) hinv
    rw [e] at h1
    simp only [Measure.map_apply hT.measurable hs, e, withDensity_apply _ hs, withDensity_apply _ hA] at h2
    rw [withDensity_apply _ hA, withDensity_apply _ hA, h1, h2]
  have h3 := (withDensity_eq_iff_of_sigmaFinite (hf.comp hT.measurable).aemeasurable hf.aemeasurable).1 key
  have h4 : p ∘ T =ᵐ[ν.restrict U] p := ae_restrict_of_ae (h3.mono fun x hx => by
    have h : ENNReal.ofReal (p (T x)) = ENNReal.ofReal (p x) := hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hp0 _) (hp0 _)).1 h)
  exact Measure.eqOn_open_of_ae_eq h4 hU (hpU.comp T.continuous.continuousOn hTU) hpU

/-- **The local form**: a measure `μ` invariant under `T` which has on an open set `U = T⁻¹(U)` a density with respect to `ν`, continuous and nonnegative
on `U`: this density is invariant at every point of `U`. -/
theorem density_comp_eqOn_of_restrict [SigmaFinite ν] [ν.IsOpenPosMeasure] {μ : Measure X} (T : X ≃ₜ X) (hT : MeasurePreserving T ν ν)
    (hinv : μ.map T = μ) {p : X → ℝ} {U : Set X} (hU : IsOpen U) (hp0 : ∀ x ∈ U, 0 ≤ p x) (hpU : ContinuousOn p U)
    (hd : ∀ A ⊆ U, MeasurableSet A → μ A = ∫⁻ x in A, ENNReal.ofReal (p x) ∂ν) (hTU : T ⁻¹' U = U) : EqOn (p ∘ T) p U := by
  classical
  have hTm : MapsTo T U U := fun x hx => (hTU.symm ▸ hx : x ∈ T ⁻¹' U)
  have hq : Measurable (U.indicator p) := by
    rw [← piecewise_eq_indicator]
    exact hpU.measurable_piecewise continuousOn_const hU.measurableSet
  have hq0 : ∀ x, 0 ≤ U.indicator p x := fun x => indicator_nonneg hp0 x
  have e : (ν.withDensity fun x => ENNReal.ofReal (U.indicator p x)) = μ.restrict U := by
    refine Measure.ext fun A hA => ?_
    have h1 : (fun x => ENNReal.ofReal (U.indicator p x)) = U.indicator fun x => ENNReal.ofReal (p x) := funext fun x => by
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
    rw [withDensity_apply _ hA, h1, setLIntegral_indicator hU.measurableSet, Measure.restrict_apply hA, inter_comm A U,
      hd _ inter_subset_left (hU.measurableSet.inter hA)]
  have hinv' : (ν.withDensity fun x => ENNReal.ofReal (U.indicator p x)).map T = ν.withDensity fun x => ENNReal.ofReal (U.indicator p x) := by
    rw [e]
    refine Measure.ext fun A hA => ?_
    have h2 := congrArg (fun m : Measure X => m (A ∩ U)) hinv
    simp only [Measure.map_apply hT.measurable (hA.inter hU.measurableSet), preimage_inter, hTU] at h2
    rw [Measure.map_apply hT.measurable hA, Measure.restrict_apply (hT.measurable hA), Measure.restrict_apply hA, h2]
  have h3 := density_comp_eqOn T hT hq hq0 hinv' hU (hpU.congr fun x hx => indicator_of_mem hx p) hTm
  intro x hx
  have h4 := h3 hx
  rwa [Function.comp_apply, indicator_of_mem (hTm hx), indicator_of_mem hx] at h4

end CoreLean
