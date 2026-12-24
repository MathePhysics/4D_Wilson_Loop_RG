module

public import CoreLean.RAF17

@[expose] public section

/-! # `prop:action-fluctuation`, RAF18: vanishing to the third order under composition

The proof of `prop:action-fluctuation`, *the order of `𝖶`*: "`½⟨𝒜₁, Γ𝒜₁⟩` [vanishes] to the fourth, and
`𝖵_π(𝒜₁ + 𝔄)`, the composition of a function vanishing to the third order with one vanishing at `0`, to the third". In
the library's form of "vanishing to the third order" (`RetainedPotentialCubic`: `f 0 = 0`, `f'(0) = 0`, `f''(0) = 0`):
for `F`, `h` twice continuously differentiable at `0` with `h 0 = 0`, `F 0 = 0`, `F'(0) = 0` and
`F''(0)(h'(0)u, h'(0)v) = 0`, the composition `F ∘ h` vanishes to the third order. The second derivative of `F ∘ h` at
`0` is `F''(0)(h'(0)·, h'(0)·) + F'(0)h''(0)` (`HasFDerivAt.clm_comp`).
* `cubic_comp`. -/

namespace CoreLean.WalkLocal

open Filter Topology

noncomputable section

/-- **Vanishing to the third order under composition.** -/
theorem cubic_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : F → ℂ} {h : E → F} (hh0 : h 0 = 0) (hf : ContDiffAt ℂ 2 f 0) (hh : ContDiffAt ℂ 2 h 0)
    (hf0 : f 0 = 0) (hf1 : fderiv ℂ f 0 = 0)
    (hf2 : ∀ u v, fderiv ℂ (fderiv ℂ f) 0 (fderiv ℂ h 0 u) (fderiv ℂ h 0 v) = 0) :
    RetainedPotentialCubic (f ∘ h) := by
  have hf' : ContDiffAt ℂ 2 f (h 0) := by rw [hh0]; exact hf
  -- first derivatives near `0`
  have hdf : ∀ᶠ y in 𝓝 (0 : F), DifferentiableAt ℂ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hdh : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ h x :=
    (hh.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hhc : ContinuousAt h 0 := hh.continuousAt
  have hdf' : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ f (h x) := by
    have := hhc.eventually (hh0.symm ▸ hdf)
    exact this
  have hEq : fderiv ℂ (f ∘ h) =ᶠ[𝓝 0] fun x => (fderiv ℂ f (h x)).comp (fderiv ℂ h x) := by
    filter_upwards [hdh, hdf'] with x hx hfx
    exact fderiv_comp x hfx hx
  refine ⟨?_, ?_, ?_⟩
  · simp only [Function.comp_apply, hh0, hf0]
  · rw [hEq.eq_of_nhds, hh0, hf1, ContinuousLinearMap.zero_comp]
  · rw [hEq.fderiv_eq]
    -- the two factors and their derivatives at `0`
    have hD1 : DifferentiableAt ℂ (fderiv ℂ f) (h 0) :=
      (hf'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hD2 : DifferentiableAt ℂ (fderiv ℂ h) 0 :=
      (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hA : HasFDerivAt (fun x => fderiv ℂ f (h x)) ((fderiv ℂ (fderiv ℂ f) (h 0)).comp (fderiv ℂ h 0)) 0 :=
      hD1.hasFDerivAt.comp 0 (hh.differentiableAt (by norm_num)).hasFDerivAt
    have hB := hD2.hasFDerivAt
    have hC := hA.clm_comp hB
    rw [hC.fderiv]
    ext v u
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply]
    rw [hh0, hf1, hf2]
    simp

end

end CoreLean.WalkLocal
