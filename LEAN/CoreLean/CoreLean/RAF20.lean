module

public import CoreLean.RAF19

@[expose] public section

/-! # `prop:action-fluctuation`, RAF20: the order of `𝖶`

`𝖶(𝔟) = ½⟨𝒜₁, Γ𝒜₁⟩ + 𝖵_π(𝒜₁ + 𝔄)`, `𝔄 = H₁𝔟`, `𝒜₁ = 𝒜₁(𝔄)`, is holomorphic at `0` and vanishes to the third order
there (`RetainedPotentialCubic`, the library's form of the statement for `prop:potential`):
`½⟨𝒜₁, Γ𝒜₁⟩` because `𝒜₁(0) = 0` and `𝒜₁'(0) = 0` (RAF19) and the quadratic form `½⟨·, Γ·⟩` vanishes with its
derivative at `0`; `𝖵_π(𝒜₁ + 𝔄)` because `𝖵_π` vanishes to the third order (`prop:potential`) and `𝒜₁ + 𝔄` vanishes at
`0`; both by `cubic_comp` (RAF18), and their sum by `cubic_add`.
* `cubic_add`, `cubic_congr`, `bilinear_cubic`. The statement for `𝖶` itself is in RAF21. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet RetainedGauge RetainedVariational SFBounds ConcretePairing CompressedInverse
open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The sum of two functions vanishing to the third order. -/
theorem cubic_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f₁ f₂ : E → ℂ}
    (h₁ : ContDiffAt ℂ 2 f₁ 0) (h₂ : ContDiffAt ℂ 2 f₂ 0) (c₁ : RetainedPotentialCubic f₁)
    (c₂ : RetainedPotentialCubic f₂) : RetainedPotentialCubic (fun x => f₁ x + f₂ x) := by
  have hd₁ : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ f₁ x :=
    (h₁.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hd₂ : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ f₂ x :=
    (h₂.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hEq : fderiv ℂ (fun x => f₁ x + f₂ x) =ᶠ[𝓝 0] fun x => fderiv ℂ f₁ x + fderiv ℂ f₂ x := by
    filter_upwards [hd₁, hd₂] with x hx₁ hx₂
    exact fderiv_add hx₁ hx₂
  have hD₁ : DifferentiableAt ℂ (fderiv ℂ f₁) 0 :=
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD₂ : DifferentiableAt ℂ (fderiv ℂ f₂) 0 :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [c₁.1, c₂.1, add_zero]
  · rw [hEq.eq_of_nhds, c₁.2.1, c₂.2.1, add_zero]
  · rw [hEq.fderiv_eq]
    have e : (fun x => fderiv ℂ f₁ x + fderiv ℂ f₂ x) = fderiv ℂ f₁ + fderiv ℂ f₂ := rfl
    rw [e, fderiv_add hD₁ hD₂, c₁.2.2, c₂.2.2, add_zero]

/-- Vanishing to the third order is a local property at `0`. -/
theorem cubic_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f₁ f₂ : E → ℂ}
    (h : f₁ =ᶠ[𝓝 0] f₂) (c : RetainedPotentialCubic f₂) : RetainedPotentialCubic f₁ :=
  ⟨h.eq_of_nhds.trans c.1, h.fderiv_eq.trans c.2.1, h.fderiv.fderiv_eq.trans c.2.2⟩

/-- **A quadratic form composed with a function vanishing to the second order vanishes to the third order.** -/
theorem bilinear_cubic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (Bc : F →L[ℂ] F →L[ℂ] ℂ) (Γc : F →L[ℂ] F) {g : E → F} (hg : ContDiffAt ℂ 2 g 0)
    (hg0 : g 0 = 0) (hg1 : fderiv ℂ g 0 = 0) :
    RetainedPotentialCubic (fun x => (1 / 2 : ℂ) * Bc (g x) (Γc (g x))) := by
  let Q : F → ℂ := fun y => (1 / 2 : ℂ) * Bc y (Γc y)
  have hQa : ∀ y, AnalyticAt ℂ Q y := fun y => by
    have h1 : AnalyticAt ℂ (fun y : F => (y, Γc y)) y := analyticAt_id.prod (Γc.analyticAt y)
    have h2 := (Bc.analyticAt_bilinear (y, Γc y)).comp_of_eq h1 rfl
    exact analyticAt_const.mul h2
  have hQ : ContDiffAt ℂ 2 Q 0 := (hQa 0).contDiffAt
  have hQ1 : fderiv ℂ Q 0 = 0 := by
    have hc : HasFDerivAt (fun y : F => Bc y) Bc 0 := Bc.hasFDerivAt
    have hu : HasFDerivAt (fun y : F => Γc y) Γc 0 := Γc.hasFDerivAt
    have hp := (hc.clm_apply hu).const_mul (1 / 2 : ℂ)
    rw [hp.fderiv]
    simp only [map_zero, ContinuousLinearMap.zero_comp, zero_add]
    ext; simp
  have h := cubic_comp (f := Q) (h := g) hg0 hQ hg (by simp [Q]) hQ1
    (fun u v => by rw [hg1]; simp)
  exact h

end

end CoreLean.WalkLocal
