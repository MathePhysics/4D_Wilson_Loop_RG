module

public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Derivatives of inverses of units, and of products with a factor vanishing at the point

Two small facts of the calculus of normed algebras, for maps on a normed space `E`.

* In a normed algebra `A` with summable geometric series (for instance a complete one), the
  inverse `Ring.inverse` has the derivative `h ↦ -x⁻¹ h x⁻¹` at every unit `x`
  (`hasFDerivAt_ringInverse`).  So where `g` has the derivative `g'` and `g x` is a unit,
  `p ↦ Ring.inverse (g p)` has the derivative `h ↦ -(g x)⁻¹ g'(h) (g x)⁻¹`
  (`HasFDerivAt.ringInverse`), and so do the inverses of a family of units
  (`HasFDerivAt.val_units_inv`).
* If `f x = 0`, the product `g f` of a map `f` differentiable at `x` with a map `g` that is only
  continuous at `x` is differentiable at `x`, with the derivative `h ↦ g(x) f'(h)`
  (`ContinuousAt.hasFDerivAt_mul_of_eq_zero`).

Mathlib candidates, for `Mathlib/Analysis/Calculus/FDeriv/Mul.lean`.  The analytic counterparts
of the first are `AnalyticAt.ringInverse`, `AnalyticAt.val_units_inv`; the forms for curves are in
`ForMathlib/Analysis/Calculus/Deriv/Mul.lean`.

## Main statements

* `HasFDerivAt.ringInverse`, `HasFDerivAt.val_units_inv`: the derivative of the inverses.
* `ContinuousAt.hasFDerivAt_mul_of_eq_zero`: `D(g f)(x) = g(x) Df(x)` where `f(x) = 0`.
-/

@[expose] public section

open Filter Topology Asymptotics

variable {𝕜 E A : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedRing A] [NormedAlgebra 𝕜 A]

section Inverse

variable [HasSummableGeomSeries A]

/-- **The derivative of the inverse of a map where its value is a unit**: where `g` has the
derivative `g'` and `g x` is a unit, `p ↦ Ring.inverse (g p)` has the derivative
`h ↦ -(g x)⁻¹ g'(h) (g x)⁻¹` (`hasFDerivAt_ringInverse`). -/
theorem HasFDerivAt.ringInverse {g : E → A} {g' : E →L[𝕜] A} {x : E} (hg : HasFDerivAt g g' x)
    (hx : IsUnit (g x)) :
    HasFDerivAt (fun p ↦ Ring.inverse (g p))
      ((-ContinuousLinearMap.mulLeftRight 𝕜 A (Ring.inverse (g x)) (Ring.inverse (g x))).comp
        g') x := by
  obtain ⟨u, hu⟩ := hx
  have h := hasFDerivAt_ringInverse (𝕜 := 𝕜) u
  rw [hu] at h
  rw [← hu, Ring.inverse_unit]
  exact h.comp x hg

/-- **The derivative of the inverses of a family of units**: where `p ↦ (g p : A)` has the
derivative `g'`, `p ↦ ((g p)⁻¹ : A)` has the derivative `h ↦ -(g x)⁻¹ g'(h) (g x)⁻¹`. -/
theorem HasFDerivAt.val_units_inv {g : E → Aˣ} {g' : E →L[𝕜] A} {x : E}
    (hg : HasFDerivAt (fun p ↦ (g p : A)) g' x) :
    HasFDerivAt (fun p ↦ (((g p)⁻¹ : Aˣ) : A))
      ((-ContinuousLinearMap.mulLeftRight 𝕜 A ↑(g x)⁻¹ ↑(g x)⁻¹).comp g') x := by
  simpa only [Ring.inverse_unit] using hg.ringInverse (g x).isUnit

end Inverse

/-- **The derivative of a product whose second factor vanishes at the point**: if `f x = 0`, `f`
has the derivative `f'` at `x` and `g` is continuous at `x`, then `p ↦ g p * f p` has the
derivative `h ↦ g x * f' h` at `x`: `g (x + h) f (x + h) - g x f' h` is
`g (x + h) (f (x + h) - f x - f' h) + (g (x + h) - g x) f' h = o(h)`. -/
theorem ContinuousAt.hasFDerivAt_mul_of_eq_zero {f g : E → A} {f' : E →L[𝕜] A} {x : E}
    (hg : ContinuousAt g x) (hf : HasFDerivAt f f' x) (h0 : f x = 0) :
    HasFDerivAt (fun p ↦ g p * f p) ((ContinuousLinearMap.mul 𝕜 A (g x)).comp f') x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  have hx : Tendsto (fun h : E ↦ x + h) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds.add tendsto_id : Tendsto (fun h : E ↦ x + h) (𝓝 0) (𝓝 (x + 0)))
  have hc : Tendsto (fun h ↦ g (x + h)) (𝓝 0) (𝓝 (g x)) := hg.tendsto.comp hx
  have hg0 : Tendsto (fun h ↦ g (x + h) - g x) (𝓝 0) (𝓝 0) := by
    simpa using hc.sub_const (g x)
  have h₁ : (fun h ↦ g (x + h) * (f (x + h) - f x - f' h)) =o[𝓝 0] fun h ↦ h :=
    ((hc.isBigO_one ℝ).mul_isLittleO hf.norm_right |>.congr_right fun _ ↦ one_mul _).of_norm_right
  have h₂ : (fun h ↦ (g (x + h) - g x) * f' h) =o[𝓝 0] fun h ↦ h :=
    (((isLittleO_one_iff ℝ).2 hg0).mul_isBigO (f'.isBigO_id _).norm_right
      |>.congr_right fun _ ↦ one_mul _).of_norm_right
  refine (h₁.add h₂).congr_left fun h ↦ ?_
  simp [h0, mul_sub, sub_mul]
