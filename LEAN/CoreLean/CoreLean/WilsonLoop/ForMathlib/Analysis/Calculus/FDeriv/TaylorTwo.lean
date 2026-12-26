module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.VanishingOrder

/-!
# The derivatives at a point of an expansion of the second order

If `f(y) = c + ℓ (y - x₀) + ½ b(y - x₀, y - x₀) + W(y)` near `x₀`, with `ℓ` continuous linear, `b`
continuous bilinear and `W` of class `C²` at `x₀` with `W(y) = O(‖y - x₀‖³)`, then `f` is of class
`C²` at `x₀`, `Df(x₀) = ℓ` and `D²f(x₀)(u, v) = ½ (b(u, v) + b(v, u))`.  This is the converse of
`AnalyticAt.isBigO_sub_taylor_two`: the derivatives of a function are read off an expansion with a
remainder of the third order, as in Core `prop:action-fluctuation`
(`Continuum Limit Drafts/BALABAN_CORE.tex`).

## Main statements

* `ContinuousLinearMap.hasFDerivAt_apply_self`: `D(y ↦ b(y, y))(x) = b(x, ·) + b(·, x)`.
* `ContinuousLinearMap.fderiv_fderiv_apply_self`: `D²(y ↦ b(y, y))(x)(u, v) = b(u, v) + b(v, u)`.
* `contDiffAt_of_eventuallyEq_taylor_two`, `fderiv_eq_of_eventuallyEq_taylor_two`,
  `fderiv_fderiv_apply_eq_of_eventuallyEq_taylor_two`: the class and the derivatives of the first
  and the second order of an expansion of the second order with a remainder `O(‖y - x₀‖³)`.
-/

@[expose] public section

open Filter Asymptotics ContinuousLinearMap
open scoped Topology

section Bilinear

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The derivative of the diagonal of a continuous bilinear map**:
`D(y ↦ b(y, y))(x) = b(x, ·) + b(·, x)` (`ContinuousLinearMap.hasFDerivAt_of_bilinear`). -/
theorem ContinuousLinearMap.hasFDerivAt_apply_self (b : E →L[𝕜] E →L[𝕜] F) (x : E) :
    HasFDerivAt (fun y ↦ b y y) (b x + b.flip x) x := by
  refine (b.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)).congr_fderiv ?_
  ext u
  simp

/-- **The second derivative of the diagonal of a continuous bilinear map**:
`D²(y ↦ b(y, y))(x)(u, v) = b(u, v) + b(v, u)`. -/
theorem ContinuousLinearMap.fderiv_fderiv_apply_self (b : E →L[𝕜] E →L[𝕜] F) (x u v : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ b y y) x u v = b u v + b v u := by
  have h : fderiv 𝕜 (fun y ↦ b y y) = ⇑(b + b.flip) :=
    funext fun y ↦ (b.hasFDerivAt_apply_self y).fderiv
  rw [h, (b + b.flip).fderiv]
  rfl

end Bilinear

section TaylorTwo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f W : E → F} {x₀ : E} {c : F} {ℓ : E →L[ℝ] F} {b : E →L[ℝ] E →L[ℝ] F}

/-- The polynomial `c + ℓ (y - x₀) + b(y - x₀, y - x₀)` has the derivative
`ℓ + (b + b^t)(y - x₀)` at every `y`. -/
private theorem hasFDerivAt_taylor_two (y : E) :
    HasFDerivAt (fun y ↦ c + ℓ (y - x₀) + b (y - x₀) (y - x₀)) (ℓ + (b + b.flip) (y - x₀)) y := by
  refine (((hasFDerivAt_const c y).add (ℓ.hasFDerivAt.comp y (hasFDerivAt_sub_const x₀))).add
    ((b.hasFDerivAt_apply_self (y - x₀)).comp y (hasFDerivAt_sub_const x₀))).congr_fderiv ?_
  ext u
  simp

private theorem contDiff_taylor_two :
    ContDiff ℝ 2 fun y ↦ c + ℓ (y - x₀) + (2 : ℝ)⁻¹ • b (y - x₀) (y - x₀) :=
  (contDiff_const.add (ℓ.contDiff.comp (contDiff_id.sub contDiff_const))).add
    (((b.contDiff.comp (contDiff_id.sub contDiff_const)).clm_apply
      (contDiff_id.sub contDiff_const)).const_smul _)

/-- The expansion with the bilinear map `½ b`. -/
private theorem eventuallyEq_taylor_two_smul
    (hf : f =ᶠ[𝓝 x₀] fun y ↦ c + ℓ (y - x₀) + (2 : ℝ)⁻¹ • b (y - x₀) (y - x₀) + W y) :
    f =ᶠ[𝓝 x₀] fun y ↦ (c + ℓ (y - x₀) + ((2 : ℝ)⁻¹ • b) (y - x₀) (y - x₀)) + W y := by
  simpa using hf

/-- **An expansion of the second order is of class `C²`**: if
`f(y) = c + ℓ (y - x₀) + ½ b(y - x₀, y - x₀) + W(y)` near `x₀`, with `W` of class `C²` at `x₀`,
then `f` is of class `C²` at `x₀`. -/
theorem contDiffAt_of_eventuallyEq_taylor_two (hW : ContDiffAt ℝ 2 W x₀)
    (hf : f =ᶠ[𝓝 x₀] fun y ↦ c + ℓ (y - x₀) + (2 : ℝ)⁻¹ • b (y - x₀) (y - x₀) + W y) :
    ContDiffAt ℝ 2 f x₀ :=
  (contDiff_taylor_two.contDiffAt.add hW).congr_of_eventuallyEq hf

/-- **The derivative of an expansion of the second order**: if
`f(y) = c + ℓ (y - x₀) + ½ b(y - x₀, y - x₀) + W(y)` near `x₀`, with `W(y) = O(‖y - x₀‖³)`, then
`Df(x₀) = ℓ`. -/
theorem fderiv_eq_of_eventuallyEq_taylor_two (hWO : W =O[𝓝 x₀] fun y ↦ ‖y - x₀‖ ^ 3)
    (hf : f =ᶠ[𝓝 x₀] fun y ↦ c + ℓ (y - x₀) + (2 : ℝ)⁻¹ • b (y - x₀) (y - x₀) + W y) :
    fderiv ℝ f x₀ = ℓ := by
  have hP := hasFDerivAt_taylor_two (x₀ := x₀) (c := c) (ℓ := ℓ) (b := (2 : ℝ)⁻¹ • b) x₀
  rw [sub_self, map_zero, add_zero] at hP
  rw [(eventuallyEq_taylor_two_smul hf).fderiv_eq,
    (hP.fun_add (hWO.hasFDerivAt (by norm_num))).fderiv, add_zero]

/-- **The second derivative of an expansion of the second order**: if
`f(y) = c + ℓ (y - x₀) + ½ b(y - x₀, y - x₀) + W(y)` near `x₀`, with `W` of class `C²` at `x₀` and
`W(y) = O(‖y - x₀‖³)`, then `D²f(x₀)(u, v) = ½ (b(u, v) + b(v, u))`. -/
theorem fderiv_fderiv_apply_eq_of_eventuallyEq_taylor_two (hW : ContDiffAt ℝ 2 W x₀)
    (hWO : W =O[𝓝 x₀] fun y ↦ ‖y - x₀‖ ^ 3)
    (hf : f =ᶠ[𝓝 x₀] fun y ↦ c + ℓ (y - x₀) + (2 : ℝ)⁻¹ • b (y - x₀) (y - x₀) + W y)
    (u v : E) :
    fderiv ℝ (fderiv ℝ f) x₀ u v = (2 : ℝ)⁻¹ • (b u v + b v u) := by
  set b' : E →L[ℝ] E →L[ℝ] F := (2 : ℝ)⁻¹ • b
  set P : E → F := fun y ↦ c + ℓ (y - x₀) + b' (y - x₀) (y - x₀)
  -- the derivative of `P` is affine, with the derivative `b' + b'^t`
  have hDP : fderiv ℝ P = fun y ↦ ℓ + (b' + b'.flip) (y - x₀) :=
    funext fun y ↦ (hasFDerivAt_taylor_two y).fderiv
  have hP₂ : fderiv ℝ (fderiv ℝ P) x₀ = b' + b'.flip := by
    rw [hDP]
    simpa using (((b' + b'.flip).hasFDerivAt.comp x₀ (hasFDerivAt_sub_const x₀)).const_add
      ℓ).fderiv
  have hPc : ContDiffAt ℝ 2 P x₀ := by
    simpa [P, b'] using (contDiff_taylor_two (x₀ := x₀) (c := c) (ℓ := ℓ) (b := b)).contDiffAt
  rw [(eventuallyEq_taylor_two_smul hf).fderiv.fderiv_eq, fderiv_fderiv_add hPc hW, add_apply,
    add_apply, hWO.fderiv_fderiv_eq_zero (by norm_num) hW, hP₂]
  simp [b', smul_add]

end TaylorTwo
