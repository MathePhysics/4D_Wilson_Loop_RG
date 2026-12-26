module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.VanishingOrder

/-!
# The derivatives at a point of an expansion of the second order

If `f(y) = c + ℓ y + ½ b(y, y) + W(y)` near `0`, with `ℓ` continuous linear, `b` continuous
bilinear and `W` of class `C²` at `0` with `W(y) = O(‖y‖³)`, then `f` is of class `C²` at `0`,
`Df(0) = ℓ` and `D²f(0)(u, v) = ½ (b(u, v) + b(v, u))`.  This is how the derivatives of a function
are read off an expansion with a remainder of the third order, as in Core `prop:action-fluctuation`
(`Continuum Limit Drafts/BALABAN_CORE.tex`).

## Main statements

* `ContinuousLinearMap.fderiv_fderiv_apply_self`: `D²(y ↦ b(y, y))(x)(u, v) = b(u, v) + b(v, u)`.
* `fderiv_eq_and_fderiv_fderiv_eq_of_eventuallyEq_taylor_two`: the derivatives of the first and
  the second order of an expansion of the second order with a remainder `O(‖y‖³)`.
-/

@[expose] public section

open Filter Asymptotics ContinuousLinearMap
open scoped Topology

section Bilinear

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The second derivative of the diagonal of a continuous bilinear map**:
`D²(y ↦ b(y, y))(x)(u, v) = b(u, v) + b(v, u)` (`fderiv_fderiv_clm_apply_apply`). -/
theorem ContinuousLinearMap.fderiv_fderiv_apply_self (b : E →L[𝕜] E →L[𝕜] F) (x u v : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ b y y) x u v = b u v + b v u := by
  have h := fderiv_fderiv_clm_apply_apply (Φ := b) (a := id) (x := x) b.contDiff.contDiffAt
    contDiff_id.contDiffAt u v
  have hb : fderiv 𝕜 (⇑b) = fun _ ↦ b := funext fun _ ↦ b.fderiv
  have hid : fderiv 𝕜 (id : E → E) = fun _ ↦ ContinuousLinearMap.id 𝕜 E :=
    funext fun _ ↦ fderiv_id
  simpa [hb, hid] using h

/-- The derivative at `0` of the diagonal of a continuous bilinear map vanishes. -/
theorem ContinuousLinearMap.hasFDerivAt_apply_self_zero (b : E →L[𝕜] E →L[𝕜] F) :
    HasFDerivAt (fun y ↦ b y y) (0 : E →L[𝕜] F) 0 := by
  simpa using b.hasFDerivAt.clm_apply (hasFDerivAt_id (0 : E))

end Bilinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The derivatives of an expansion of the second order with a remainder `O(‖y‖³)`**: if
`f(y) = c + ℓ y + ½ b(y, y) + W(y)` near `0`, with `ℓ` continuous linear, `b` continuous bilinear,
and `W` of class `C²` at `0` with `W(y) = O(‖y‖³)`, then `f` is of class `C²` at `0`, `Df(0) = ℓ`,
and `D²f(0)(u, v) = ½ (b(u, v) + b(v, u))`. -/
theorem fderiv_eq_and_fderiv_fderiv_eq_of_eventuallyEq_taylor_two {f W : E → F} {c : F}
    (ℓ : E →L[ℝ] F) (b : E →L[ℝ] E →L[ℝ] F) (hW : ContDiffAt ℝ 2 W 0)
    (hWO : W =O[𝓝 0] fun y ↦ ‖y‖ ^ 3)
    (hf : f =ᶠ[𝓝 0] fun y ↦ c + ℓ y + (2 : ℝ)⁻¹ • b y y + W y) :
    ContDiffAt ℝ 2 f 0 ∧ fderiv ℝ f 0 = ℓ ∧
      ∀ u v, fderiv ℝ (fderiv ℝ f) 0 u v = (2 : ℝ)⁻¹ • (b u v + b v u) := by
  set b' : E →L[ℝ] E →L[ℝ] F := (2 : ℝ)⁻¹ • b
  set P : E → F := fun y ↦ c + ℓ y + b' y y
  have hfP : f =ᶠ[𝓝 0] fun y ↦ P y + W y := by
    simpa [P, b'] using hf
  have hP : ContDiff ℝ 2 P :=
    (contDiff_const.add ℓ.contDiff).add (b'.contDiff.clm_apply contDiff_id)
  have hWO' : W =O[𝓝 0] fun y ↦ ‖y - 0‖ ^ 3 := by simpa using hWO
  -- the derivatives of `W` at `0` vanish
  have hW₁ : HasFDerivAt W (0 : E →L[ℝ] F) 0 := hWO'.hasFDerivAt (by norm_num)
  have hW₂ : fderiv ℝ (fderiv ℝ W) 0 = 0 := hWO'.fderiv_fderiv_eq_zero (by norm_num) hW
  -- the derivatives of `P`
  have hP₁ : HasFDerivAt P ℓ 0 := by
    simpa using ((hasFDerivAt_const c 0).fun_add ℓ.hasFDerivAt).fun_add
      b'.hasFDerivAt_apply_self_zero
  have hDl : fderiv ℝ (fun y ↦ c + ℓ y) = fun _ ↦ ℓ :=
    funext fun y ↦ ((hasFDerivAt_const c y).add ℓ.hasFDerivAt).fderiv.trans (zero_add _)
  have hP₂ (u v : E) : fderiv ℝ (fderiv ℝ P) 0 u v = (2 : ℝ)⁻¹ • (b u v + b v u) := by
    have h := fderiv_fderiv_add (x := (0 : E)) (f := fun y ↦ c + ℓ y) (g := fun y ↦ b' y y)
      (contDiff_const.add ℓ.contDiff).contDiffAt (b'.contDiff.clm_apply contDiff_id).contDiffAt
    rw [show (fun y ↦ c + ℓ y + b' y y) = P from rfl] at h
    rw [h, add_apply, add_apply, b'.fderiv_fderiv_apply_self, hDl]
    simp [b', smul_add]
  refine ⟨(hP.contDiffAt.add hW).congr_of_eventuallyEq hfP, ?_, fun u v ↦ ?_⟩
  · rw [hfP.fderiv_eq, (hP₁.fun_add hW₁).fderiv, add_zero]
  · rw [hfP.fderiv.fderiv_eq, fderiv_fderiv_add hP.contDiffAt hW, add_apply, add_apply, hW₂,
      zero_apply, zero_apply, add_zero, hP₂]
