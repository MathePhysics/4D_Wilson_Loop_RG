module

public import CoreLean.WilsonLoop.Core.TaylorSymbolEquation
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

/-!
# The calculus of the complex second derivative

The complex second derivative at `0` (`complexFDeriv₂`) is additive on the maps of class `C²`
(`complexFDeriv₂_add`), vanishes on continuous linear maps (`complexFDeriv₂_continuousLinearMap`),
and is composed on the left with the complex extension of a continuous linear map applied after
the map (`complexFDeriv₂_clm_comp`).  These are the cases of the second-order Leibniz rule for
an application `x ↦ A(x)(J(x))` (`complexFDeriv₂_clm_apply`) that the Landau map
`F = E₁ᵀF₁ + E₂ᵀF₂ + E₃ᵀE₃` of the Landau system needs.

For a family `A : Z → W' →L[ℝ] W` of operators and a map `J : Z → W'`, both of class `C²` at `0`,
with `J(0) = 0`, the second derivative at `0` of `x ↦ A(x)(J(x))` is
`A(0) D²J(0)[a, b] + DA(0)[a](DJ(0)b) + DA(0)[b](DJ(0)a)`: the term `D²A(0)[a, b](J(0))` of the
second-order Leibniz rule (`fderiv_fderiv_clm_apply_apply`) vanishes.  Extended to the complex
fields (`complexFDeriv₂`), the first term is `Ã(0) J̃₂`, and the symmetrised cross term is the
complex extension of the real bilinear map `(a, b) ↦ DA(0)[a](DJ(0)b) + DA(0)[b](DJ(0)a)`
(`complexFDeriv₂_clm_apply_of_apply_eq_zero`), the case `J(0) = 0` of the second-order Leibniz
rule `complexFDeriv₂_clm_apply`.

This is the form of the second derivative of the criticality map `F₂(X) = Π(X)J(X)` of the
Landau system, `J(0) = 0` being the current of the trivial configuration (Supplement
`S-lem:top-taylor` (i), `S-sec:symbols`).

## Main statements

* `complexFDeriv₂_add`, `complexFDeriv₂_clm_comp`, `complexFDeriv₂_continuousLinearMap`: sums,
  continuous linear maps on the left, and continuous linear maps.
* `complexFDeriv₂_clm_apply`: `(A J)~₂ = Ã(0) J̃₂ + (DA[·]DJ[·] + its flip + D²A[·, ·]J(0))~`.
* `complexFDeriv₂_clm_apply_of_apply_eq_zero`: `(A J)~₂ = Ã(0) J̃₂ + (DA[·]DJ[·] + its flip)~`
  where `J(0) = 0`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {Z W W' Vz Vw Vw' : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [AddCommGroup Vz] [Module ℂ Vz] [AddCommGroup Vw] [Module ℂ Vw] [AddCommGroup Vw']
  [Module ℂ Vw'] (ez : RealForm Z Vz) (ew : RealForm W Vw) (ew' : RealForm W' Vw')

/-- **The complex second derivative of an application** (the second-order Leibniz rule): for `A`
and `J` of class `C²` at `0`, the complex second derivative of `x ↦ A(x)(J(x))` is `Ã(0) J̃₂` plus
the complex extension of `(a, b) ↦ DA(0)[a](DJ(0)b) + DA(0)[b](DJ(0)a) + D²A(0)[a, b](J(0))`
(`fderiv_fderiv_clm_apply_apply`; the extensions are determined by the real fields,
`RealForm.ext_incl`). -/
theorem complexFDeriv₂_clm_apply {A : Z → W' →L[ℝ] W} {J : Z → W'} (hA : ContDiffAt ℝ 2 A 0)
    (hJ : ContDiffAt ℝ 2 J 0) :
    complexFDeriv₂ ez ew (fun x ↦ A x (J x)) =
      (complexFDeriv₂ ez ew' J).compr₂ (ew'.extendHom ew (A 0 : W' →ₗ[ℝ] W)) +
        ez.extendLinear₂ ez
          (((fderiv ℝ A 0).toLinearMap₁₂.compl₂ (fderiv ℝ J 0 : Z →ₗ[ℝ] W') +
            ((fderiv ℝ A 0).toLinearMap₁₂.compl₂ (fderiv ℝ J 0 : Z →ₗ[ℝ] W')).flip +
              (fderiv ℝ (fderiv ℝ A) 0).toLinearMap₁₂.compr₂
                (ContinuousLinearMap.apply ℝ W (J 0) : (W' →L[ℝ] W) →ₗ[ℝ] W)).compr₂
            ew.incl) := by
  refine ez.ext_incl fun a ↦ ez.ext_incl fun b ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.compr₂_apply, complexFDeriv₂_incl_incl,
    RealForm.extendHom_incl, RealForm.extendLinear₂_incl_incl, LinearMap.compl₂_apply,
    LinearMap.flip_apply, ContinuousLinearMap.toLinearMap₁₂_apply, ContinuousLinearMap.coe_coe]
  rw [fderiv_fderiv_clm_apply_apply hA hJ, ← map_add]
  congr 1
  simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coeLMₛₗ_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply]
  abel

/-- **The complex second derivative of an application at a zero of the argument**: for `A` and
`J` of class `C²` at `0` with `J(0) = 0`, the term `D²A(0)[a, b](J(0))` of the Leibniz rule
(`complexFDeriv₂_clm_apply`) vanishes, and the complex second derivative of `x ↦ A(x)(J(x))` is
`Ã(0) J̃₂` plus the complex extension of the symmetrised cross term
`(a, b) ↦ DA(0)[a](DJ(0)b) + DA(0)[b](DJ(0)a)`. -/
theorem complexFDeriv₂_clm_apply_of_apply_eq_zero {A : Z → W' →L[ℝ] W} {J : Z → W'}
    (hA : ContDiffAt ℝ 2 A 0) (hJ : ContDiffAt ℝ 2 J 0) (hJ₀ : J 0 = 0) :
    complexFDeriv₂ ez ew (fun x ↦ A x (J x)) =
      (complexFDeriv₂ ez ew' J).compr₂ (ew'.extendHom ew (A 0 : W' →ₗ[ℝ] W)) +
        ez.extendLinear₂ ez
          (((fderiv ℝ A 0).toLinearMap₁₂.compl₂ (fderiv ℝ J 0 : Z →ₗ[ℝ] W') +
            ((fderiv ℝ A 0).toLinearMap₁₂.compl₂ (fderiv ℝ J 0 : Z →ₗ[ℝ] W')).flip).compr₂
              ew.incl) := by
  have h0 : (fderiv ℝ (fderiv ℝ A) 0).toLinearMap₁₂.compr₂ (0 : (W' →L[ℝ] W) →ₗ[ℝ] W) = 0 := by
    ext
    simp
  rw [complexFDeriv₂_clm_apply ez ew ew' hA hJ, hJ₀, map_zero,
    ContinuousLinearMap.toLinearMap_zero, h0, add_zero]

/-- **The complex second derivative is additive** on the maps of class `C²` at `0`
(`fderiv_fderiv_add`). -/
theorem complexFDeriv₂_add {F G : Z → W} (hF : ContDiffAt ℝ 2 F 0) (hG : ContDiffAt ℝ 2 G 0) :
    complexFDeriv₂ ez ew (fun x ↦ F x + G x) = complexFDeriv₂ ez ew F + complexFDeriv₂ ez ew G := by
  refine ez.ext_incl fun a ↦ ez.ext_incl fun b ↦ ?_
  rw [LinearMap.add_apply, LinearMap.add_apply, complexFDeriv₂_incl_incl, complexFDeriv₂_incl_incl,
    complexFDeriv₂_incl_incl, fderiv_fderiv_add hF hG, ← map_add]
  rfl

/-- **The complex second derivative of a map followed by a continuous linear map** is the complex
second derivative followed by the complex extension of the map (`complexFDeriv₂_clm_apply` for a
constant family). -/
theorem complexFDeriv₂_clm_comp (T : W' →L[ℝ] W) {F : Z → W'} (hF : ContDiffAt ℝ 2 F 0) :
    complexFDeriv₂ ez ew (fun x ↦ T (F x)) =
      (complexFDeriv₂ ez ew' F).compr₂ (ew'.extendHom ew (T : W' →ₗ[ℝ] W)) := by
  rw [complexFDeriv₂_clm_apply ez ew ew' (A := fun _ ↦ T) contDiffAt_const hF]
  convert add_zero _
  refine ez.ext_incl fun a ↦ ez.ext_incl fun b ↦ ?_
  simp

/-- **A continuous linear map has the complex second derivative `0`.** -/
@[simp]
theorem complexFDeriv₂_continuousLinearMap (T : Z →L[ℝ] W) :
    complexFDeriv₂ ez ew T = 0 :=
  have h : fderiv ℝ T = fun _ ↦ T := funext fun _ ↦ T.fderiv
  ez.ext_incl fun a ↦ ez.ext_incl fun b ↦ by simp [h]

end CoreLean.WilsonLoop
