module

public import CoreLean.WilsonLoop.Core.LieForm

/-!
# Analyticity of the extension by zero and of the restriction of functions with values in `𝔤`

The extension by zero `lieForm` of the functions on a finite set `T` of bonds with values in `𝔤`
and the restriction `lieRestrict` of the forms to `T`, projected onto `𝔤`, are real linear maps
of finite-dimensional spaces, hence real analytic: along real analytic families of functions
(forms), their images are real analytic.  The coordinates of the fluctuation
(`linearisedField`, Core `eq:fluctuation-coordinates`) are read through them.

## Main statements

* `AnalyticAt.lieForm`, `AnalyticAt.lieRestrict`: the extension by zero and the restriction of a
  real analytic family are real analytic.

## References

* Core `eq:fluctuation-coordinates`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ} [NeZero n]
  {T : Finset (Fin 4 × Site n)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}

/-- **The extension by zero of a real analytic family of functions with values in `𝔤` is real
analytic**: `lieForm` is a real linear map of finite-dimensional spaces. -/
theorem _root_.AnalyticAt.lieForm {f : E → T → LieSpace hG} (hf : AnalyticAt ℝ f p₀) :
    AnalyticAt ℝ (fun p ↦ WilsonLoop.lieForm hG T (f p)) p₀ :=
  ((LinearMap.toContinuousLinearMap (WilsonLoop.lieForm hG T)).analyticAt _).comp hf

/-- **The restriction to `T` of a real analytic family of forms, projected onto `𝔤`, is real
analytic**: at each bond of `T` it is the continuous projection onto `𝔤` (`LieSpace.projL`) of
the value of the form. -/
theorem _root_.AnalyticAt.lieRestrict {f : E → Form1 N n} (hf : AnalyticAt ℝ f p₀) :
    AnalyticAt ℝ (fun p ↦ WilsonLoop.lieRestrict hG T (f p)) p₀ :=
  analyticAt_pi_iff.2 fun b ↦
    ((LieSpace.projL hG).analyticAt _).comp_of_eq (hf.form1_apply b.1.1 b.1.2) rfl

end CoreLean.WilsonLoop
