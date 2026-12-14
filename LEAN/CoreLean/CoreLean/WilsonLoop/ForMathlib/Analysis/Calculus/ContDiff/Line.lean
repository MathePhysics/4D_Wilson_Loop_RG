import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Differentiable

/-!
# The derivatives of a function of class `C²` along a line

For a function `F` of class `C²` at `0` and a vector `x`, the curve `t ↦ F(t x)` has the derivative
`DF(u x) x` at every `u` near `0` (`ContDiffAt.eventually_hasDerivAt_comp_smul`), and the first
derivative `u ↦ DF(u x) y` has the derivative `D²F(0)(x, y)` at `0`
(`ContDiffAt.hasDerivAt_fderiv_comp_smul`), so that `D²F(0)(x, x)` is the second derivative of
`t ↦ F(t x)` at `0` (`ContDiffAt.fderiv_fderiv_apply_self_eq_deriv_deriv`).  These are the
hypotheses of the one-variable calculus of second derivatives (for instance of `log det` along a
curve of operators), read along the lines through `0`; what holds near `0` holds near `0` along
every line (`Filter.Eventually.comp_smul_nhds_zero`).  Mathlib candidates, for
`Mathlib/Analysis/Calculus/ContDiff/Comp.lean`.
-/

open Filter
open scoped Topology

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {F : V → W}

/-- **What holds near `0` holds near `0` along every line through `0`.** -/
theorem Filter.Eventually.comp_smul_nhds_zero {p : V → Prop} (h : ∀ᶠ y in 𝓝 0, p y) (x : V) :
    ∀ᶠ u in 𝓝 (0 : 𝕜), p (u • x) :=
  ((continuous_id.smul continuous_const).tendsto' (0 : 𝕜) (0 : V) (zero_smul 𝕜 x)).eventually h

namespace ContDiffAt

/-- **Along a line, a function of class `C²` at `0` has the derivative `DF(u x) x` near `0`.** -/
theorem eventually_hasDerivAt_comp_smul (hF : ContDiffAt 𝕜 2 F 0) (x : V) :
    ∀ᶠ u in 𝓝 (0 : 𝕜), HasDerivAt (fun t : 𝕜 ↦ F (t • x)) (fderiv 𝕜 F (u • x) x) u :=
  ((hF.eventually_differentiableAt (by norm_num)).comp_smul_nhds_zero x).mono fun u hu ↦
    (hu.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).smul_const x)).congr_deriv (by simp)

/-- **Along a line, the first derivative `u ↦ DF(u x) y` of a function of class `C²` at `0` has
the derivative `D²F(0)(x, y)` at `0`.** -/
theorem hasDerivAt_fderiv_comp_smul (hF : ContDiffAt 𝕜 2 F 0) (x y : V) :
    HasDerivAt (fun u : 𝕜 ↦ fderiv 𝕜 F (u • x) y) (fderiv 𝕜 (fderiv 𝕜 F) 0 x y) 0 := by
  have hl : HasDerivAt (fun s : 𝕜 ↦ s • x) x 0 := by
    simpa using (hasDerivAt_id (0 : 𝕜)).smul_const x
  simpa using ((hF.differentiableAt_fderiv le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq (0 : 𝕜) hl
    (by simp)).clm_apply (hasDerivAt_const (0 : 𝕜) y)

/-- **The second derivative along a line is the diagonal of the second derivative**: for a function
of class `C²` at `0`, `t ↦ ∂_t F(t x)` has the derivative `D²F(0)(x, x)` at `0`. -/
theorem hasDerivAt_deriv_comp_smul (hF : ContDiffAt 𝕜 2 F 0) (x : V) :
    HasDerivAt (deriv fun t : 𝕜 ↦ F (t • x)) (fderiv 𝕜 (fderiv 𝕜 F) 0 x x) 0 :=
  (hF.hasDerivAt_fderiv_comp_smul x x).congr_of_eventuallyEq
    ((hF.eventually_hasDerivAt_comp_smul x).mono fun _ hu ↦ hu.deriv)

/-- `D²F(0)(x, x) = ∂_t² F(t x)|_{t=0}` for a function of class `C²` at `0`. -/
theorem fderiv_fderiv_apply_self_eq_deriv_deriv (hF : ContDiffAt 𝕜 2 F 0) (x : V) :
    fderiv 𝕜 (fderiv 𝕜 F) 0 x x = deriv (deriv fun t : 𝕜 ↦ F (t • x)) 0 :=
  (hF.hasDerivAt_deriv_comp_smul x).deriv.symm

end ContDiffAt
