module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Differentiable

/-!
# The derivatives of a function of class `C²` along a line

For a function `F` of class `C²` at `x₀` and a vector `x`, the curve `t ↦ F(x₀ + t x)` has the
derivative `DF(x₀ + u x) x` at every `u` near `0`
(`ContDiffAt.eventually_hasDerivAt_comp_add_smul`), and the first derivative `u ↦ DF(x₀ + u x) y`
has the derivative `D²F(x₀)(x, y)` at `0`
(`ContDiffAt.hasDerivAt_fderiv_comp_add_smul`), so that `D²F(x₀)(x, x)` is the second derivative
of `t ↦ F(x₀ + t x)` at `0` (`ContDiffAt.fderiv_fderiv_apply_self_eq_deriv_deriv`).  These are
the hypotheses of the one-variable calculus of second derivatives (for instance of `log det` along
a curve of operators), read along the lines through `x₀`; what holds near `x₀` holds near `0`
along every line (`Filter.Eventually.comp_add_smul_nhds`).  The forms at `x₀ = 0` are
`ContDiffAt.eventually_hasDerivAt_comp_smul`, `ContDiffAt.hasDerivAt_fderiv_comp_smul` and
`Filter.Eventually.comp_smul_nhds_zero`.  Mathlib candidates, for
`Mathlib/Analysis/Calculus/ContDiff/Comp.lean`.
-/

@[expose] public section

open Filter
open scoped Topology

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {F : V → W}

/-- **What holds near `x₀` holds near `0` along every line `u ↦ x₀ + u x` through `x₀`.** -/
theorem Filter.Eventually.comp_add_smul_nhds {p : V → Prop} {x₀ : V} (h : ∀ᶠ y in 𝓝 x₀, p y)
    (x : V) : ∀ᶠ u in 𝓝 (0 : 𝕜), p (x₀ + u • x) :=
  ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : 𝕜) x₀
    (by simp)).eventually h

/-- **What holds near `0` holds near `0` along every line through `0`.** -/
theorem Filter.Eventually.comp_smul_nhds_zero {p : V → Prop} (h : ∀ᶠ y in 𝓝 0, p y) (x : V) :
    ∀ᶠ u in 𝓝 (0 : 𝕜), p (u • x) := by
  simpa using h.comp_add_smul_nhds (𝕜 := 𝕜) x

namespace ContDiffAt

variable {x₀ : V}

/-- **Along a line, a function of class `C²` at `x₀` has the derivative `DF(x₀ + u x) x` near
`0`.** -/
theorem eventually_hasDerivAt_comp_add_smul (hF : ContDiffAt 𝕜 2 F x₀) (x : V) :
    ∀ᶠ u in 𝓝 (0 : 𝕜),
      HasDerivAt (fun t : 𝕜 ↦ F (x₀ + t • x)) (fderiv 𝕜 F (x₀ + u • x) x) u :=
  ((hF.eventually_differentiableAt (by norm_num)).comp_add_smul_nhds x).mono fun u hu ↦
    (hu.hasFDerivAt.comp_hasDerivAt u
      (((hasDerivAt_id u).smul_const x).const_add x₀)).congr_deriv (by simp)

/-- **Along a line, the first derivative `u ↦ DF(x₀ + u x) y` of a function of class `C²` at `x₀`
has the derivative `D²F(x₀)(x, y)` at `0`.** -/
theorem hasDerivAt_fderiv_comp_add_smul (hF : ContDiffAt 𝕜 2 F x₀) (x y : V) :
    HasDerivAt (fun u : 𝕜 ↦ fderiv 𝕜 F (x₀ + u • x) y) (fderiv 𝕜 (fderiv 𝕜 F) x₀ x y) 0 := by
  have hl : HasDerivAt (fun s : 𝕜 ↦ x₀ + s • x) x 0 := by
    simpa using HasDerivAt.const_add x₀ ((hasDerivAt_id (0 : 𝕜)).smul_const x)
  simpa using ((hF.differentiableAt_fderiv le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq (0 : 𝕜) hl
    (by simp)).clm_apply (hasDerivAt_const (0 : 𝕜) y)

/-- **The second derivative along a line is the diagonal of the second derivative**: for a function
of class `C²` at `x₀`, `t ↦ ∂_t F(x₀ + t x)` has the derivative `D²F(x₀)(x, x)` at `0`. -/
theorem hasDerivAt_deriv_comp_add_smul (hF : ContDiffAt 𝕜 2 F x₀) (x : V) :
    HasDerivAt (deriv fun t : 𝕜 ↦ F (x₀ + t • x)) (fderiv 𝕜 (fderiv 𝕜 F) x₀ x x) 0 :=
  (hF.hasDerivAt_fderiv_comp_add_smul x x).congr_of_eventuallyEq
    ((hF.eventually_hasDerivAt_comp_add_smul x).mono fun _ hu ↦ hu.deriv)

/-- `D²F(x₀)(x, x) = ∂_t² F(x₀ + t x)|_{t=0}` for a function of class `C²` at `x₀`. -/
theorem fderiv_fderiv_apply_self_eq_deriv_deriv (hF : ContDiffAt 𝕜 2 F x₀) (x : V) :
    fderiv 𝕜 (fderiv 𝕜 F) x₀ x x = deriv (deriv fun t : 𝕜 ↦ F (x₀ + t • x)) 0 :=
  (hF.hasDerivAt_deriv_comp_add_smul x).deriv.symm

/-- **Along a line, a function of class `C²` at `0` has the derivative `DF(u x) x` near `0`**
(`ContDiffAt.eventually_hasDerivAt_comp_add_smul` at `x₀ = 0`). -/
theorem eventually_hasDerivAt_comp_smul (hF : ContDiffAt 𝕜 2 F 0) (x : V) :
    ∀ᶠ u in 𝓝 (0 : 𝕜), HasDerivAt (fun t : 𝕜 ↦ F (t • x)) (fderiv 𝕜 F (u • x) x) u := by
  simpa using hF.eventually_hasDerivAt_comp_add_smul x

/-- **Along a line, the first derivative `u ↦ DF(u x) y` of a function of class `C²` at `0` has
the derivative `D²F(0)(x, y)` at `0`** (`ContDiffAt.hasDerivAt_fderiv_comp_add_smul` at
`x₀ = 0`). -/
theorem hasDerivAt_fderiv_comp_smul (hF : ContDiffAt 𝕜 2 F 0) (x y : V) :
    HasDerivAt (fun u : 𝕜 ↦ fderiv 𝕜 F (u • x) y) (fderiv 𝕜 (fderiv 𝕜 F) 0 x y) 0 := by
  simpa using hF.hasDerivAt_fderiv_comp_add_smul x y

end ContDiffAt
