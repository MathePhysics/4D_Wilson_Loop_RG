import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The derivatives of the restriction of a holomorphic map to the real line

For a map `g : ℂ → F` into a complex normed space, complex differentiable at a real point `x`,
the restriction `t ↦ g t` of `g` to the real line is differentiable at `x` with the same
derivative (`HasDerivAt.comp_ofReal'`).  For `g` analytic at `x`, the iterated derivatives of the
restriction are those of `g` (`AnalyticAt.iteratedDeriv_comp_ofReal`).

## Main statements

* `HasDerivAt.comp_ofReal'`: Mathlib's `HasDerivAt.comp_ofReal` with values in a complex normed
  space instead of `ℂ`.
* `AnalyticAt.iteratedDeriv_comp_ofReal`: `(d/dt)^k g(t) |_{t = x} = g^{(k)}(x)` for `g` analytic
  at the real point `x`.

## Implementation notes

The restriction takes values in `F` with its real structure `NormedSpace.complexToReal`.
Mathlib candidates, for `Mathlib/Analysis/Complex/RealDeriv.lean`; the first one generalises
`HasDerivAt.comp_ofReal`, which it should replace.
-/

open Filter
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The restriction of a complex differentiable map to the real line**: if `e : ℂ → F` has the
derivative `e'` at a real point `z`, its restriction `t ↦ e t` to `ℝ` has the derivative `e'` at
`z`.  Mathlib's `HasDerivAt.comp_ofReal` is the case `F = ℂ`. -/
theorem HasDerivAt.comp_ofReal' {e : ℂ → F} {e' : F} {z : ℝ} (hf : HasDerivAt e e' z) :
    HasDerivAt (fun y : ℝ ↦ e y) e' z := by
  simpa [Function.comp_def] using
    (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt z Complex.ofRealCLM.hasDerivAt

/-- **The iterated derivatives of the restriction of an analytic map to the real line**: for
`g : ℂ → F` analytic at the real point `x`, the `k`-th derivative at `x` of `t ↦ g t` is the
`k`-th complex derivative of `g` at `x`. -/
theorem AnalyticAt.iteratedDeriv_comp_ofReal [CompleteSpace F] {g : ℂ → F} {x : ℝ}
    (hg : AnalyticAt ℂ g x) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ g t) x = iteratedDeriv k g x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    -- the real points at which `g` is analytic form an open set
    have hS : IsOpen {t : ℝ | AnalyticAt ℂ g t} :=
      (isOpen_analyticAt ℂ g).preimage Complex.continuous_ofReal
    have heq : iteratedDeriv k (fun t : ℝ ↦ g t) =ᶠ[𝓝 x] fun t ↦ iteratedDeriv k g t :=
      eventually_of_mem (hS.mem_nhds hg) fun t ht ↦ ih ht
    have hd : HasDerivAt (iteratedDeriv k g) (deriv (iteratedDeriv k g) x) x := by
      rw [iteratedDeriv_eq_iterate]
      exact (hg.iterated_deriv k).differentiableAt.hasDerivAt
    rw [iteratedDeriv_succ, heq.deriv_eq, iteratedDeriv_succ, hd.comp_ofReal'.deriv]
