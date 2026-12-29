module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates

/-!
# The iterated derivatives of the restriction of a holomorphic map to the real line

For a map `g : ℂ → F` into a complex normed space, of class `C^k` over `ℂ` at a real point `x`,
the `k`-th derivative at `x` of its restriction `t ↦ g t` to the real line is the `k`-th complex
derivative of `g` at `x` (`ContDiffAt.iteratedDeriv_comp_ofReal`).

## Main statements

* `ContDiffAt.iteratedDeriv_comp_ofReal`: `(d/dt)^k g(t) |_{t = x} = g^{(k)}(x)`.

## Implementation notes

The restriction takes values in `F` with its real structure `NormedSpace.complexToReal`.  The
proof reads both sides as the iterated derivative on the diagonal `(1, …, 1)`: over `ℝ` through the
slice `t ↦ g (x + t • 1)` (`ContDiffAt.iteratedDeriv_comp_line`), and over `ℂ` through
`ContDiffAt.restrictScalars_iteratedFDeriv`, which identifies the real and complex iterated
derivatives of a map of class `C^k` over `ℂ`.  Compare Mathlib's `HasDerivAt.comp_ofReal`
(order one, values in `ℂ`).  A Mathlib candidate, for `Mathlib/Analysis/Complex/RealDeriv.lean`.
-/

@[expose] public section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The iterated derivatives of the restriction of a holomorphic map to the real line**: for
`g : ℂ → F` of class `C^k` over `ℂ` at the real point `x`, the `k`-th derivative at `x` of
`t ↦ g t` is the `k`-th complex derivative of `g` at `x`. -/
theorem ContDiffAt.iteratedDeriv_comp_ofReal {g : ℂ → F} {x : ℝ} {k : ℕ}
    (hg : ContDiffAt ℂ k g x) :
    iteratedDeriv k (fun t : ℝ ↦ g t) x = iteratedDeriv k g x := by
  have hline := (hg.restrict_scalars ℝ).iteratedDeriv_comp_line (1 : ℂ) le_rfl
  have hshift : (fun t : ℝ ↦ g ((x : ℂ) + t • (1 : ℂ))) = fun t : ℝ ↦ g ↑(x + t) := by
    funext t
    simp
  have h := congrFun (iteratedDeriv_comp_const_add (n := k) (f := fun s : ℝ ↦ g s) (s := x)) 0
  rw [hshift] at hline
  rw [hline, add_zero] at h
  rw [← h, ← hg.restrictScalars_iteratedFDeriv (𝕜 := ℝ), iteratedDeriv_eq_iteratedFDeriv]
  rfl
