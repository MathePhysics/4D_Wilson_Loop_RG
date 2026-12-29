module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Logic.Function.DependsOn
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Add

/-!
# The derivatives of a map which depends on some of the coordinates

Let `f` be a map on a finite product `Π i, E i` of normed spaces which depends on the coordinates
in a set `s` only (`DependsOn f s`). Then so do its derivatives, and they vanish in the directions
which vanish on `s`:
* `D f` depends on the coordinates in `s` only (`DependsOn.fderiv`);
* `D f(x) v = 0` if `v i = 0` for `i ∈ s` (`DependsOn.fderiv_apply_eq_zero`);
* `D² f(x)(u, v) = 0` if `u` or `v` vanishes on `s` (`DependsOn.fderiv_fderiv_apply_eq_zero_left`,
  `DependsOn.fderiv_fderiv_apply_eq_zero_right`).

No differentiability is assumed: `f` is invariant under the translations by the vectors which
vanish on `s`, so it is differentiable at `x + v` iff it is at `x`
(`fderiv_add_eq_of_forall_add`), and where it is not, the derivatives are the junk value `0`.

In BALABAN_CORE.tex, lem:remainder-local(ii), (iii), a function `𝐕(Y; A)` of the values of a field
`A` at the bonds in a domain `Y` has a second derivative, hence a kernel `𝒬(Y; A)(b, b')`, which
depends on the values in `Y` only and vanishes unless `b` and `b'` lie in `Y`.

A Mathlib candidate, for `Mathlib/Analysis/Calculus/FDeriv/Pi.lean`.

## Main statements

* `DependsOn.fderiv`, `DependsOn.fderiv_apply_eq_zero`,
  `DependsOn.fderiv_fderiv_apply_eq_zero_left`, `DependsOn.fderiv_fderiv_apply_eq_zero_right`.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Finite ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {f : (Π i, E i) → F} {s : Set ι}

namespace DependsOn

variable (𝕜) in
/-- **The derivative of a map of some of the coordinates is a map of the same coordinates.** -/
theorem fderiv (hf : DependsOn f s) : DependsOn (_root_.fderiv 𝕜 f) s := by
  intro x y hxy
  have := Fintype.ofFinite ι
  have h : ∀ z, f (z + (y - x)) = f z + 0 := fun z ↦ by
    rw [add_zero]
    exact hf fun i hi ↦ by simp [hxy i hi]
  simpa using (fderiv_add_eq_of_forall_add (𝕜 := 𝕜) h x).symm

/-- **A map of some of the coordinates has no derivative in the other directions**:
`D f(x) v = 0` if `v` vanishes on the coordinates which `f` reads. -/
theorem fderiv_apply_eq_zero (hf : DependsOn f s) (x : Π i, E i) {v : Π i, E i}
    (hv : ∀ i ∈ s, v i = 0) : _root_.fderiv 𝕜 f x v = 0 := by
  have := Fintype.ofFinite ι
  by_cases hd : DifferentiableAt 𝕜 f x
  · have hc : (fun t : 𝕜 ↦ f (x + t • v)) = fun _ ↦ f x :=
      funext fun t ↦ hf fun i hi ↦ by simp [hv i hi]
    rw [← hd.lineDeriv_eq_fderiv, lineDeriv, hc, deriv_const]
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]

/-- **The second derivative of a map of some of the coordinates vanishes in the other directions,
in its first argument**: `D² f(x)(u, v) = 0` if `u` vanishes on the coordinates which `f` reads. -/
theorem fderiv_fderiv_apply_eq_zero_left (hf : DependsOn f s) (x : Π i, E i) {u : Π i, E i}
    (hu : ∀ i ∈ s, u i = 0) : _root_.fderiv 𝕜 (_root_.fderiv 𝕜 f) x u = 0 := by
  have := Fintype.ofFinite ι
  exact (hf.fderiv 𝕜).fderiv_apply_eq_zero x hu

/-- **The second derivative of a map of some of the coordinates vanishes in the other directions,
in its second argument**: `D² f(x)(u, v) = 0` if `v` vanishes on the coordinates which `f`
reads. -/
theorem fderiv_fderiv_apply_eq_zero_right (hf : DependsOn f s) (x u : Π i, E i) {v : Π i, E i}
    (hv : ∀ i ∈ s, v i = 0) : _root_.fderiv 𝕜 (_root_.fderiv 𝕜 f) x u v = 0 := by
  have := Fintype.ofFinite ι
  by_cases hd : DifferentiableAt 𝕜 (_root_.fderiv 𝕜 f) x
  · have h0 : (fun y ↦ _root_.fderiv 𝕜 f y v) = fun _ ↦ 0 :=
      funext fun y ↦ hf.fderiv_apply_eq_zero y hv
    have h1 := HasFDerivAt.clm_apply hd.hasFDerivAt (hasFDerivAt_const v x)
    rw [h0] at h1
    simpa using congrArg (· u) (h1.unique (hasFDerivAt_const 0 x))
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply,
      zero_apply]

end DependsOn
