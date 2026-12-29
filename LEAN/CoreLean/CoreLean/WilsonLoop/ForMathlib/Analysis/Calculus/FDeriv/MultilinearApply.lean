module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Differentiability of the evaluation of continuous multilinear maps

If a continuous multilinear map `f x` and its arguments `g i x` depend differentiably on `x`, so
does the value `f x (g · x)`.  Mathlib has the forms with a derivative
(`HasFDerivAt.continuousMultilinearMap_apply` and its relatives); these are the forms without
one, as `DifferentiableAt.continuousMultilinear_apply_const` is for constant arguments.

## Main statements

* `DifferentiableWithinAt.continuousMultilinearMap_apply`,
  `DifferentiableAt.continuousMultilinearMap_apply`,
  `DifferentiableOn.continuousMultilinearMap_apply`,
  `Differentiable.continuousMultilinearMap_apply`.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Finite ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : G → ContinuousMultilinearMap 𝕜 E F} {g : ∀ i, G → E i} {s : Set G} {x : G}

/-- **The value of a differentiable continuous multilinear map at differentiable arguments is
differentiable**, within a set (`HasFDerivWithinAt.continuousMultilinearMap_apply`). -/
theorem DifferentiableWithinAt.continuousMultilinearMap_apply (hf : DifferentiableWithinAt 𝕜 f s x)
    (hg : ∀ i, DifferentiableWithinAt 𝕜 (g i) s x) :
    DifferentiableWithinAt 𝕜 (fun x ↦ f x (g · x)) s x := by
  classical
  have := Fintype.ofFinite ι
  exact (hf.hasFDerivWithinAt.continuousMultilinearMap_apply fun i ↦
    (hg i).hasFDerivWithinAt).differentiableWithinAt

/-- **The value of a differentiable continuous multilinear map at differentiable arguments is
differentiable** (`HasFDerivAt.continuousMultilinearMap_apply`). -/
theorem DifferentiableAt.continuousMultilinearMap_apply (hf : DifferentiableAt 𝕜 f x)
    (hg : ∀ i, DifferentiableAt 𝕜 (g i) x) : DifferentiableAt 𝕜 (fun x ↦ f x (g · x)) x := by
  classical
  have := Fintype.ofFinite ι
  exact (hf.hasFDerivAt.continuousMultilinearMap_apply fun i ↦
    (hg i).hasFDerivAt).differentiableAt

/-- **The value of a differentiable continuous multilinear map at differentiable arguments is
differentiable** on a set. -/
theorem DifferentiableOn.continuousMultilinearMap_apply (hf : DifferentiableOn 𝕜 f s)
    (hg : ∀ i, DifferentiableOn 𝕜 (g i) s) : DifferentiableOn 𝕜 (fun x ↦ f x (g · x)) s :=
  fun x hx ↦ (hf x hx).continuousMultilinearMap_apply fun i ↦ hg i x hx

/-- **The value of a differentiable continuous multilinear map at differentiable arguments is
differentiable** everywhere. -/
theorem Differentiable.continuousMultilinearMap_apply (hf : Differentiable 𝕜 f)
    (hg : ∀ i, Differentiable 𝕜 (g i)) : Differentiable 𝕜 (fun x ↦ f x (g · x)) :=
  fun x ↦ (hf x).continuousMultilinearMap_apply fun i ↦ hg i x
