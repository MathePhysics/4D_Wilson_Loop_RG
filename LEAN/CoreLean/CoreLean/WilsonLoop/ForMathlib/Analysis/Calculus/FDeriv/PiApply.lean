module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

/-!
# Derivatives of functions into a product, entry by entry

The derivatives of a function `Φ : E → Π i, F i` are computed entry by entry: the entry `i` of
`DΦ(x)[u]` is the derivative of `y ↦ Φ y i` (`fderiv_apply_apply`, from Mathlib's `fderiv_apply`),
and the entry `i` of `D²Φ(x)[u, v]` is the second derivative of `y ↦ Φ y i`
(`fderiv_fderiv_apply_apply`).
-/

@[expose] public section

open ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace 𝕜 (F i)] {Φ : E → (i : ι) → F i} {x : E}

omit [Fintype ι] in
/-- **The derivative of a function into a product, entry by entry**: the entry `i` of `DΦ(x)[u]`
is the derivative of `y ↦ Φ y i` (`fderiv_apply`). -/
theorem fderiv_apply_apply (hΦ : DifferentiableAt 𝕜 Φ x) (u : E) (i : ι) :
    fderiv 𝕜 Φ x u i = fderiv 𝕜 (fun y ↦ Φ y i) x u := by
  rw [fderiv_apply hΦ i]
  rfl

/-- **The second derivative of a function into a product, entry by entry**: the entry `i` of
`D²Φ(x)[u, v]` is the second derivative of `y ↦ Φ y i`, for `Φ` of class `C²` at `x`
(`ContinuousLinearMap.fderiv_fderiv_comp_left_apply` for the projection). -/
theorem fderiv_fderiv_apply_apply (hΦ : ContDiffAt 𝕜 2 Φ x) (u v : E) (i : ι) :
    fderiv 𝕜 (fderiv 𝕜 Φ) x u v i = fderiv 𝕜 (fderiv 𝕜 fun y ↦ Φ y i) x u v :=
  ((proj (R := 𝕜) (φ := F) i).fderiv_fderiv_comp_left_apply hΦ u v).symm
