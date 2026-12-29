module

public import CoreLean.WilsonLoop.Core.Polarisation
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.CompLeftInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.MemSubmodule

/-!
# The coefficient of a real function is real — Core `def:polarisation`, `thm:inductive`

The proof of Core `thm:inductive` ("Real terms") takes the real version of every new term, so that
the families of regular terms are real at the real pairs, and concludes that their coefficients
`β(𝐄)` (`def:polarisation`, `eq:coefficient`) are real: the remark after
`def:reference-coefficient` needs a real moment for `β(𝐄)` to be a coefficient.  The coefficient is
read off the second derivative at `0` of a function of the unit fields, and this file shows that it
is real when the function is real near `0`.  No differentiability is assumed.

## Main statements

* `im_polarisation_eq_zero`: the polarisation of a complex function which is real near `0` is real.
* `im_polarisationBeta_eq_zero`, `im_polarisationBeta_ofReal`: so is its coefficient `β`.
* `polarisation_ofReal`, `polarisationBeta_ofReal`: the polarisation and the coefficient of the
  complexification of a real function are those of the function, read in `ℂ`.

## References

* Core `def:polarisation`, `eq:coefficient`, `def:reference-coefficient` and the remark after it,
  the proof of `thm:inductive` ("Real terms").
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

section Polarisation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → ℂ}

/-- **The polarisation of a function which is real near `0` is real**: `Im Π(B₁, B₂) = 0`, the
imaginary part being a continuous real-linear map which kills `F` near `0`
(`ContinuousLinearMap.map_fderiv_fderiv_apply_eq_zero`). -/
theorem im_polarisation_eq_zero (h : ∀ᶠ B in 𝓝 0, (F B).im = 0) (B₁ B₂ : V) :
    (polarisation F B₁ B₂).im = 0 :=
  Complex.imCLM.map_fderiv_fderiv_apply_eq_zero h B₁ B₂

/-- **The polarisation of the complexification of a real function is the complexification of its
polarisation**, with no differentiability assumed: the inclusion `ℝ → ℂ` has the continuous left
inverse `Re` (`ContinuousLinearMap.comp_fderiv_fderiv_of_leftInverse`). -/
theorem polarisation_ofReal (f : V → ℝ) (B₁ B₂ : V) :
    polarisation (fun B ↦ (f B : ℂ)) B₁ B₂ = ((polarisation f B₁ B₂ : ℝ) : ℂ) :=
  congr($(ContinuousLinearMap.comp_fderiv_fderiv_of_leftInverse (L := Complex.ofRealCLM)
    (P := Complex.reCLM) (f := f) (x := 0) Complex.ofReal_re) B₁ B₂)

end Polarisation

section Torus

variable {d n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {F : (Fin (d + 2) × (Fin (d + 2) → ZMod n) → E) → ℂ}

/-- **The coefficient `β` of a function which is real near `0` is real** (Core `eq:coefficient`;
the proof of `thm:inductive`, "Real terms"): it is a real combination of values of the
polarisation (`im_polarisation_eq_zero`). -/
theorem im_polarisationBeta_eq_zero (h : ∀ᶠ B in 𝓝 0, (F B).im = 0) :
    (polarisationBeta F).im = 0 := by
  simp [polarisationBeta, polarisationMoment, polarisationKernel, polarisationCoeff,
    Complex.im_sum, im_polarisation_eq_zero (F := F) h]

/-- **The coefficient `β` of a real function is real.** -/
theorem im_polarisationBeta_ofReal (f : (Fin (d + 2) × (Fin (d + 2) → ZMod n) → E) → ℝ) :
    (polarisationBeta fun B ↦ (f B : ℂ)).im = 0 :=
  im_polarisationBeta_eq_zero (Eventually.of_forall fun B ↦ Complex.ofReal_im (f B))

/-- **The coefficient `β` of the complexification of a real function is the complexification of its
coefficient** (`polarisation_ofReal`). -/
theorem polarisationBeta_ofReal (f : (Fin (d + 2) × (Fin (d + 2) → ZMod n) → E) → ℝ) :
    (polarisationBeta fun B ↦ (f B : ℂ)) = ((polarisationBeta f : ℝ) : ℂ) := by
  simp [polarisationBeta, polarisationMoment, polarisationKernel, polarisationCoeff,
    polarisation_ofReal]

end Torus

end CoreLean.WilsonLoop
