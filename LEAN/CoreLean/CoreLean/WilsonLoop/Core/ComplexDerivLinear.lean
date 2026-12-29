module

public import CoreLean.WilsonLoop.Core.ComplexDerivCalculus
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMapSMul

/-!
# The derivatives at the complex fields of linear combinations of families

Supplement `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols"): the derivatives at `0` of a family
`G(z)` of maps of a field `z`, extended to the complex fields (`complexDerivMap`,
`complexDeriv₂Map`), are real linear in the family: those of a sum, a negative, a difference, a
real multiple and a sum with a constant are the sums, negatives, differences and complex multiples
of the derivatives, and the derivatives of the family.  With the Leibniz rules and the expansion of
the inverse (`Core/ComplexDerivCalculus.lean`) they give the derivatives of the real linear
combinations of composites and inverses of which the operators of a step are built.

## Main statements

* `complexDerivMap_add`, `complexDerivMap_neg`, `complexDerivMap_sub`,
  `complexDerivMap_const_smul`, `complexDerivMap_add_const`, `complexDerivMap_const`: the first
  derivatives.
* `complexDeriv₂Map_add`, `complexDeriv₂Map_neg`, `complexDeriv₂Map_sub`,
  `complexDeriv₂Map_const_smul`, `complexDeriv₂Map_add_const`, `complexDeriv₂Map_const`: the second
  derivatives.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The derivatives of linear combinations at the complex fields -/

section Deriv

variable {Z Vz V W V₁ W₁ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [AddCommGroup Vz]
  [Module ℂ Vz] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  (ez : RealForm Z Vz) (e : RealForm V V₁) (e' : RealForm W W₁) {F G : Z → V →L[ℝ] W}

/-- **The derivative of a sum at the complex fields** is the sum of the derivatives. -/
theorem complexDerivMap_add (hF : DifferentiableAt ℝ F 0) (hG : DifferentiableAt ℝ G 0) :
    complexDerivMap ez e e' (fun z ↦ F z + G z) =
      complexDerivMap ez e e' F + complexDerivMap ez e e' G :=
  ez.ext_incl fun z ↦ by
    simp only [complexDerivMap_incl, fderiv_fun_add hF hG, add_apply,
      ContinuousLinearMap.toLinearMap_add, map_add, LinearMap.add_apply]

/-- **The derivative of a negative at the complex fields** is the negative of the derivative. -/
@[simp]
theorem complexDerivMap_neg :
    complexDerivMap ez e e' (fun z ↦ -F z) = -complexDerivMap ez e e' F :=
  ez.ext_incl fun z ↦ by
    simp only [complexDerivMap_incl, fderiv_fun_neg, neg_apply,
      ContinuousLinearMap.toLinearMap_neg, map_neg, LinearMap.neg_apply]

/-- **The derivative of a difference at the complex fields** is the difference of the
derivatives. -/
theorem complexDerivMap_sub (hF : DifferentiableAt ℝ F 0) (hG : DifferentiableAt ℝ G 0) :
    complexDerivMap ez e e' (fun z ↦ F z - G z) =
      complexDerivMap ez e e' F - complexDerivMap ez e e' G := by
  simpa only [sub_eq_add_neg, complexDerivMap_neg] using
    complexDerivMap_add ez e e' hF (G := fun z ↦ -G z) hG.neg

/-- **The derivative of a real multiple at the complex fields** is the complex multiple of the
derivative. -/
@[simp]
theorem complexDerivMap_const_smul (r : ℝ) :
    complexDerivMap ez e e' (fun z ↦ r • F z) = (r : ℂ) • complexDerivMap ez e e' F := by
  have h : fderiv ℝ (fun z ↦ r • F z) = r • fderiv ℝ F := fderiv_const_smul_field r
  exact ez.ext_incl fun z ↦ by
    simp only [complexDerivMap_incl, h, Pi.smul_apply, smul_apply,
      ContinuousLinearMap.toLinearMap_smul, RealForm.extendHom_real_smul, LinearMap.smul_apply]

/-- **The derivative of a sum with a constant at the complex fields** is the derivative. -/
@[simp]
theorem complexDerivMap_add_const (C : V →L[ℝ] W) :
    complexDerivMap ez e e' (fun z ↦ F z + C) = complexDerivMap ez e e' F := by
  simp only [complexDerivMap, fderiv_add_const]

/-- **A family constant in the field has no vertices.** -/
@[simp]
theorem complexDerivMap_const (C : V →L[ℝ] W) :
    complexDerivMap ez e e' (fun _ : Z ↦ C) = 0 :=
  ez.ext_incl fun z ↦ by simp

/-- **The second derivative of a sum at the complex fields** is the sum of the second
derivatives (`fderiv_fderiv_add`). -/
theorem complexDeriv₂Map_add (hF : ContDiffAt ℝ 2 F 0) (hG : ContDiffAt ℝ 2 G 0) :
    complexDeriv₂Map ez e e' (fun z ↦ F z + G z) =
      complexDeriv₂Map ez e e' F + complexDeriv₂Map ez e e' G :=
  ez.ext_incl fun z ↦ ez.ext_incl fun z' ↦ by
    simp only [complexDeriv₂Map_incl_incl, fderiv_fderiv_add hF hG,
      add_apply, ContinuousLinearMap.toLinearMap_add, map_add,
      LinearMap.add_apply]

/-- **The second derivative of a negative at the complex fields** is the negative of the second
derivative. -/
@[simp]
theorem complexDeriv₂Map_neg :
    complexDeriv₂Map ez e e' (fun z ↦ -F z) = -complexDeriv₂Map ez e e' F := by
  have h : fderiv ℝ (fun z ↦ -F z) = fun z ↦ -fderiv ℝ F z := funext fun _ ↦ fderiv_fun_neg
  exact ez.ext_incl fun z ↦ ez.ext_incl fun z' ↦ by
    simp only [complexDeriv₂Map_incl_incl, h, fderiv_fun_neg, neg_apply,
      ContinuousLinearMap.toLinearMap_neg, map_neg, LinearMap.neg_apply]

/-- **The second derivative of a difference at the complex fields** is the difference of the
second derivatives. -/
theorem complexDeriv₂Map_sub (hF : ContDiffAt ℝ 2 F 0) (hG : ContDiffAt ℝ 2 G 0) :
    complexDeriv₂Map ez e e' (fun z ↦ F z - G z) =
      complexDeriv₂Map ez e e' F - complexDeriv₂Map ez e e' G := by
  simpa only [sub_eq_add_neg, complexDeriv₂Map_neg] using complexDeriv₂Map_add ez e e' hF hG.neg

/-- **The second derivative of a real multiple at the complex fields** is the complex multiple of
the second derivative. -/
@[simp]
theorem complexDeriv₂Map_const_smul (r : ℝ) :
    complexDeriv₂Map ez e e' (fun z ↦ r • F z) = (r : ℂ) • complexDeriv₂Map ez e e' F := by
  have h : fderiv ℝ (fderiv ℝ fun z ↦ r • F z) = r • fderiv ℝ (fderiv ℝ F) := by
    rw [show (fun z ↦ r • F z) = r • F from rfl, fderiv_const_smul_field r,
      fderiv_const_smul_field r]
  exact ez.ext_incl fun z ↦ ez.ext_incl fun z' ↦ by
    simp only [complexDeriv₂Map_incl_incl, h, Pi.smul_apply, smul_apply,
      ContinuousLinearMap.toLinearMap_smul, RealForm.extendHom_real_smul, LinearMap.smul_apply]

/-- **The second derivative of a sum with a constant at the complex fields** is the second
derivative. -/
@[simp]
theorem complexDeriv₂Map_add_const (C : V →L[ℝ] W) :
    complexDeriv₂Map ez e e' (fun z ↦ F z + C) = complexDeriv₂Map ez e e' F := by
  have h : fderiv ℝ (fun z ↦ F z + C) = fderiv ℝ F := funext fun _ ↦ fderiv_add_const C
  simp only [complexDeriv₂Map, h]

/-- **A family constant in the field has no vertices of second order.** -/
@[simp]
theorem complexDeriv₂Map_const (C : V →L[ℝ] W) :
    complexDeriv₂Map ez e e' (fun _ : Z ↦ C) = 0 :=
  ez.ext_incl fun z ↦ ez.ext_incl fun z' ↦ by simp

end Deriv

end CoreLean.WilsonLoop
