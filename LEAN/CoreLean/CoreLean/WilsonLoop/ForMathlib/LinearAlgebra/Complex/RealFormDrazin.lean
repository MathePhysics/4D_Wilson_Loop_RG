module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.DrazinInverse

/-!
# The Drazin inverse of the complex extension of a real operator

The complex linear extension `S ↦ S̃` of the operators of a finite-dimensional real form
(`RealForm.extendAlgHom`) is a homomorphism of rings, so it commutes with the Drazin inverse:
`(Sᴰ)~ = (S̃)ᴰ` (`RealForm.extend_drazinInverse`), with no invertibility.  This is the analogue of
`RealForm.extend_ringInverse` for the Drazin inverse, which inverts an operator on its invertible
part only.

## Main statements

* `RealForm.extend_drazinInverse`: `(Sᴰ)~ = (S̃)ᴰ`.
-/

@[expose] public section

noncomputable section

namespace RealForm

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V]
  [Module ℂ V] [FiniteDimensional ℂ V] (e : RealForm E V)

/-- **The extension commutes with the Drazin inverse**: `(Sᴰ)~ = (S̃)ᴰ` for every operator `S`
(`Module.End.map_drazinInverse` for the homomorphism `RealForm.extendAlgHom`). -/
@[simp]
theorem extend_drazinInverse (S : Module.End ℝ E) :
    e.extend (Module.End.drazinInverse S) = Module.End.drazinInverse (e.extend S) :=
  (Module.End.map_drazinInverse S e.extendAlgHom).symm

end RealForm
