module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormMap

/-!
# The complex extension of a real multiple

The complex extension `f̃` of a real linear map along real forms (`RealForm.extendHom`) is real
linear in `f`; for a real multiple it is the complex multiple: `(r f)~ = (r : ℂ) f̃`
(`RealForm.extendHom_real_smul`).

## Implementation notes

This belongs in `RealFormMap.lean`, next to `RealForm.extendHom`.  It is in a file of its own
because that file is upstream of most of the folder, so that an edit to it rebuilds every slot;
it is to be moved there with the next batched move.

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.
-/

@[expose] public section

namespace RealForm

/-- **The complex extension of a real multiple** `r f` is the complex multiple `(r : ℂ) f̃`. -/
theorem extendHom_real_smul {E E' V V' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (e : RealForm E V) (e' : RealForm E' V') (r : ℝ) (f : E →ₗ[ℝ] E') :
    e.extendHom e' (r • f) = (r : ℂ) • e.extendHom e' f := by
  rw [map_smul]
  exact (Complex.coe_smul r _).symm

end RealForm
