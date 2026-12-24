module

public import CoreLean.RetainedUnitForm
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry

@[expose] public section

/-!
# The values of a field at the oriented bonds: the bridge to upstream

A field on the positive bonds is extended to the oriented bonds by `B(b⁻¹) = -B(b)`
(`CoreLean.WilsonLoop.orientedVal`, Core, proof of `prop:polarisation`(ii)).  Upstream has the same
extension for the curried forms `Fin 4 → Site n → E`: `CoreLean.RetainedUnit.bval`
(`RetainedUnitForm.lean`), on which its sums along paths are built.  The same extension appears
upstream as `CoreLean.RegularAverages.Aof` (the field `A_b = (1/i) Log V(b)`, `A_{b⁻¹} = -A_b`) and
as the continuous linear map `CoreLean.RelativeAverage.bondL` on the matrix-valued forms.

## Main statements

* `CoreLean.WilsonLoop.orientedVal_uncurry`: `orientedVal (uncurry B) b = RetainedUnit.bval B b`.
-/

namespace CoreLean.WilsonLoop

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]

/-- **`orientedVal` is upstream's `RetainedUnit.bval`** on the curried forms. -/
theorem orientedVal_uncurry (B : Fin 4 → Site n → E) (b : Bond n) :
    orientedVal (Function.uncurry B) b = RetainedUnit.bval B b := by
  obtain ⟨x, μ, s⟩ := b
  cases s <;> rfl

end CoreLean.WilsonLoop
