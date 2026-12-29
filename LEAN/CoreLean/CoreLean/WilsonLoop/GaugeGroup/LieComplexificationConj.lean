module

public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormConj

/-!
# The conjugation of `𝔤^c` along `𝔤` is the adjoint

The conjugation `A + iB ↦ A - iB` of `𝔤^c = 𝔤 ⊕ i𝔤` along its real form `𝔤`
(`LieSpace.realForm`, `RealForm.conjₛₗ`) is the adjoint `Z ↦ Z^*` of matrices, the elements of
`𝔤` being Hermitian (Core, `def:group`(i)).  So the conjugate values `ū` of the adjoint rule for
the symbols of the vertices (`HasBlochVertexSymbolsAlong.adjoint`) are, for fields with values in
`𝔤^c`, the adjoints of the matrices.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.coe_realForm_conjₛₗ_apply`: `(Z̄ : Mat) = Z^*`.

## References

* Core, `def:group`(i).
-/

@[expose] public section

open Matrix

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **The conjugation of `𝔤^c` along `𝔤` is the adjoint of matrices**:
`A + iB ↦ A - iB = (A + iB)^*` for `A, B ∈ 𝔤` Hermitian (Core, `def:group`(i)). -/
@[simp]
theorem coe_realForm_conjₛₗ_apply (Z : G.lieCSubmodule hG) :
    ((realForm hG).conjₛₗ Z : Matrix (Fin N) (Fin N) ℂ) = (Z : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  obtain ⟨⟨A, B⟩, rfl⟩ := (realForm hG).equiv.surjective Z
  rw [RealForm.conjₛₗ_equiv]
  change (prodEquivLieC hG (A, -B) : Matrix (Fin N) (Fin N) ℂ) = (prodEquivLieC hG (A, B))ᴴ
  rw [coe_prodEquivLieC_apply, coe_prodEquivLieC_apply, map_neg, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, (isHermitian_val A).eq, (isHermitian_val B).eq, Complex.star_def,
    Complex.conj_I, smul_neg, neg_smul]

end CoreLean.GaugeGroup.LieSpace
