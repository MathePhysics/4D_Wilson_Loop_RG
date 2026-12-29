module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormConj
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Complexification
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.TwistedIntertwining

/-!
# The conjugation of a real form on the isotypic components

## Main statements

* `RealForm.IsComplexification.conjₛₗ_mem_isotypic`: the conjugate of a vector of the character `χ`
  has the character `-χ`.
-/

@[expose] public section

namespace RealForm

/-- **The conjugate of a Bloch field of the character `χ` has the character `-χ`.** -/
theorem IsComplexification.conjₛₗ_mem_isotypic {E V H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Finite H] {e : RealForm E V}
    {ρ : Representation ℝ (Multiplicative H) E} {σ : Representation ℂ (Multiplicative H) V}
    (h : e.IsComplexification ρ σ) {χ : AddChar H ℂ} {v : V} (hv : v ∈ σ.isotypic χ) :
    e.conjₛₗ v ∈ σ.isotypic (-χ) := fun g ↦ by
  have hc : σ (Multiplicative.ofAdd g) (e.conjₛₗ v) = e.conjₛₗ (σ (Multiplicative.ofAdd g) v) := by
    obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.surjective v
    rw [conjₛₗ_equiv]
    simp only [equiv_apply, map_add, map_smul, ← h _ _, conjₛₗ_incl, conjₛₗ_I_smul, map_neg,
      smul_neg]
  rw [hc, hv g, LinearMap.map_smulₛₗ, AddChar.neg_apply, AddChar.map_neg_eq_conj]

end RealForm
