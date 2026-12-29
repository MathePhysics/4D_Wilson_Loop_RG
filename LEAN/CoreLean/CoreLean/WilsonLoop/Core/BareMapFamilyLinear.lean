module

public import CoreLean.WilsonLoop.Core.BareFibreIntegrand

/-!
# The families of the bare torus are linear in the map

Supplement `S-sec:symbols` ("Symbols"): the family `b ↦ A(e^{ib})` of a map `A` of the
configurations (`bareMapFamily`) is real linear in `A`, and the family of the adjoints is the
family of the adjoints.  The rules of the Bloch vertex families for sums, real multiples and
transposes (`IsBlochVertexFamilyOn.add`, `IsBlochVertexFamilyOn.const_smul`,
`IsBlochVertexFamilyAlong.adjoint`) then apply to the families of linear combinations of maps.

## Main statements

* `bareMapFamily_add`, `bareMapFamily_neg`, `bareMapFamily_sub`, `bareMapFamily_smul`: the family
  is real linear in the map.
* `bareMapFamily_adjoint`: the family of the adjoints is the family of the adjoints.

## Implementation notes

These belong in `Core/BareFibreIntegrand.lean`, next to `bareMapFamily`; they are in a file of
their own so that the many modules downstream of that file are not rebuilt.

## References

* Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **The family of a sum is the sum of the families.** -/
theorem bareMapFamily_add (A B : Config N K → V →ₗ[ℝ] W) :
    bareMapFamily hG (A + B) = bareMapFamily hG A + bareMapFamily hG B := by
  funext b
  simp only [bareMapFamily, Pi.add_apply, map_add]

/-- **The family of a negative is the negative of the family.** -/
theorem bareMapFamily_neg (A : Config N K → V →ₗ[ℝ] W) :
    bareMapFamily hG (-A) = -bareMapFamily hG A := by
  funext b
  simp only [bareMapFamily, Pi.neg_apply, map_neg]

/-- **The family of a difference is the difference of the families.** -/
theorem bareMapFamily_sub (A B : Config N K → V →ₗ[ℝ] W) :
    bareMapFamily hG (A - B) = bareMapFamily hG A - bareMapFamily hG B := by
  funext b
  simp only [bareMapFamily, Pi.sub_apply, map_sub]

/-- **The family of a real multiple is the multiple of the family.** -/
theorem bareMapFamily_smul (r : ℝ) (A : Config N K → V →ₗ[ℝ] W) :
    bareMapFamily hG (r • A) = r • bareMapFamily hG A := by
  funext b
  simp only [bareMapFamily, Pi.smul_apply, map_smul]

/-- **The family of the adjoints is the family of the adjoints**: `(A(e^{ib}))ᵀ`, read as a
continuous linear map, is the adjoint of the continuous linear map `A(e^{ib})`
(`LinearMap.adjoint_toContinuousLinearMap`). -/
theorem bareMapFamily_adjoint [FiniteDimensional ℝ W] (A : Config N K → V →ₗ[ℝ] W) :
    bareMapFamily hG (fun U ↦ (A U).adjoint) =
      fun b ↦ ContinuousLinearMap.adjoint (bareMapFamily hG A b) := by
  funext b
  simp only [bareMapFamily, LinearMap.adjoint_toContinuousLinearMap]

end CoreLean.WilsonLoop
