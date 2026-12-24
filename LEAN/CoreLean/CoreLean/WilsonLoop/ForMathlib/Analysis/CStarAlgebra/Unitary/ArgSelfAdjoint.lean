module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

@[expose] public section

/-!
# The argument of a unitary is natural

`Unitary.argSelfAdjoint u` is the selfadjoint element `arg u` given by the continuous functional
calculus.  Continuous star algebra isomorphisms commute with the continuous functional calculus
(`StarAlgHomClass.map_cfc`; a star algebra homomorphism of C⋆-algebras is continuous) and preserve
the spectrum, so they commute with `argSelfAdjoint` as
well, including when `arg` is not continuous on the spectrum (both sides are then `0`).  In
particular `arg (w u w⋆) = w (arg u) w⋆` for unitaries `u` and `w`.

## Main statements

* `StarAlgEquiv.map_argSelfAdjoint`: `φ (arg u) = arg (φ u)` for a star algebra isomorphism `φ`
  of C⋆-algebras (automatically continuous).
* `Unitary.argSelfAdjoint_conj`: `arg (w u w⋆) = w (arg u) w⋆`.
-/

open Complex
open scoped CStarAlgebra

/-- **Star algebra isomorphisms of C⋆-algebras commute with the argument of the unitaries**:
`φ (arg u) = arg v` for `v = φ u`.  Where `arg` is continuous on the spectrum of `u` this is
`StarAlgHomClass.map_cfc` (`φ` is continuous, as every star algebra homomorphism of
C⋆-algebras); elsewhere both sides are `0`, the spectra of `u` and `φ u` being equal. -/
theorem StarAlgEquiv.map_argSelfAdjoint {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A ≃⋆ₐ[ℂ] B) {u : unitary A} {v : unitary B} (h : (v : B) = φ u) :
    φ (Unitary.argSelfAdjoint u : A) = Unitary.argSelfAdjoint v := by
  simp only [Unitary.argSelfAdjoint_coe, h]
  by_cases hf : ContinuousOn (fun z : ℂ ↦ (arg z : ℂ)) (spectrum ℂ (u : A))
  · exact StarAlgHomClass.map_cfc φ _ _ hf (map_continuous φ)
  · have hs : spectrum ℂ (φ (u : A)) = spectrum ℂ (u : A) :=
      AlgEquiv.spectrum_eq (AlgEquiv.ofClass φ) _
    rw [cfc_apply_of_not_continuousOn _ hf, cfc_apply_of_not_continuousOn _ (hs ▸ hf), map_zero]

/-- **The argument of a conjugate unitary**: `arg (w u w⋆) = w (arg u) w⋆` for unitaries `u` and
`w` (`StarAlgEquiv.map_argSelfAdjoint` for `Unitary.conjStarAlgAut`). -/
theorem Unitary.argSelfAdjoint_conj {A : Type*} [CStarAlgebra A] (w u : unitary A) :
    (Unitary.argSelfAdjoint (w * u * star w) : A) =
      (w : A) * Unitary.argSelfAdjoint u * (star w : A) :=
  ((conjStarAlgAut ℂ A w).map_argSelfAdjoint rfl).symm
