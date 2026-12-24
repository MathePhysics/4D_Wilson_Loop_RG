module

public import CoreLean.WilsonLoop.GaugeGroup.IrrepRepresentation

@[expose] public section

/-!
# Schur's lemma for an irreducible representation

Let `π` be an irreducible unitary representation of `G` (`CoreLean.WilsonLoop.Irrep`). A
complex matrix which commutes with every `π(g)` is a multiple of the identity.  The multiple is the
normalised trace.  A matrix `A` with `A π(g) = σ(g) A` for two irreducible representations is `0`
or invertible.

## Main statements

* `CoreLean.WilsonLoop.Irrep.exists_eq_smul_one_of_commute`: **Schur's lemma**: a matrix `A`
  commuting with `π(G)` is `ω 1`.
* `CoreLean.WilsonLoop.Irrep.eq_ntr_smul_one_of_commute`: then `A = tr(A) 1`, with the
  normalised trace `tr`.
* `CoreLean.WilsonLoop.Irrep.eq_ntr_smul_one_of_toHom_mul_mul_toHom_inv_eq`: a matrix `Y` with
  `π(u) Y π(u⁻¹) = Y` for all `u` is `tr(Y) 1`, the flat value of [WL] `sec:small-field-map`.
* `CoreLean.WilsonLoop.Irrep.bijective_mulVec_or_eq_zero`: **Schur's lemma for two
  representations**: a matrix `A` with `A π(g) = σ(g) A` is `0` or bijective.
* `CoreLean.WilsonLoop.Irrep.equivOfIntertwining`: a nonzero such `A` is an equivalence of the
  representations.
* `CoreLean.WilsonLoop.Irrep.commute_toHom_center`: the image of a central element commutes with
  `π(G)`.

## Implementation notes

`Irrep` is a matrix representation whose irreducibility is stated on the submodules of
`Fin (dim π) → ℂ` (`Irrep.irreducible`).  Schur's lemma is Mathlib's
(`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`, through
`Representation.IsIrreducible.exists_eq_smul_one_of_commute`), applied to the representation
`Irrep.toRepresentation`, which is irreducible (`Irrep.isIrreducible_toRepresentation`); a matrix
commuting with `π(G)` is an intertwining map of it (`Irrep.isIntertwiningMap_toLin'_iff`), and the
multiple is the normalised trace by
`Representation.IsIrreducible.eq_trace_div_finrank_smul_one_of_commute`.  It was
first written for the centre of `G`, whose case is `Irrep.toHom_center_eq_character_smul`
(`Proof/CentreSymmetry.lean`), through `Irrep.commute_toHom_center`.

## References

* [WL] `rem:winding` (the centre), `eq:casimir-number` (the Casimir operator),
  `sec:small-field-map` (the flat parts) and `sec:reference-gas` (the flat values `c_W`).
-/

namespace CoreLean

namespace WilsonLoop

namespace Irrep

variable {N : ℕ} {G : GaugeGroup N} (π : Irrep G)

/-- **Schur's lemma, with the multiple**: a matrix `A` which commutes with every `π(g)` is
`tr(A) 1`, with the normalised trace `tr = (dim π)⁻¹ Tr`. -/
theorem eq_ntr_smul_one_of_commute {A : Matrix (Fin π.dim) (Fin π.dim) ℂ}
    (hA : ∀ g : G.carrier, Commute A (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ)) :
    A = ntr A • 1 := by
  refine Matrix.toLin'.injective <|
    (Representation.IsIrreducible.eq_trace_div_finrank_smul_one_of_commute
      (ρ := π.toRepresentation) (f := Matrix.toLin' A) <|
        Representation.isIntertwiningMap_iff_commute.1 <|
          isIntertwiningMap_toLin'_iff.2 fun g ↦ (hA g).eq).trans ?_
  simp [ntr, Matrix.trace_toLin'_eq, div_eq_inv_mul, Module.End.one_eq_id]

/-- **Schur's lemma**: a matrix which commutes with every `π(g)` of an irreducible
representation `π` is a multiple of the identity. -/
theorem exists_eq_smul_one_of_commute {A : Matrix (Fin π.dim) (Fin π.dim) ℂ}
    (hA : ∀ g : G.carrier, Commute A (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ)) :
    ∃ ω : ℂ, A = ω • 1 :=
  ⟨ntr A, π.eq_ntr_smul_one_of_commute hA⟩

/-- **The flat value is a scalar**: a matrix `Y` with `π(u) Y π(u⁻¹) = Y` for every `u ∈ G` is
`tr(Y) 1`, with the normalised trace `tr`.  This is [WL] `sec:small-field-map` ("The flat
parts"): the flat value of a group on one loop, the insertion at the trivial background, is
invariant under the constant gauge transformations, which fix that background, and by Schur's
lemma it is the multiple `c_W id` of the identity, `c_W` being its normalised trace (the activities
of the reference gas, [WL] `sec:reference-gas`). -/
theorem eq_ntr_smul_one_of_toHom_mul_mul_toHom_inv_eq {Y : Matrix (Fin π.dim) (Fin π.dim) ℂ}
    (hY : ∀ u : G.carrier, (π.toHom u : Matrix (Fin π.dim) (Fin π.dim) ℂ) * Y * π.toHom u⁻¹ = Y) :
    Y = ntr Y • 1 :=
  π.eq_ntr_smul_one_of_commute fun u ↦
    calc Y * π.toHom u = π.toHom u * Y * π.toHom u⁻¹ * π.toHom u := by rw [hY u]
      _ = π.toHom u * Y := by simp [Matrix.mul_assoc]

/-- **Schur's lemma for two irreducible representations**: a matrix `A` with `A π(g) = σ(g) A` for
every `g` is `0`, or it is bijective (so that `π` and `σ` are equivalent). -/
theorem bijective_mulVec_or_eq_zero {σ : Irrep G} {A : Matrix (Fin σ.dim) (Fin π.dim) ℂ}
    (hA : ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
      (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A) :
    Function.Bijective A.mulVec ∨ A = 0 :=
  (Representation.IsIrreducible.bijective_or_eq_zero (intertwiningMapOfMatrix hA)).imp id
    (intertwiningMapOfMatrix_eq_zero_iff hA).1

/-- **Schur's lemma for two irreducible representations**: a nonzero matrix `A` with
`A π(g) = σ(g) A` for every `g` is an equivalence of `π` with `σ`, `v ↦ A v`. -/
noncomputable def equivOfIntertwining {σ : Irrep G} {A : Matrix (Fin σ.dim) (Fin π.dim) ℂ}
    (hA : ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
      (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A) (hA0 : A ≠ 0) :
    π.toRepresentation.Equiv σ.toRepresentation :=
  (intertwiningMapOfMatrix hA).ofBijective ((π.bijective_mulVec_or_eq_zero hA).resolve_right hA0)

@[simp]
theorem equivOfIntertwining_apply {σ : Irrep G} {A : Matrix (Fin σ.dim) (Fin π.dim) ℂ}
    (hA : ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
      (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A) (hA0 : A ≠ 0) (v : Fin π.dim → ℂ) :
    π.equivOfIntertwining hA hA0 v = A.mulVec v :=
  rfl

/-- The image of a central element commutes with `π(G)`. -/
theorem commute_toHom_center (z : Subgroup.center G.carrier) (g : G.carrier) :
    Commute (π.toHom z : Matrix (Fin π.dim) (Fin π.dim) ℂ) (π.toHom g) := by
  rw [Commute, SemiconjBy, ← Submonoid.coe_mul, ← Submonoid.coe_mul, ← map_mul, ← map_mul,
    Subgroup.mem_center_iff.1 z.2 g]

end Irrep

end WilsonLoop

end CoreLean
