module

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.Order.Partition.Finpartition

/-!
# Tensor products over a dependent sum, and over the parts of a partition

For a family of modules `M i b` indexed by a dependent sum `Σ i, β i`, the tensor product over
the pairs `⟨i, b⟩` is the tensor product over `i` of the tensor products over `b`:
`⨂_{⟨i, b⟩} M i b ≅ ⨂_i ⨂_b M i b`, `⨂ₜ_{⟨i, b⟩} m i b ↦ ⨂ₜ_i ⨂ₜ_b m i b`.  The map
(`PiTensorProduct.sigmaCurry`) exists over any commutative semiring; it is an isomorphism
(`PiTensorProduct.sigmaCurryEquiv`) for finite index types and free modules, where it maps a
product basis to a product basis.  For a finite partition `𝔓` of the indices this gives
`⨂_{S ∈ 𝔓} ⨂_{i ∈ S} M i ≅ ⨂_i M i` (`PiTensorProduct.finpartitionEquiv`).

Mathlib has the binary case (`PiTensorProduct.tmulEquivDep`) and notes that it has no
associativity of `PiTensorProduct` yet (`Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean`).  A
Mathlib candidate, for `Mathlib/LinearAlgebra/PiTensorProduct/Basis.lean`; the isomorphism holds
without freeness, which a proof by the universal property would give.

## Main definitions

* `PiTensorProduct.sigmaCurry`: `⨂_{⟨i, b⟩} M i b →ₗ ⨂_i ⨂_b M i b`.
* `PiTensorProduct.sigmaCurryEquiv`: the same as a linear equivalence, for finite index types and
  free modules.
* `PiTensorProduct.finpartitionEquiv`: `⨂_{S ∈ 𝔓} ⨂_{i ∈ S} M i ≃ₗ ⨂_i M i` for a finite
  partition `𝔓` of a finite type.

## Main statements

* `PiTensorProduct.bijective_sigmaCurry`: `sigmaCurry` is bijective for finite index types and
  free modules.
* `PiTensorProduct.sigmaCurry_tprod`, `PiTensorProduct.sigmaCurryEquiv_symm_tprod_tprod`,
  `PiTensorProduct.finpartitionEquiv_tprod_tprod`, `PiTensorProduct.finpartitionEquiv_symm_tprod`:
  the maps on pure tensors.

## Implementation notes

The bijectivity is proved with product bases (`Basis.piTensorProduct`), chosen by
`Module.Free.chooseBasis`; the maps do not depend on the choice.  Use the `_tprod` lemmas rather
than unfolding the definitions.

## References

* The Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:fluctuation-identity`(iii):
  "the tensor product of the spaces of all the factors being identified with the product over the
  classes of the products over `𝔊(C)`".
-/

@[expose] public section

open Finset Module

open scoped TensorProduct

namespace PiTensorProduct

variable {R : Type*} [CommSemiring R]

section Sigma

variable {ι : Type*} {β : ι → Type*} {M : ∀ i, β i → Type*} [∀ i b, AddCommMonoid (M i b)]
  [∀ i b, Module R (M i b)]

variable (R M) in
/-- **The tensor product over a dependent sum as an iterated tensor product**:
`⨂_{⟨i, b⟩} M i b → ⨂_i ⨂_b M i b`, `⨂ₜ_{⟨i, b⟩} m i b ↦ ⨂ₜ_i ⨂ₜ_b m i b`. -/
noncomputable def sigmaCurry : (⨂[R] (j : Σ i, β i), M j.1 j.2) →ₗ[R] ⨂[R] i, ⨂[R] b, M i b :=
  lift (MultilinearMap.compMultilinearMap (tprod R) fun _ ↦ tprod R)

@[simp]
theorem sigmaCurry_tprod (m : ∀ j : Σ i, β i, M j.1 j.2) :
    sigmaCurry R M (tprod R m) = ⨂ₜ[R] i, ⨂ₜ[R] b, m ⟨i, b⟩ := by
  rw [sigmaCurry, lift.tprod]
  rfl

variable [Finite ι] [∀ i, Finite (β i)] [∀ i b, Free R (M i b)]

/-- **`sigmaCurry` is bijective** for finite index types and free modules: it maps the product
basis of `⨂_{⟨i, b⟩} M i b` onto the product basis of `⨂_i ⨂_b M i b`. -/
theorem bijective_sigmaCurry : Function.Bijective (sigmaCurry R M) := by
  let B := Basis.piTensorProduct fun j : Σ i, β i ↦ Free.chooseBasis R (M j.1 j.2)
  let e := B.equiv
    (Basis.piTensorProduct fun i ↦ Basis.piTensorProduct fun b ↦ Free.chooseBasis R (M i b))
    (Equiv.piCurry fun i b ↦ Free.ChooseBasisIndex R (M i b))
  have he : e.toLinearMap = sigmaCurry R M := B.ext fun p ↦ by
    rw [LinearEquiv.coe_coe, Basis.equiv_apply]
    simp only [B, Basis.piTensorProduct_apply, sigmaCurry_tprod]
    rfl
  rw [← he, LinearEquiv.coe_coe]
  exact e.bijective

variable (R M) in
/-- **The tensor product over a dependent sum is the iterated tensor product**, for finite index
types and free modules: `sigmaCurry` as a linear equivalence
`⨂_{⟨i, b⟩} M i b ≃ ⨂_i ⨂_b M i b`. -/
noncomputable def sigmaCurryEquiv :
    (⨂[R] (j : Σ i, β i), M j.1 j.2) ≃ₗ[R] ⨂[R] i, ⨂[R] b, M i b :=
  .ofBijective (sigmaCurry R M) bijective_sigmaCurry

@[simp]
theorem coe_sigmaCurryEquiv : ⇑(sigmaCurryEquiv R M) = sigmaCurry R M :=
  rfl

theorem sigmaCurryEquiv_tprod (m : ∀ j : Σ i, β i, M j.1 j.2) :
    sigmaCurryEquiv R M (tprod R m) = ⨂ₜ[R] i, ⨂ₜ[R] b, m ⟨i, b⟩ :=
  sigmaCurry_tprod m

@[simp]
theorem sigmaCurryEquiv_symm_tprod_tprod (m : ∀ i b, M i b) :
    (sigmaCurryEquiv R M).symm (⨂ₜ[R] i, ⨂ₜ[R] b, m i b) = ⨂ₜ[R] j : Σ i, β i, m j.1 j.2 := by
  rw [LinearEquiv.symm_apply_eq, sigmaCurryEquiv_tprod]

end Sigma

section Finpartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] [∀ i, Free R (M i)]

variable (R M) in
/-- **The tensor product over the parts of a partition of the tensor products over the parts**:
`⨂_{S ∈ 𝔓} ⨂_{i ∈ S} M i ≃ ⨂_i M i` for a finite partition `𝔓` of a finite type and free modules,
`⨂ₜ_S ⨂ₜ_{i ∈ S} m i ↦ ⨂ₜ_i m i`. -/
noncomputable def finpartitionEquiv (𝔓 : Finpartition (univ : Finset ι)) :
    (⨂[R] (S : 𝔓.parts), ⨂[R] (i : S.1), M i) ≃ₗ[R] ⨂[R] i, M i :=
  (sigmaCurryEquiv R fun (S : 𝔓.parts) (i : S.1) ↦ M i).symm ≪≫ₗ
    (reindex R M ((Equiv.subtypeUnivEquiv mem_univ).symm.trans 𝔓.equivSigmaParts)).symm

@[simp]
theorem finpartitionEquiv_tprod_tprod (𝔓 : Finpartition (univ : Finset ι)) (m : ∀ i, M i) :
    finpartitionEquiv R M 𝔓 (⨂ₜ[R] (S : 𝔓.parts), ⨂ₜ[R] (i : S.1), m i) = ⨂ₜ[R] i, m i := by
  rw [finpartitionEquiv]
  refine (LinearEquiv.trans_apply _).trans ?_
  rw [sigmaCurryEquiv_symm_tprod_tprod (M := fun (S : 𝔓.parts) (i : S.1) ↦ M i) fun _ i ↦ m i]
  exact reindex_symm_tprod _ m

@[simp]
theorem finpartitionEquiv_symm_tprod (𝔓 : Finpartition (univ : Finset ι)) (m : ∀ i, M i) :
    (finpartitionEquiv R M 𝔓).symm (⨂ₜ[R] i, m i) =
      ⨂ₜ[R] (S : 𝔓.parts), ⨂ₜ[R] (i : S.1), m i := by
  rw [LinearEquiv.symm_apply_eq, finpartitionEquiv_tprod_tprod]

end Finpartition

end PiTensorProduct
