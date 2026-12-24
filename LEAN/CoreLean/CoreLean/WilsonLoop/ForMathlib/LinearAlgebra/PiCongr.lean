module

public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Reindexing and fibrewise linear equivalences of dependent functions

For an equivalence `h₁ : ι ≃ ι'` of index types and linear equivalences
`w b : φ (h₁.symm b) ≃ₗ[R] ψ b`, `b : ι'`, the map `B ↦ (b ↦ w b (B (h₁.symm b)))` is a linear
equivalence `(∀ i, φ i) ≃ₗ[R] (∀ b, ψ b)`: the reindexing along `h₁` followed by `w b` in the
coordinate `b`.  It is `Equiv.piCongr' h₁ w` as a linear equivalence.

The changes of variables of lattice gauge theory under the symmetries of the lattice are of this
form: the action of a symmetry on the fields on the positive bonds, with the weights `±1` (the
sign of a reversed bond) or `-Ad_{V(b)}⁻¹` (the pull-back of `1`-forms at a configuration `V`),
and the adjoint action of a gauge transformation, with `h₁ = id`.

## Main definitions

* `LinearEquiv.piCongr' h₁ w`: the linear equivalence `B ↦ (b ↦ w b (B (h₁.symm b)))`.

## Main statements

* `LinearEquiv.piCongr'_apply`, `LinearEquiv.piCongr'_symm_apply_symm_apply`: its values and
  those of its inverse; `LinearEquiv.piCongr'_symm_apply`, `LinearEquiv.piCongr'_symm`: the
  inverse between non-dependent function spaces, a `piCongr'` along `h₁.symm`.
* `LinearEquiv.piCongr'_toEquiv`: its equivalence is `Equiv.piCongr'`.
* `LinearEquiv.piCongr'_trans`: the composite of two is one, with the composed weights.
* `LinearEquiv.piCongr'_refl_left`, `LinearEquiv.piCongr'_refl_right`, `LinearEquiv.piCongr'_refl`:
  with the identity reindexing it is `LinearEquiv.piCongrRight`, with the identity weights the
  reindexing `LinearEquiv.piCongrLeft'`, and with both the identity.

## Implementation notes

A Mathlib candidate, for `Mathlib/LinearAlgebra/Pi.lean`, after `LinearEquiv.piCongrLeft'`.  The
convention is that of `Equiv.piCongr'` (the fibres of the weights are indexed by the new indices
`b`), which makes the values `piCongr' h₁ w B b = w b (B (h₁.symm b))` hold without a cast.
`Equiv.piCongr`, `Homeomorph.piCongr` and `UniformEquiv.piCongr` index the fibres by the old
indices instead, and their forward values carry a cast; no linear version of those is needed
here.  The measure preservation is in `CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiCongr`,
the continuous version in `CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.PiCongr`.
-/

namespace LinearEquiv

variable {R : Type*} [Semiring R] {ι ι' ι'' : Type*} {φ : ι → Type*} {ψ : ι' → Type*}
  {χ : ι'' → Type*} [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)]
  [∀ b, AddCommMonoid (ψ b)] [∀ b, Module R (ψ b)] [∀ c, AddCommMonoid (χ c)]
  [∀ c, Module R (χ c)]

/-- **Reindexing followed by fibrewise linear equivalences**: for `h₁ : ι ≃ ι'` and linear
equivalences `w b : φ (h₁.symm b) ≃ₗ[R] ψ b`, the linear equivalence
`B ↦ (b ↦ w b (B (h₁.symm b)))` of the dependent functions: the reindexing
`LinearEquiv.piCongrLeft' R φ h₁` followed by `LinearEquiv.piCongrRight w`.  It is
`Equiv.piCongr' h₁ w` as a linear equivalence (`piCongr'_toEquiv`). -/
def piCongr' (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃ₗ[R] ψ b) : (∀ i, φ i) ≃ₗ[R] ∀ b, ψ b :=
  (piCongrLeft' R φ h₁).trans (piCongrRight w)

@[simp]
theorem piCongr'_apply (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃ₗ[R] ψ b) (B : ∀ i, φ i)
    (b : ι') : piCongr' h₁ w B b = w b (B (h₁.symm b)) :=
  rfl

theorem piCongr'_toEquiv (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃ₗ[R] ψ b) :
    (piCongr' h₁ w).toEquiv = Equiv.piCongr' h₁ fun b ↦ (w b).toEquiv :=
  rfl

@[simp]
theorem piCongr'_symm_apply_symm_apply (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃ₗ[R] ψ b)
    (B : ∀ b, ψ b) (b : ι') : (piCongr' h₁ w).symm B (h₁.symm b) = (w b).symm (B b) :=
  Equiv.piCongr'_symm_apply_symm_apply h₁ (fun b ↦ (w b).toEquiv) B b

section NonDependent

variable {E F : Type*} [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]

/-- The inverse of `piCongr'` between non-dependent function spaces. -/
theorem piCongr'_symm_apply (h₁ : ι ≃ ι') (w : ι' → E ≃ₗ[R] F) (B : ι' → F) (i : ι) :
    (piCongr' (φ := fun _ ↦ E) (ψ := fun _ ↦ F) h₁ w).symm B i = (w (h₁ i)).symm (B (h₁ i)) := by
  obtain ⟨b, rfl⟩ := h₁.symm.surjective i
  rw [piCongr'_symm_apply_symm_apply, h₁.apply_symm_apply]

/-- **The inverse of `piCongr'`** between non-dependent function spaces is the `piCongr'` along
`h₁.symm` with the inverse weights. -/
theorem piCongr'_symm (h₁ : ι ≃ ι') (w : ι' → E ≃ₗ[R] F) :
    (piCongr' (φ := fun _ ↦ E) (ψ := fun _ ↦ F) h₁ w).symm =
      piCongr' (φ := fun _ ↦ F) (ψ := fun _ ↦ E) h₁.symm fun i ↦ (w (h₁ i)).symm := by
  ext B i
  exact piCongr'_symm_apply h₁ w B i

end NonDependent

/-- **The composite of two `piCongr'` is one**, along the composite reindexing, with the composed
weights. -/
@[simp]
theorem piCongr'_trans (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃ₗ[R] ψ b) (h₂ : ι' ≃ ι'')
    (w' : ∀ c, ψ (h₂.symm c) ≃ₗ[R] χ c) :
    (piCongr' h₁ w).trans (piCongr' h₂ w') =
      piCongr' (h₁.trans h₂) fun c ↦ (w (h₂.symm c)).trans (w' c) := by
  ext
  rfl

/-- With the identity reindexing `piCongr'` is the fibrewise map `LinearEquiv.piCongrRight`. -/
@[simp]
theorem piCongr'_refl_left {ψ' : ι → Type*} [∀ i, AddCommMonoid (ψ' i)] [∀ i, Module R (ψ' i)]
    (w : ∀ i, φ i ≃ₗ[R] ψ' i) : piCongr' (Equiv.refl ι) w = piCongrRight w :=
  rfl

/-- With the identity weights `piCongr'` is the reindexing `LinearEquiv.piCongrLeft'`. -/
@[simp]
theorem piCongr'_refl_right (h₁ : ι ≃ ι') :
    piCongr' h₁ (fun b ↦ refl R (φ (h₁.symm b))) = piCongrLeft' R φ h₁ :=
  rfl

/-- With the identity reindexing and the identity weights `piCongr'` is the identity (`simp`
proves it, by `piCongr'_refl_left` and `LinearEquiv.piCongrRight_refl`). -/
theorem piCongr'_refl : piCongr' (Equiv.refl ι) (fun i ↦ refl R (φ i)) = refl R (∀ i, φ i) :=
  rfl

end LinearEquiv
