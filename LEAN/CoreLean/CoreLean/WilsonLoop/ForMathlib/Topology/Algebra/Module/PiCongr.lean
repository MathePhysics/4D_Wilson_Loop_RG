module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiCongr
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Reindexing and fibrewise continuous linear equivalences of dependent functions

For an equivalence `h₁ : ι ≃ ι'` of index types and continuous linear equivalences
`w b : φ (h₁.symm b) ≃L[R] ψ b`, `b : ι'`, the map `B ↦ (b ↦ w b (B (h₁.symm b)))` is a
continuous linear equivalence `(∀ i, φ i) ≃L[R] (∀ b, ψ b)`: the reindexing along `h₁` followed
by `w b` in the coordinate `b`.  Its underlying linear equivalence is `LinearEquiv.piCongr'`
(by `rfl`).

The weighted permutations of the fields under the symmetries of the lattice
(`CoreLean.WilsonLoop.permField`) are of this form.

## Main definitions

* `ContinuousLinearEquiv.piCongr' h₁ w`: the continuous linear equivalence
  `B ↦ (b ↦ w b (B (h₁.symm b)))`.

## Main statements

* `ContinuousLinearEquiv.piCongr'_toLinearEquiv`: its linear equivalence is
  `LinearEquiv.piCongr'`.
* `ContinuousLinearEquiv.piCongr'_apply`, `ContinuousLinearEquiv.piCongr'_symm_apply_symm_apply`:
  its values and those of its inverse; `ContinuousLinearEquiv.piCongr'_symm_apply`,
  `ContinuousLinearEquiv.piCongr'_symm`: the inverse between non-dependent function spaces, a
  `piCongr'` along `h₁.symm`.
* `ContinuousLinearEquiv.piCongr'_trans`: the composite of two is one, with the composed weights.
* `ContinuousLinearEquiv.piCongr'_refl_left`, `ContinuousLinearEquiv.piCongr'_refl_right`,
  `ContinuousLinearEquiv.piCongr'_refl`: with the identity reindexing it is
  `ContinuousLinearEquiv.piCongrRight`, with the identity weights the reindexing
  `ContinuousLinearEquiv.piCongrLeft`, and with both the identity.
* `ContinuousLinearEquiv.piCongrRight_refl`, `ContinuousLinearEquiv.piCongrRight_symm`,
  `ContinuousLinearEquiv.piCongrRight_trans`, `ContinuousLinearEquiv.smulLeft_symm`: missing from
  Mathlib, which has the first three for `LinearEquiv`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Topology/Algebra/Module/Equiv/Pi.lean`.  The convention is that
of `Equiv.piCongr'` and `LinearEquiv.piCongr'`: the values
`piCongr' h₁ w B b = w b (B (h₁.symm b))` hold without a cast.  `Homeomorph.piCongr` and
`UniformEquiv.piCongr` follow `Equiv.piCongr` instead, with the fibres indexed by the old indices.
-/

@[expose] public section

namespace ContinuousLinearEquiv

variable {R : Type*} [Semiring R] {ι ι' ι'' : Type*} {φ : ι → Type*} {ψ : ι' → Type*}
  {χ : ι'' → Type*} [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)] [∀ i, TopologicalSpace (φ i)]
  [∀ b, AddCommMonoid (ψ b)] [∀ b, Module R (ψ b)] [∀ b, TopologicalSpace (ψ b)]
  [∀ c, AddCommMonoid (χ c)] [∀ c, Module R (χ c)] [∀ c, TopologicalSpace (χ c)]

/-! ### The fibrewise maps -/

section PiCongrRight

variable {φ' : ι → Type*} [∀ i, AddCommMonoid (φ' i)] [∀ i, Module R (φ' i)]
  [∀ i, TopologicalSpace (φ' i)] {φ'' : ι → Type*} [∀ i, AddCommMonoid (φ'' i)]
  [∀ i, Module R (φ'' i)] [∀ i, TopologicalSpace (φ'' i)]

/-- `ContinuousLinearEquiv.piCongrRight` of the identities is the identity. -/
@[simp]
theorem piCongrRight_refl :
    piCongrRight (fun i ↦ ContinuousLinearEquiv.refl R (φ i)) =
      ContinuousLinearEquiv.refl R (∀ i, φ i) :=
  rfl

/-- The inverse of `ContinuousLinearEquiv.piCongrRight` is that of the inverses. -/
@[simp]
theorem piCongrRight_symm (w : ∀ i, φ i ≃L[R] φ' i) :
    (piCongrRight w).symm = piCongrRight fun i ↦ (w i).symm :=
  rfl

/-- The composite of two `ContinuousLinearEquiv.piCongrRight` is that of the composites. -/
@[simp]
theorem piCongrRight_trans (w : ∀ i, φ i ≃L[R] φ' i) (w' : ∀ i, φ' i ≃L[R] φ'' i) :
    (piCongrRight w).trans (piCongrRight w') = piCongrRight fun i ↦ (w i).trans (w' i) :=
  rfl

end PiCongrRight

/-! ### Reindexing with fibrewise maps -/

/-- **Reindexing followed by fibrewise continuous linear equivalences**: for `h₁ : ι ≃ ι'` and
continuous linear equivalences `w b : φ (h₁.symm b) ≃L[R] ψ b`, the continuous linear
equivalence `B ↦ (b ↦ w b (B (h₁.symm b)))` of the dependent functions, `LinearEquiv.piCongr'`
with its continuity: the reindexing `(ContinuousLinearEquiv.piCongrLeft R φ h₁.symm).symm`
followed by `ContinuousLinearEquiv.piCongrRight w`. -/
def piCongr' (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃L[R] ψ b) : (∀ i, φ i) ≃L[R] ∀ b, ψ b where
  toLinearEquiv := LinearEquiv.piCongr' h₁ fun b ↦ (w b).toLinearEquiv
  continuous_toFun := ((piCongrLeft R φ h₁.symm).symm.trans (piCongrRight w)).continuous
  continuous_invFun := ((piCongrLeft R φ h₁.symm).symm.trans (piCongrRight w)).symm.continuous

@[simp]
theorem piCongr'_toLinearEquiv (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃L[R] ψ b) :
    (piCongr' h₁ w).toLinearEquiv = LinearEquiv.piCongr' h₁ fun b ↦ (w b).toLinearEquiv :=
  rfl

@[simp]
theorem piCongr'_apply (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃L[R] ψ b) (B : ∀ i, φ i)
    (b : ι') : piCongr' h₁ w B b = w b (B (h₁.symm b)) :=
  rfl

@[simp]
theorem piCongr'_symm_apply_symm_apply (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃L[R] ψ b)
    (B : ∀ b, ψ b) (b : ι') : (piCongr' h₁ w).symm B (h₁.symm b) = (w b).symm (B b) :=
  LinearEquiv.piCongr'_symm_apply_symm_apply h₁ (fun b ↦ (w b).toLinearEquiv) B b

section NonDependent

variable {E F : Type*} [AddCommMonoid E] [Module R E] [TopologicalSpace E] [AddCommMonoid F]
  [Module R F] [TopologicalSpace F]

/-- The inverse of `piCongr'` between non-dependent function spaces. -/
theorem piCongr'_symm_apply (h₁ : ι ≃ ι') (w : ι' → E ≃L[R] F) (B : ι' → F) (i : ι) :
    (piCongr' (φ := fun _ ↦ E) (ψ := fun _ ↦ F) h₁ w).symm B i = (w (h₁ i)).symm (B (h₁ i)) :=
  LinearEquiv.piCongr'_symm_apply h₁ (fun b ↦ (w b).toLinearEquiv) B i

/-- **The inverse of `piCongr'`** between non-dependent function spaces is the `piCongr'` along
`h₁.symm` with the inverse weights. -/
theorem piCongr'_symm (h₁ : ι ≃ ι') (w : ι' → E ≃L[R] F) :
    (piCongr' (φ := fun _ ↦ E) (ψ := fun _ ↦ F) h₁ w).symm =
      piCongr' (φ := fun _ ↦ F) (ψ := fun _ ↦ E) h₁.symm fun i ↦ (w (h₁ i)).symm := by
  ext B i
  exact piCongr'_symm_apply h₁ w B i

end NonDependent

/-- **The composite of two `piCongr'` is one**, along the composite reindexing, with the composed
weights. -/
@[simp]
theorem piCongr'_trans (h₁ : ι ≃ ι') (w : ∀ b, φ (h₁.symm b) ≃L[R] ψ b) (h₂ : ι' ≃ ι'')
    (w' : ∀ c, ψ (h₂.symm c) ≃L[R] χ c) :
    (piCongr' h₁ w).trans (piCongr' h₂ w') =
      piCongr' (h₁.trans h₂) fun c ↦ (w (h₂.symm c)).trans (w' c) := by
  ext
  rfl

/-- With the identity reindexing `piCongr'` is the fibrewise map
`ContinuousLinearEquiv.piCongrRight`. -/
@[simp]
theorem piCongr'_refl_left {ψ' : ι → Type*} [∀ i, AddCommMonoid (ψ' i)] [∀ i, Module R (ψ' i)]
    [∀ i, TopologicalSpace (ψ' i)] (w : ∀ i, φ i ≃L[R] ψ' i) :
    piCongr' (Equiv.refl ι) w = piCongrRight w :=
  rfl

/-- With the identity weights `piCongr'` is the reindexing `ContinuousLinearEquiv.piCongrLeft`. -/
@[simp]
theorem piCongr'_refl_right (h₁ : ι ≃ ι') :
    piCongr' h₁ (fun b ↦ ContinuousLinearEquiv.refl R (φ (h₁.symm b))) =
      (piCongrLeft R φ h₁.symm).symm :=
  rfl

/-- With the identity reindexing and the identity weights `piCongr'` is the identity (`simp`
proves it, by `piCongr'_refl_left` and `piCongrRight_refl`). -/
theorem piCongr'_refl :
    piCongr' (Equiv.refl ι) (fun i ↦ ContinuousLinearEquiv.refl R (φ i)) =
      ContinuousLinearEquiv.refl R (∀ i, φ i) :=
  rfl

/-! ### Scalar multiplication -/

section SMulLeft

variable {M G : Type*} [AddCommMonoid M] [Module R M] [TopologicalSpace M] [Group G]
  [DistribMulAction G M] [ContinuousConstSMul G M] [SMulCommClass G R M]

/-- The inverse of the scalar multiplication by `g` is that by `g⁻¹`. -/
@[simp]
theorem smulLeft_symm (g : G) :
    (smulLeft g : M ≃L[R] M).symm = smulLeft g⁻¹ := by
  rw [map_inv]
  rfl

end SMulLeft

end ContinuousLinearEquiv
