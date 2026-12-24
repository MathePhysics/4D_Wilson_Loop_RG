module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# The scalar part of a linear map of vector-valued functions

For a vector space `E` over a field `𝕜`, a linear map `A` of the scalar functions `β → 𝕜` on a
finite type acts on the functions `β → E` "on the components alike": its extension
`piExtend E A = A ⊗ id_E` has `(A ⊗ id_E)(v X) = (A v) X` for the functions `v X : b ↦ v(b) X`.
Conversely, for `E` of finite dimension, every linear map `D` of the functions `β → E` has a scalar
part `piScalarPart D`, the normalised partial trace `(A v)(b') = (dim E)⁻¹ tr (X ↦ D(v X)(b'))`; if
`D` acts on the components alike through some `A`, then `A` is its scalar part
(`piScalarPart_eq_of_forall_smul`, for `E ≠ 0` in characteristic `0`) and `D` is the extension of
`A` (`eq_piExtend_of_forall_smul_const`).

## Main definitions

* `LinearMap.piSmul 𝕜 β E`: the bilinear map `(v, X) ↦ (b ↦ v(b) X)`.
* `LinearMap.piScalarPart D`: the scalar part of a linear map `D` of the functions with values in
  `E`, linear in `D`.
* `LinearMap.piExtend E A`: the extension `A ⊗ id_E` of a linear map `A` of the scalar functions
  to the functions with values in `E`, linear in `A`:
  `(A ⊗ id_E)(B)(b') = Σ_b A(𝟙_b)(b') B(b)`.

## Main statements

* `LinearMap.piScalarPart_eq_of_forall_smul`: uniqueness of the scalar part.
* `LinearMap.piScalarPart_comp`: the scalar part of `D' ∘ D` for `D` acting on the components
  alike.
* `LinearMap.piExtend_smul_const`: `(A ⊗ id_E)(v X) = (A v) X`;
  `LinearMap.eq_piExtend_of_forall_smul_const`: the extension is the only such map.
* `LinearMap.piExtend_comp`, `LinearMap.piExtend_id`, `LinearMap.comp_piExtend`: the extension is
  functorial in `A` and natural in `E`.
* `LinearMap.piScalarPart_piExtend`: the scalar part of `A ⊗ id_E` is `A`;
  `LinearMap.piScalarPart_piExtend_comp`: the scalar part of `(A' ⊗ id_E) ∘ D` is
  `A' ∘ piScalarPart D`, for every `D`.
* `LinearMap.piScalarRight_lTensor`: under Mathlib's `TensorProduct.piScalarRight`, the extension
  is `LinearMap.lTensor`.
-/

open Module

/-- **The function `𝟙_b X` is the indicator `𝟙_b` times `X`**: `(Pi.single b 1) • X` is
`Pi.single b X`, for the scalars acting on a module. -/
theorem Pi.single_one_smul {R E β : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    [DecidableEq β] (b : β) (X : E) :
    (fun b₁ ↦ (Pi.single b 1 : β → R) b₁ • X) = Pi.single b X := by
  funext b₁
  rcases eq_or_ne b₁ b with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

namespace LinearMap

variable (𝕜 : Type*) [Field 𝕜] (β : Type*) {β' β'' : Type*} (E : Type*) [AddCommGroup E]
  [Module 𝕜 E]

/-- **The functions `v X`**: the bilinear map `(v, X) ↦ (b ↦ v(b) X)` of the scalar functions on
`β` and the vectors of `E` into the functions on `β` with values in `E`. -/
def piSmul : (β → 𝕜) →ₗ[𝕜] E →ₗ[𝕜] (β → E) :=
  mk₂ 𝕜 (fun v X b ↦ v b • X) (fun _ _ _ ↦ funext fun _ ↦ add_smul _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ mul_smul _ _ _) (fun _ _ _ ↦ funext fun _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ smul_comm _ _ _)

variable {𝕜 β E}

@[simp]
theorem piSmul_apply (v : β → 𝕜) (X : E) (b : β) : piSmul 𝕜 β E v X b = v b • X :=
  rfl

/-! ### The scalar part -/

/-- **The scalar part of a linear map of the functions with values in `E`**: the linear map `A`
of the scalar functions with `(A v)(b') = (dim E)⁻¹ tr (X ↦ D(v X)(b'))`, the normalised partial
trace of `D`; it is linear in `D`.  If `D(v X) = (A' v) X` for all `v` and `X`, then `A' = A`
(`piScalarPart_eq_of_forall_smul`). -/
noncomputable def piScalarPart :
    ((β → E) →ₗ[𝕜] (β' → E)) →ₗ[𝕜] (β → 𝕜) →ₗ[𝕜] (β' → 𝕜) where
  toFun D := pi fun b' ↦ ((finrank 𝕜 E : 𝕜)⁻¹ • trace 𝕜 E) ∘ₗ
    llcomp 𝕜 E (β → E) E (proj b' ∘ₗ D) ∘ₗ piSmul 𝕜 β E
  map_add' D D' := by
    ext v b'
    simp [comp_add, add_comp]
  map_smul' c D := by
    ext v b'
    simp [comp_smul, smul_comp]

@[simp]
theorem piScalarPart_apply (D : (β → E) →ₗ[𝕜] (β' → E)) (v : β → 𝕜) (b' : β') :
    piScalarPart D v b' =
      (finrank 𝕜 E : 𝕜)⁻¹ * trace 𝕜 E (proj b' ∘ₗ D ∘ₗ piSmul 𝕜 β E v) :=
  rfl

/-- **The scalar part of a composite**: if `D` acts on the components alike, through its scalar
part, the scalar part of `D' ∘ D` is the composite of the scalar parts, for every `D'`. -/
theorem piScalarPart_comp {D : (β → E) →ₗ[𝕜] (β' → E)} (D' : (β' → E) →ₗ[𝕜] (β'' → E))
    (hD : ∀ v X, D (fun b ↦ v b • X) = fun b' ↦ piScalarPart D v b' • X) :
    piScalarPart (D' ∘ₗ D) = piScalarPart D' ∘ₗ piScalarPart D := by
  ext v b''
  rw [comp_apply, piScalarPart_apply, piScalarPart_apply]
  congr 2
  ext X
  exact congrArg (fun B ↦ D' B b'') (hD v X)

/-- **The scalar part is unique**: if `D(v X) = (A v) X` for all scalar functions `v` and all
`X ∈ E`, then `A` is the scalar part of `D` (`E ≠ 0` of finite dimension, characteristic `0`). -/
theorem piScalarPart_eq_of_forall_smul [FiniteDimensional 𝕜 E] [Nontrivial E] [CharZero 𝕜]
    {D : (β → E) →ₗ[𝕜] (β' → E)}
    {A : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜)} (h : ∀ v X, D (fun b ↦ v b • X) = fun b' ↦ A v b' • X) :
    piScalarPart D = A := by
  refine LinearMap.ext fun v ↦ funext fun b' ↦ ?_
  have hD : proj b' ∘ₗ D ∘ₗ piSmul 𝕜 β E v = A v b' • LinearMap.id :=
    LinearMap.ext fun X ↦ congrFun (h v X) b'
  have hE : (finrank 𝕜 E : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [piScalarPart_apply, hD, map_smul, trace_id, smul_eq_mul, mul_comm, mul_assoc,
    mul_inv_cancel₀ hE, mul_one]

/-! ### The extension of a linear map of the scalar functions -/

section Extend

variable [Fintype β] [DecidableEq β]

variable (E) in
/-- **The extension `A ⊗ id_E` of a linear map of the scalar functions** to the functions with
values in `E`: `(A ⊗ id_E)(B)(b') = Σ_b A(𝟙_b)(b') B(b)`, the map which acts on the components
alike through `A` (`piExtend_smul_const`, `eq_piExtend_of_forall_smul_const`); it is linear in `A`.
Under `TensorProduct.piScalarRight` it is `LinearMap.lTensor E A` (`piScalarRight_lTensor`).  For
`𝕜 = ℝ` and `E = ℂ` it is the complexification of `A`. -/
def piExtend : ((β → 𝕜) →ₗ[𝕜] (β' → 𝕜)) →ₗ[𝕜] (β → E) →ₗ[𝕜] (β' → E) where
  toFun A :=
    { toFun := fun B b' ↦ ∑ b, A (Pi.single b 1) b' • B b
      map_add' := fun B B' ↦ by ext b'; simp [Finset.sum_add_distrib]
      map_smul' := fun c B ↦ by ext b'; simp [Finset.smul_sum, smul_comm c] }
  map_add' A A' := by ext B b'; simp [add_smul, Finset.sum_add_distrib]
  map_smul' c A := by ext B b'; simp [Finset.smul_sum, mul_smul]

theorem piExtend_apply (A : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜)) (B : β → E) (b' : β') :
    piExtend E A B b' = ∑ b, A (Pi.single b 1) b' • B b :=
  rfl

/-- A linear map of the scalar functions on a finite type is determined by its values on the
indicators: `A v = Σ_b v(b) A(𝟙_b)` (`LinearMap.pi_apply_eq_sum_univ`, with `Pi.single`). -/
theorem apply_eq_sum_smul_single {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    (A : (β → 𝕜) →ₗ[𝕜] M) (v : β → 𝕜) : A v = ∑ b, v b • A (Pi.single b 1) := by
  rw [A.pi_apply_eq_sum_univ v]
  refine Finset.sum_congr rfl fun b _ ↦ congrArg (v b • A ·) (funext fun j ↦ ?_)
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- **The extension acts on the components alike**: `(A ⊗ id_E)(v X) = (A v) X`. -/
theorem piExtend_smul_const (A : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜)) (v : β → 𝕜) (X : E) :
    piExtend E A (fun b ↦ v b • X) = fun b' ↦ A v b' • X := by
  funext b'
  simp only [piExtend_apply, smul_smul, ← Finset.sum_smul]
  rw [apply_eq_sum_smul_single A v, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm]

@[simp]
theorem piExtend_single (A : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜)) (b : β) (X : E) :
    piExtend E A (Pi.single b X) = fun b' ↦ A (Pi.single b 1) b' • X := by
  rw [← piExtend_smul_const, Pi.single_one_smul]

/-- **The extension is the only map which acts on the components alike through `A`**: if
`D(v X) = (A v) X` for all scalar functions `v` and all `X ∈ E`, then `D = A ⊗ id_E`. -/
theorem eq_piExtend_of_forall_smul_const {D : (β → E) →ₗ[𝕜] (β' → E)}
    {A : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜)} (h : ∀ v X, D (fun b ↦ v b • X) = fun b' ↦ A v b' • X) :
    D = piExtend E A :=
  pi_ext fun b X ↦ by rw [piExtend_single, ← Pi.single_one_smul (R := 𝕜), h]

/-- The extension to the scalar functions is the map itself. -/
@[simp]
theorem piExtend_self (A : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜)) : piExtend 𝕜 A = A :=
  (eq_piExtend_of_forall_smul_const fun v X ↦ by
    rw [show (fun b ↦ v b • X) = X • v from funext fun b ↦ mul_comm _ _, map_smul]
    exact funext fun b' ↦ mul_comm _ _).symm

/-- The extension of the identity is the identity. -/
@[simp]
theorem piExtend_id : piExtend E (LinearMap.id : (β → 𝕜) →ₗ[𝕜] (β → 𝕜)) = LinearMap.id :=
  (eq_piExtend_of_forall_smul_const fun _ _ ↦ rfl).symm

/-- **The extension is functorial**: `(A' ∘ A) ⊗ id_E = (A' ⊗ id_E) ∘ (A ⊗ id_E)`. -/
theorem piExtend_comp [Fintype β'] [DecidableEq β'] (A' : (β' → 𝕜) →ₗ[𝕜] (β'' → 𝕜))
    (A : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜)) :
    piExtend E (A' ∘ₗ A) = piExtend E A' ∘ₗ piExtend E A :=
  (eq_piExtend_of_forall_smul_const fun v X ↦ by
    rw [comp_apply, piExtend_smul_const, piExtend_smul_const, comp_apply]).symm

/-- **The extension is natural in the space of the values**: `φ ∘ (A ⊗ id_E)(B) =
(A ⊗ id_F)(φ ∘ B)` for a linear map `φ : E → F`. -/
theorem comp_piExtend {F : Type*} [AddCommGroup F] [Module 𝕜 F] (φ : E →ₗ[𝕜] F)
    (A : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜)) (B : β → E) :
    φ ∘ piExtend E A B = piExtend F A (φ ∘ B) := by
  funext b'
  simp [piExtend_apply]

/-- **The scalar part after an extension**: the scalar part of `(A' ⊗ id_E) ∘ D` is
`A' ∘ piScalarPart D`, for every linear map `D` of the functions with values in `E`. -/
theorem piScalarPart_piExtend_comp {γ : Type*} (A' : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜))
    (D : (γ → E) →ₗ[𝕜] (β → E)) :
    piScalarPart (piExtend E A' ∘ₗ D) = A' ∘ₗ piScalarPart D := by
  ext v b'
  have hproj : proj b' ∘ₗ piExtend E A' ∘ₗ D ∘ₗ piSmul 𝕜 γ E v =
      ∑ b, A' (Pi.single b 1) b' • (proj b ∘ₗ D ∘ₗ piSmul 𝕜 γ E v) := by
    ext X
    simp [piExtend_apply]
  have hA : A' (piScalarPart D v) b' = ∑ b, piScalarPart D v b * A' (Pi.single b 1) b' := by
    rw [apply_eq_sum_smul_single A', Finset.sum_apply]
    rfl
  rw [comp_apply, hA, piScalarPart_apply, comp_assoc, hproj, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, piScalarPart_apply, smul_eq_mul]
  ring

/-- **The scalar part of the extension** `A ⊗ id_E` is `A` (`E ≠ 0` of finite dimension,
characteristic `0`). -/
@[simp]
theorem piScalarPart_piExtend [FiniteDimensional 𝕜 E] [Nontrivial E] [CharZero 𝕜]
    (A : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜)) : piScalarPart (piExtend E A) = A :=
  piScalarPart_eq_of_forall_smul (piExtend_smul_const A)

/-- **The extension is `LinearMap.lTensor`** under Mathlib's identification
`TensorProduct.piScalarRight` of `E ⊗ (β → 𝕜)` with `β → E`. -/
theorem piScalarRight_lTensor [Fintype β'] [DecidableEq β'] (A : (β → 𝕜) →ₗ[𝕜] (β' → 𝕜))
    (t : TensorProduct 𝕜 E (β → 𝕜)) :
    TensorProduct.piScalarRight 𝕜 𝕜 E β' (A.lTensor E t) =
      piExtend E A (TensorProduct.piScalarRight 𝕜 𝕜 E β t) := by
  induction t using TensorProduct.inductionOn with
  | tmul X v =>
    simp only [lTensor_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, piExtend_smul_const]
  | add t t' ht ht' => simp only [map_add, ht, ht']

end Extend

end LinearMap
