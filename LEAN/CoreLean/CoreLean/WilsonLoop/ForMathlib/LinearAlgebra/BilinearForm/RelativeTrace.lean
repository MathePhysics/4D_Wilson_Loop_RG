module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# The trace of a bilinear form relative to a nondegenerate one

For bilinear forms `Φ, B` on a finite-dimensional vector space with `B` nondegenerate, let `S` be
the operator with `B (S v) w = Φ v w` (Mathlib's `LinearMap.BilinForm.symmCompOfNondegenerate`).
The *trace of `Φ` relative to `B`* is `Tr S`.  It is basis-free, and for a `B`-orthonormal
basis `(bᵢ)` it is `∑ᵢ Φ bᵢ bᵢ`.  If `Φ = c B`, then `S = c` and the relative
trace is `c dim V`, so that `c` is the relative trace divided by the dimension.

This is the Casimir number `C₂(π) = ∑_α tr(π_*(t_α)²)` of a representation `π` of a compact Lie
algebra, with `Φ` the trace form of `π` and `B` the inner product, and the constant `κ` of the
Killing form.

## Main definitions

* `LinearMap.BilinForm.relOperator Φ B`: the operator `S` with `B (S v) w = Φ v w` (`0` if `B`
  is degenerate).
* `LinearMap.BilinForm.relTrace Φ B`: the trace of `Φ` relative to `B` (`0` if `B` is
  degenerate).

## Main statements

* `LinearMap.BilinForm.nondegenerate_of_orthonormal`: a form with an orthonormal basis is
  nondegenerate.
* `LinearMap.BilinForm.trace_eq_sum_of_orthonormal`: `Tr T = ∑ᵢ B bᵢ (T bᵢ)` for a
  `B`-orthonormal basis `(bᵢ)` (Mathlib's `LinearMap.trace_eq_sum_inner` for an inner product).
* `LinearMap.BilinForm.relTrace_eq_sum_of_orthonormal`: `relTrace Φ B = ∑ᵢ Φ bᵢ bᵢ`.
* `LinearMap.BilinForm.sum_apply_self_eq_of_orthonormal`: for a bilinear map `β` with values in
  any vector space, `∑ᵢ β bᵢ bᵢ` is the same for all `B`-orthonormal bases.
* `LinearMap.BilinForm.relTrace_smul_self`, `LinearMap.BilinForm.relTrace_div_finrank_of_eq`:
  if `Φ = c B`, the relative trace is `c dim V`, and `c` is the relative trace divided by
  `dim V`.

A Mathlib candidate, for `Mathlib/LinearAlgebra/BilinearForm/Properties.lean`.
-/

open LinearMap (BilinForm)

open Module

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

section Orthonormal

variable {B : BilinForm K V} {ι : Type*} [DecidableEq ι] {b : Basis ι K V}
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
include hb

omit hb in
/-- A basis is `B`-orthonormal if and only if it is `Bᵀ`-orthonormal. -/
theorem flip_orthonormal_iff :
    (∀ i j, B.flip (b i) (b j) = if i = j then 1 else 0) ↔
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0 :=
  ⟨fun h i j ↦ by rw [← flip_apply, h]; exact if_congr eq_comm rfl rfl,
    fun h i j ↦ by rw [flip_apply, h]; exact if_congr eq_comm rfl rfl⟩

/-- **The coordinates in a `B`-orthonormal basis are the values of `B` against its vectors**:
`b.repr v i = B bᵢ v`.  An orthonormal basis is its own dual basis, so this is a case of
`LinearMap.BilinForm.dualBasis_repr_apply`; it needs no nondegeneracy hypothesis. -/
theorem basis_repr_apply_of_orthonormal (v : V) (i : ι) : b.repr v i = B (b i) v := by
  have h : b.coord i = B (b i) := b.ext fun j ↦ by
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, hb]
    exact if_congr eq_comm rfl rfl
  exact LinearMap.congr_fun h v

/-- The coordinates in a `B`-orthonormal basis, in the other slot: `b.repr v i = B v bᵢ`. -/
theorem basis_repr_apply_of_orthonormal' (v : V) (i : ι) : b.repr v i = B v (b i) :=
  basis_repr_apply_of_orthonormal (flip_orthonormal_iff.2 hb) v i

/-- **A form with an orthonormal basis is nondegenerate.** -/
theorem nondegenerate_of_orthonormal : B.Nondegenerate :=
  ⟨fun v hv ↦ b.ext_elem fun i ↦ by
      rw [basis_repr_apply_of_orthonormal' hb, hv, map_zero, Finsupp.zero_apply],
    fun v hv ↦ b.ext_elem fun i ↦ by
      rw [basis_repr_apply_of_orthonormal hb, hv, map_zero, Finsupp.zero_apply]⟩

/-- **The trace in a `B`-orthonormal basis**: `Tr T = ∑ᵢ B bᵢ (T bᵢ)`, the bilinear-form version
of `LinearMap.trace_eq_sum_inner`. -/
theorem trace_eq_sum_of_orthonormal [Fintype ι] (T : V →ₗ[K] V) :
    LinearMap.trace K V T = ∑ i, B (b i) (T (b i)) := by
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, basis_repr_apply_of_orthonormal hb]

end Orthonormal

variable [FiniteDimensional K V]

/-- **The operator of `Φ` relative to `B`**: the operator `S` with `B (S v) w = Φ v w`
(`LinearMap.BilinForm.symmCompOfNondegenerate`) if `B` is nondegenerate, and `0` otherwise. -/
noncomputable def relOperator (Φ B : BilinForm K V) : V →ₗ[K] V :=
  open scoped Classical in
  if h : B.Nondegenerate then Φ.symmCompOfNondegenerate B h else 0

/-- For a nondegenerate `B`, the operator of `Φ` relative to `B` is `symmCompOfNondegenerate`. -/
@[simp]
theorem relOperator_of_nondegenerate (Φ : BilinForm K V) {B : BilinForm K V}
    (hB : B.Nondegenerate) : relOperator Φ B = Φ.symmCompOfNondegenerate B hB := by
  simp [relOperator, hB]

/-- The operator of `Φ` relative to a nondegenerate `B` represents `Φ`: `B (S v) w = Φ v w`. -/
theorem relOperator_left_apply (Φ : BilinForm K V) {B : BilinForm K V} (hB : B.Nondegenerate)
    (v w : V) : B (relOperator Φ B v) w = Φ v w := by
  rw [relOperator_of_nondegenerate Φ hB, symmCompOfNondegenerate_left_apply]

/-- **The trace of `Φ` relative to `B`**: the trace of the operator `S` with `B (S v) w = Φ v w`
(`LinearMap.BilinForm.relOperator`), `0` if `B` is degenerate.  For a `B`-orthonormal basis it is
`∑ᵢ Φ bᵢ bᵢ` (`LinearMap.BilinForm.relTrace_eq_sum_of_orthonormal`); for `Φ = c B` it is
`c dim V` (`LinearMap.BilinForm.relTrace_smul_self`). -/
noncomputable def relTrace (Φ B : BilinForm K V) : K :=
  LinearMap.trace K V (relOperator Φ B)

theorem relTrace_of_nondegenerate (Φ : BilinForm K V) {B : BilinForm K V}
    (hB : B.Nondegenerate) :
    relTrace Φ B = LinearMap.trace K V (Φ.symmCompOfNondegenerate B hB) := by
  rw [relTrace, relOperator_of_nondegenerate Φ hB]

/-- **The relative trace in an orthonormal basis**: `relTrace Φ B = ∑ᵢ Φ bᵢ bᵢ` for a
`B`-orthonormal basis `(bᵢ)`. -/
theorem relTrace_eq_sum_of_orthonormal (Φ : BilinForm K V) {B : BilinForm K V} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {b : Basis ι K V}
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    relTrace Φ B = ∑ i, Φ (b i) (b i) := by
  rw [relTrace_of_nondegenerate Φ (nondegenerate_of_orthonormal hb),
    trace_eq_sum_of_orthonormal (flip_orthonormal_iff.2 hb)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [flip_apply, symmCompOfNondegenerate_left_apply]

/-- **A sum over a `B`-orthonormal basis does not depend on the basis**: `∑ᵢ β bᵢ bᵢ` is the same
for all `B`-orthonormal bases `(bᵢ)`, for a bilinear map `β` with values in any vector space `W`.
Each linear form `ℓ` of it is `relTrace (ℓ ∘ β) B` (`relTrace_eq_sum_of_orthonormal`). -/
theorem sum_apply_self_eq_of_orthonormal {W : Type*} [AddCommGroup W] [Module K W]
    (β : V →ₗ[K] V →ₗ[K] W) {B : BilinForm K V} {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {b : Basis ι K V} {b' : Basis ι' K V}
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (hb' : ∀ i j, B (b' i) (b' j) = if i = j then 1 else 0) :
    ∑ i, β (b i) (b i) = ∑ i, β (b' i) (b' i) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro ℓ
  have h := (relTrace_eq_sum_of_orthonormal (β.compr₂ ℓ) hb).symm.trans
    (relTrace_eq_sum_of_orthonormal (β.compr₂ ℓ) hb')
  simpa [map_sum, sub_eq_zero] using h

/-- **The trace of `c B` relative to `B` is `c dim V`.** -/
theorem relTrace_smul_self {B : BilinForm K V} (hB : B.Nondegenerate) (c : K) :
    relTrace (c • B) B = c * finrank K V := by
  have h : (c • B).symmCompOfNondegenerate B hB = c • LinearMap.id := by
    ext v
    refine sub_eq_zero.1 (hB.1 _ fun w ↦ ?_)
    simp [symmCompOfNondegenerate_left_apply]
  rw [relTrace_of_nondegenerate _ hB, h, map_smul, LinearMap.trace_id, smul_eq_mul]

/-- **The constant of a multiple of `B`**: if `Φ v w = c B v w` for all `v, w`, `B` is
nondegenerate and `V ≠ 0`, then `c = relTrace Φ B / dim V`. -/
theorem relTrace_div_finrank_of_eq [CharZero K] [Nontrivial V] {Φ B : BilinForm K V}
    (hB : B.Nondegenerate) {c : K} (h : ∀ v w, Φ v w = c * B v w) :
    relTrace Φ B / finrank K V = c := by
  have hΦ : Φ = c • B := LinearMap.ext₂ fun v w ↦ by simp [h]
  rw [hΦ, relTrace_smul_self hB, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]

end LinearMap.BilinForm
