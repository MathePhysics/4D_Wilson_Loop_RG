module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ProjCompress
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SchurDeterminant
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.SchurComplement

/-!
# The Schur complement of a compression, and the determinant of a form completed on a range

Let `Δ` be a symmetric operator of a finite-dimensional inner product space `E` and `K` a subspace
on which the compression `Δ|_K = ι_K^* Δ ι_K` is invertible.  The *Schur complement* of `Δ|_K` is
the operator `Δ_S = Δ - Δ ι_K (Δ|_K)⁻¹ ι_K^* Δ` of `E` (`LinearMap.schurComplement`): it vanishes
on `K`, and on `Kᗮ` it is the Schur complement of the block `Δ|_K` in the block decomposition
`E = K ⊕ Kᗮ`.

For an injective `B : V → E`, the form `Δ + B Bᵀ` completed on the range of `B` has the
determinant

`det (Δ + B Bᵀ) = det (Bᵀ B) · det (Δ|_{(ran B)^⊥}) · det (1 + S_B 𝒲)`,

with `S_B = (Bᵀ B)⁻²` and `𝒲 = Bᵀ Δ_S B`, `Δ_S` the Schur complement of `Δ|_{(ran B)^⊥}`
(`LinearMap.IsSymmetric.det_add_comp_adjoint_eq_mul_det_one_add`).  When `Δ` vanishes on the range
of `B` the last factor is `1`, and this is `LinearMap.IsSymmetric.det_add_comp_adjoint`.  With
`Δ = 𝐇` the Hessian of the action and `B = D` the covariant derivative, the gauge invariant form
`h = (1 - Π_D) 𝐇 (1 - Π_D)` has the same compression to `(ran D)^⊥`, so that

`det (𝐇 + D Dᵀ) = det (h + D Dᵀ) · det (1 + S_D 𝒲)`

(`LinearMap.IsSymmetric.det_add_comp_adjoint_eq_det_projCompress_add_mul`): the Feynman gauge
determinant is the determinant of the Feynman form of `h` times a determinant on the `0`-forms.
This is Supplement `S-eq:one-determinant`, Step 1 of `S-prop:bare-polarisation`, in general form.

## Main definitions

* `LinearMap.schurComplement Δ K`: `Δ - Δ ι_K (Δ|_K)⁻¹ ι_K^* Δ`.
* `LinearMap.schurLift Δ B`: the right inverse `a = (1 - ι_K (Δ|_K)⁻¹ ι_K^* Δ) B (Bᵀ B)⁻¹` of `Bᵀ`,
  `K = (ran B)^⊥`, whose values are `Δ`-orthogonal to `K`.

## Main statements

* `LinearMap.IsSymmetric.ringInverse`: the inverse of a symmetric operator is symmetric.
* `LinearMap.schurComplement_comp_subtype`, `LinearMap.adjoint_subtype_comp_schurComplement`,
  `LinearMap.IsSymmetric.schurComplement`: the Schur complement vanishes on `K`, its values are
  orthogonal to `K`, and it is symmetric; `LinearMap.compress_schurComplement`: its blocks.
* `LinearMap.IsSymmetric.schurComplement_toQuadraticMap_apply`: for `𝕜 = ℝ` its form is the Schur
  complement `QuadraticForm.schurComplement` of the form `⟪x, Δ x⟫` along `ι_K`.
* `LinearMap.adjoint_comp_schurLift`, `LinearMap.adjoint_comp_comp_schurLift`: `Bᵀ a = 1` and
  `aᵀ Δ a = (Bᵀ B)⁻¹ 𝒲 (Bᵀ B)⁻¹`.
* `LinearMap.IsSymmetric.det_add_comp_adjoint_eq_mul_det_one_add`:
  `det (Δ + B Bᵀ) = det (Bᵀ B) det (Δ|_{(ran B)^⊥}) det (1 + S_B 𝒲)`.
* `LinearMap.IsSymmetric.det_add_comp_adjoint_eq_det_projCompress_add_mul`:
  `det (Δ + B Bᵀ) = det (P Δ P + B Bᵀ) det (1 + S_B 𝒲)`, `P` the projection onto `(ran B)^⊥`.
* `LinearMap.IsSymmetric.isUnit_projCompress_add_comp_adjoint_iff`,
  `LinearMap.ringInverse_projCompress_add_comp_adjoint`,
  `LinearMap.starProjection_comp_ringInverse_projCompress_add_comp_adjoint_comp`,
  `LinearMap.schurComplement_eq_sub_comp_ringInverse_projCompress_add`: `P Δ P + B Bᵀ` is
  invertible iff `Δ|_{(ran B)^⊥}` is, its inverse is `ι (Δ|_{(ran B)^⊥})⁻¹ ιᵀ + B (Bᵀ B)⁻² Bᵀ`, so
  that `P (P Δ P + B Bᵀ)⁻¹ P = ι (Δ|_{(ran B)^⊥})⁻¹ ιᵀ` and
  `Δ_S = Δ - Δ P (P Δ P + B Bᵀ)⁻¹ P Δ`: the Schur complement through the inverse of the Feynman
  form, as Supplement `S-prop:bare-polarisation`, Step 1, writes it.

## Implementation notes

Everything is over `RCLike 𝕜`, since the Bloch fibres of the operators are complex; only the
bridge to quadratic forms is real.

The determinant identity is the Schur determinant formula along the surjection `Bᵀ`
(`LinearMap.IsSymmetric.det_eq_det_compress_ker_mul_det`), with the right inverse `schurLift` of
`Bᵀ`, whose values are `(Δ + B Bᵀ)`-orthogonal to `K = ker Bᵀ`, and
`aᵀ (Δ + B Bᵀ) a = 1 + (Bᵀ B)⁻¹ 𝒲 (Bᵀ B)⁻¹`; Sylvester's identity
(`LinearMap.det_one_add_comp_comm`) moves the factors `(Bᵀ B)⁻¹` together.  The source takes the
Schur complement of the block `h_⊥` in `(ran D)^⊥ ⊕ ran D` and applies Sylvester's identity to
`D S_D Dᵀ` on `ran D`; the right inverse avoids the change of space.

The Schur complement here is the operator version of the algebraic
`QuadraticForm.schurComplement` (`ForMathlib/LinearAlgebra/QuadraticForm/SchurComplement.lean`,
completing the square without an inner product or determinants); the bridge is
`LinearMap.IsSymmetric.schurComplement_toQuadraticMap_apply`, and the shift is
`(Δ|_K)⁻¹ ι_K^* Δ` (`LinearMap.IsSymmetric.schurShift_toQuadraticMap`).  For a positive `Δ` the
form `⟪x, Δ_S x⟫` is the minimum of `⟪·, Δ ·⟫` over the coset `x + K`, the hypothesis of the
coset-minimum determinant formula `LinearMap.IsPositive.det_eq_det_compress_mul_det_of_isLeast`
(`SchurDeterminant.lean`).

A Mathlib candidate, with `Analysis/InnerProductSpace/SchurDeterminant.lean`, for
`Mathlib/Analysis/InnerProductSpace/Positive.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:bare-polarisation` (Step 1),
  `S-eq:one-determinant`, `S-eq:feynman-determinant`.
-/

@[expose] public section

open Function Module Submodule
open scoped InnerProductSpace

namespace LinearMap

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The inverse of a symmetric operator is symmetric** (it is `0` if the operator is not
invertible).  This is Mathlib's `IsSelfAdjoint.ringInverse` for `IsSymmetric`, which needs no
completeness and no finite dimension (`LinearMap.isSymmetric_iff_isSelfAdjoint`). -/
theorem IsSymmetric.ringInverse {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    (Ring.inverse T).IsSymmetric := by
  by_cases hu : IsUnit T
  · have h (z : E) : T (Ring.inverse T z) = z := by
      simpa using LinearMap.congr_fun (Ring.mul_inverse_cancel T hu) z
    intro x y
    conv_lhs => rw [← h y]
    rw [← hT, h]
  · rw [Ring.inverse_non_unit _ hu]
    intro x y
    simp

variable [FiniteDimensional 𝕜 E] (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E)

/-- **The Schur complement of the compression of `A` to `K`**, the operator
`A - A ι_K (A|_K)⁻¹ ι_K^* A` of `E`, `ι_K` the inclusion of `K` and `A|_K = ι_K^* A ι_K` the
compression (`LinearMap.compress`).  If `A|_K` is invertible it vanishes on `K`
(`schurComplement_comp_subtype`) and its values are orthogonal to `K`
(`adjoint_subtype_comp_schurComplement`), and on `Kᗮ` it is the Schur complement
`A_{⊥⊥} - A_{⊥K} A_{KK}⁻¹ A_{K⊥}` of the block `A_{KK}` of `A` in the decomposition `E = K ⊕ Kᗮ`
(`compress_schurComplement`).  If `A|_K` is not invertible, `Ring.inverse` gives `0` and the
Schur complement is `A` (`schurComplement_of_not_isUnit`), a junk value.  For the Hessian `𝐇` of
the action and `K = (ran D)^⊥` it is the form `𝐇_S` of Supplement `S-prop:bare-polarisation`
(Step 1). -/
noncomputable def schurComplement : E →ₗ[𝕜] E :=
  A - A ∘ₗ K.subtype ∘ₗ Ring.inverse (A.compress K) ∘ₗ K.subtype.adjoint ∘ₗ A

theorem schurComplement_apply (x : E) :
    A.schurComplement K x =
      A x - A (Ring.inverse (A.compress K) (K.subtype.adjoint (A x)) : E) :=
  rfl

variable {A K}

/-- **The Schur complement of an invertible compression vanishes on the subspace.** -/
theorem schurComplement_comp_subtype (hu : IsUnit (A.compress K)) :
    A.schurComplement K ∘ₗ K.subtype = 0 := by
  have h (x : K) : Ring.inverse (A.compress K) (A.compress K x) = x := by
    simpa using LinearMap.congr_fun (Ring.inverse_mul_cancel _ hu) x
  ext x
  have hx : K.subtype.adjoint (A x) = A.compress K x := rfl
  simp [schurComplement_apply, hx, h]

/-- **The values of the Schur complement of an invertible compression are orthogonal to the
subspace**: `ι_K^* A_S = 0`. -/
theorem adjoint_subtype_comp_schurComplement (hu : IsUnit (A.compress K)) :
    K.subtype.adjoint ∘ₗ A.schurComplement K = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [comp_apply, schurComplement_apply, map_sub]
  change _ - A.compress K (Ring.inverse (A.compress K) _) = (0 : E →ₗ[𝕜] K) x
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self, sub_self,
    LinearMap.zero_apply]

/-- **The Schur complement of an invertible compression of an operator which vanishes on the
orthogonal complement is `0`**: it vanishes on `K` (`schurComplement_comp_subtype`), and on `Kᗮ`
both of its terms vanish.  For the Hessian `𝐇` at `U = 1`, which annihilates the gradients, and
`K = (ran D)^⊥` it is the vanishing of `𝐇_S` there (Supplement `S-prop:bare-polarisation`). -/
theorem schurComplement_eq_zero (hu : IsUnit (A.compress K)) (hA : ∀ y ∈ Kᗮ, A y = 0) :
    A.schurComplement K = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨k, hk, y, hy, rfl⟩ := Submodule.mem_sup.1
    (K.sup_orthogonal_of_hasOrthogonalProjection ▸ Submodule.mem_top (x := x))
  rw [map_add, show A.schurComplement K k = 0 from
    LinearMap.congr_fun (schurComplement_comp_subtype hu) ⟨k, hk⟩, schurComplement_apply, hA y hy]
  simp

/-- **The Schur complement of a compression which is not invertible** is the operator itself
(`Ring.inverse` is `0` there). -/
theorem schurComplement_of_not_isUnit (hu : ¬IsUnit (A.compress K)) : A.schurComplement K = A := by
  rw [schurComplement, Ring.inverse_non_unit _ hu, zero_comp, comp_zero, comp_zero, sub_zero]

/-- **The blocks of the Schur complement**: its compression to a subspace `L` is
`A_{LL} - A_{LK} (A_{KK})⁻¹ A_{KL}`, with `A_{MN} = ι_M^* A ι_N`.  For `L = Kᗮ` it is the Schur
complement of the block `A_{KK}` in the decomposition `E = K ⊕ Kᗮ`. -/
theorem compress_schurComplement (L : Submodule 𝕜 E) :
    (A.schurComplement K).compress L = A.compress L -
      (L.subtype.adjoint ∘ₗ A ∘ₗ K.subtype) ∘ₗ Ring.inverse (A.compress K) ∘ₗ
        (K.subtype.adjoint ∘ₗ A ∘ₗ L.subtype) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [compress_apply, schurComplement_apply, map_sub, LinearMap.sub_apply, compress_apply]
  rfl

/-- **The Schur complement of a symmetric operator is symmetric.** -/
theorem IsSymmetric.schurComplement (hA : A.IsSymmetric) : (A.schurComplement K).IsSymmetric := by
  have hc := (hA.compress K).ringInverse
  intro x y
  simp only [schurComplement_apply, inner_sub_left, inner_sub_right]
  congr 1
  · exact hA x y
  · set c := Ring.inverse (A.compress K)
    have e₁ : ⟪(c (K.subtype.adjoint (A x)) : E), A y⟫_𝕜 =
        ⟪c (K.subtype.adjoint (A x)), K.subtype.adjoint (A y)⟫_𝕜 :=
      (adjoint_inner_right K.subtype _ _).symm
    have e₂ : ⟪x, A (c (K.subtype.adjoint (A y)) : E)⟫_𝕜 =
        ⟪K.subtype.adjoint (A x), c (K.subtype.adjoint (A y))⟫_𝕜 := by
      rw [← hA]
      exact (adjoint_inner_left K.subtype _ _).symm
    rw [hA, e₁, e₂, hc]

end RCLike

section Determinant

variable {𝕜 E V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

variable (Δ : E →ₗ[𝕜] E) (B : V →ₗ[𝕜] E)

/-- **The lift through `Bᵀ` which is `Δ`-orthogonal to `(ran B)^⊥`**: `a = (1 - ι c ι^* Δ) B g`,
with `ι` the inclusion of `K = (ran B)^⊥`, `c = (Δ|_K)⁻¹` and `g = (Bᵀ B)⁻¹`.  For `B` injective
and `Δ|_K` invertible it is a right inverse of `Bᵀ` (`adjoint_comp_schurLift`) whose values are
`Δ`-orthogonal to `K` (`adjoint_subtype_comp_comp_schurLift`): `a v` is the stationary point of the
form of `Δ` on the fibre `Bᵀ x = v`, its minimum when `Δ` is positive. -/
noncomputable def schurLift : V →ₗ[𝕜] E :=
  B ∘ₗ Ring.inverse (B.adjoint ∘ₗ B) - (range B)ᗮ.subtype ∘ₗ
    Ring.inverse (Δ.compress (range B)ᗮ) ∘ₗ (range B)ᗮ.subtype.adjoint ∘ₗ Δ ∘ₗ B ∘ₗ
      Ring.inverse (B.adjoint ∘ₗ B)

theorem schurLift_apply (v : V) :
    Δ.schurLift B v = B (Ring.inverse (B.adjoint ∘ₗ B) v) -
      (Ring.inverse (Δ.compress (range B)ᗮ) ((range B)ᗮ.subtype.adjoint
        (Δ (B (Ring.inverse (B.adjoint ∘ₗ B) v)))) : E) :=
  rfl

variable {Δ B}

/-- `Bᵀ` vanishes on `(ran B)^⊥`. -/
theorem adjoint_apply_coe_orthogonal_range (k : (range B)ᗮ) : B.adjoint (k : E) = 0 := by
  rw [← mem_ker, ← LinearMap.orthogonal_range]
  exact k.2

/-- **The lift is a right inverse of `Bᵀ`**, for `B` injective. -/
theorem adjoint_comp_schurLift (hB : Injective B) : B.adjoint ∘ₗ Δ.schurLift B = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  rw [comp_apply, schurLift_apply, map_sub, adjoint_apply_coe_orthogonal_range, sub_zero,
    ← comp_apply B.adjoint B, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _
      (isUnit_adjoint_comp_self hB), one_apply_eq_self, id_apply]

/-- **The values of the lift are `Δ`-orthogonal to `(ran B)^⊥`**, for `Δ|_{(ran B)^⊥}`
invertible: `ι^* Δ a = 0`. -/
theorem adjoint_subtype_comp_comp_schurLift (hu : IsUnit (Δ.compress (range B)ᗮ)) :
    (range B)ᗮ.subtype.adjoint ∘ₗ Δ ∘ₗ Δ.schurLift B = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  rw [comp_apply, comp_apply, schurLift_apply, map_sub, map_sub, LinearMap.zero_apply]
  change _ - Δ.compress (range B)ᗮ (Ring.inverse (Δ.compress (range B)ᗮ) _) = 0
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self, sub_self]

/-- **The values of the lift are `Δ`-orthogonal to `(ran B)^⊥`**: `⟪u, Δ (a v)⟫ = 0` for
`u ⊥ ran B`. -/
theorem inner_apply_schurLift_eq_zero (hu : IsUnit (Δ.compress (range B)ᗮ)) {u : E}
    (hu' : u ∈ (range B)ᗮ) (v : V) : ⟪u, Δ (Δ.schurLift B v)⟫_𝕜 = 0 := by
  have e := adjoint_inner_right (range B)ᗮ.subtype ⟨u, hu'⟩ (Δ (Δ.schurLift B v))
  have h0 : (range B)ᗮ.subtype.adjoint (Δ (Δ.schurLift B v)) = 0 := by
    simpa using LinearMap.congr_fun (adjoint_subtype_comp_comp_schurLift hu) v
  rw [h0, inner_zero_right] at e
  exact e.symm

/-- **The form of `Δ` on the lift**: `aᵀ Δ a = g 𝒲 g`, with `g = (Bᵀ B)⁻¹` and `𝒲 = Bᵀ Δ_S B`,
`Δ_S` the Schur complement of `Δ|_{(ran B)^⊥}`. -/
theorem adjoint_comp_comp_schurLift (hu : IsUnit (Δ.compress (range B)ᗮ)) :
    (Δ.schurLift B).adjoint ∘ₗ Δ ∘ₗ Δ.schurLift B = Ring.inverse (B.adjoint ∘ₗ B) ∘ₗ
      (B.adjoint ∘ₗ Δ.schurComplement (range B)ᗮ ∘ₗ B) ∘ₗ Ring.inverse (B.adjoint ∘ₗ B) := by
  set g := Ring.inverse (B.adjoint ∘ₗ B)
  have hg : g.IsSymmetric := (isSymmetric_adjoint_comp_self B).ringInverse
  refine LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ ?_
  rw [comp_apply, comp_apply, adjoint_inner_right, schurLift_apply Δ B x, inner_sub_left,
    inner_apply_schurLift_eq_zero hu (Submodule.coe_mem _), sub_zero, schurLift_apply Δ B y,
    map_sub, ← schurComplement_apply, comp_apply, comp_apply, comp_apply, ← hg,
    adjoint_inner_right]
  rfl

/-- **The determinant of a form completed on the range of an injective map** (Supplement
`S-prop:bare-polarisation`, Step 1, `S-eq:one-determinant`, and `S-eq:feynman-determinant`, to
which it reduces when `Δ` vanishes on `ran B`): for a symmetric `Δ`, an injective `B` and
`Δ|_{(ran B)^⊥}` invertible,
`det (Δ + B Bᵀ) = det (Bᵀ B) det (Δ|_{(ran B)^⊥}) det (1 + S_B 𝒲)`, with `S_B = (Bᵀ B)⁻²` and
`𝒲 = Bᵀ Δ_S B`, `Δ_S` the Schur complement of `Δ|_{(ran B)^⊥}` (`schurComplement`).

It is the Schur determinant formula along `Bᵀ` (`IsSymmetric.det_eq_det_compress_ker_mul_det`)
for the right inverse `schurLift` of `Bᵀ`, with `aᵀ (Δ + B Bᵀ) a = 1 + g 𝒲 g`
(`adjoint_comp_comp_schurLift`), `g = (Bᵀ B)⁻¹`, and Sylvester's identity
(`LinearMap.det_one_add_comp_comm`).  The symmetry of `Δ` is used by that Schur formula; the
identity itself does not need it. -/
theorem IsSymmetric.det_add_comp_adjoint_eq_mul_det_one_add (hΔ : Δ.IsSymmetric)
    (hB : Injective B) (hu : IsUnit (Δ.compress (range B)ᗮ)) :
    LinearMap.det (Δ + B ∘ₗ B.adjoint) =
      LinearMap.det (B.adjoint ∘ₗ B) * LinearMap.det (Δ.compress (range B)ᗮ) *
        LinearMap.det (1 + Ring.inverse (B.adjoint ∘ₗ B) ∘ₗ Ring.inverse (B.adjoint ∘ₗ B) ∘ₗ
          B.adjoint ∘ₗ Δ.schurComplement (range B)ᗮ ∘ₗ B) := by
  set a := Δ.schurLift B
  set g := Ring.inverse (B.adjoint ∘ₗ B)
  set W := B.adjoint ∘ₗ Δ.schurComplement (range B)ᗮ ∘ₗ B
  have hkerB : ker B.adjoint = (range B)ᗮ := (LinearMap.orthogonal_range B).symm
  have hqa := adjoint_comp_schurLift (Δ := Δ) hB
  have hBB : (B ∘ₗ B.adjoint).IsSymmetric := by
    simpa only [adjoint_adjoint] using isSymmetric_adjoint_comp_self B.adjoint
  -- the values of `a` are `(Δ + B Bᵀ)`-orthogonal to `ker Bᵀ`
  have haT : range ((Δ + B ∘ₗ B.adjoint) ∘ₗ a) ≤ (ker B.adjoint)ᗮ := by
    rintro _ ⟨v, rfl⟩
    rw [hkerB, mem_orthogonal]
    intro u hu'
    rw [comp_apply, LinearMap.add_apply, comp_apply, inner_add_right,
      inner_apply_schurLift_eq_zero hu hu', zero_add]
    exact (mem_orthogonal' _ _).1 hu' _ (mem_range_self B _)
  -- the compression of `Δ + B Bᵀ` to `ker Bᵀ` is that of `Δ`
  have hcomp : (Δ + B ∘ₗ B.adjoint).compress (range B)ᗮ = Δ.compress (range B)ᗮ := by
    refine LinearMap.ext fun x ↦ ?_
    change (range B)ᗮ.subtype.adjoint (Δ x + B (B.adjoint x)) = (range B)ᗮ.subtype.adjoint (Δ x)
    rw [adjoint_apply_coe_orthogonal_range, map_zero, add_zero]
  -- `aᵀ (Δ + B Bᵀ) a = 1 + g 𝒲 g`
  have h1 : a.adjoint ∘ₗ (B ∘ₗ B.adjoint) ∘ₗ a = 1 := by
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← adjoint_adjoint B, ← adjoint_comp,
      adjoint_adjoint, LinearMap.comp_assoc, hqa, comp_id, adjoint_id]
    rfl
  have haTa : a.adjoint ∘ₗ (Δ + B ∘ₗ B.adjoint) ∘ₗ a = 1 + g ∘ₗ W ∘ₗ g := by
    rw [add_comp, comp_add, h1, ← adjoint_comp_comp_schurLift hu, add_comm]
  rw [(hΔ.add hBB).det_eq_det_compress_ker_mul_det hqa haT, hkerB, adjoint_adjoint, hcomp, haTa]
  congr 1
  rw [det_one_add_comp_comm, LinearMap.comp_assoc, det_one_add_comp_comm, LinearMap.comp_assoc]

/-- **The Feynman gauge determinant is the determinant of the Feynman form of the compression,
times a determinant on the source of `B`** (Supplement `S-prop:bare-polarisation`, Step 1,
`S-eq:one-determinant`): for a symmetric `Δ`, an injective `B` and `Δ|_{(ran B)^⊥}` invertible,
`det (Δ + B Bᵀ) = det (P Δ P + B Bᵀ) det (1 + S_B 𝒲)`, `P` the orthogonal projection onto
`(ran B)^⊥` (`projCompress`), `S_B = (Bᵀ B)⁻²` and `𝒲 = Bᵀ Δ_S B`.  With `Δ = 𝐇` and `B = D` it is
`det (𝐇 + D Dᵀ) = det (h + D Dᵀ) det (1 + S_D 𝒲)`. -/
theorem IsSymmetric.det_add_comp_adjoint_eq_det_projCompress_add_mul (hΔ : Δ.IsSymmetric)
    (hB : Injective B) (hu : IsUnit (Δ.compress (range B)ᗮ)) :
    LinearMap.det (Δ + B ∘ₗ B.adjoint) =
      LinearMap.det (Δ.projCompress (range B)ᗮ + B ∘ₗ B.adjoint) *
        LinearMap.det (1 + Ring.inverse (B.adjoint ∘ₗ B) ∘ₗ Ring.inverse (B.adjoint ∘ₗ B) ∘ₗ
          B.adjoint ∘ₗ Δ.schurComplement (range B)ᗮ ∘ₗ B) := by
  rw [hΔ.det_add_comp_adjoint_eq_mul_det_one_add hB hu,
    (hΔ.projCompress _).det_add_comp_adjoint hB
      (projCompress_comp_eq_zero _ _ (le_orthogonal_orthogonal _)),
    compress_projCompress]

/-- **The Feynman form of a compression is invertible iff the compression is**, for `Δ` symmetric
and `B` injective: `det (P Δ P + B Bᵀ) = det (Bᵀ B) det (Δ|_{(ran B)^⊥})`
(`LinearMap.IsSymmetric.det_add_comp_adjoint`). -/
theorem IsSymmetric.isUnit_projCompress_add_comp_adjoint_iff (hΔ : Δ.IsSymmetric)
    (hB : Injective B) :
    IsUnit (Δ.projCompress (range B)ᗮ + B ∘ₗ B.adjoint) ↔ IsUnit (Δ.compress (range B)ᗮ) := by
  rw [LinearMap.isUnit_iff_isUnit_det, (hΔ.projCompress _).det_add_comp_adjoint hB
      (projCompress_comp_eq_zero _ _ (le_orthogonal_orthogonal _)), compress_projCompress,
    IsUnit.mul_iff, ← LinearMap.isUnit_iff_isUnit_det, ← LinearMap.isUnit_iff_isUnit_det]
  exact and_iff_right (isUnit_adjoint_comp_self hB)

/-- **The inverse of the Feynman form of a compression** (Supplement `S-prop:bare-polarisation`,
Step 1): for `B` injective and `Δ|_K` invertible, `K = (ran B)^⊥`,
`(P Δ P + B Bᵀ)⁻¹ = ι_K (Δ|_K)⁻¹ ι_K^* + B (Bᵀ B)⁻² Bᵀ`, `P` the orthogonal projection onto `K`:
the form is `Δ|_K ⊕ B Bᵀ` for `E = K ⊕ ran B`. -/
theorem ringInverse_projCompress_add_comp_adjoint (hB : Injective B)
    (hu : IsUnit (Δ.compress (range B)ᗮ)) :
    Ring.inverse (Δ.projCompress (range B)ᗮ + B ∘ₗ B.adjoint) =
      (range B)ᗮ.subtype ∘ₗ Ring.inverse (Δ.compress (range B)ᗮ) ∘ₗ (range B)ᗮ.subtype.adjoint +
        B ∘ₗ Ring.inverse (B.adjoint ∘ₗ B) ∘ₗ Ring.inverse (B.adjoint ∘ₗ B) ∘ₗ B.adjoint := by
  set K := (range B)ᗮ
  set c := Ring.inverse (Δ.compress K)
  set g := Ring.inverse (B.adjoint ∘ₗ B)
  have hG := isUnit_adjoint_comp_self hB
  have hGg (v : V) : B.adjoint (B (g v)) = v := by
    rw [← comp_apply B.adjoint B, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hG,
      one_apply_eq_self]
  have hgG (v : V) : g (B.adjoint (B v)) = v := by
    change (g * (B.adjoint ∘ₗ B)) v = v
    rw [Ring.inverse_mul_cancel _ hG, one_apply_eq_self]
  have hc (k : K) : Δ.compress K (c k) = k := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  have hP (y : E) : K.starProjection y = (K.subtype.adjoint y : E) := by
    rw [K.adjoint_subtype]
    rfl
  -- `x = P x + B g Bᵀ x`, since `x - P x ∈ Kᗮ = ran B`
  have hsplit (x : E) : K.starProjection x + B (g (B.adjoint x)) = x := by
    have hx := K.sub_starProjection_mem_orthogonal x
    rw [orthogonal_orthogonal] at hx
    obtain ⟨v, hv⟩ := hx
    have hx : B.adjoint x = B.adjoint (B v) := by
      rw [hv, map_sub, hP, adjoint_apply_coe_orthogonal_range, sub_zero]
    rw [hx, hgG, hv, add_sub_cancel]
  have h1 : (Δ.projCompress K + B ∘ₗ B.adjoint) *
      (K.subtype ∘ₗ c ∘ₗ K.subtype.adjoint + B ∘ₗ g ∘ₗ g ∘ₗ B.adjoint) = 1 := by
    refine LinearMap.ext fun x ↦ ?_
    have hPB : K.starProjection (B (g (g (B.adjoint x)))) = 0 :=
      K.starProjection_apply_eq_zero_iff.2 (le_orthogonal_orthogonal _ (mem_range_self B _))
    have hPk : K.starProjection (c (K.subtype.adjoint x) : E) = c (K.subtype.adjoint x) :=
      K.starProjection_eq_self_iff.2 (c _).2
    simp only [mul_apply_eq_comp, LinearMap.add_apply, comp_apply, map_add, projCompress_apply,
      hPB, map_zero, add_zero, hPk, Submodule.subtype_apply, adjoint_apply_coe_orthogonal_range,
      hGg, one_apply_eq_self]
    rw [hP (Δ _), ← compress_apply, hc, ← hP, zero_add, hsplit]
  exact Ring.inverse_unit ⟨_, _, h1, mul_eq_one_comm.1 h1⟩

/-- **The compression of the inverse of the Feynman form of a compression is the inverse of the
compression**: `P (P Δ P + B Bᵀ)⁻¹ P = ι_K (Δ|_K)⁻¹ ι_K^*`, `K = (ran B)^⊥` and `P` the orthogonal
projection onto `K`, for `B` injective and `Δ|_K` invertible: the operator `Π h_⊥⁻¹ Π` of
Supplement `S-prop:bare-polarisation`, Step 1. -/
theorem starProjection_comp_ringInverse_projCompress_add_comp_adjoint_comp (hB : Injective B)
    (hu : IsUnit (Δ.compress (range B)ᗮ)) :
    ((range B)ᗮ.starProjection : E →ₗ[𝕜] E) ∘ₗ
        Ring.inverse (Δ.projCompress (range B)ᗮ + B ∘ₗ B.adjoint) ∘ₗ
          ((range B)ᗮ.starProjection : E →ₗ[𝕜] E) =
      (range B)ᗮ.subtype ∘ₗ Ring.inverse (Δ.compress (range B)ᗮ) ∘ₗ
        (range B)ᗮ.subtype.adjoint := by
  set K := (range B)ᗮ
  have hP (y : E) : K.starProjection y = (K.subtype.adjoint y : E) := by
    rw [K.adjoint_subtype]
    rfl
  refine LinearMap.ext fun x ↦ ?_
  rw [ringInverse_projCompress_add_comp_adjoint hB hu]
  simp only [comp_apply, LinearMap.add_apply, ContinuousLinearMap.coe_coe, map_add,
    Submodule.subtype_apply]
  rw [K.starProjection_apply_eq_zero_iff.2 (le_orthogonal_orthogonal _ (mem_range_self B _)),
    add_zero, K.starProjection_eq_self_iff.2 (Submodule.coe_mem _), hP x,
    K.adjoint_subtype_apply_coe]

/-- **The Schur complement through the inverse of the Feynman form of the compression**:
`Δ_S = Δ - Δ P (P Δ P + B Bᵀ)⁻¹ P Δ`, `K = (ran B)^⊥` and `P` the orthogonal projection onto `K`,
for `B` injective and `Δ|_K` invertible.  This is the form `𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇` of Supplement
`S-prop:bare-polarisation`, Step 1, written with the Feynman form `h + D Dᵀ`, which is analytic
where `h_⊥⁻¹` alone is not defined. -/
theorem schurComplement_eq_sub_comp_ringInverse_projCompress_add (hB : Injective B)
    (hu : IsUnit (Δ.compress (range B)ᗮ)) :
    Δ.schurComplement (range B)ᗮ = Δ - Δ ∘ₗ ((range B)ᗮ.starProjection : E →ₗ[𝕜] E) ∘ₗ
      Ring.inverse (Δ.projCompress (range B)ᗮ + B ∘ₗ B.adjoint) ∘ₗ
        ((range B)ᗮ.starProjection : E →ₗ[𝕜] E) ∘ₗ Δ := by
  have h := starProjection_comp_ringInverse_projCompress_add_comp_adjoint_comp hB hu
  rw [schurComplement]
  congr 1
  simpa only [LinearMap.comp_assoc] using (congrArg (fun T ↦ Δ ∘ₗ T ∘ₗ Δ) h).symm

end Determinant

section QuadraticForm

/-! ### The Schur complement of the quadratic form `⟪x, A x⟫` -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : E →ₗ[ℝ] E}
  {K : Submodule ℝ E}

/-- **The polar form of `x ↦ ⟪x, A x⟫`** is `⟪x, A y⟫`, for `A` symmetric. -/
theorem IsSymmetric.associated_toQuadraticMap (hA : A.IsSymmetric) (x y : E) :
    QuadraticMap.associated (BilinMap.toQuadraticMap ((innerₗ E).compl₂ A)) x y =
      ⟪x, A y⟫_ℝ := by
  rw [QuadraticMap.associated_left_inverse ℝ fun u v ↦ by
    change ⟪u, A v⟫_ℝ = ⟪v, A u⟫_ℝ
    rw [← hA v u, real_inner_comm]]
  rfl

variable [FiniteDimensional ℝ E]

/-- **The polar form of `⟪x, A x⟫` along `K` is nondegenerate iff the compression is
invertible**, for `A` symmetric. -/
theorem IsSymmetric.nondegenerate_associated_comp_subtype_iff (hA : A.IsSymmetric) :
    (QuadraticMap.associated
        ((BilinMap.toQuadraticMap ((innerₗ E).compl₂ A)).comp K.subtype)).Nondegenerate ↔
      IsUnit (A.compress K) := by
  have e (x y : K) : QuadraticMap.associated
      ((BilinMap.toQuadraticMap ((innerₗ E).compl₂ A)).comp K.subtype) x y =
        ⟪A.compress K x, y⟫_ℝ := by
    rw [QuadraticMap.associated_comp, compl₁₂_apply, hA.associated_toQuadraticMap,
      inner_compress_left, hA]
    rfl
  have e' (x y : K) : QuadraticMap.associated
      ((BilinMap.toQuadraticMap ((innerₗ E).compl₂ A)).comp K.subtype) x y =
        ⟪x, A.compress K y⟫_ℝ := by
    rw [e, hA.compress K]
  have hinj : Injective (A.compress K) ↔ ∀ x, A.compress K x = 0 → x = 0 :=
    injective_iff_map_eq_zero _
  rw [Module.End.isUnit_iff, Bijective, ← injective_iff_surjective, and_self, hinj]
  refine ⟨fun h x hx ↦ h.1 x fun y ↦ by rw [e, hx, inner_zero_left], fun h ↦ ⟨fun x hx ↦ h x ?_,
    fun y hy ↦ h y ?_⟩⟩
  · exact ext_inner_right ℝ fun y ↦ by rw [← e, hx, inner_zero_left]
  · exact ext_inner_left ℝ fun x ↦ by rw [← e', hy, inner_zero_right]

/-- **The shift of the Schur complement of `⟪x, A x⟫` along `K`** (`QuadraticForm.schurShift`)
is `(A|_K)⁻¹ ι_K^* A`, for `A` symmetric with `A|_K` invertible. -/
theorem IsSymmetric.schurShift_toQuadraticMap (hA : A.IsSymmetric)
    (hu : IsUnit (A.compress K)) :
    QuadraticForm.schurShift (BilinMap.toQuadraticMap ((innerₗ E).compl₂ A)) K.subtype =
      Ring.inverse (A.compress K) ∘ₗ K.subtype.adjoint ∘ₗ A := by
  refine LinearMap.ext fun y ↦ (QuadraticForm.schurShift_eq_iff
    (hA.nondegenerate_associated_comp_subtype_iff.2 hu) _ _).2 fun x ↦ ?_
  have hc : A.compress K (Ring.inverse (A.compress K) (K.subtype.adjoint (A y))) =
      K.subtype.adjoint (A y) := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
  rw [QuadraticMap.associated_comp, compl₁₂_apply, hA.associated_toQuadraticMap,
    hA.associated_toQuadraticMap, comp_apply, comp_apply, Submodule.subtype_apply,
    Submodule.subtype_apply, ← inner_compress, ← (hA.compress K), hc, adjoint_inner_left, hA]
  rfl

/-- **The Schur complement of the quadratic form `⟪x, A x⟫` along `K`**
(`QuadraticForm.schurComplement`, completing the square) is the form `⟪x, A_S x⟫` of the Schur
complement operator `A_S = A - A ι_K (A|_K)⁻¹ ι_K^* A`, for `A` symmetric with `A|_K`
invertible. -/
theorem IsSymmetric.schurComplement_toQuadraticMap_apply (hA : A.IsSymmetric)
    (hu : IsUnit (A.compress K)) (y : E) :
    QuadraticForm.schurComplement (BilinMap.toQuadraticMap ((innerₗ E).compl₂ A)) K.subtype y =
      ⟪y, A.schurComplement K y⟫_ℝ := by
  set Q := BilinMap.toQuadraticMap ((innerₗ E).compl₂ A)
  have hs := QuadraticForm.associated_comp_schurShift
    (hA.nondegenerate_associated_comp_subtype_iff.2 hu) y (QuadraticForm.schurShift Q K.subtype y)
  rw [QuadraticMap.associated_eq_self_apply, hA.associated_toQuadraticMap,
    QuadraticMap.comp_apply, hA.schurShift_toQuadraticMap hu] at hs
  rw [QuadraticForm.schurComplement_apply, hA.schurShift_toQuadraticMap hu, hs,
    schurComplement_apply, inner_sub_right]
  rfl

end QuadraticForm

end LinearMap
