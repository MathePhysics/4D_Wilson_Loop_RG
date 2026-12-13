import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ProjCompress
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SchurDeterminant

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

## Main statements

* `LinearMap.IsSymmetric.ringInverse`: the inverse of a symmetric operator is symmetric.
* `LinearMap.schurComplement_comp_subtype`, `LinearMap.IsSymmetric.schurComplement`: the Schur
  complement vanishes on `K`, and is symmetric.
* `LinearMap.IsSymmetric.det_add_comp_adjoint_eq_mul_det_one_add`:
  `det (Δ + B Bᵀ) = det (Bᵀ B) det (Δ|_{(ran B)^⊥}) det (1 + S_B 𝒲)`.
* `LinearMap.IsSymmetric.det_add_comp_adjoint_eq_det_projCompress_add_mul`:
  `det (Δ + B Bᵀ) = det (P Δ P + B Bᵀ) det (1 + S_B 𝒲)`, `P` the projection onto `(ran B)^⊥`.

## Implementation notes

The proof is the Schur determinant formula along the surjection `Bᵀ`
(`LinearMap.IsSymmetric.det_eq_det_compress_ker_mul_det`), with the right inverse
`a = (1 - ι (Δ|_K)⁻¹ ι^* Δ) B (Bᵀ B)⁻¹` of `Bᵀ`, whose values are `(Δ + B Bᵀ)`-orthogonal to
`K = ker Bᵀ`, and `aᵀ (Δ + B Bᵀ) a = 1 + (Bᵀ B)⁻¹ 𝒲 (Bᵀ B)⁻¹`.  The source uses Sylvester's
identity `det (1 + X Y) = det (1 + Y X)` instead; here the conjugation by `Bᵀ B` does it.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:bare-polarisation` (Step 1),
  `S-eq:one-determinant`, `S-eq:feynman-determinant`.
-/

open Function Module Submodule
open scoped InnerProductSpace

namespace LinearMap

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The inverse of a symmetric operator is symmetric** (it is `0` if the operator is not
invertible). -/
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
(`schurComplement_comp_subtype`), and on `Kᗮ` it is the Schur complement `A_{⊥⊥} - A_{⊥K} A_{KK}⁻¹
A_{K⊥}` of the block `A_{KK}` of `A` in the decomposition `E = K ⊕ Kᗮ`.  For the Hessian `𝐇` of the
action and `K = (ran D)^⊥` it is the form `𝐇_S` of Supplement `S-prop:bare-polarisation`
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

section Real

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The compression of `P_K A P_K` to `K` is that of `A`.** -/
theorem compress_projCompress (A : E →ₗ[ℝ] E) (K : Submodule ℝ E) :
    (A.projCompress K).compress K = A.compress K := by
  ext x
  rw [coe_compress_apply, coe_compress_apply, projCompress_apply,
    K.starProjection_eq_self_iff.2 x.2,
    K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem _)]

/-- **The determinant of a form completed on the range of an injective map** (Supplement
`S-prop:bare-polarisation`, Step 1, `S-eq:one-determinant`, in general form): for a symmetric
`Δ`, an injective `B` and `Δ|_{(ran B)^⊥}` invertible,
`det (Δ + B Bᵀ) = det (Bᵀ B) det (Δ|_{(ran B)^⊥}) det (1 + S_B 𝒲)`, with `S_B = (Bᵀ B)⁻²` and
`𝒲 = Bᵀ Δ_S B`, `Δ_S` the Schur complement of `Δ|_{(ran B)^⊥}` (`schurComplement`).

It is the Schur determinant formula along `Bᵀ` (`IsSymmetric.det_eq_det_compress_ker_mul_det`):
`a = (1 - ι c ι^* Δ) B g`, `g = (Bᵀ B)⁻¹` and `c = (Δ|_K)⁻¹`, is a right inverse of `Bᵀ` whose
values are `(Δ + B Bᵀ)`-orthogonal to `K = ker Bᵀ = (ran B)^⊥`, and
`aᵀ (Δ + B Bᵀ) a = 1 + g 𝒲 g`, which is conjugate to `1 + g g 𝒲`. -/
theorem IsSymmetric.det_add_comp_adjoint_eq_mul_det_one_add {Δ : E →ₗ[ℝ] E}
    (hΔ : Δ.IsSymmetric) {B : V →ₗ[ℝ] E} (hB : Injective B)
    (hu : IsUnit (Δ.compress (range B)ᗮ)) :
    LinearMap.det (Δ + B ∘ₗ B.adjoint) =
      LinearMap.det (B.adjoint ∘ₗ B) * LinearMap.det (Δ.compress (range B)ᗮ) *
        LinearMap.det (1 + Ring.inverse (B.adjoint ∘ₗ B) ∘ₗ Ring.inverse (B.adjoint ∘ₗ B) ∘ₗ
          B.adjoint ∘ₗ Δ.schurComplement (range B)ᗮ ∘ₗ B) := by
  set K := (range B)ᗮ
  set G := B.adjoint ∘ₗ B
  set g := Ring.inverse G
  set c := Ring.inverse (Δ.compress K)
  set W := B.adjoint ∘ₗ Δ.schurComplement K ∘ₗ B
  set T := Δ + B ∘ₗ B.adjoint
  have hG : IsUnit G := isUnit_adjoint_comp_self hB
  have hGg (z : V) : G (g z) = z := by
    simpa using LinearMap.congr_fun (Ring.mul_inverse_cancel G hG) z
  have hc (k : K) : Δ.compress K (c k) = k := by
    simpa using LinearMap.congr_fun (Ring.mul_inverse_cancel _ hu) k
  have hkerB : ker B.adjoint = K := (LinearMap.orthogonal_range B).symm
  have hBK (k : K) : B.adjoint (k : E) = 0 := by
    rw [← mem_ker, hkerB]
    exact k.2
  have hKB (k : K) (v : V) : ⟪(k : E), B v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact k.2 _ (mem_range_self B v)
  -- the right inverse `a = (1 - ι c ι^* Δ) B g` of `Bᵀ`
  set a : V →ₗ[ℝ] E := B ∘ₗ g - K.subtype ∘ₗ c ∘ₗ K.subtype.adjoint ∘ₗ Δ ∘ₗ B ∘ₗ g
  have ha (z : V) : a z = B (g z) - (c (K.subtype.adjoint (Δ (B (g z)))) : E) := rfl
  have hqa' (z : V) : B.adjoint (a z) = z := by
    rw [ha, map_sub, hBK, sub_zero]
    exact hGg z
  have hqa : B.adjoint ∘ₗ a = LinearMap.id := LinearMap.ext hqa'
  have hΔa (z : V) (k : K) : ⟪(k : E), Δ (a z)⟫_ℝ = 0 := by
    have e (w : E) : ⟪(k : E), w⟫_ℝ = ⟪k, K.subtype.adjoint w⟫_ℝ :=
      (adjoint_inner_right K.subtype k w).symm
    rw [ha, map_sub, inner_sub_right, e, e (Δ _)]
    change _ - ⟪k, Δ.compress K (c _)⟫_ℝ = 0
    rw [hc, sub_self]
  have hTa (z : V) (k : K) : ⟪(k : E), T (a z)⟫_ℝ = 0 := by
    change ⟪(k : E), Δ (a z) + B (B.adjoint (a z))⟫_ℝ = 0
    rw [inner_add_right, hΔa, hKB, add_zero]
  have haT : range (T ∘ₗ a) ≤ (ker B.adjoint)ᗮ := by
    rintro _ ⟨z, rfl⟩
    rw [hkerB, mem_orthogonal]
    exact fun u hu ↦ hTa z ⟨u, hu⟩
  have hBB : (B ∘ₗ B.adjoint).IsSymmetric := fun x y ↦ by
    rw [comp_apply, comp_apply, ← adjoint_inner_right, adjoint_inner_left]
  have hcomp : T.compress K = Δ.compress K := by
    refine LinearMap.ext fun x ↦ ?_
    change K.subtype.adjoint (Δ x + B (B.adjoint x)) = K.subtype.adjoint (Δ x)
    rw [hBK, map_zero, add_zero]
  -- `aᵀ T a = 1 + g 𝒲 g`
  have hGs : G.IsSymmetric := fun x y ↦ by
    rw [comp_apply, comp_apply, adjoint_inner_left, adjoint_inner_right]
  have hg : g.IsSymmetric := hGs.ringInverse
  have haTa : a.adjoint ∘ₗ T ∘ₗ a = 1 + g ∘ₗ W ∘ₗ g := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
    have h₁ : T (a y) = Δ (a y) + B y := by
      change Δ (a y) + B (B.adjoint (a y)) = _
      rw [hqa']
    have h₂ : ⟪a x, B y⟫_ℝ = ⟪x, y⟫_ℝ := by
      rw [← adjoint_inner_left, hqa']
    have h₃ : ⟪a x, Δ (a y)⟫_ℝ = ⟪B (g x), Δ.schurComplement K (B (g y))⟫_ℝ := by
      rw [ha x, inner_sub_left, hΔa, sub_zero, ha y, map_sub, schurComplement_apply]
    rw [comp_apply, comp_apply, adjoint_inner_right, h₁, inner_add_right, h₂, h₃,
      ← adjoint_inner_right, hg, LinearMap.add_apply, inner_add_right, one_apply_eq_self,
      add_comm]
    rfl
  -- `1 + g 𝒲 g` is conjugate to `1 + g g 𝒲`
  have hconj : 1 + g ∘ₗ W ∘ₗ g = G ∘ₗ (1 + g ∘ₗ g ∘ₗ W) ∘ₗ g := by
    ext z
    simp [hGg]
  have hdet : LinearMap.det G * LinearMap.det g = 1 := by
    rw [← det_comp, show G ∘ₗ g = 1 from LinearMap.ext hGg, map_one]
  rw [(hΔ.add hBB).det_eq_det_compress_ker_mul_det hqa haT, hkerB, adjoint_adjoint, hcomp, haTa,
    hconj, det_comp, det_comp]
  linear_combination (LinearMap.det G * LinearMap.det (Δ.compress K) *
    LinearMap.det (1 + g ∘ₗ g ∘ₗ W)) * hdet

/-- **The Feynman gauge determinant is the determinant of the Feynman form of the compression,
times a determinant on the source of `B`** (Supplement `S-prop:bare-polarisation`, Step 1,
`S-eq:one-determinant`): for a symmetric `Δ`, an injective `B` and `Δ|_{(ran B)^⊥}` invertible,
`det (Δ + B Bᵀ) = det (P Δ P + B Bᵀ) det (1 + S_B 𝒲)`, `P` the orthogonal projection onto
`(ran B)^⊥` (`projCompress`), `S_B = (Bᵀ B)⁻²` and `𝒲 = Bᵀ Δ_S B`.  With `Δ = 𝐇` and `B = D` it is
`det (𝐇 + D Dᵀ) = det (h + D Dᵀ) det (1 + S_D 𝒲)`. -/
theorem IsSymmetric.det_add_comp_adjoint_eq_det_projCompress_add_mul {Δ : E →ₗ[ℝ] E}
    (hΔ : Δ.IsSymmetric) {B : V →ₗ[ℝ] E} (hB : Injective B)
    (hu : IsUnit (Δ.compress (range B)ᗮ)) :
    LinearMap.det (Δ + B ∘ₗ B.adjoint) =
      LinearMap.det (Δ.projCompress (range B)ᗮ + B ∘ₗ B.adjoint) *
        LinearMap.det (1 + Ring.inverse (B.adjoint ∘ₗ B) ∘ₗ Ring.inverse (B.adjoint ∘ₗ B) ∘ₗ
          B.adjoint ∘ₗ Δ.schurComplement (range B)ᗮ ∘ₗ B) := by
  rw [hΔ.det_add_comp_adjoint_eq_mul_det_one_add hB hu,
    (hΔ.projCompress _).det_add_comp_adjoint hB
      (projCompress_comp_eq_zero _ _ (le_orthogonal_orthogonal _)),
    compress_projCompress]

end Real

end LinearMap
