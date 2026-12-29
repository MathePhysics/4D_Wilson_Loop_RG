module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Determinant

/-!
# Compressions of operators, and minima of positive forms on cosets

For an operator `A` of a finite-dimensional inner product space `E` and a subspace `K`, the
*compression* of `A` to `K` is the operator `ι_K^* A ι_K` of `K`, `ι_K` the inclusion: the operator
of the form `(x, y) ↦ ⟪x, A y⟫` restricted to `K`.  Its determinant is the determinant of the
restricted form relative to the inner product, the `det(h|_W)` of Gaussian integrals.

A positive (symmetric, nonnegative) operator `h` of a finite-dimensional real inner product space
attains the minimum of its form `⟪x, h x⟫` on every coset `x + K` of a subspace, at a point
`x + m x` which depends linearly on `x`.  This is the source of the quadratic forms defined by
minima, such as the forms of the levels of the Balaban Supplement (`S-def:level-functionals`).

## Main definitions

* `LinearMap.compress A K`: the compression `ι_K^* A ι_K` of `A` to `K`.

## Main statements

* `LinearMap.inner_compress`: `⟪x, A.compress K y⟫ = ⟪x, A y⟫` for `x y ∈ K`.
* `LinearMap.coe_compress_apply`: `A.compress K x = P_K (A x)`;
  `LinearMap.compress_eq_restrict`: the compression of an operator preserving `K` is its
  restriction.
* `LinearMap.IsSymmetric.compress`, `LinearMap.IsPositive.compress`;
  `LinearMap.compress_adjoint_comp_self`: the compression of `B^* B` is the Gram operator of the
  restriction of `B`.
* `Submodule.adjoint_subtype`: `ι_K^*` is the orthogonal projection onto `K`;
  `Submodule.adjoint_subtype_comp_subtype`, `Submodule.ker_adjoint_subtype`: `ι_K^* ι_K = 1` and
  `ker ι_K^* = Kᗮ`.
* `LinearMap.compress_map_subtype`, `LinearMap.det_compress_compress`: the compression of a
  compression is the compression to the image subspace.
* `LinearMap.IsSymmetric.inner_add_apply_add_of_apply_eq_zero`: the form of a symmetric operator
  is invariant along its kernel.
* `LinearMap.IsSymmetric.isPositive_of_le_ker`: a symmetric operator which vanishes on a subspace
  and is nonnegative on its orthogonal complement is positive.
* `LinearMap.IsSymmetric.inner_apply_eq_zero_of_forall_le`: **the first-order condition** at a
  minimum of a form along a line.
* `LinearMap.IsPositive.apply_eq_zero_of_inner_self_eq_zero`: `⟪x, h x⟫ = 0` forces `h x = 0` for
  a positive operator `h`.  Hence `LinearMap.IsPositive.inner_self_pos_of_isUnit`: a positive
  invertible operator is positive definite.
* `LinearMap.IsPositive.exists_linear_forall_le`: **the minimum of a positive form on the cosets
  of a subspace** is attained at a point which depends linearly on the coset representative;
  `LinearMap.IsPositive.exists_linear_forall_le_of_sub_mem`: the same on the cosets `s z + K` of a
  linear family `s`.
* `LinearMap.IsSymmetric.det_add_comp_adjoint`: **the determinant of a form completed on the
  range of an injective map**, `det (Δ + B Bᵀ) = det (Bᵀ B) det (Δ|_{(ran B)^⊥})` for symmetric `Δ`
  with `Δ B = 0`.  With `Δ = h` and `B = D` it is `det Δ_F = det(Dᵀ D) det_⊥ h`, Supplement
  `S-eq:feynman-determinant` (`BALABAN_SUPPLEMENT.tex`) in general form;
  `LinearMap.IsSymmetric.det_compress_add_comp_adjoint`: the same on a subspace containing the
  range, `det ((Δ + B Bᵀ)|_K) = det (Bᵀ B) det (Δ|_{K ⊖ ran B})`, through the corestriction of `B`
  (`LinearMap.adjoint_comp_codRestrict`, `LinearMap.det_compress_orthogonal_range_codRestrict`).

* `ContinuousLinearMap.isUnit_of_forall_mul_sq_le_re_inner`,
  `ContinuousLinearMap.norm_ringInverse_le_of_forall_mul_sq_le_re_inner`: an operator with
  `c ‖v‖² ≤ re ⟪v, a v⟫`, `c > 0`, is invertible, with an inverse of norm at most `c⁻¹`.
* `ContinuousLinearMap.norm_orthogonalProjectionOnto_comp_comp_subtypeL_le`: the compression
  `P_K X ι_K` has norm at most `‖X‖`;
  `ContinuousLinearMap.mul_sq_le_re_inner_orthogonalProjectionOnto_comp_comp_subtypeL`,
  `ContinuousLinearMap.norm_ringInverse_orthogonalProjectionOnto_comp_comp_subtypeL_le`:
  coercivity passes to it, and its inverse has norm at most `c⁻¹`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Positive.lean`.
-/

@[expose] public section

open Module Submodule
open scoped InnerProductSpace RealInnerProductSpace

namespace LinearMap

section Compress

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **The compression** `ι_K^* A ι_K : K → K` of an operator `A` of `E` to a subspace `K`, `ι_K`
the inclusion: the operator of the form `(x, y) ↦ ⟪x, A y⟫` on `K` (`inner_compress`), and
`P_K A` read on `K` (`coe_compress_apply`).  It is the restriction of `A` when `A` preserves `K`
(`compress_eq_restrict`).  The adjoint needs `E` finite-dimensional.  In Mathlib's terms it is
`K.orthogonalProjectionOnto ∘L T ∘L K.subtypeL` for a continuous `T`; upstream's
`CompressedInverse.ckern` (`P T P + 1 - P` for an idempotent `P`) and our
`Core/CompressedInverseRetract.lean` are algebraic versions without an inner product. -/
noncomputable def compress (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) : K →ₗ[𝕜] K :=
  K.subtype.adjoint ∘ₗ A ∘ₗ K.subtype

theorem compress_apply (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) (x : K) :
    A.compress K x = K.subtype.adjoint (A x) :=
  rfl

@[simp]
theorem inner_compress (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) (x y : K) :
    ⟪x, A.compress K y⟫_𝕜 = ⟪(x : E), A y⟫_𝕜 := by
  simp [compress, adjoint_inner_right]

@[simp]
theorem inner_compress_left (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) (x y : K) :
    ⟪A.compress K x, y⟫_𝕜 = ⟪A x, (y : E)⟫_𝕜 := by
  simp [compress, adjoint_inner_left]

@[simp]
theorem coe_compress_apply (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) (x : K) :
    (A.compress K x : E) = K.starProjection (A x) := by
  have : A.compress K x = K.orthogonalProjectionOnto (A x) := by
    refine ext_inner_left 𝕜 fun u ↦ ?_
    rw [inner_compress, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [this, Submodule.starProjection_apply]

/-- The compression of an operator which preserves `K` is its restriction to `K`. -/
theorem compress_eq_restrict (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) (hA : ∀ x ∈ K, A x ∈ K) :
    A.compress K = A.restrict hA := by
  ext x
  rw [coe_compress_apply, coe_restrict_apply, K.starProjection_eq_self_iff.2 (hA x x.2)]

theorem IsSymmetric.compress {A : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (K : Submodule 𝕜 E) :
    (A.compress K).IsSymmetric := fun x y ↦ by
  rw [inner_compress_left, inner_compress, hA]

theorem IsPositive.compress {A : E →ₗ[𝕜] E} (hA : A.IsPositive) (K : Submodule 𝕜 E) :
    (A.compress K).IsPositive :=
  hA.adjoint_conj K.subtype

/-- The compression of the Gram operator `B^* B` to a subspace `K` is the Gram operator of the
restriction of `B` to `K`. -/
theorem compress_adjoint_comp_self {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] (B : E →ₗ[𝕜] F) (K : Submodule 𝕜 E) :
    (B.adjoint ∘ₗ B).compress K = (B ∘ₗ K.subtype).adjoint ∘ₗ (B ∘ₗ K.subtype) := by
  rw [adjoint_comp]
  rfl

/-- **The adjoint of the inclusion of a subspace is the orthogonal projection onto it**: the
version for linear maps of `Submodule.adjoint_subtypeL`. -/
theorem _root_.Submodule.adjoint_subtype (K : Submodule 𝕜 E) :
    K.subtype.adjoint = (K.orthogonalProjectionOnto : E →ₗ[𝕜] K) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  change (K.subtypeL : K →ₗ[𝕜] E).adjoint = _
  rw [ContinuousLinearMap.adjoint_toLinearMap, K.adjoint_subtypeL]

/-- The orthogonal projection `ι_K^*` onto `K` fixes `K` (`Submodule.adjoint_subtype`,
`Submodule.orthogonalProjectionOnto_mem_subspace_eq_self`). -/
@[simp]
theorem _root_.Submodule.adjoint_subtype_apply_coe (K : Submodule 𝕜 E) (x : K) :
    K.subtype.adjoint (x : E) = x := by
  rw [K.adjoint_subtype, ContinuousLinearMap.coe_coe,
    K.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The inclusion of a subspace is an isometry: `ι_K^* ι_K = 1`. -/
@[simp]
theorem _root_.Submodule.adjoint_subtype_comp_subtype (K : Submodule 𝕜 E) :
    K.subtype.adjoint ∘ₗ K.subtype = LinearMap.id :=
  LinearMap.ext K.adjoint_subtype_apply_coe

/-- The kernel of the orthogonal projection `ι_K^*` onto `K` is `Kᗮ` (`Submodule.adjoint_subtype`,
`Submodule.ker_orthogonalProjectionOnto`). -/
@[simp]
theorem _root_.Submodule.ker_adjoint_subtype (K : Submodule 𝕜 E) : ker K.subtype.adjoint = Kᗮ := by
  rw [K.adjoint_subtype]
  exact K.ker_orthogonalProjectionOnto

/-- **The compression of a compression** is the compression to the image subspace, read through the
isomorphism `S ≃ ι_K(S)`; in particular they have the same determinant
(`det_compress_compress`). -/
theorem compress_map_subtype (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) (S : Submodule 𝕜 K) :
    A.compress (S.map K.subtype) =
      ((S.equivMapOfInjective _ K.injective_subtype : S ≃ₗ[𝕜] S.map K.subtype) :
          S →ₗ[𝕜] S.map K.subtype) ∘ₗ (A.compress K).compress S ∘ₗ
        ((S.equivMapOfInjective _ K.injective_subtype).symm : S.map K.subtype →ₗ[𝕜] S) := by
  set e := S.equivMapOfInjective _ K.injective_subtype
  have he (x : S.map K.subtype) : ((e.symm x : K) : E) = x := by
    conv_rhs => rw [← e.apply_symm_apply x]
    rfl
  refine LinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ ?_
  rw [inner_compress, comp_apply, comp_apply]
  conv_lhs => rw [← he x, ← he y]
  rw [← inner_compress, ← inner_compress]
  conv_rhs => rw [← e.apply_symm_apply y]
  rfl

/-- **The determinant of a compression of a compression** is that of the compression to the
image subspace. -/
theorem det_compress_compress (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) (S : Submodule 𝕜 K) :
    LinearMap.det ((A.compress K).compress S) = LinearMap.det (A.compress (S.map K.subtype)) := by
  rw [compress_map_subtype, det_conj]

end Compress

end LinearMap

namespace ContinuousLinearMap

/-! ### Coercive operators and the norms of compressions -/

section Coercive

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {a : E →L[𝕜] E} {c : ℝ}

/-- **A coercive operator is antilipschitz**: `c ‖v‖² ≤ re ⟪v, a v⟫` with `c > 0` gives
`‖v‖ ≤ c⁻¹ ‖a v‖` (`ContinuousLinearMap.antilipschitz_of_forall_le_inner_map`). -/
theorem antilipschitz_of_forall_mul_sq_le_re_inner (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, a v⟫_𝕜) : AntilipschitzWith ⟨c, hc.le⟩⁻¹ a :=
  a.antilipschitz_of_forall_le_inner_map (c := ⟨c, hc.le⟩) hc fun v ↦ by
    rw [← inner_conj_symm, RCLike.norm_conj, mul_comm]
    exact (h v).trans (RCLike.re_le_norm _)

/-- **A coercive operator is invertible**: `c ‖v‖² ≤ re ⟪v, a v⟫` with `c > 0`
(`ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map`). -/
theorem isUnit_of_forall_mul_sq_le_re_inner [CompleteSpace E] (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, a v⟫_𝕜) : IsUnit a :=
  a.isUnit_of_forall_le_norm_inner_map (c := ⟨c, hc.le⟩) hc fun v ↦ by
    rw [← inner_conj_symm, RCLike.norm_conj, mul_comm]
    exact (h v).trans (RCLike.re_le_norm _)

/-- **The inverse of a coercive operator has norm at most `c⁻¹`**: `c ‖v‖² ≤ re ⟪v, a v⟫` with
`c > 0` (`antilipschitz_of_forall_mul_sq_le_re_inner`). -/
theorem norm_ringInverse_le_of_forall_mul_sq_le_re_inner [CompleteSpace E] (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, a v⟫_𝕜) : ‖Ring.inverse a‖ ≤ c⁻¹ := by
  obtain ⟨u, rfl⟩ := isUnit_of_forall_mul_sq_le_re_inner hc h
  rw [Ring.inverse_unit]
  refine opNorm_le_bound _ (inv_nonneg.2 hc.le) fun w ↦ ?_
  have hw : (u : E →L[𝕜] E) ((↑u⁻¹ : E →L[𝕜] E) w) = w := by
    change ((u : E →L[𝕜] E) * ↑u⁻¹) w = w
    rw [Units.mul_inv]
    rfl
  have := (antilipschitz_of_forall_mul_sq_le_re_inner hc h).le_mul_norm (map_zero _)
    ((↑u⁻¹ : E →L[𝕜] E) w)
  rw [hw] at this
  exact this

end Coercive

section Compression

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (X : E →L[𝕜] E) {c : ℝ}

/-- **The compression of an operator has norm at most that of the operator**: the orthogonal
projection and the inclusion have norm at most `1`.  On a finite-dimensional space the
compression is `LinearMap.compress` (`Submodule.adjoint_subtype`). -/
theorem norm_orthogonalProjectionOnto_comp_comp_subtypeL_le :
    ‖K.orthogonalProjectionOnto ∘L X ∘L K.subtypeL‖ ≤ ‖X‖ :=
  (opNorm_comp_le _ _).trans <| (mul_le_of_le_one_left (norm_nonneg _)
    K.orthogonalProjectionOnto_norm_le).trans <| (opNorm_comp_le _ _).trans <|
      mul_le_of_le_one_right (norm_nonneg _) K.norm_subtypeL_le

/-- The form of the compression is the form of the operator on `K`. -/
@[simp]
theorem inner_orthogonalProjectionOnto_comp_comp_subtypeL_apply (x y : K) :
    ⟪x, (K.orthogonalProjectionOnto ∘L X ∘L K.subtypeL) y⟫_𝕜 = ⟪(x : E), X y⟫_𝕜 :=
  K.inner_orthogonalProjectionOnto_eq_of_mem_left x (X y)

variable {K X}

/-- **Coercivity passes to the compressions**: `c ‖v‖² ≤ re ⟪v, X v⟫` on `E` gives the same bound
for the compression to `K`. -/
theorem mul_sq_le_re_inner_orthogonalProjectionOnto_comp_comp_subtypeL
    (h : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, X v⟫_𝕜) (x : K) :
    c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (K.orthogonalProjectionOnto ∘L X ∘L K.subtypeL) x⟫_𝕜 := by
  rw [inner_orthogonalProjectionOnto_comp_comp_subtypeL_apply, ← Submodule.norm_coe]
  exact h x

/-- **The compression of a coercive operator is invertible**
(`mul_sq_le_re_inner_orthogonalProjectionOnto_comp_comp_subtypeL`). -/
theorem isUnit_orthogonalProjectionOnto_comp_comp_subtypeL [CompleteSpace K] (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, X v⟫_𝕜) :
    IsUnit (K.orthogonalProjectionOnto ∘L X ∘L K.subtypeL) :=
  isUnit_of_forall_mul_sq_le_re_inner hc
    (mul_sq_le_re_inner_orthogonalProjectionOnto_comp_comp_subtypeL h)

/-- **The inverse of the compression of a coercive operator has norm at most `c⁻¹`**
(`mul_sq_le_re_inner_orthogonalProjectionOnto_comp_comp_subtypeL`). -/
theorem norm_ringInverse_orthogonalProjectionOnto_comp_comp_subtypeL_le [CompleteSpace K]
    (hc : 0 < c) (h : ∀ v, c * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, X v⟫_𝕜) :
    ‖Ring.inverse (K.orthogonalProjectionOnto ∘L X ∘L K.subtypeL)‖ ≤ c⁻¹ :=
  norm_ringInverse_le_of_forall_mul_sq_le_re_inner hc
    (mul_sq_le_re_inner_orthogonalProjectionOnto_comp_comp_subtypeL h)

end Compression

end ContinuousLinearMap

namespace LinearMap

section Minimum

/-- **A symmetric operator's form is invariant along its kernel**: `⟪x + v, h (x + v)⟫ = ⟪x, h x⟫`
for `h v = 0`. -/
theorem IsSymmetric.inner_add_apply_add_of_apply_eq_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {h : E →ₗ[𝕜] E} (hh : h.IsSymmetric) {v : E}
    (hv : h v = 0) (x : E) : ⟪x + v, h (x + v)⟫_𝕜 = ⟪x, h x⟫_𝕜 := by
  rw [map_add, hv, add_zero, inner_add_left, ← hh v x, hv, inner_zero_left, add_zero]

/-- **A symmetric operator which vanishes on a subspace and is nonnegative on its orthogonal
complement is positive**: `x = u + v` with `u ∈ K ⊆ ker h` and `v ∈ Kᗮ` has
`⟪x, h x⟫ = ⟪v, h v⟫`.  With `K = ran D`: a symmetric `h` with `h D = 0` whose form is
nonnegative on `(ran D)^⊥` is positive. -/
theorem IsSymmetric.isPositive_of_le_ker {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {h : E →ₗ[𝕜] E} (hh : h.IsSymmetric) {K : Submodule 𝕜 E}
    [K.HasOrthogonalProjection] (hK : K ≤ ker h) (hpos : ∀ x ∈ Kᗮ, 0 ≤ RCLike.re ⟪x, h x⟫_𝕜) :
    h.IsPositive := by
  refine ⟨hh, fun x ↦ ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := K.exists_add_mem_mem_orthogonal x
  rw [hh, add_comm, hh.inner_add_apply_add_of_apply_eq_zero (hK hu)]
  exact hpos v hv

/-- **A positive operator vanishes where its form vanishes**: `⟪x, h x⟫ = 0` forces `h x = 0`.
With `y = h x`, `0 ≤ re ⟪x - t y, h (x - t y)⟫ = -2t ‖y‖² + t² re ⟪y, h y⟫` for every real `t`,
which is negative for small `t > 0` unless `y = 0`. -/
theorem IsPositive.apply_eq_zero_of_inner_self_eq_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {h : E →ₗ[𝕜] E} (hh : h.IsPositive) {x : E}
    (hx : ⟪x, h x⟫_𝕜 = 0) : h x = 0 := by
  set y := h x
  set c := RCLike.re ⟪y, h y⟫_𝕜
  have hc : 0 ≤ c := hh.re_inner_nonneg_right y
  have key (t : ℝ) : 0 ≤ -2 * t * ‖y‖ ^ 2 + t ^ 2 * c := by
    have := hh.re_inner_nonneg_right (x - (t : 𝕜) • y)
    have hxy : ⟪x, h y⟫_𝕜 = ⟪y, y⟫_𝕜 := (hh.isSymmetric x y).symm
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, hx, hxy, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K] at this
    convert this using 1
    simp only [c, map_sub, RCLike.re_ofReal_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, map_zero]
    ring
  have hc1 : 0 < c + 1 := by linarith
  have h2 : 0 ≤ -(‖y‖ ^ 2) ^ 2 * (c + 2) := by
    have := mul_nonneg (sq_nonneg (c + 1)) (key (‖y‖ ^ 2 / (c + 1)))
    convert this using 1
    field_simp
    ring
  have h3 : (‖y‖ ^ 2) ^ 2 ≤ 0 := by nlinarith
  have h4 : ‖y‖ ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

open scoped ComplexOrder in
/-- A positive invertible operator is **positive definite**: `0 < ⟪x, T x⟫` for `x ≠ 0`, since
`⟪x, T x⟫ = 0` forces `T x = 0` (`IsPositive.apply_eq_zero_of_inner_self_eq_zero`).  The converse
is `isUnit_of_forall_inner_self_pos`. -/
theorem IsPositive.inner_self_pos_of_isUnit {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {T : E →ₗ[𝕜] E} (hT : T.IsPositive) (hTu : IsUnit T) {x : E}
    (hx : x ≠ 0) : 0 < ⟪x, T x⟫_𝕜 :=
  (hT.inner_nonneg_right x).lt_of_ne fun h ↦ hx <|
    ((Module.End.isUnit_iff T).1 hTu).1 <| by
      rw [hT.apply_eq_zero_of_inner_self_eq_zero h.symm, map_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h : E →ₗ[ℝ] E}

/-- **The first-order condition at a minimum of a form along a line**: if `x` minimises
`⟪·, h ·⟫` on the line `x + ℝ y`, for a symmetric `h`, then `⟪y, h x⟫ = 0`.  The form
`t ↦ ⟪x + t y, h (x + t y)⟫ - ⟪x, h x⟫ = 2t ⟪y, h x⟫ + t² ⟪y, h y⟫` is nonnegative for every `t`. -/
theorem IsSymmetric.inner_apply_eq_zero_of_forall_le (hh : h.IsSymmetric) {x y : E}
    (hmin : ∀ t : ℝ, ⟪x, h x⟫ ≤ ⟪x + t • y, h (x + t • y)⟫) : ⟪y, h x⟫ = 0 := by
  set b := ⟪y, h x⟫
  set c := ⟪y, h y⟫
  have key (t : ℝ) : 0 ≤ 2 * t * b + t ^ 2 * c := by
    have := hmin t
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, ← hh x y, real_inner_comm y (h x)]
      at this
    simp only [conj_trivial] at this
    nlinarith
  have hd : 0 < |c| + 1 := by positivity
  set t := -b / (|c| + 1)
  have ht : t * (|c| + 1) = -b := by simp only [t]; field_simp
  have h₁ : (|c| + 1) ^ 2 * (2 * t * b + t ^ 2 * c) = -2 * b ^ 2 * (|c| + 1) + b ^ 2 * c := by
    linear_combination (2 * b * (|c| + 1) + c * (t * (|c| + 1) - b)) * ht
  have h₂ := mul_nonneg (sq_nonneg (|c| + 1)) (key t)
  rw [h₁] at h₂
  have hb : b ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 (le_abs_self c)),
      mul_nonneg (sq_nonneg b) (abs_nonneg c)]
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hb (sq_nonneg b))

variable [FiniteDimensional ℝ E]

/-- **The minimum of a positive form on the cosets of a subspace**: for a positive operator `h`
and a subspace `K`, there is a linear map `m` with values in `K` such that `x + m x` minimises
`⟪·, h ·⟫` on the coset `x + K`, for every `x`.

On the complement `K'` of `K ⊓ ker h` in `K` the compression of `h` is positive definite, and
`m x = -h_{K'}⁻¹ ι_{K'}^* h x` makes `h (x + m x)` orthogonal to `K'`; the directions of
`K ⊓ ker h` do not change the form. -/
theorem IsPositive.exists_linear_forall_le (hh : h.IsPositive) (K : Submodule ℝ E) :
    ∃ m : E →ₗ[ℝ] E, (∀ x, m x ∈ K) ∧
      ∀ x, ∀ k ∈ K, ⟪x + m x, h (x + m x)⟫ ≤ ⟪x + k, h (x + k)⟫ := by
  let N : Submodule ℝ E := K ⊓ ker h
  let K' : Submodule ℝ E := K ⊓ Nᗮ
  -- the compression of `h` to `K'` is injective, hence has a right inverse `g`
  have hinj : Function.Injective (h.compress K') := by
    refine (injective_iff_map_eq_zero _).2 fun k hk ↦ ?_
    have h0 : ⟪(k : E), h k⟫ = 0 := by rw [← inner_compress, hk, inner_zero_right]
    have hkN : (k : E) ∈ N := ⟨k.2.1, hh.apply_eq_zero_of_inner_self_eq_zero h0⟩
    exact Subtype.ext (inner_self_eq_zero.1 (k.2.2 _ hkN))
  obtain ⟨g, hg⟩ := (h.compress K').exists_rightInverse_of_surjective
    (range_eq_top.2 (injective_iff_surjective.1 hinj))
  let m : E →ₗ[ℝ] E := -(K'.subtype ∘ₗ g ∘ₗ K'.subtype.adjoint ∘ₗ h)
  have hmK' (x : E) : m x ∈ K' := by simp [m, K'.neg_mem, (g _).2]
  refine ⟨m, fun x ↦ (hmK' x).1, fun x k hk ↦ ?_⟩
  -- `h (x + m x)` is orthogonal to `K'`
  have hy (d : K') : ⟪(d : E), h (x + m x)⟫ = 0 := by
    have hc : h.compress K' (g (K'.subtype.adjoint (h x))) = K'.subtype.adjoint (h x) :=
      LinearMap.congr_fun hg _
    have hm : K'.subtype.adjoint (h (m x)) = -K'.subtype.adjoint (h x) := by
      change K'.subtype.adjoint (h (-K'.subtype (g (K'.subtype.adjoint (h x))))) = _
      rw [map_neg, map_neg]
      exact congrArg Neg.neg hc
    rw [← Submodule.coe_subtype, ← adjoint_inner_right, map_add, map_add, hm, add_neg_cancel,
      inner_zero_right]
  -- decompose `x + k = (x + m x) + d + n` with `d ∈ K'` and `n ∈ K ⊓ ker h`
  have hkm : k - m x ∈ K := K.sub_mem hk (hmK' x).1
  have hn : N.starProjection (k - m x) ∈ N := N.starProjection_apply_mem _
  have hd : k - m x - N.starProjection (k - m x) ∈ K' :=
    ⟨K.sub_mem hkm hn.1, N.sub_starProjection_mem_orthogonal _⟩
  have hxk : x + k = x + m x + (k - m x - N.starProjection (k - m x)) +
      N.starProjection (k - m x) := by abel
  have hdy : ⟪k - m x - N.starProjection (k - m x), h (x + m x)⟫ = 0 := hy ⟨_, hd⟩
  rw [hxk]
  generalize x + m x = y at hdy ⊢
  generalize k - m x - N.starProjection (k - m x) = d at hdy ⊢
  generalize N.starProjection (k - m x) = n at hn ⊢
  have hhn : h n = 0 := hn.2
  rw [map_add h (y + d) n, hhn, add_zero, inner_add_left, ← hh.isSymmetric n, hhn,
    inner_zero_left, add_zero, map_add, inner_add_left, inner_add_right, inner_add_right,
    ← hh.isSymmetric y d, real_inner_comm d (h y), hdy]
  linarith [hh.inner_nonneg_right d]

/-- **The minimum of a positive form on a linear family of cosets**: for a positive operator `h`,
a subspace `K` and a linear map `s : F → E`, there is a linear map `a` with `a z ∈ s z + K` which
minimises `⟪·, h ·⟫` on the coset `s z + K`, for every `z`: `a = (1 + m) s`, with `m` the linear
minimiser of `exists_linear_forall_le`.  With `s` a right inverse of a surjection `q` and
`K = ker q`, `a` is the minimiser on the fibres of `q`
(`IsPositive.exists_rightInverse_forall_le`). -/
theorem IsPositive.exists_linear_forall_le_of_sub_mem {F : Type*} [AddCommGroup F] [Module ℝ F]
    (hh : h.IsPositive) (K : Submodule ℝ E) (s : F →ₗ[ℝ] E) :
    ∃ a : F →ₗ[ℝ] E, (∀ z, a z - s z ∈ K) ∧
      ∀ z x, x - s z ∈ K → ⟪a z, h (a z)⟫ ≤ ⟪x, h x⟫ := by
  obtain ⟨m, hmK, hm⟩ := hh.exists_linear_forall_le K
  refine ⟨s + m ∘ₗ s, fun z ↦ by simpa using hmK (s z), fun z x hx ↦ ?_⟩
  simpa using hm (s z) (x - s z) hx

end Minimum

section Determinant

variable {𝕜 E V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **The determinant of a form completed on the range of an injective map**: if a symmetric `Δ`
vanishes on the range of an injective `B`, then `Δ + B Bᵀ` is block diagonal for
`E = ran B ⊕ (ran B)^⊥`, with the blocks `B Bᵀ ≅ Bᵀ B` and the compression of `Δ`, so that
`det (Δ + B Bᵀ) = det (Bᵀ B) det (Δ|_{(ran B)^⊥})`. -/
theorem IsSymmetric.det_add_comp_adjoint {Δ : E →ₗ[𝕜] E} (hΔ : Δ.IsSymmetric) {B : V →ₗ[𝕜] E}
    (hB : Function.Injective B) (hΔB : Δ ∘ₗ B = 0) :
    LinearMap.det (Δ + B ∘ₗ B.adjoint) =
      LinearMap.det (B.adjoint ∘ₗ B) * LinearMap.det (Δ.compress (range B)ᗮ) := by
  have hΔB' (y : V) : Δ (B y) = 0 := LinearMap.congr_fun hΔB y
  have hBw {w : E} (hw : w ∈ (range B)ᗮ) : B.adjoint w = 0 :=
    ext_inner_left 𝕜 fun y ↦ by
      rw [adjoint_inner_right, inner_zero_right, hw _ (mem_range_self B y)]
  have hΔw {w : E} (hw : w ∈ (range B)ᗮ) : Δ w ∈ (range B)ᗮ := by
    rintro _ ⟨y, rfl⟩
    rw [← hΔ, hΔB', inner_zero_left]
  have hres := compress_eq_restrict Δ _ fun w hw ↦ hΔw hw
  -- the splitting `V × (ran B)^⊥ ≃ E`, `(y, w) ↦ B y + w`
  have hbij : Function.Bijective (B.coprod (range B)ᗮ.subtype) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨y, w⟩ hyw ↦ ?_, fun z ↦ ?_⟩
    · simp only [coprod_apply, Submodule.subtype_apply] at hyw
      have hw : (w : E) = 0 := by
        have h0 := w.2 _ (mem_range_self B y)
        rwa [eq_neg_of_add_eq_zero_left hyw, inner_neg_left, neg_eq_zero,
          inner_self_eq_zero] at h0
      have hy : y = 0 := hB (by rw [map_zero]; simpa [hw] using hyw)
      refine Prod.ext hy ?_
      ext
      simpa using hw
    · obtain ⟨y, hy⟩ := (range B).starProjection_apply_mem z
      exact ⟨(y, ⟨_, (range B).sub_starProjection_mem_orthogonal z⟩), by simp [hy]⟩
  let Φ := LinearEquiv.ofBijective _ hbij
  have hTΦ : (Δ + B ∘ₗ B.adjoint) ∘ₗ (Φ : V × (range B)ᗮ →ₗ[𝕜] E) =
      (Φ : V × (range B)ᗮ →ₗ[𝕜] E) ∘ₗ (B.adjoint ∘ₗ B).prodMap (Δ.compress (range B)ᗮ) := by
    ext y
    · simp [Φ, hΔB']
    · simp [Φ, hBw y.2, hres]
  have hconj : Δ + B ∘ₗ B.adjoint =
      (Φ : V × (range B)ᗮ →ₗ[𝕜] E) ∘ₗ (B.adjoint ∘ₗ B).prodMap (Δ.compress (range B)ᗮ) ∘ₗ
        (Φ.symm : E →ₗ[𝕜] V × (range B)ᗮ) := by
    ext z
    obtain ⟨p, rfl⟩ := Φ.surjective z
    simpa using LinearMap.congr_fun hTΦ p
  rw [hconj, det_conj, det_prodMap]

/-- **The adjoint of a corestriction** to a subspace `K` is the adjoint of the map, on `K`:
`(B.codRestrict K h)^* x = B^* x`. -/
theorem adjoint_codRestrict_apply {B : V →ₗ[𝕜] E} {K : Submodule 𝕜 E} (hBK : ∀ v, B v ∈ K)
    (x : K) : (B.codRestrict K hBK).adjoint x = B.adjoint x := by
  have h : B = K.subtype ∘ₗ B.codRestrict K hBK := rfl
  conv_rhs => rw [h, adjoint_comp, comp_apply, K.adjoint_subtype_apply_coe]

/-- The Gram operator of a corestriction is the Gram operator of the map. -/
theorem adjoint_comp_codRestrict {B : V →ₗ[𝕜] E} {K : Submodule 𝕜 E} (hBK : ∀ v, B v ∈ K) :
    (B.codRestrict K hBK).adjoint ∘ₗ B.codRestrict K hBK = B.adjoint ∘ₗ B := by
  ext v
  rw [comp_apply, comp_apply, adjoint_codRestrict_apply]
  rfl

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 V] in
/-- **The orthogonal complement of the range of a corestriction**: for `B` with values in `K`, the
orthogonal complement in `K` of the range of the corestriction of `B`, read in `E`, is
`K ⊖ ran B`. -/
theorem map_subtype_orthogonal_range_codRestrict {B : V →ₗ[𝕜] E} {K : Submodule 𝕜 E}
    (hBK : ∀ v, B v ∈ K) :
    (range (B.codRestrict K hBK))ᗮ.map K.subtype = K ⊓ (range B)ᗮ := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_orthogonal,
    LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff, Submodule.subtype_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun v ↦ hy v⟩
  · rintro ⟨hx, hBx⟩
    exact ⟨⟨x, hx⟩, fun v ↦ hBx v, rfl⟩

omit [FiniteDimensional 𝕜 V] in
/-- **The compression to `K ⊖ ran B`, through `K`**: for `B` with values in `K`, the compression of
`Δ|_K` to the orthogonal complement in `K` of the range of the corestriction of `B` has the
determinant of the compression of `Δ` to `K ⊖ ran B`. -/
theorem det_compress_orthogonal_range_codRestrict (Δ : E →ₗ[𝕜] E) {B : V →ₗ[𝕜] E}
    {K : Submodule 𝕜 E} (hBK : ∀ v, B v ∈ K) :
    LinearMap.det ((Δ.compress K).compress (range (B.codRestrict K hBK))ᗮ) =
      LinearMap.det (Δ.compress (K ⊓ (range B)ᗮ)) := by
  rw [det_compress_compress, map_subtype_orthogonal_range_codRestrict]

/-- **The determinant of a compression of a form completed on the range of an injective map**: if
a symmetric `Δ` vanishes on the range of an injective `B` with values in a subspace `K`, then
`det ((Δ + B Bᵀ)|_K) = det (Bᵀ B) det (Δ|_{K ⊖ ran B})`.  It is `det_add_comp_adjoint` on `K`, for
the compression of `Δ` and the corestriction of `B`. -/
theorem IsSymmetric.det_compress_add_comp_adjoint {Δ : E →ₗ[𝕜] E} (hΔ : Δ.IsSymmetric)
    {B : V →ₗ[𝕜] E} (hB : Function.Injective B) (hΔB : Δ ∘ₗ B = 0) {K : Submodule 𝕜 E}
    (hBK : range B ≤ K) :
    LinearMap.det ((Δ + B ∘ₗ B.adjoint).compress K) =
      LinearMap.det (B.adjoint ∘ₗ B) * LinearMap.det (Δ.compress (K ⊓ (range B)ᗮ)) := by
  have hBK' (v : V) : B v ∈ K := hBK (mem_range_self B v)
  have hsplit : (Δ + B ∘ₗ B.adjoint).compress K =
      Δ.compress K + B.codRestrict K hBK' ∘ₗ (B.codRestrict K hBK').adjoint := by
    refine LinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ ?_
    have h₁ : ⟪(y : E), B (B.adjoint x)⟫_𝕜 = ⟪B.adjoint y, B.adjoint x⟫_𝕜 :=
      (adjoint_inner_left B _ _).symm
    have h₂ : ⟪y, B.codRestrict K hBK' ((B.codRestrict K hBK').adjoint x)⟫_𝕜 =
        ⟪(B.codRestrict K hBK').adjoint y, (B.codRestrict K hBK').adjoint x⟫_𝕜 :=
      (adjoint_inner_left _ _ _).symm
    simp only [LinearMap.add_apply, inner_add_right, inner_compress, comp_apply]
    rw [h₁, h₂, adjoint_codRestrict_apply, adjoint_codRestrict_apply]
  have hΔB' : Δ.compress K ∘ₗ B.codRestrict K hBK' = 0 := by
    ext v
    simp [compress_apply, show Δ (B v) = 0 from LinearMap.congr_fun hΔB v]
  rw [hsplit, (hΔ.compress K).det_add_comp_adjoint
      (fun _ _ h ↦ hB (congrArg Subtype.val h)) hΔB', det_compress_orthogonal_range_codRestrict,
    adjoint_comp_codRestrict]

end Determinant

end LinearMap
