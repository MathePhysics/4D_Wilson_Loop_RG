module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Determinant
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlock
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Transport

@[expose] public section

/-!
# Gaussian integrals over the Bloch blocks

Let `ρ` be a real representation of a finite abelian group `H` (the translations of a torus) on a
finite-dimensional inner product space `V`, and `ψ₀` a character of `H` (the plane wave of a
momentum `p`).  A positive invertible operator `A` of `V` which commutes with the translations
`T_p = ker ψ₀` is block-diagonal in the real Bloch blocks `X_𝒪` of the pairs `{𝒪, -𝒪}` of cosets of
`ℤψ₀`, so that its Gaussian integral is the product of the Gaussian integrals of its blocks:

`∫_V e^{-⟪x, A x⟫/2} dx = ∏_{{𝒪, -𝒪}} ∫_{X_𝒪} e^{-⟪x, A_𝒪 x⟫/2} dx`,

and its logarithm is the sum over the cosets.  This is Step 1 of the proof of Supplement
`S-prop:one-loop-window`: "each `log Z^{(j)}` is the sum of its restrictions to the fields of the
cosets of `p₀`".

The translations act on the functions `X → V` on a set `X` on which `H` acts
(`Representation.translation`); on the inner product space `PiLp 2 (fun _ : X ↦ V)` of their `ℓ²`
scalar product they form an orthogonal representation (`Representation.translationL2`).

## Main definitions

* `Representation.translationL2 𝕜 V H X`: the translations on `PiLp 2 (fun _ : X ↦ V)`.
* `Representation.blochGaussianIntegral ρ ψ₀ A j`: the Gaussian integral of the block of `A` on the
  real Bloch block of `j`.
* `Representation.IsBlochPosDef ρ ψ₀ A j`: the form of `A` is positive definite on the real Bloch
  block of `j`.

## Main statements

* `Representation.isUnitary_translationL2`: the translations preserve the `ℓ²` scalar product.
* `Representation.IsUnitary.commute_of_inner_map_map`: an operator whose form is invariant under a
  unitary `ρ g` commutes with it.
* `Representation.sum_finrank_blochBlock`: the dimensions of the blocks add up to that of `V`.
* `Representation.isPositive_blochBlockMap`, `LinearMap.IsSymmetric.blochBlockMap`,
  `Representation.IsKerIntertwining.isUnit_blochBlockMap`: the blocks of a positive, symmetric or
  invertible operator (which commutes with `T_p`) are positive, symmetric or invertible.
* `Representation.isPositive_blochBlockMap_of_isBlochPosDef`,
  `Representation.isUnit_blochBlockMap_of_isBlochPosDef`: where the form of the operator is
  positive definite on a block, the block is positive (for a symmetric operator) and invertible.
* `Representation.blochGaussianIntegral_pos`: the Gaussian integral of a block is positive where
  the form of the operator is positive definite on the block.
* `Representation.isBlochPosDef_of_isUnit`, `Representation.isBlochPosDef_iff`: the form of a
  symmetric operator is positive definite on a block exactly when the block is positive and
  invertible.
* `Representation.blochGaussianIntegral_eq_of_isUnit`,
  `Representation.log_blochGaussianIntegral_eq_of_isUnit`: **the Gaussian integral of a positive
  invertible block** is `(2π)^{dim X_j / 2} det(A_j)^{-1/2}`, and its logarithm; only the block
  enters, and the operator need not commute with `T_p`.  The same for a symmetric operator whose
  form is positive definite on the block
  (`Representation.blochGaussianIntegral_eq_of_isBlochPosDef`,
  `Representation.log_blochGaussianIntegral_eq_of_isBlochPosDef`) and for a positive invertible
  operator (`Representation.blochGaussianIntegral_eq`,
  `Representation.log_blochGaussianIntegral_eq`).
* `Representation.IsKerIntertwining.integral_exp_neg_inner_div_two_eq_prod`,
  `Representation.IsKerIntertwining.log_integral_exp_neg_inner_div_two_eq_add_sum`: **the Gaussian
  integral of an operator which commutes with `T_p` is the product of those of its blocks**, and
  its logarithm the term of `ℤψ₀` plus the sum over the cosets `𝒪 ≠ ℤψ₀`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window`
  (Step 1).
-/

open Finset MeasureTheory Module Real
open scoped InnerProductSpace RealInnerProductSpace

namespace Representation

/-! ### The translations on `ℓ²` -/

section TranslationL2

variable (𝕜 V H X : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [AddCommGroup H] [AddAction H X]

/-- **The translations on the `ℓ²` functions**: `H` acts on `PiLp 2 (fun _ : X ↦ V)` by
`(g · f)(x) = f(g +ᵥ x)`, the translation representation (`Representation.translation`) on the
inner product space of the scalar product `⟪f, f'⟫ = Σ_x ⟪f x, f' x⟫`. -/
noncomputable def translationL2 : Representation 𝕜 (Multiplicative H) (PiLp 2 fun _ : X ↦ V) :=
  (translation 𝕜 V H X).transport (WithLp.linearEquiv 2 𝕜 (X → V)).symm

variable {𝕜 V H X}

@[simp]
theorem translationL2_apply (g : Multiplicative H) (f : PiLp 2 fun _ : X ↦ V) (x : X) :
    (translationL2 𝕜 V H X g f).ofLp x = f.ofLp (Multiplicative.toAdd g +ᵥ x) :=
  rfl

/-- **The translations preserve the `ℓ²` scalar product.** -/
theorem isUnitary_translationL2 [Fintype X] : (translationL2 𝕜 V H X).IsUnitary := fun g f f' ↦ by
  simp only [PiLp.inner_apply, translationL2_apply]
  exact Fintype.sum_equiv (MulAction.toPerm g : Equiv.Perm X) _ _ fun _ ↦ rfl

end TranslationL2

/-! ### Operators which commute with a unitary representation -/

section Commute

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {ρ : Representation 𝕜 G V}

/-- **An operator whose form is invariant under a unitary `ρ g` commutes with it**: if
`⟪A (ρ g v), ρ g w⟫ = ⟪A v, w⟫` for all `v`, `w`, then `A ρ g = ρ g A`. -/
theorem IsUnitary.commute_of_inner_map_map (hρ : ρ.IsUnitary) {A : Module.End 𝕜 V} {g : G}
    (h : ∀ v w, ⟪A (ρ g v), ρ g w⟫_𝕜 = ⟪A v, w⟫_𝕜) : Commute A (ρ g) := by
  refine LinearMap.ext fun v ↦ ext_inner_right 𝕜 fun w ↦ ?_
  have hw : ρ g (ρ g⁻¹ w) = w := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← hw, h, hρ.inner_map_map]

end Commute

/-! ### The dimensions of the blocks -/

variable {H V : Type*} [AddCommGroup H] [Fintype H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ (Multiplicative H) V)
  (ψ₀ : AddChar H ℂ)

/-- **The dimensions of the real Bloch blocks add up to the dimension of `V`**: the blocks of the
pairs `{𝒪, -𝒪}` are complementary.  The real Bloch projections are idempotents which add up to the
identity (`completeOrthogonalIdempotents_realBlochProj`), and the trace of an idempotent is the
dimension of its range. -/
theorem sum_finrank_blochBlock :
    ∑ j ∈ univ.image ψ₀.blochPair, finrank ℝ (ρ.blochBlock ψ₀ j) = finrank ℝ V := by
  have hP := ρ.completeOrthogonalIdempotents_realBlochProj ψ₀
  rw [sum_subset (subset_univ _) fun j _ hj ↦ ?_]
  · refine Nat.cast_injective (R := ℝ) ?_
    rw [Nat.cast_sum, ← LinearMap.trace_id, ← Module.End.one_eq_id, ← hP.complete, map_sum]
    exact sum_congr rfl fun j _ ↦
      ((LinearMap.IsIdempotentElem.isProj_range _ (hP.idem j)).trace).symm
  · rw [ρ.blochBlock_eq_bot ψ₀ hj, finrank_bot]

/-! ### Operators positive definite on a block -/

/-- **The form of `A` is positive definite on the real Bloch block of `j`**: `⟪v, A v⟫ > 0` for
every nonzero `v ∈ X_j`.  The operator need not commute with `T_p`, nor be symmetric; this is what
the Gaussian integral of its block needs (`blochGaussianIntegral_pos`,
`blochGaussianIntegral_eq_of_isBlochPosDef`). -/
def IsBlochPosDef (A : V →ₗ[ℝ] V) (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    Prop :=
  ∀ v ∈ ρ.blochBlock ψ₀ j, v ≠ 0 → 0 < ⟪v, A v⟫

omit [FiniteDimensional ℝ V] in
variable {ρ ψ₀} in
/-- A positive invertible operator is positive definite on every block. -/
theorem _root_.LinearMap.IsPositive.isBlochPosDef {A : V →ₗ[ℝ] V} (hA : A.IsPositive)
    (hA' : IsUnit A) (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ρ.IsBlochPosDef ψ₀ A j :=
  fun _ _ hv ↦ hA.inner_self_pos_of_isUnit hA' hv

/-! ### Gaussian integrals over the blocks -/

variable [MeasurableSpace V] [BorelSpace V]

/-- **The Gaussian integral of the block of `A` on the real Bloch block of `j`**:
`∫_{X_j} e^{-⟪x, A_j x⟫/2} dx`, with the volume of the block `X_j` and the block `A_j` of `A`
(`Representation.blochBlockMap`, a compression, so that the definition is total).  It is
`(2π)^{dim X_j / 2} det(A_j)^{-1/2}` for `A_j` positive and invertible
(`LinearMap.IsPositive.integral_exp_neg_inner_div_two`). -/
noncomputable def blochGaussianIntegral (A : V →ₗ[ℝ] V)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : ℝ :=
  ∫ x : ρ.blochBlock ψ₀ j, exp (-⟪x, blochBlockMap ρ ρ ψ₀ A j x⟫ / 2)

variable {ρ ψ₀} {A : V →ₗ[ℝ] V}

omit [MeasurableSpace V] [BorelSpace V] in
/-- The blocks of a positive operator are positive. -/
theorem isPositive_blochBlockMap (hA : A.IsPositive)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (blochBlockMap ρ ρ ψ₀ A j).IsPositive :=
  hA.compress _

omit [MeasurableSpace V] [BorelSpace V] in
/-- The blocks of a symmetric operator are symmetric. -/
theorem _root_.LinearMap.IsSymmetric.blochBlockMap (hA : A.IsSymmetric)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (blochBlockMap ρ ρ ψ₀ A j).IsSymmetric :=
  hA.compress _

omit [MeasurableSpace V] [BorelSpace V] in
/-- The form of a block is the form of the operator on the block: `⟪x, A_j x⟫ = ⟪x, A x⟫`. -/
theorem inner_blochBlockMap_apply_self (A : V →ₗ[ℝ] V)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (x : ρ.blochBlock ψ₀ j) :
    ⟪x, blochBlockMap ρ ρ ψ₀ A j x⟫ = ⟪(x : V), A x⟫ := by
  rw [blochBlockMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
/-- **The form of a block is positive definite** where the form of the operator is positive
definite on the block. -/
theorem inner_blochBlockMap_apply_self_pos {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (h : ρ.IsBlochPosDef ψ₀ A j) {x : ρ.blochBlock ψ₀ j} (hx : x ≠ 0) :
    0 < ⟪x, blochBlockMap ρ ρ ψ₀ A j x⟫ := by
  rw [inner_blochBlockMap_apply_self]
  exact h _ x.2 (by simpa using hx)

/-- **The Gaussian integral of a block is positive** where the form of the operator is positive
definite on the block (`integral_exp_neg_inner_div_two_pos`); the operator need not commute with
`T_p`, nor be symmetric. -/
theorem blochGaussianIntegral_pos {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (h : ρ.IsBlochPosDef ψ₀ A j) : 0 < blochGaussianIntegral ρ ψ₀ A j :=
  integral_exp_neg_inner_div_two_pos (fun _ ↦ inner_blochBlockMap_apply_self_pos h) volume

/-- **The Gaussian integral of a positive invertible block** is
`(2π)^{dim X_j / 2} det(A_j)^{-1/2}`: only the block enters, and the operator need not commute with
`T_p`, nor be symmetric.  This is all that the restriction of a Gaussian normalisation to a coset
reads of the operator; the other forms are corollaries
(`blochGaussianIntegral_eq_of_isBlochPosDef`, `blochGaussianIntegral_eq`). -/
theorem blochGaussianIntegral_eq_of_isUnit {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hA : (blochBlockMap ρ ρ ψ₀ A j).IsPositive) (hu : IsUnit (blochBlockMap ρ ρ ψ₀ A j)) :
    blochGaussianIntegral ρ ψ₀ A j = (2 * π) ^ ((finrank ℝ (ρ.blochBlock ψ₀ j) : ℝ) / 2) /
      √(LinearMap.det (blochBlockMap ρ ρ ψ₀ A j)) :=
  hA.integral_exp_neg_inner_div_two hu

/-- **The logarithm of the Gaussian integral of a positive invertible block**:
`(dim X_j / 2) log 2π - ½ log det A_j`. -/
theorem log_blochGaussianIntegral_eq_of_isUnit
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hA : (blochBlockMap ρ ρ ψ₀ A j).IsPositive) (hu : IsUnit (blochBlockMap ρ ρ ψ₀ A j)) :
    log (blochGaussianIntegral ρ ψ₀ A j) = (finrank ℝ (ρ.blochBlock ψ₀ j) : ℝ) / 2 * log (2 * π) -
      2⁻¹ * log (LinearMap.det (blochBlockMap ρ ρ ψ₀ A j)) := by
  have hdet := hA.det_pos hu
  rw [blochGaussianIntegral_eq_of_isUnit hA hu, log_div (by positivity) (sqrt_pos.2 hdet).ne',
    log_rpow (by positivity), log_sqrt hdet.le]
  ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- **The form of an operator is positive definite on a block whose block is positive and
invertible** (`inner_blochBlockMap_apply_self`). -/
theorem isBlochPosDef_of_isUnit {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hA : (blochBlockMap ρ ρ ψ₀ A j).IsPositive) (hu : IsUnit (blochBlockMap ρ ρ ψ₀ A j)) :
    ρ.IsBlochPosDef ψ₀ A j := fun v hv hv0 ↦ by
  have h := hA.inner_self_pos_of_isUnit hu (x := ⟨v, hv⟩) (by simpa using hv0)
  rwa [inner_blochBlockMap_apply_self] at h

section IsBlochPosDef

variable (hA : A.IsSymmetric) {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
  (h : ρ.IsBlochPosDef ψ₀ A j)
include hA h

omit [MeasurableSpace V] [BorelSpace V] in
/-- **The block of a symmetric operator whose form is positive definite on the block is
positive.** -/
theorem isPositive_blochBlockMap_of_isBlochPosDef : (blochBlockMap ρ ρ ψ₀ A j).IsPositive :=
  (hA.blochBlockMap j).isPositive_of_forall_inner_self_pos fun _ ↦
    inner_blochBlockMap_apply_self_pos h

omit hA [MeasurableSpace V] [BorelSpace V] in
/-- **The block of an operator whose form is positive definite on the block is invertible.** -/
theorem isUnit_blochBlockMap_of_isBlochPosDef : IsUnit (blochBlockMap ρ ρ ψ₀ A j) :=
  LinearMap.isUnit_of_forall_inner_self_pos fun _ ↦ inner_blochBlockMap_apply_self_pos h

omit h [MeasurableSpace V] [BorelSpace V] in
/-- **The form of a symmetric operator is positive definite on a block exactly when the block is
positive and invertible.** -/
theorem isBlochPosDef_iff :
    ρ.IsBlochPosDef ψ₀ A j ↔
      (blochBlockMap ρ ρ ψ₀ A j).IsPositive ∧ IsUnit (blochBlockMap ρ ρ ψ₀ A j) :=
  ⟨fun h ↦ ⟨isPositive_blochBlockMap_of_isBlochPosDef hA h,
    isUnit_blochBlockMap_of_isBlochPosDef h⟩, fun h ↦ isBlochPosDef_of_isUnit h.1 h.2⟩

/-- **The Gaussian integral of a block of a symmetric operator whose form is positive definite on
the block** is `(2π)^{dim X_j / 2} det(A_j)^{-1/2}` (`blochGaussianIntegral_eq_of_isUnit`). -/
theorem blochGaussianIntegral_eq_of_isBlochPosDef :
    blochGaussianIntegral ρ ψ₀ A j = (2 * π) ^ ((finrank ℝ (ρ.blochBlock ψ₀ j) : ℝ) / 2) /
      √(LinearMap.det (blochBlockMap ρ ρ ψ₀ A j)) :=
  blochGaussianIntegral_eq_of_isUnit (isPositive_blochBlockMap_of_isBlochPosDef hA h)
    (isUnit_blochBlockMap_of_isBlochPosDef h)

/-- The logarithm of the Gaussian integral of a block of a symmetric operator whose form is
positive definite on the block: `(dim X_j / 2) log 2π - ½ log det A_j`. -/
theorem log_blochGaussianIntegral_eq_of_isBlochPosDef :
    log (blochGaussianIntegral ρ ψ₀ A j) = (finrank ℝ (ρ.blochBlock ψ₀ j) : ℝ) / 2 * log (2 * π) -
      2⁻¹ * log (LinearMap.det (blochBlockMap ρ ρ ψ₀ A j)) :=
  log_blochGaussianIntegral_eq_of_isUnit (isPositive_blochBlockMap_of_isBlochPosDef hA h)
    (isUnit_blochBlockMap_of_isBlochPosDef h)

end IsBlochPosDef

/-- The Gaussian integral of a block of a positive invertible operator is
`(2π)^{dim X_j / 2} det(A_j)^{-1/2}`. -/
theorem blochGaussianIntegral_eq (hA : A.IsPositive) (hA' : IsUnit A)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochGaussianIntegral ρ ψ₀ A j = (2 * π) ^ ((finrank ℝ (ρ.blochBlock ψ₀ j) : ℝ) / 2) /
      √(LinearMap.det (blochBlockMap ρ ρ ψ₀ A j)) :=
  blochGaussianIntegral_eq_of_isBlochPosDef hA.isSymmetric (hA.isBlochPosDef hA' j)

/-- The logarithm of the Gaussian integral of a block of a positive invertible operator:
`(dim X_j / 2) log 2π - ½ log det A_j`. -/
theorem log_blochGaussianIntegral_eq (hA : A.IsPositive) (hA' : IsUnit A)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    log (blochGaussianIntegral ρ ψ₀ A j) = (finrank ℝ (ρ.blochBlock ψ₀ j) : ℝ) / 2 * log (2 * π) -
      2⁻¹ * log (LinearMap.det (blochBlockMap ρ ρ ψ₀ A j)) :=
  log_blochGaussianIntegral_eq_of_isBlochPosDef hA.isSymmetric (hA.isBlochPosDef hA' j)

namespace IsKerIntertwining

omit [MeasurableSpace V] [BorelSpace V] in
/-- **The blocks of an invertible operator which commutes with `T_p` are invertible**: on a pair
`{𝒪, -𝒪}` its determinant is a factor of `det A` (`det_eq_prod_det_blochBlockMap`), and every
other block is on the zero space (`Representation.blochBlock_eq_bot`). -/
theorem isUnit_blochBlockMap (hf : ρ.IsKerIntertwining ρ ψ₀ A) (hA' : IsUnit A)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    IsUnit (blochBlockMap ρ ρ ψ₀ A j) := by
  by_cases hj : j ∈ univ.image ψ₀.blochPair
  · have h := (LinearMap.isUnit_iff_isUnit_det A).1 hA'
    rw [hf.det_eq_prod_det_blochBlockMap, isUnit_iff_ne_zero, prod_ne_zero_iff] at h
    exact (LinearMap.isUnit_iff_isUnit_det _).2 (h j hj).isUnit
  · have : Subsingleton (ρ.blochBlock ψ₀ j) := by
      rw [ρ.blochBlock_eq_bot ψ₀ hj]
      infer_instance
    exact isUnit_of_subsingleton _

/-- **The Gaussian integral of an operator which commutes with `T_p` is the product of the
Gaussian integrals of its blocks** (Supplement `S-prop:one-loop-window`, Step 1, for a
normalisation which is a Gaussian integral): for `A` positive and invertible,
`∫_V e^{-⟪x, A x⟫/2} dx = ∏_{{𝒪, -𝒪}} ∫_{X_𝒪} e^{-⟪x, A_𝒪 x⟫/2} dx`.  The dimensions of the
blocks add up to that of `V` (`sum_finrank_blochBlock`) and the determinant of `A` is the product
of those of its blocks (`det_eq_prod_det_blochBlockMap`). -/
theorem integral_exp_neg_inner_div_two_eq_prod (hf : ρ.IsKerIntertwining ρ ψ₀ A)
    (hA : A.IsPositive) (hA' : IsUnit A) :
    ∫ x : V, exp (-⟪x, A x⟫ / 2) =
      ∏ j ∈ univ.image ψ₀.blochPair, blochGaussianIntegral ρ ψ₀ A j := by
  rw [hA.integral_exp_neg_inner_div_two hA', prod_congr rfl fun j _ ↦
    blochGaussianIntegral_eq hA hA' j, prod_div_distrib, ← sum_finrank_blochBlock ρ ψ₀,
    hf.det_eq_prod_det_blochBlockMap, Nat.cast_sum, sum_div,
    rpow_sum_of_pos (by positivity), sqrt_prod _ fun j _ ↦
      ((isPositive_blochBlockMap hA j).det_pos (hf.isUnit_blochBlockMap hA' j)).le]

/-- **The logarithm of the Gaussian integral of an operator which commutes with `T_p` is the sum
of its restrictions to the cosets** (Supplement `S-prop:one-loop-window`, Step 1): the logarithm of
the Gaussian integral of the block of `ℤψ₀` plus those of the blocks of the cosets `𝒪 ≠ ℤψ₀`. -/
theorem log_integral_exp_neg_inner_div_two_eq_add_sum (hf : ρ.IsKerIntertwining ρ ψ₀ A)
    (hA : A.IsPositive) (hA' : IsUnit A) :
    log (∫ x : V, exp (-⟪x, A x⟫ / 2)) =
      log (blochGaussianIntegral ρ ψ₀ A (ψ₀.blochPair 0)) +
        ∑ j ∈ ψ₀.nonzeroBlochPairs, log (blochGaussianIntegral ρ ψ₀ A j) := by
  rw [hf.integral_exp_neg_inner_div_two_eq_prod hA hA',
    log_prod fun j _ ↦ (blochGaussianIntegral_pos fun _ _ hv ↦
      hA.inner_self_pos_of_isUnit hA' hv).ne',
    AddChar.sum_image_blochPair]

end IsKerIntertwining

end Representation
