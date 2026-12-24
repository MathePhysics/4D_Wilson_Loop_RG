module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SymmetricEigenspaces
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Exponential
public import Mathlib.Combinatorics.Derangements.Basic

@[expose] public section

/-!
# Inverses, inverse square roots and logarithms of an operator on a part of a space

Let `R : E →L[𝕜] E` be a projection onto a subspace (the restriction `1_S` to the functions on a
set `S`), `V ⊆ E` a set of elements on which an operator is to be inverted (the functions with
values in a complexified Lie algebra `𝔤^c`), `W ⊆ E` a set of "real" elements (the functions with
values in `𝔤`) and `B` a bilinear form on `E` (the trace pairing `Σ_c tr μ(c)ν(c)`).  This file
states what it means for an operator `X` to be the inverse, the inverse square root or the
logarithm of an operator `A` *on the range of `R`*, characterising these operators by equations
instead of computing them: `A` itself need not be invertible on `E`, and its square root and
logarithm are taken on the real elements of the range of `R`, where `A` is symmetric and positive
definite for `B`, and extended by linearity.

## Main definitions

The elements of `W` in the range of `R` are written `W ∩ Function.fixedPoints R`.

* `ContinuousLinearMap.IsInverseOn R V A X`: `X = R X R`, `X` maps `V` to `V`, and on `V`,
  `X A = R` and `A X = R`.
* `ContinuousLinearMap.IsSymmPosDefOn R W B A`: `A` maps `W ∩ fixedPoints R` to itself and is
  symmetric and positive definite there for `B`.
* `ContinuousLinearMap.IsInvSqrtOn R W B A X`: `X = R X R`, `X` is symmetric and positive definite
  on `W ∩ fixedPoints R`, and `X X A = 1` there.
* `ContinuousLinearMap.IsLogOn R W B A X`: `X = R X R`, `X` maps `W ∩ fixedPoints R` to itself and
  is symmetric there, and `exp X = A` there.

## Main statements

* `ContinuousLinearMap.IsInverseOn.eqOn`: two inverses of `A` on `V` agree on `V`, for an
  idempotent `R`.
* `ContinuousLinearMap.isInverseOn_iff`, `ContinuousLinearMap.IsInverseOn.of_comp_eq`,
  `ContinuousLinearMap.IsInverseOn.of_comp_eq'`: the conditions spelled out, and the inverse of
  the form `A X = R`, `X A = R`, `X = R X R` (or `X R = X`, `R X = X`).
* `ContinuousLinearMap.IsInverseOn.invOn`: `X` and `A` are inverse maps of `V ∩ fixedPoints R`
  (`Set.InvOn`).
* `ContinuousLinearMap.IsInvSqrtOn.eqOn`, `ContinuousLinearMap.IsLogOn.eqOn`: the uniqueness on
  `W ∩ fixedPoints R` in finite dimension, for a form `B` whose real part is a scalar product there
  (the uniqueness of the positive square root and of the symmetric logarithm).
* `ContinuousLinearMap.eqOn_of_forall_re_apply_eq_zero`: two operators which are symmetric on a
  real part `V` of the space agree there if their eigenvectors in `V` for distinct real eigenvalues
  are orthogonal; both uniqueness statements are proved from it.
* `ContinuousLinearMap.IsSymmPosDefOn.pos_of_apply_eq_smul`,
  `ContinuousLinearMap.IsSymmPosDefOn.injOn`: a positive definite operator has positive real
  eigenvalues and is injective.

## Implementation notes

The sets `V` and `W` are sets, not submodules: the real elements `W` form a real subspace of a
complex space, which as a `Submodule ℝ E` would carry a second `ℝ`-module structure on the
spaces of matrices.  The uniqueness statements take the closure of `W` under real linear
combinations as a hypothesis.

"Compressed" here means `X = R X R` for a projection `R` of `E`; it is not
`LinearMap.compress A K = ι_K^* A ι_K` (`ForMathlib/Analysis/InnerProductSpace/Compression.lean`),
the operator induced on a closed subspace, although the two agree under the identification of the
range of an orthogonal `R` with `K`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `thm:unit-lattice`(v),
  `lem:unit-second-entry`(iii), `lem:square-root-walks`, `lem:logarithm-walks`.
-/

namespace ContinuousLinearMap

open Function (fixedPoints)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (R : E →L[𝕜] E) (V W : Set E) (B : LinearMap.BilinForm 𝕜 E)

variable {R} in
/-- For an idempotent `R`, the elements of `W` fixed by `R` are those in its range. -/
theorem inter_fixedPoints_eq_inter_range (hR : IsIdempotentElem R) :
    W ∩ fixedPoints R = W ∩ Set.range R := by
  ext μ
  refine and_congr_right fun _ ↦ ⟨fun hμ ↦ ⟨μ, hμ⟩, ?_⟩
  rintro ⟨ν, rfl⟩
  exact congr($hR ν)

/-! ### Inverses on a part of the space -/

/-- **`X` is the inverse of `A` on the elements of `V` in the range of `R`**: `X = R X R`, `X` maps
`V` to `V`, and on `V`, `X A = R` and `A X = R`.  For `R = 1_S` and `V` the functions with values
in `𝔤^c`, this is the inverse of `A` on the functions on `S` with values in `𝔤^c`, extended by `0`
off `S` (Core, `thm:unit-lattice`(v), `lem:unit-second-entry`(iii)). -/
structure IsInverseOn (A X : E →L[𝕜] E) : Prop where
  /-- `X = R X R`: the outputs lie in the range of `R`, the inputs are read through `R` (`X` is
  compressed by `R`; see the implementation notes). -/
  eq_compress : X = R ∘L X ∘L R
  /-- `X` maps `V` to `V`. -/
  mapsTo : Set.MapsTo X V V
  /-- `X A = R` on `V`. -/
  left_inv : ∀ μ ∈ V, X (A μ) = R μ
  /-- `A X = R` on `V`. -/
  right_inv : ∀ μ ∈ V, A (X μ) = R μ

variable {R V}

/-- **The conditions of `IsInverseOn`, spelled out** (the form of upstream's
`WalkFamilies.UnitLatticeVStatementT`(b)). -/
theorem isInverseOn_iff {A X : E →L[𝕜] E} :
    IsInverseOn R V A X ↔
      X = R ∘L X ∘L R ∧ ∀ μ ∈ V, X μ ∈ V ∧ A (X μ) = R μ ∧ X (A μ) = R μ :=
  ⟨fun h ↦ ⟨h.eq_compress, fun μ hμ ↦ ⟨h.mapsTo hμ, h.right_inv μ hμ, h.left_inv μ hμ⟩⟩,
    fun h ↦ ⟨h.1, fun _ hμ ↦ (h.2 _ hμ).1, fun _ hμ ↦ (h.2 _ hμ).2.2,
      fun _ hμ ↦ (h.2 _ hμ).2.1⟩⟩

/-- **An inverse in the operator form is an inverse on `V`** if it maps `V` to `V`: `A X = R`,
`X A = R` and `X = R X R` (the form of upstream's `WalkFamilies.UnitSecondEntryStatement`(iii)). -/
theorem IsInverseOn.of_comp_eq {A X : E →L[𝕜] E} (hAX : A ∘L X = R) (hXA : X ∘L A = R)
    (hX : X = R ∘L X ∘L R) (hV : Set.MapsTo X V V) : IsInverseOn R V A X :=
  ⟨hX, hV, fun μ _ ↦ congr($hXA μ), fun μ _ ↦ congr($hAX μ)⟩

/-- **An inverse in the operator form is an inverse on `V`**, with `X = R X R` in the form
`X R = X`, `R X = X` (the form of upstream's `WalkFamilies.UnitLatticeVStatementT`(b)). -/
theorem IsInverseOn.of_comp_eq' {A X : E →L[𝕜] E} (hAX : A ∘L X = R) (hXA : X ∘L A = R)
    (hXR : X ∘L R = X) (hRX : R ∘L X = X) (hV : Set.MapsTo X V V) : IsInverseOn R V A X :=
  .of_comp_eq hAX hXA (by rw [hXR, hRX]) hV

namespace IsInverseOn

variable {A X X' : E →L[𝕜] E}

/-- The outputs of an inverse on the range of an idempotent `R` lie in the range: `R X = X`. -/
theorem comp_left (hR : IsIdempotentElem R) (h : IsInverseOn R V A X) : R ∘L X = X := by
  have hR' : ∀ μ, R (R μ) = R μ := fun μ ↦ congr($hR μ)
  ext μ
  rw [comp_apply, h.eq_compress]
  simp only [comp_apply, hR']

/-- An inverse on the range of an idempotent `R` reads its inputs through `R`: `X R = X`. -/
theorem comp_right (hR : IsIdempotentElem R) (h : IsInverseOn R V A X) : X ∘L R = X := by
  have hR' : ∀ μ, R (R μ) = R μ := fun μ ↦ congr($hR μ)
  ext μ
  rw [comp_apply, h.eq_compress]
  simp only [comp_apply, hR']

/-- **Uniqueness of the inverse on `V`**: for an idempotent `R`, two inverses of `A` on `V` agree
on `V`. -/
theorem eqOn (hR : IsIdempotentElem R) (h : IsInverseOn R V A X) (h' : IsInverseOn R V A X') :
    Set.EqOn X X' V := fun μ hμ ↦ by
  calc X μ = X (R μ) := by rw [← comp_apply, h.comp_right hR]
    _ = X (A (X' μ)) := by rw [h'.right_inv μ hμ]
    _ = R (X' μ) := h.left_inv _ (h'.mapsTo hμ)
    _ = X' μ := by rw [← comp_apply, h'.comp_left hR]

/-- **`X` and `A` are inverse maps** of the elements of `V` fixed by `R` (`Set.InvOn`). -/
theorem invOn (h : IsInverseOn R V A X) :
    Set.InvOn X A (V ∩ fixedPoints R) (V ∩ fixedPoints R) :=
  ⟨fun μ hμ ↦ by rw [h.left_inv μ hμ.1, hμ.2], fun μ hμ ↦ by rw [h.right_inv μ hμ.1, hμ.2]⟩

end IsInverseOn

/-! ### Symmetric positive definite operators, inverse square roots and logarithms -/

variable (R)

/-- **`A` is symmetric and positive definite on the real elements of the range of `R`** for the
form `B` (Core, `lem:square-root-walks`, `lem:logarithm-walks`: "symmetric and positive definite
on the functions with values in `𝔤`"): `A` maps `W ∩ fixedPoints R` to itself, and there
`B μ (A ν) = B (A μ) ν` and `0 < re B μ (A μ)` for `μ ≠ 0`. -/
structure IsSymmPosDefOn (A : E →L[𝕜] E) : Prop where
  /-- `A` maps the real elements of the range of `R` to such elements. -/
  mapsTo : Set.MapsTo A (W ∩ fixedPoints R) (W ∩ fixedPoints R)
  /-- `A` is symmetric on them. -/
  symm : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ (A ν) = B (A μ) ν
  /-- `A` is positive definite on them. -/
  pos : ∀ μ ∈ W ∩ fixedPoints R, μ ≠ 0 → 0 < RCLike.re (B μ (A μ))

/-- **`X` is `A^{-1/2}` on the real elements of the range of `R`** (Core,
`lem:square-root-walks`): `X = R X R`, `X` is symmetric and positive definite on
`W ∩ fixedPoints R`, and `X X A = 1` there.  For `A` mapping `W ∩ fixedPoints R` to itself, these
conditions determine `X` there (`IsInvSqrtOn.eqOn`, in finite dimension); the first one determines
it off the range of `R`, and linearity on the complex span of `W ∩ fixedPoints R`. -/
structure IsInvSqrtOn (A X : E →L[𝕜] E) : Prop where
  /-- `X = R X R`. -/
  eq_compress : X = R ∘L X ∘L R
  /-- `X` is symmetric and positive definite on the real elements of the range of `R`. -/
  isSymmPosDefOn : IsSymmPosDefOn R W B X
  /-- `X X A = 1` on the real elements of the range of `R`. -/
  sq_comp_apply : ∀ μ ∈ W ∩ fixedPoints R, X (X (A μ)) = μ

/-- **`X` is `log A` on the real elements of the range of `R`** (Core, `lem:logarithm-walks`, with
`A = Γ_S/γ_r`): `X = R X R`, `X` maps `W ∩ fixedPoints R` to itself and is symmetric there, and
`exp X = A` there.  These conditions determine `X` on `W ∩ fixedPoints R` (`IsLogOn.eqOn`, in
finite dimension); the first one determines it off the range of `R`, and linearity on the complex
span of `W ∩ fixedPoints R`. -/
structure IsLogOn (A X : E →L[𝕜] E) : Prop where
  /-- `X = R X R`. -/
  eq_compress : X = R ∘L X ∘L R
  /-- `X` maps the real elements of the range of `R` to such elements. -/
  mapsTo : Set.MapsTo X (W ∩ fixedPoints R) (W ∩ fixedPoints R)
  /-- `X` is symmetric on them. -/
  symm : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ (X ν) = B (X μ) ν
  /-- `exp X = A` on them. -/
  exp_apply : ∀ μ ∈ W ∩ fixedPoints R, NormedSpace.exp X μ = A μ

variable {R W B}

/-! ### Uniqueness of the inverse square root and of the logarithm -/

variable (R) in
/-- The elements of `W` fixed by `R` are closed under real linear combinations if `W` is. -/
theorem smul_add_smul_mem_inter_fixedPoints
    (hW : ∀ μ ∈ W, ∀ ν ∈ W, ∀ a b : ℝ, (a : 𝕜) • μ + (b : 𝕜) • ν ∈ W) :
    ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, ∀ a b : ℝ,
      (a : 𝕜) • μ + (b : 𝕜) • ν ∈ W ∩ fixedPoints R := fun μ hμ ν hν a b ↦
  ⟨hW μ hμ.1 ν hν.1 a b, by
    rw [Function.mem_fixedPoints, Function.IsFixedPt, map_add, map_smul, map_smul, hμ.2.eq,
      hν.2.eq]⟩

namespace IsSymmPosDefOn

variable {A : E →L[𝕜] E}

/-- **The real eigenvalues of a positive definite operator are positive**, on the eigenvectors in
`W ∩ fixedPoints R`, for a form whose real part is positive there. -/
theorem pos_of_apply_eq_smul (hA : IsSymmPosDefOn R W B A)
    (hBpos : ∀ μ ∈ W ∩ fixedPoints R, μ ≠ 0 → 0 < RCLike.re (B μ μ)) {μ : E}
    (hμ : μ ∈ W ∩ fixedPoints R) (hμ0 : μ ≠ 0) {a : ℝ} (haμ : A μ = (a : 𝕜) • μ) : 0 < a := by
  have h := hA.pos μ hμ hμ0
  rw [haμ, map_smul, smul_eq_mul, RCLike.re_ofReal_mul] at h
  exact (pos_iff_pos_of_mul_pos h).2 (hBpos μ hμ hμ0)

/-- **A positive definite operator is injective** on `W ∩ fixedPoints R`, if `W` is closed under
real linear combinations. -/
theorem injOn (hA : IsSymmPosDefOn R W B A)
    (hW : ∀ μ ∈ W, ∀ ν ∈ W, ∀ a b : ℝ, (a : 𝕜) • μ + (b : 𝕜) • ν ∈ W) :
    Set.InjOn A (W ∩ fixedPoints R) := fun μ hμ ν hν hμν ↦ by
  have hmem := smul_add_smul_mem_inter_fixedPoints R hW μ hμ ν hν 1 (-1)
  simp only [RCLike.ofReal_one, one_smul, RCLike.ofReal_neg, neg_smul, ← sub_eq_add_neg] at hmem
  by_contra hne
  have h := hA.pos _ hmem (sub_ne_zero.2 hne)
  rw [map_sub A, hμν, sub_self, map_zero, map_zero] at h
  exact h.false

end IsSymmPosDefOn

/-- **Two operators which are symmetric on a real part `V` of the space are equal there if their
eigenvectors in `V` for distinct real eigenvalues are orthogonal**: in finite dimension, for a set
`V` closed under real linear combinations on which the real part of `B` is a symmetric positive
definite form.  The real subspace `V` with this form is a Euclidean space, on which the restrictions
of `X` and `X'` are symmetric (`LinearMap.IsSelfAdjoint.eq_of_forall_apply_eq_zero`).  Only the
real parts of the symmetry conditions are used.  This is how
the functions of a symmetric operator (its inverse square root, its logarithm) are shown to be
unique. -/
theorem eqOn_of_forall_re_apply_eq_zero [FiniteDimensional 𝕜 E] {V : Set E}
    (hV : ∀ μ ∈ V, ∀ ν ∈ V, ∀ a b : ℝ, (a : 𝕜) • μ + (b : 𝕜) • ν ∈ V)
    (hBsymm : ∀ μ ∈ V, ∀ ν ∈ V, RCLike.re (B μ ν) = RCLike.re (B ν μ))
    (hBpos : ∀ μ ∈ V, μ ≠ 0 → 0 < RCLike.re (B μ μ)) {X X' : E →L[𝕜] E}
    (hX : Set.MapsTo X V V) (hX' : Set.MapsTo X' V V)
    (hXB : ∀ μ ∈ V, ∀ ν ∈ V, RCLike.re (B μ (X ν)) = RCLike.re (B (X μ) ν))
    (hX'B : ∀ μ ∈ V, ∀ ν ∈ V, RCLike.re (B μ (X' ν)) = RCLike.re (B (X' μ) ν))
    (h : ∀ a b : ℝ, a ≠ b → ∀ μ ∈ V, X μ = (a : 𝕜) • μ → ∀ ν ∈ V, X' ν = (b : 𝕜) • ν →
      RCLike.re (B μ ν) = 0) :
    Set.EqOn X X' V := by
  intro μ hμ
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have hsmul (r : ℝ) (x : E) : r • x = (r : 𝕜) • x := rfl
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : FiniteDimensional ℝ E := .trans ℝ 𝕜 E
  let p : Submodule ℝ E :=
    { carrier := V
      add_mem' := fun {x y} hx hy ↦ by simpa using hV x hx y hy 1 1
      zero_mem' := by simpa using hV μ hμ μ hμ 0 0
      smul_mem' := fun r x hx ↦ by rw [hsmul]; simpa using hV x hx x hx r 0 }
  -- the real part of `B` on `V`, a real bilinear form
  let b : LinearMap.BilinForm ℝ p := LinearMap.mk₂ ℝ (fun x y ↦ RCLike.re (B x y))
    (fun x y z ↦ by simp)
    (fun r x y ↦ by simp only [Submodule.coe_smul, hsmul]; simp [RCLike.smul_re])
    (fun x y z ↦ by simp)
    (fun r x y ↦ by simp only [Submodule.coe_smul, hsmul]; simp [RCLike.smul_re])
  let T : p →ₗ[ℝ] p := ((X : E →ₗ[𝕜] E).restrictScalars ℝ).restrict fun x hx ↦ hX hx
  let S : p →ₗ[ℝ] p := ((X' : E →ₗ[𝕜] E).restrictScalars ℝ).restrict fun x hx ↦ hX' hx
  have hTS : T = S := by
    refine LinearMap.IsSelfAdjoint.eq_of_forall_apply_eq_zero (b := b)
      ⟨fun x y ↦ ?_⟩ (fun x hx ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_) fun a c hac x hx y hy ↦ ?_
    · exact hBsymm x x.2 y y.2
    · exact hBpos x x.2 fun h0 ↦ hx (Subtype.ext h0)
    · exact (hXB x x.2 y y.2).symm
    · exact (hX'B x x.2 y y.2).symm
    · exact h a c hac x x.2 congr($hx) y y.2 congr($hy)
  exact congr(($hTS ⟨μ, hμ⟩ : E))

/-- **Uniqueness of the inverse square root**: in finite dimension, if `W` is closed under real
linear combinations and the real part of `B` is a symmetric positive definite form on
`W ∩ fixedPoints R`, two inverse square roots of an operator which maps `W ∩ fixedPoints R` to
itself agree there: the positive square root of the inverse of `A` on the Euclidean space
`W ∩ fixedPoints R` is unique.  The proof checks the criterion of
`eqOn_of_forall_re_apply_eq_zero`: for eigenvectors `X μ = a μ` and `X' ν = c ν` (`a, c > 0` by
positivity), `X'² A ν = ν` and the injectivity of `X'` give `A ν = c⁻² ν`, hence `X² ν = c² ν`;
since `X²` is symmetric and `X² μ = a² μ`, the vectors `μ, ν` are orthogonal for `a ≠ c`. -/
theorem IsInvSqrtOn.eqOn [FiniteDimensional 𝕜 E]
    (hW : ∀ μ ∈ W, ∀ ν ∈ W, ∀ a b : ℝ, (a : 𝕜) • μ + (b : 𝕜) • ν ∈ W)
    (hBsymm : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ ν = B ν μ)
    (hBpos : ∀ μ ∈ W ∩ fixedPoints R, μ ≠ 0 → 0 < RCLike.re (B μ μ)) {A X X' : E →L[𝕜] E}
    (hA : Set.MapsTo A (W ∩ fixedPoints R) (W ∩ fixedPoints R)) (h : IsInvSqrtOn R W B A X)
    (h' : IsInvSqrtOn R W B A X') :
    Set.EqOn X X' (W ∩ fixedPoints R) := by
  have hV := smul_add_smul_mem_inter_fixedPoints R hW
  have hX := h.isSymmPosDefOn
  have hX' := h'.isSymmPosDefOn
  refine eqOn_of_forall_re_apply_eq_zero hV (fun μ hμ ν hν ↦ congrArg _ (hBsymm μ hμ ν hν)) hBpos
    hX.mapsTo hX'.mapsTo (fun μ hμ ν hν ↦ congrArg _ (hX.symm μ hμ ν hν))
    (fun μ hμ ν hν ↦ congrArg _ (hX'.symm μ hμ ν hν)) fun a c hac μ hμ haμ ν hν hcν ↦ ?_
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp
  have ha := hX.pos_of_apply_eq_smul hBpos hμ hμ0 haμ
  have hc := hX'.pos_of_apply_eq_smul hBpos hν hν0 hcν
  have hc0 : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hc.ne'
  -- `A ν = c⁻² ν`: both are sent to `ν` by `X'²`, which is injective on `W ∩ fixedPoints R`
  have hζ : (((c ^ 2)⁻¹ : ℝ) : 𝕜) • ν ∈ W ∩ fixedPoints R := by
    have := hV ν hν ν hν (c ^ 2)⁻¹ 0
    rwa [RCLike.ofReal_zero, zero_smul, add_zero] at this
  have hX'ζ : X' (X' ((((c ^ 2)⁻¹ : ℝ) : 𝕜) • ν)) = ν := by
    simp only [map_smul, hcν, smul_smul]
    convert one_smul 𝕜 ν
    push_cast
    field_simp
  have hAν : A ν = (((c ^ 2)⁻¹ : ℝ) : 𝕜) • ν :=
    hX'.injOn hW (hA hν) hζ <| hX'.injOn hW (hX'.mapsTo (hA hν)) (hX'.mapsTo hζ) <| by
      rw [h'.sq_comp_apply ν hν, hX'ζ]
  have hXν : X (X ν) = (c : 𝕜) ^ 2 • ν := by
    have hν_eq : ν = (c : 𝕜) ^ 2 • A ν := by
      rw [hAν, smul_smul]
      convert (one_smul 𝕜 ν).symm
      push_cast
      field_simp
    conv_lhs => rw [hν_eq]
    rw [map_smul, map_smul, h.sq_comp_apply ν hν]
  have hXμ : X (X μ) = (a : 𝕜) ^ 2 • μ := by rw [haμ, map_smul, haμ, smul_smul, sq]
  have hac' : (a : 𝕜) ^ 2 ≠ (c : 𝕜) ^ 2 := by
    rw [← RCLike.ofReal_pow, ← RCLike.ofReal_pow, Ne, RCLike.ofReal_inj]
    exact fun h2 ↦ hac ((sq_eq_sq₀ ha.le hc.le).1 h2)
  rw [B.apply_eq_zero_of_apply_eq_smul (P := fun x ↦ X (X x))
    (by rw [hX.symm μ hμ _ (hX.mapsTo hν), hX.symm _ (hX.mapsTo hμ) ν hν]) hXμ hXν hac', map_zero]

/-- **Uniqueness of the logarithm**: in finite dimension, if `W` is closed under real linear
combinations and the real part of `B` is a symmetric positive definite form on
`W ∩ fixedPoints R`, two logarithms of `A` there agree there: the exponential is injective on the
symmetric operators of the Euclidean space `W ∩ fixedPoints R`.  The proof checks the criterion of
`eqOn_of_forall_re_apply_eq_zero`: for eigenvectors `X μ = a μ` and `X' ν = c ν`,
`exp X μ = eᵃ μ` and `exp X ν = A ν = exp X' ν = eᶜ ν`; since `exp X` is symmetric there, the
vectors `μ, ν` are orthogonal for `a ≠ c`. -/
theorem IsLogOn.eqOn [FiniteDimensional 𝕜 E]
    (hW : ∀ μ ∈ W, ∀ ν ∈ W, ∀ a b : ℝ, (a : 𝕜) • μ + (b : 𝕜) • ν ∈ W)
    (hBsymm : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ ν = B ν μ)
    (hBpos : ∀ μ ∈ W ∩ fixedPoints R, μ ≠ 0 → 0 < RCLike.re (B μ μ)) {A X X' : E →L[𝕜] E}
    (h : IsLogOn R W B A X) (h' : IsLogOn R W B A X') :
    Set.EqOn X X' (W ∩ fixedPoints R) := by
  refine eqOn_of_forall_re_apply_eq_zero (smul_add_smul_mem_inter_fixedPoints R hW)
    (fun μ hμ ν hν ↦ congrArg _ (hBsymm μ hμ ν hν)) hBpos h.mapsTo h'.mapsTo
    (fun μ hμ ν hν ↦ congrArg _ (h.symm μ hμ ν hν))
    (fun μ hμ ν hν ↦ congrArg _ (h'.symm μ hμ ν hν)) fun a c hac μ hμ haμ ν hν hcν ↦ ?_
  have := FiniteDimensional.completeSpace 𝕜 E
  have hν' : NormedSpace.exp X ν = ((Real.exp c : ℝ) : 𝕜) • ν := by
    rw [h.exp_apply ν hν, ← h'.exp_apply ν hν, exp_apply_of_apply_eq_smul hcν, RCLike.ofReal_exp]
  rw [B.apply_eq_zero_of_apply_eq_smul
    (LinearMap.BilinForm.apply_exp_apply_eq_of_mapsTo h.mapsTo h.symm μ hμ ν hν)
    (by rw [exp_apply_of_apply_eq_smul haμ, RCLike.ofReal_exp]) hν'
    (RCLike.ofReal_injective.ne (Real.exp_injective.ne hac)), map_zero]

end ContinuousLinearMap
