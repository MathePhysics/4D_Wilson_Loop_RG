module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.OrthonormalEigenbasisOn
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Exponential
public import Mathlib.Combinatorics.Derangements.Basic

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
* `ContinuousLinearMap.IsRealFormOn R W B`: `W` is closed under real linear combinations and the
  real part of `B` is a scalar product on `W ∩ fixedPoints R`.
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
  Both are proved from `ContinuousLinearMap.eqOn_of_forall_re_apply_eq_zero`
  (`OrthonormalEigenbasisOn.lean`).
* `ContinuousLinearMap.IsSymmPosDefOn.pos_of_apply_eq_smul`,
  `ContinuousLinearMap.IsSymmPosDefOn.injOn`: a positive definite operator has positive real
  eigenvalues and is injective.
* `ContinuousLinearMap.IsSymmPosDefOn.exists_isOrthonormalEigenbasisOn`: in finite dimension it
  has an eigenbasis of `W ∩ fixedPoints R` orthonormal for `re B`, with positive eigenvalues; and
  `ContinuousLinearMap.IsOrthonormalEigenbasisOn.isSymmPosDefOn`: its functions which are positive
  on the eigenvalues are symmetric and positive definite.
* `ContinuousLinearMap.IsInverseOn.apply_eq_inv_smul`,
  `ContinuousLinearMap.IsInverseOn.apply_eq_inv_add_smul`: an inverse acts on an eigenvector by
  the inverse eigenvalue; a resolvent `(x + A)⁻¹` by `(x + t)⁻¹`.

## Implementation notes

The sets `V` and `W` are sets, not submodules: the real elements `W` form a real subspace of a
complex space, which as a `Submodule ℝ E` would carry a second `ℝ`-module structure on the
spaces of matrices.  The uniqueness statements take the closure of `W` under real linear
combinations (`Set.IsRealSpanClosed`) as a hypothesis, with the conditions on `B`
(`IsRealFormOn`).

"Compressed" here means `X = R X R` for a projection `R` of `E`; it is not
`LinearMap.compress A K = ι_K^* A ι_K` (`ForMathlib/Analysis/InnerProductSpace/Compression.lean`),
the operator induced on a closed subspace, although the two agree under the identification of the
range of an orthogonal `R` with `K`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `thm:unit-lattice`(v),
  `lem:unit-second-entry`(iii), `lem:square-root-walks`, `lem:logarithm-walks`.
-/

@[expose] public section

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

/-- **An inverse on `V` acts on the eigenvectors in `V` fixed by `R` by the inverse eigenvalue**:
`A μ = c • μ` with `c ≠ 0` gives `X μ = c⁻¹ • μ`.  For the resolvents `X(x)` of `A` (inverses of
`x R + A`), an eigenvector of `A` for `t` is one of `X(x)` for `(x + t)⁻¹`. -/
theorem apply_eq_inv_smul (h : IsInverseOn R V A X) {μ : E} (hμ : μ ∈ V ∩ fixedPoints R) {c : 𝕜}
    (hAμ : A μ = c • μ) (hc : c ≠ 0) : X μ = c⁻¹ • μ := by
  rw [eq_inv_smul_iff₀ hc, ← map_smul, ← hAμ, h.left_inv μ hμ.1, hμ.2]

/-- **A resolvent on an eigenvector**: if `X` is an inverse of `x R + A` on `V` and `μ ∈ V` is
fixed by `R` with `A μ = t • μ` for real `x, t` with `x + t ≠ 0`, then `X μ = (x + t)⁻¹ • μ`. -/
theorem apply_eq_inv_add_smul {x t : ℝ} (h : IsInverseOn R V ((x : 𝕜) • R + A) X) {μ : E}
    (hμ : μ ∈ V ∩ fixedPoints R) (hAμ : A μ = (t : 𝕜) • μ) (hxt : x + t ≠ 0) :
    X μ = (((x + t)⁻¹ : ℝ) : 𝕜) • μ := by
  rw [h.apply_eq_inv_smul hμ (c := ((x + t : ℝ) : 𝕜)) ?_ (RCLike.ofReal_ne_zero.2 hxt),
    RCLike.ofReal_inv]
  rw [add_apply, smul_apply, hμ.2, hAμ, ← add_smul, RCLike.ofReal_add]

end IsInverseOn

/-! ### Symmetric positive definite operators, inverse square roots and logarithms -/

variable (R)

/-- **The real part of `B` is a scalar product on the real elements of the range of `R`** (Core,
`lem:square-root-walks`, `lem:logarithm-walks`: the pairing of the functions with values in `𝔤`):
`W` is closed under real linear combinations, and on `W ∩ fixedPoints R` the form `B` is symmetric
with a positive definite real part.  `W ∩ fixedPoints R` with `re B` is then a Euclidean space,
in which the functions of the symmetric operators (inverse square roots, logarithms) are unique
(`IsInvSqrtOn.eqOn`, `IsLogOn.eqOn`). -/
structure IsRealFormOn : Prop where
  /-- `W` is closed under real linear combinations. -/
  isRealSpanClosed : W.IsRealSpanClosed 𝕜
  /-- `B` is symmetric on `W ∩ fixedPoints R`. -/
  symm : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ ν = B ν μ
  /-- The real part of `B` is positive definite on `W ∩ fixedPoints R`. -/
  re_pos : ∀ μ ∈ W ∩ fixedPoints R, μ ≠ 0 → 0 < RCLike.re (B μ μ)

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
theorem injOn (hA : IsSymmPosDefOn R W B A) (hW : W.IsRealSpanClosed 𝕜) :
    Set.InjOn A (W ∩ fixedPoints R) := fun μ hμ ν hν hμν ↦ by
  have hmem := (hW.inter_fixedPoints R).sub_mem hμ hν
  by_contra hne
  have h := hA.pos _ hmem (sub_ne_zero.2 hne)
  rw [map_sub A, hμν, sub_self, map_zero, map_zero] at h
  exact h.false

/-- **The spectral theorem for a positive definite operator on the real elements of the range of
`R`**: in finite dimension, if the real part of `B` is a scalar product on `W ∩ fixedPoints R`
(`IsRealFormOn`), an operator symmetric and positive definite there has an eigenbasis of
`W ∩ fixedPoints R` orthonormal for `re B`, with positive eigenvalues. -/
theorem exists_isOrthonormalEigenbasisOn [FiniteDimensional 𝕜 E] (hB : IsRealFormOn R W B)
    (hA : IsSymmPosDefOn R W B A) :
    ∃ (n : ℕ) (v : Fin n → E) (t : Fin n → ℝ),
      IsOrthonormalEigenbasisOn (W ∩ fixedPoints R) B A v t ∧ ∀ i, 0 < t i := by
  obtain ⟨n, v, t, hv⟩ := ContinuousLinearMap.exists_isOrthonormalEigenbasisOn
    (hB.isRealSpanClosed.inter_fixedPoints R)
    (fun μ hμ ν hν ↦ congrArg _ (hB.symm μ hμ ν hν)) hB.re_pos hA.mapsTo
    fun μ hμ ν hν ↦ congrArg _ (hA.symm μ hμ ν hν)
  exact ⟨n, v, t, hv, fun i ↦ hA.pos_of_apply_eq_smul hB.re_pos (hv.mem i) (hv.ne_zero i)
    (hv.apply_eq i)⟩

end IsSymmPosDefOn

/-- **A function of a symmetric operator which is positive on its eigenvalues is symmetric and
positive definite**: for a form `B` whose real part is a scalar product on `W ∩ fixedPoints R`
(`IsRealFormOn`), if `v` is an eigenbasis of `A` there orthonormal for `re B`, with `A` symmetric
for `B` there, an operator `T` with `T (v i) = f (t i) • v i` for a function `f` positive on the
eigenvalues is symmetric and positive definite there. -/
theorem IsOrthonormalEigenbasisOn.isSymmPosDefOn (hB : IsRealFormOn R W B) {A T : E →L[𝕜] E}
    {ι : Type*} [Fintype ι] {v : ι → E} {t : ι → ℝ}
    (hv : IsOrthonormalEigenbasisOn (W ∩ fixedPoints R) B A v t)
    (hA : ∀ μ ∈ W ∩ fixedPoints R, ∀ ν ∈ W ∩ fixedPoints R, B μ (A ν) = B (A μ) ν) {f : ℝ → ℝ}
    (hT : ∀ i, T (v i) = (f (t i) : 𝕜) • v i) (hf : ∀ i, 0 < f (t i)) :
    IsSymmPosDefOn R W B T where
  mapsTo := hv.mapsTo_of_apply_eq_smul (hB.isRealSpanClosed.inter_fixedPoints R) hT
  symm := hv.apply_apply_eq_of_apply_eq_smul (f := fun s ↦ (f s : 𝕜)) hA hT
  pos _ hμ hμ0 := hv.re_apply_apply_pos_of_apply_eq_smul hT hf hμ hμ0

/-- **Uniqueness of the inverse square root**: in finite dimension, if `W` is closed under real
linear combinations and the real part of `B` is a symmetric positive definite form on
`W ∩ fixedPoints R` (`IsRealFormOn`), two inverse square roots of an operator which maps
`W ∩ fixedPoints R` to itself agree there: the positive square root of the inverse of `A` on the
Euclidean space `W ∩ fixedPoints R` is unique.  The proof checks the criterion of
`eqOn_of_forall_re_apply_eq_zero`: for eigenvectors `X μ = a μ` and `X' ν = c ν` (`a, c > 0` by
positivity), `X'² A ν = ν` and the injectivity of `X'` give `A ν = c⁻² ν`, hence `X² ν = c² ν`;
since `X²` is symmetric and `X² μ = a² μ`, the vectors `μ, ν` are orthogonal for `a ≠ c`. -/
theorem IsInvSqrtOn.eqOn [FiniteDimensional 𝕜 E] (hB : IsRealFormOn R W B)
    {A X X' : E →L[𝕜] E} (hA : Set.MapsTo A (W ∩ fixedPoints R) (W ∩ fixedPoints R))
    (h : IsInvSqrtOn R W B A X) (h' : IsInvSqrtOn R W B A X') :
    Set.EqOn X X' (W ∩ fixedPoints R) := by
  obtain ⟨hW, hBsymm, hBpos⟩ := hB
  have hV := hW.inter_fixedPoints R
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
    exact hV.ofReal_smul_mem hν _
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
`W ∩ fixedPoints R` (`IsRealFormOn`), two logarithms of `A` there agree there: the exponential is
injective on the symmetric operators of the Euclidean space `W ∩ fixedPoints R`.  The proof checks
the criterion of
`eqOn_of_forall_re_apply_eq_zero`: for eigenvectors `X μ = a μ` and `X' ν = c ν`,
`exp X μ = eᵃ μ` and `exp X ν = A ν = exp X' ν = eᶜ ν`; since `exp X` is symmetric there, the
vectors `μ, ν` are orthogonal for `a ≠ c`. -/
theorem IsLogOn.eqOn [FiniteDimensional 𝕜 E] (hB : IsRealFormOn R W B)
    {A X X' : E →L[𝕜] E} (h : IsLogOn R W B A X) (h' : IsLogOn R W B A X') :
    Set.EqOn X X' (W ∩ fixedPoints R) := by
  obtain ⟨hW, hBsymm, hBpos⟩ := hB
  refine eqOn_of_forall_re_apply_eq_zero (hW.inter_fixedPoints R)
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
