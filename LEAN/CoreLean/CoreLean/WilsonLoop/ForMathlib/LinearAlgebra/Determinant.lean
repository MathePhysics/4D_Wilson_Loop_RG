module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Block-triangular determinants, descent along a surjection, and Sylvester's identity

For a linear map `T` of a product `M₁ × M₂` of finite free modules whose block `M₂ → M₁` (or
`M₁ → M₂`) vanishes, `det T` is the product of the determinants of the diagonal blocks
`M₁ → M₁` and `M₂ → M₂` (`LinearMap.det_eq_mul_of_fst_comp_comp_inr_eq_zero`,
`LinearMap.det_eq_mul_of_snd_comp_comp_inl_eq_zero`); in particular, if `T` is the identity on
one factor modulo the other, `det T` is the determinant of its block on the other factor
(`LinearMap.det_eq_of_fst_comp_eq_fst`, `LinearMap.det_eq_of_snd_comp_eq_snd`).  These are
`Matrix.det_fromBlocks_zero₁₂` and `Matrix.det_fromBlocks_zero₂₁` for linear maps.

The same holds without a product: if a linear map `e` of `E` descends along a surjection
`q : E → F` to a map `f` of `F` (`q e = f q`), `det e` is the product of the determinants of `e`
on `ker q` and of `f` (`LinearMap.det_eq_det_mul_det_of_surjective`), Mathlib's
`LinearMap.det_eq_det_mul_det` with the quotient `E ⧸ ker q` identified with `F` by `q`.

## Main statements

* `LinearMap.toMatrix_prod_eq_fromBlocks`: the matrix of a linear map `M₁ × M₂ → M₁' × M₂'` in
  product bases is the block matrix of its four blocks.
* `LinearMap.det_eq_mul_of_fst_comp_comp_inr_eq_zero`,
  `LinearMap.det_eq_mul_of_snd_comp_comp_inl_eq_zero`: the determinant of a block-triangular map.
* `LinearMap.det_eq_of_fst_comp_eq_fst`, `LinearMap.det_eq_of_snd_comp_eq_snd`.
* `LinearMap.det_eq_det_mul_det_of_surjective`: the determinant of a map which descends along a
  surjection.
* `LinearMap.det_ofIsCompl`: `det (f ⊕ g) = det f * det g` for a module `M = p ⊕ q`.
* `LinearMap.det_eq_of_semiconj`: `det B' = det B` when a linear equivalence carries `B` to `B'`.
* `LinearMap.det_one_add_comp_comm`, `LinearMap.det_one_sub_comp_comm`: Sylvester's identity
  `det (1 + f g) = det (1 + g f)` for `f : M → N`, `g : N → M`.

## Implementation notes

`LinearMap.toMatrix_prod_eq_fromBlocks` is in current Mathlib (`Mathlib/LinearAlgebra/Matrix/
ToLin.lean`) with this statement, but not in the version pinned here; it is to be removed at the
next bump.  The determinant lemmas are Mathlib candidates for
`Mathlib/LinearAlgebra/Matrix/Block.lean`, and `det_eq_det_mul_det_of_surjective` for
`Mathlib/LinearAlgebra/Determinant.lean`, next to `LinearMap.det_eq_det_mul_det`.
-/

@[expose] public section

open Module

-- TODO: in Mathlib, remove at bump
/-- **The matrix of a linear map of products in product bases** is the block matrix of its four
blocks `fst ∘ φ ∘ inl`, `fst ∘ φ ∘ inr`, `snd ∘ φ ∘ inl` and `snd ∘ φ ∘ inr`. -/
theorem LinearMap.toMatrix_prod_eq_fromBlocks {R : Type*} [CommSemiring R] {m n : Type*}
    [Fintype n] [DecidableEq n] {M₁ M₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [Module R M₁] [Module R M₂] (v₁ : Basis n R M₁) (v₂ : Basis m R M₂) [Fintype m]
    {m' n' M₁' M₂' : Type*} [Finite n'] [Finite m'] [AddCommMonoid M₁'] [AddCommMonoid M₂']
    [Module R M₁'] [Module R M₂'] (v₁' : Basis n' R M₁') (v₂' : Basis m' R M₂') [DecidableEq m]
    (φ : M₁ × M₂ →ₗ[R] M₁' × M₂') :
    toMatrix (v₁.prod v₂) (v₁'.prod v₂') φ =
      Matrix.fromBlocks (toMatrix v₁ v₁' (fst R M₁' M₂' ∘ₗ φ ∘ₗ inl R M₁ M₂))
        (toMatrix v₂ v₁' (fst R M₁' M₂' ∘ₗ φ ∘ₗ inr R M₁ M₂))
        (toMatrix v₁ v₂' (snd R M₁' M₂' ∘ₗ φ ∘ₗ inl R M₁ M₂))
        (toMatrix v₂ v₂' (snd R M₁' M₂' ∘ₗ φ ∘ₗ inr R M₁ M₂)) := by
  ext (i | i) (j | j) <;> simp [toMatrix_apply]

namespace LinearMap

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [Module.Free R M₁] [Module.Finite R M₁] [Module.Free R M₂] [Module.Finite R M₂]

/-- The determinant of a linear map of `M₁ × M₂` is that of its block matrix in the product of
chosen bases. -/
private theorem det_eq_det_fromBlocks (T : Module.End R (M₁ × M₂)) :
    LinearMap.det T = (Matrix.fromBlocks
      (toMatrix (Free.chooseBasis R M₁) (Free.chooseBasis R M₁) (fst R M₁ M₂ ∘ₗ T ∘ₗ inl R M₁ M₂))
      (toMatrix (Free.chooseBasis R M₂) (Free.chooseBasis R M₁) (fst R M₁ M₂ ∘ₗ T ∘ₗ inr R M₁ M₂))
      (toMatrix (Free.chooseBasis R M₁) (Free.chooseBasis R M₂) (snd R M₁ M₂ ∘ₗ T ∘ₗ inl R M₁ M₂))
      (toMatrix (Free.chooseBasis R M₂) (Free.chooseBasis R M₂)
        (snd R M₁ M₂ ∘ₗ T ∘ₗ inr R M₁ M₂))).det := by
  classical
  rw [← det_toMatrix ((Free.chooseBasis R M₁).prod (Free.chooseBasis R M₂)),
    toMatrix_prod_eq_fromBlocks]

/-- **The determinant of a block-triangular map**: if the block `M₂ → M₁` of a linear map `T` of
`M₁ × M₂` vanishes, `det T` is the product of the determinants of its diagonal blocks.  For a map
which preserves a submodule, or descends along a surjection, without a product decomposition, see
`LinearMap.det_eq_det_mul_det_of_surjective`. -/
theorem det_eq_mul_of_fst_comp_comp_inr_eq_zero (T : Module.End R (M₁ × M₂))
    (hT : fst R M₁ M₂ ∘ₗ T ∘ₗ inr R M₁ M₂ = 0) :
    LinearMap.det T = LinearMap.det (fst R M₁ M₂ ∘ₗ T ∘ₗ inl R M₁ M₂) *
      LinearMap.det (snd R M₁ M₂ ∘ₗ T ∘ₗ inr R M₁ M₂) := by
  classical
  rw [det_eq_det_fromBlocks, hT, map_zero, Matrix.det_fromBlocks_zero₁₂, det_toMatrix,
    det_toMatrix]

/-- **The determinant of a block-triangular map**: if the block `M₁ → M₂` of a linear map `T` of
`M₁ × M₂` vanishes, `det T` is the product of the determinants of its diagonal blocks. -/
theorem det_eq_mul_of_snd_comp_comp_inl_eq_zero (T : Module.End R (M₁ × M₂))
    (hT : snd R M₁ M₂ ∘ₗ T ∘ₗ inl R M₁ M₂ = 0) :
    LinearMap.det T = LinearMap.det (fst R M₁ M₂ ∘ₗ T ∘ₗ inl R M₁ M₂) *
      LinearMap.det (snd R M₁ M₂ ∘ₗ T ∘ₗ inr R M₁ M₂) := by
  classical
  rw [det_eq_det_fromBlocks, hT, map_zero, Matrix.det_fromBlocks_zero₂₁, det_toMatrix,
    det_toMatrix]

/-- **The determinant of a map which is the identity on the first factor modulo the second**: if
`fst ∘ T = fst`, `det T` is the determinant of the block `snd ∘ T ∘ inr` of `T` on `M₂`. -/
theorem det_eq_of_fst_comp_eq_fst (T : Module.End R (M₁ × M₂))
    (hT : fst R M₁ M₂ ∘ₗ T = fst R M₁ M₂) :
    LinearMap.det T = LinearMap.det (snd R M₁ M₂ ∘ₗ T ∘ₗ inr R M₁ M₂) := by
  rw [det_eq_mul_of_fst_comp_comp_inr_eq_zero T (by rw [← comp_assoc, hT, fst_comp_inr]),
    ← comp_assoc, hT, fst_comp_inl, det_id, one_mul]

/-- **The determinant of a map which is the identity on the second factor modulo the first**: if
`snd ∘ T = snd`, `det T` is the determinant of the block `fst ∘ T ∘ inl` of `T` on `M₁`. -/
theorem det_eq_of_snd_comp_eq_snd (T : Module.End R (M₁ × M₂))
    (hT : snd R M₁ M₂ ∘ₗ T = snd R M₁ M₂) :
    LinearMap.det T = LinearMap.det (fst R M₁ M₂ ∘ₗ T ∘ₗ inl R M₁ M₂) := by
  rw [det_eq_mul_of_snd_comp_comp_inl_eq_zero T (by rw [← comp_assoc, hT, snd_comp_inl]),
    ← comp_assoc (inr R M₁ M₂), hT, snd_comp_inr, det_id, mul_one]

section IsCompl

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {p q : Submodule R M}
  [Module.Free R p] [Module.Finite R p] [Module.Free R q] [Module.Finite R q]

/-- **The determinant of a map given on two complementary submodules**: if `M = p ⊕ q`, the map
which is `f` on `p` and `g` on `q` (`LinearMap.ofIsCompl`) has the determinant `det f * det g`.  For
a given map which preserves `p` and `q` this is Mathlib's
`LinearMap.det_eq_det_restrict_mul_of_isCompl`. -/
theorem det_ofIsCompl (h : IsCompl p q) (f : p →ₗ[R] p) (g : q →ₗ[R] q) :
    LinearMap.det (ofIsCompl h (p.subtype ∘ₗ f) (q.subtype ∘ₗ g)) =
      LinearMap.det f * LinearMap.det g := by
  set e := Submodule.prodEquivOfIsCompl p q h
  have : ofIsCompl h (p.subtype ∘ₗ f) (q.subtype ∘ₗ g) =
      (e : p × q →ₗ[R] M) ∘ₗ f.prodMap g ∘ₗ (e.symm : M →ₗ[R] p × q) :=
    ofIsCompl_eq h (fun u ↦ by simp [e]) (fun u ↦ by simp [e])
  rw [this, det_conj, det_prodMap]

end IsCompl

section Surjective

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E] [Module.Finite R E]
  [AddCommGroup F] [Module R F] [Module.Free R F]

/-- **The determinant of a map which descends along a surjection**: if `q : E → F` is onto,
`q ∘ e = f ∘ q`, and `e'` is the restriction of `e` to `ker q`, then `det e = det e' * det f`.
It is `LinearMap.det_eq_det_mul_det` with the quotient `E ⧸ ker q` identified with `F` by `q`;
for a product `E = M₁ × M₂` and `q` the second projection it is
`LinearMap.det_eq_mul_of_fst_comp_comp_inr_eq_zero`.  The kernel is finite, a direct summand of
`E` since `F` is free. -/
theorem det_eq_det_mul_det_of_surjective {q : E →ₗ[R] F} [Module.Free R (ker q)]
    (hq : Function.Surjective q) {e : E →ₗ[R] E} {e' : ker q →ₗ[R] ker q} {f : F →ₗ[R] F}
    (he : (ker q).subtype ∘ₗ e' = e ∘ₗ (ker q).subtype) (hf : q ∘ₗ e = f ∘ₗ q) :
    LinearMap.det e = LinearMap.det e' * LinearMap.det f := by
  let φ := q.quotKerEquivOfSurjective hq
  have : Module.Free R (E ⧸ ker q) := Module.Free.of_equiv φ.symm
  -- `ker q` is the image of the projection `1 - s q`, `s` a section of `q`
  have : Module.Finite R (ker q) := by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
    have hπ (x : E) : x - s (q x) ∈ ker q := by
      simp [mem_ker, show q (s (q x)) = q x from LinearMap.congr_fun hs (q x)]
    refine Module.Finite.of_surjective (M := E) ((LinearMap.id - s ∘ₗ q).codRestrict (ker q) hπ)
      fun k ↦ ⟨k, Subtype.ext ?_⟩
    simp [mem_ker.1 k.2]
  have hle : ker q ≤ (ker q).comap e := fun x hx ↦ by
    have := LinearMap.congr_fun he ⟨x, hx⟩
    simp only [comp_apply, Submodule.subtype_apply] at this
    rw [Submodule.mem_comap, ← this]
    exact (e' ⟨x, hx⟩).2
  have he' : e' = e.restrict hle := by
    ext x
    simpa using LinearMap.congr_fun he x
  have hf' : (ker q).mapQ (ker q) e hle =
      (φ.symm : F →ₗ[R] E ⧸ ker q) ∘ₗ f ∘ₗ (φ.symm.symm : E ⧸ ker q →ₗ[R] F) := by
    ext x
    have hx : φ (Submodule.Quotient.mk (e x)) = f (φ (Submodule.Quotient.mk x)) := by
      simp only [φ, quotKerEquivOfSurjective_apply_mk]
      exact LinearMap.congr_fun hf x
    simp [← hx]
  rw [det_eq_det_mul_det (ker q) e hle, he', hf', det_conj]

end Surjective

section Semiconj

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

/-- **A linear equivalence which carries `B` to `B'` preserves the determinant**: if
`e ∘ B = B' ∘ e`, then `det B' = det B`.  It is `LinearMap.det_conj` with the hypothesis stated
pointwise. -/
theorem det_eq_of_semiconj {B : M →ₗ[R] M} {B' : M' →ₗ[R] M'} (e : M ≃ₗ[R] M')
    (h : Function.Semiconj e B B') : LinearMap.det B' = LinearMap.det B := by
  rw [← LinearMap.det_conj B e]
  congr 1
  ext y
  simpa using (h (e.symm y)).symm

end Semiconj

section Sylvester

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- **Sylvester's determinant identity** for linear maps: for `f : M → N` and `g : N → M` between
finite free modules, `det (1 + f g) = det (1 + g f)` (`Matrix.det_one_add_mul_comm`). -/
theorem det_one_add_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    LinearMap.det (1 + f ∘ₗ g) = LinearMap.det (1 + g ∘ₗ f) := by
  classical
  let bM := Free.chooseBasis R M
  let bN := Free.chooseBasis R N
  rw [← det_toMatrix bN, ← det_toMatrix bM, map_add, map_add, toMatrix_one, toMatrix_one,
    toMatrix_comp bN bM bN, toMatrix_comp bM bN bM, Matrix.det_one_add_mul_comm]

/-- **Sylvester's determinant identity** with a minus sign: `det (1 - f g) = det (1 - g f)`
(`Matrix.det_one_sub_mul_comm`); upstream's `RetainedUnit.det_one_sub_comp_comm` is the real
finite-dimensional case. -/
theorem det_one_sub_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    LinearMap.det (1 - f ∘ₗ g) = LinearMap.det (1 - g ∘ₗ f) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_comp, det_one_add_comp_comm, comp_neg]

end Sylvester

end LinearMap
