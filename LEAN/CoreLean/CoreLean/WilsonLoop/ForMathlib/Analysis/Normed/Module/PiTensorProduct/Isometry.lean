module

public import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiTensorProduct.Sigma

@[expose] public section

/-!
# The projective norm under reindexing and regrouping

The identifications of tensor products that only reindex or regroup the factors are isometries
for the projective seminorms: `‖reindex e x‖ = ‖x‖`, and the regrouping
`⨂_{⟨i, b⟩} M i b ≃ ⨂_i ⨂_b M i b` (`PiTensorProduct.sigmaCurry`) and, for a finite partition `𝔓`,
`⨂_{S ∈ 𝔓} ⨂_{i ∈ S} M i ≃ ⨂_i M i` (`PiTensorProduct.finpartitionEquiv`) preserve the norm.  The
factors are any seminormed spaces over a nontrivially normed field.  The projective seminorm
of Mathlib (`PiTensorProduct.projectiveSeminorm`) is the norm `eq:projective-norm` of [WL]: the
infimum of `Σ_α Π_i ‖x_{α,i}‖` over the representations `x = Σ_α ⨂ₜ_i x_{α,i}`.

The tool is the universal property of the projective seminorm
(`PiTensorProduct.norm_eval_le_projectiveSeminorm`): a linear map of the tensor product bounded
on the pure tensors by `C Π_i ‖m i‖` is bounded by `C ‖x‖`
(`PiTensorProduct.norm_apply_le_of_forall_tprod`; for a continuous linear map,
`PiTensorProduct.opNorm_le_of_forall_tprod`: `‖φ‖ ≤ C`).  This is the last step of the proof of
[WL] `lem:word-norm`: a bound on elementary tensors extends to all tensors by multilinearity and
the infimum of `eq:projective-norm`.  Applied slot by slot, a multilinear map of
tensor products bounded on the products of pure tensors is bounded by the product of the
projective norms of its arguments (`PiTensorProduct.norm_multilinearMap_le_of_tprod_tprod`).  A
Mathlib candidate.

## Main definitions

* `PiTensorProduct.reindexIsometry`: `reindex e` as a linear isometry equivalence.
* `PiTensorProduct.sigmaCurryIsometry`: `⨂_{⟨i, b⟩} M i b ≃ ⨂_i ⨂_b M i b` (`sigmaCurryEquiv`)
  as a linear isometry equivalence.
* `PiTensorProduct.finpartitionIsometry`: `⨂_{S ∈ 𝔓} ⨂_{i ∈ S} E i ≃ ⨂_i E i`
  (`finpartitionEquiv`) as a linear isometry equivalence.

## Main statements

* `PiTensorProduct.opNorm_tprodL_le`: `‖tprodL‖ ≤ 1`.
* `PiTensorProduct.norm_apply_le_of_forall_tprod`: a linear map of the tensor product with
  `‖φ (⨂ₜ m)‖ ≤ C Π_i ‖m i‖` satisfies `‖φ x‖ ≤ C ‖x‖`;
  `PiTensorProduct.opNorm_eq_norm_compContinuousMultilinearMap_tprodL`: `‖φ‖ = ‖φ ∘ tprodL‖`,
  and `PiTensorProduct.opNorm_le_of_forall_tprod`: the same for the operator norm;
  `PiTensorProduct.norm_multilinearMap_le_of_tprod_tprod`: a multilinear map of tensor products
  with `‖g (⨂ₜ_b m i b)_i‖ ≤ C Π_i Π_b ‖m i b‖` satisfies `‖g t‖ ≤ C Π_i ‖t i‖`.
* `PiTensorProduct.norm_reindex`: `‖reindex e x‖ = ‖x‖`.
* `PiTensorProduct.norm_sigmaCurry`: `‖sigmaCurry x‖ = ‖x‖`.
* `PiTensorProduct.norm_finpartitionEquiv`: `‖finpartitionEquiv 𝔓 x‖ = ‖x‖`.

## References

* The Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:fluctuation-identity`(iii);
  [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`): the projective norm `eq:projective-norm` of the
  insertions, `lem:word-norm` (words are bounded by the products of the projective norms of
  their insertions), and `eq:pre-grouping`, where the tensors `Ĥ(M)` of `prop:marked-polymers` are
  contracted into words and bounded by `Π_M ‖Ĥ(M)‖`.
-/

open Finset

open scoped TensorProduct

namespace PiTensorProduct

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Bounds

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  [∀ i, NormedSpace 𝕜 (E i)] {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A linear map of the tensor product bounded on the pure tensors is bounded**: if
`‖φ (⨂ₜ m)‖ ≤ C Π_i ‖m i‖` for all `m`, then `‖φ x‖ ≤ C ‖x‖` for the projective seminorm
(`eq:projective-norm` of [WL]; the step "take the infimum over the representations" of the proof
of [WL] `lem:word-norm`). -/
theorem norm_apply_le_of_forall_tprod (φ : (⨂[𝕜] i, E i) →ₗ[𝕜] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m : ∀ i, E i, ‖φ (tprod 𝕜 m)‖ ≤ C * ∏ i, ‖m i‖) (x : ⨂[𝕜] i, E i) :
    ‖φ x‖ ≤ C * ‖x‖ := by
  let f := MultilinearMap.mkContinuous (φ.compMultilinearMap (tprod 𝕜)) C h
  have hφ : lift f.toMultilinearMap = φ := by
    ext m
    simp only [LinearMap.compMultilinearMap_apply, lift.tprod]
    rfl
  rw [← hφ]
  exact (norm_eval_le_projectiveSeminorm f x).trans
    (mul_le_mul_of_nonneg_right (MultilinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg x))

/-- **The norm of a continuous linear map of the tensor product is that of its restriction to
the pure tensors**: `‖φ‖ = ‖φ ∘ tprodL‖`, by the universal property `liftIsometry`. -/
theorem opNorm_eq_norm_compContinuousMultilinearMap_tprodL (φ : (⨂[𝕜] i, E i) →L[𝕜] F) :
    ‖φ‖ = ‖φ.compContinuousMultilinearMap (tprodL 𝕜)‖ := by
  rw [← liftIsometry_symm_apply, LinearIsometryEquiv.norm_map]

/-- **A continuous linear map of the tensor product bounded on the pure tensors**: if
`‖φ (⨂ₜ m)‖ ≤ C Π_i ‖m i‖` for all `m`, then `‖φ‖ ≤ C` for the projective seminorm. -/
theorem opNorm_le_of_forall_tprod (φ : (⨂[𝕜] i, E i) →L[𝕜] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m : ∀ i, E i, ‖φ (tprod 𝕜 m)‖ ≤ C * ∏ i, ‖m i‖) : ‖φ‖ ≤ C := by
  rw [opNorm_eq_norm_compContinuousMultilinearMap_tprodL]
  exact ContinuousMultilinearMap.opNorm_le_bound hC fun m ↦ by simpa [tprodL_toFun] using h m

variable (𝕜 E) in
/-- **The canonical multilinear map `m ↦ ⨂ₜ m` has norm at most one** for the projective norm. -/
theorem opNorm_tprodL_le : ‖(tprodL 𝕜 : ContinuousMultilinearMap 𝕜 E (⨂[𝕜] i, E i))‖ ≤ 1 :=
  ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m ↦ by
    rw [one_mul]
    exact projectiveSeminorm_tprod_le m

end Bounds

section Reindex

variable {ι ι₂ : Type*} [Fintype ι] [Fintype ι₂] {E : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- **Reindexing the factors preserves the projective norm**: `‖reindex e x‖ = ‖x‖`. -/
theorem norm_reindex (e : ι ≃ ι₂) (x : ⨂[𝕜] i, E i) : ‖reindex 𝕜 E e x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · simpa using norm_apply_le_of_forall_tprod (reindex 𝕜 E e).toLinearMap zero_le_one
      (fun m ↦ by
        rw [LinearEquiv.coe_coe, reindex_tprod, one_mul]
        exact (projectiveSeminorm_tprod_le _).trans_eq (e.symm.prod_comp fun i ↦ ‖m i‖)) x
  · have := norm_apply_le_of_forall_tprod (reindex 𝕜 E e).symm.toLinearMap zero_le_one
      (fun g ↦ by
        obtain ⟨f, rfl⟩ := (Equiv.piCongrLeft' E e).surjective g
        change ‖(reindex 𝕜 E e).symm (tprod 𝕜 fun i ↦ f (e.symm i))‖ ≤
          1 * ∏ i, ‖f (e.symm i)‖
        rw [reindex_symm_tprod, one_mul]
        exact (projectiveSeminorm_tprod_le _).trans_eq (e.symm.prod_comp fun i ↦ ‖f i‖).symm)
      (reindex 𝕜 E e x)
    simpa using this

variable (𝕜 E) in
/-- **`reindex e : ⨂_i E i ≃ ⨂_{i₂} E (e.symm i₂)` as a linear isometry equivalence** for the
projective norms. -/
noncomputable def reindexIsometry (e : ι ≃ ι₂) : (⨂[𝕜] i, E i) ≃ₗᵢ[𝕜] ⨂[𝕜] i, E (e.symm i) :=
  ⟨reindex 𝕜 E e, norm_reindex e⟩

@[simp]
theorem coe_reindexIsometry (e : ι ≃ ι₂) : ⇑(reindexIsometry 𝕜 E e) = reindex 𝕜 E e :=
  rfl

@[simp]
theorem toLinearEquiv_reindexIsometry (e : ι ≃ ι₂) :
    (reindexIsometry 𝕜 E e).toLinearEquiv = reindex 𝕜 E e :=
  rfl

@[simp]
theorem coe_symm_reindexIsometry (e : ι ≃ ι₂) :
    ⇑(reindexIsometry 𝕜 E e).symm = (reindex 𝕜 E e).symm :=
  rfl

/-- The inverse of a reindexing preserves the projective norm. -/
theorem norm_reindex_symm (e : ι ≃ ι₂) (y : ⨂[𝕜] i, E (e.symm i)) :
    ‖(reindex 𝕜 E e).symm y‖ = ‖y‖ :=
  (reindexIsometry 𝕜 E e).symm.norm_map y

end Reindex

section Sigma

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)] {M : ∀ i, β i → Type*}
  [∀ i b, SeminormedAddCommGroup (M i b)] [∀ i b, NormedSpace 𝕜 (M i b)] {F : Type*}
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A multilinear map of tensor products bounded on the products of pure tensors is bounded**:
if `‖g (⨂ₜ_b m i b)_i‖ ≤ C Π_i Π_b ‖m i b‖` for all `m`, then `‖g t‖ ≤ C Π_i ‖t i‖` for the
projective seminorms.  The slots are freed one at a time by
`norm_apply_le_of_forall_tprod`. -/
theorem norm_multilinearMap_le_of_tprod_tprod
    (g : (Π i, ⨂[𝕜] b, M i b) →ₘₗ[𝕜] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m : ∀ i b, M i b, ‖g fun i ↦ tprod 𝕜 (m i)‖ ≤ C * ∏ i, ∏ b, ‖m i b‖)
    (t : ∀ i, ⨂[𝕜] b, M i b) : ‖g t‖ ≤ C * ∏ i, ‖t i‖ := by
  classical
  suffices H : ∀ s : Finset ι, ∀ (t : ∀ i, ⨂[𝕜] b, M i b) (m : ∀ i b, M i b),
      (∀ i ∉ s, t i = tprod 𝕜 (m i)) →
        ‖g t‖ ≤ C * (∏ i ∈ s, ‖t i‖) * ∏ i ∈ sᶜ, ∏ b, ‖m i b‖ by
    simpa using H univ t 0 (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro t m ht
    obtain rfl : t = fun i ↦ tprod 𝕜 (m i) := funext fun i ↦ ht i (notMem_empty i)
    simpa using h m
  | insert k s hk ih =>
    intro t m ht
    have hC' : 0 ≤ C * (∏ i ∈ s, ‖t i‖) * ∏ i ∈ (insert k s)ᶜ, ∏ b, ‖m i b‖ := by positivity
    have key := norm_apply_le_of_forall_tprod (g.toLinearMap t k) hC' (fun m' ↦ by
      have := ih (Function.update t k (tprod 𝕜 m')) (Function.update m k m') fun i hi ↦ by
        by_cases hik : i = k
        · subst hik
          simp
        · simp [hik, ht i (by simp [hik, hi])]
      have e₁ : ∏ i ∈ s, ‖Function.update t k (tprod 𝕜 m') i‖ = ∏ i ∈ s, ‖t i‖ :=
        prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hk)]
      have e₂ : ∏ i ∈ sᶜ, ∏ b, ‖Function.update m k m' i b‖ =
          (∏ b, ‖m' b‖) * ∏ i ∈ (insert k s)ᶜ, ∏ b, ‖m i b‖ := by
        rw [← mul_prod_erase sᶜ _ (mem_compl.2 hk), compl_insert]
        simp only [Function.update_self]
        congr 1
        exact prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]
      rw [MultilinearMap.toLinearMap_apply]
      refine this.trans_eq ?_
      rw [e₁, e₂]
      ring) (t k)
    rw [MultilinearMap.toLinearMap_apply, Function.update_eq_self] at key
    rw [prod_insert hk]
    linarith

variable (𝕜 M) in
/-- **The regrouping `⨂_{⟨i, b⟩} M i b → ⨂_i ⨂_b M i b` preserves the projective norm.** -/
theorem norm_sigmaCurry (x : ⨂[𝕜] (j : Σ i, β i), M j.1 j.2) :
    ‖sigmaCurry 𝕜 M x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · simpa using norm_apply_le_of_forall_tprod (sigmaCurry 𝕜 M) zero_le_one (fun m ↦ by
      rw [sigmaCurry_tprod, one_mul, Fintype.prod_sigma]
      exact (projectiveSeminorm_tprod_le _).trans
        (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ projectiveSeminorm_tprod_le _)) x
  · have hg := norm_multilinearMap_le_of_tprod_tprod
      ((sigmaCurryEquiv 𝕜 M).symm.toLinearMap.compMultilinearMap (tprod 𝕜)) zero_le_one
      (fun m ↦ by
        rw [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe,
          sigmaCurryEquiv_symm_tprod_tprod, one_mul]
        exact (projectiveSeminorm_tprod_le _).trans_eq (Fintype.prod_sigma _))
    have := norm_apply_le_of_forall_tprod (sigmaCurryEquiv 𝕜 M).symm.toLinearMap
      zero_le_one (fun t ↦ hg t) (sigmaCurry 𝕜 M x)
    rw [one_mul, LinearEquiv.coe_coe, ← coe_sigmaCurryEquiv, LinearEquiv.symm_apply_apply] at this
    exact this

variable (𝕜 M) in
/-- **`⨂_{⟨i, b⟩} M i b ≃ ⨂_i ⨂_b M i b` as a linear isometry equivalence** for the projective
norms. -/
noncomputable def sigmaCurryIsometry :
    (⨂[𝕜] (j : Σ i, β i), M j.1 j.2) ≃ₗᵢ[𝕜] ⨂[𝕜] i, ⨂[𝕜] b, M i b :=
  ⟨sigmaCurryEquiv 𝕜 M, norm_sigmaCurry 𝕜 M⟩

@[simp]
theorem coe_sigmaCurryIsometry : ⇑(sigmaCurryIsometry 𝕜 M) = sigmaCurry 𝕜 M :=
  rfl

@[simp]
theorem toLinearEquiv_sigmaCurryIsometry :
    (sigmaCurryIsometry 𝕜 M).toLinearEquiv = sigmaCurryEquiv 𝕜 M :=
  rfl

@[simp]
theorem coe_symm_sigmaCurryIsometry :
    ⇑(sigmaCurryIsometry 𝕜 M).symm = (sigmaCurryEquiv 𝕜 M).symm :=
  rfl

/-- The inverse `⨂_i ⨂_b M i b → ⨂_{⟨i, b⟩} M i b` of the regrouping preserves the projective
norm. -/
theorem norm_sigmaCurryEquiv_symm (y : ⨂[𝕜] i, ⨂[𝕜] b, M i b) :
    ‖(sigmaCurryEquiv 𝕜 M).symm y‖ = ‖y‖ :=
  (sigmaCurryIsometry 𝕜 M).symm.norm_map y

end Sigma

section Finpartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

variable (𝕜 E) in
/-- **`⨂_{S ∈ 𝔓} ⨂_{i ∈ S} E i ≃ ⨂_i E i` as a linear isometry equivalence** for the projective
norms: the inverse of the regrouping `sigmaCurryIsometry`, then the inverse of the reindexing
along `ι ≃ Σ S ∈ 𝔓, S`. -/
noncomputable def finpartitionIsometry (𝔓 : Finpartition (univ : Finset ι)) :
    (⨂[𝕜] (S : 𝔓.parts), ⨂[𝕜] (i : S.1), E i) ≃ₗᵢ[𝕜] ⨂[𝕜] i, E i :=
  (sigmaCurryIsometry 𝕜 fun (S : 𝔓.parts) (i : S.1) ↦ E i).symm.trans
    (reindexIsometry 𝕜 E ((Equiv.subtypeUnivEquiv mem_univ).symm.trans 𝔓.equivSigmaParts)).symm

@[simp]
theorem coe_finpartitionIsometry (𝔓 : Finpartition (univ : Finset ι)) :
    ⇑(finpartitionIsometry 𝕜 E 𝔓) = finpartitionEquiv 𝕜 E 𝔓 :=
  rfl

@[simp]
theorem toLinearEquiv_finpartitionIsometry (𝔓 : Finpartition (univ : Finset ι)) :
    (finpartitionIsometry 𝕜 E 𝔓).toLinearEquiv = finpartitionEquiv 𝕜 E 𝔓 :=
  rfl

@[simp]
theorem coe_symm_finpartitionIsometry (𝔓 : Finpartition (univ : Finset ι)) :
    ⇑(finpartitionIsometry 𝕜 E 𝔓).symm = (finpartitionEquiv 𝕜 E 𝔓).symm :=
  rfl

variable (𝕜 E) in
/-- **The identification `⨂_{S ∈ 𝔓} ⨂_{i ∈ S} E i ≃ ⨂_i E i` preserves the projective norm.** -/
theorem norm_finpartitionEquiv (𝔓 : Finpartition (univ : Finset ι))
    (x : ⨂[𝕜] (S : 𝔓.parts), ⨂[𝕜] (i : S.1), E i) : ‖finpartitionEquiv 𝕜 E 𝔓 x‖ = ‖x‖ :=
  (finpartitionIsometry 𝕜 E 𝔓).norm_map x

end Finpartition

end PiTensorProduct
