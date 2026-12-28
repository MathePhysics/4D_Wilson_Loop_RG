module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ProjCompress
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SchurComplementOperator

/-!
# Determinants on a fixed transverse space

Let `X` be an operator of a finite-dimensional inner product space `E` which lives on a subspace
`R` (`P_R X P_R = X`), and `T` a subspace of the same dimension as `R`.  The compression of `X`
to `T` is the congruence `Mᵀ X|_R M` by the map `M = P_R|_T : T → R`, so that

`det (X|_T) = det (P_R|_T) · det (X|_R)`

(`LinearMap.det_compress_eq_det_compress_starProjection_mul`), the factor `det (P_R|_T)` being the
determinant of the Gram operator `Mᵀ M` (`LinearMap.det_adjoint_comp_comp_of_finrank_eq`).  Read on
the whole space, with the operators completed by the identity on `Tᗮ`
(`LinearMap.det_projCompress_add_starProjection_orthogonal`), this is

`det (P_T X P_T + P_{Tᗮ}) = det (X|_R) · det (P_T P_R P_T + P_{Tᗮ})`.

This is how Supplement `S-prop:top-level` (a) moves the form `Δ_k` of the level, which lives on
the moving space `R = (ran D̄_V)^⊥`, to the fixed transverse space `T₀ = (ran D̄₀)^⊥`
(`S-eq:top-split`).

The form `Δ_k` itself is a Schur complement: where the compression `M|_K` is invertible,
`det M = det (M|_K) · det (M_S|_{Kᗮ})`, `M_S` the Schur complement of `M|_K`
(`LinearMap.schurComplement`; `LinearMap.det_eq_det_compress_mul_det_compress_schurComplement`, no
symmetry needed), and `M_S` lives on `Kᗮ` (`LinearMap.projCompress_schurComplement`).  For
`K = ran D̄` with `D̄` injective, `M_S = M - M D̄ (D̄ᵀ M D̄)⁻¹ D̄ᵀ M`
(`LinearMap.schurComplement_range_of_injective`) and
`det M · det (D̄ᵀ D̄) = det (D̄ᵀ M D̄) · det (M_S|_{(ran D̄)^⊥})`
(`LinearMap.det_mul_det_adjoint_comp_self`).  Together:

`det M · det (D̄ᵀ D̄) · det (P_T Π P_T + P_{Tᗮ}) = det (D̄ᵀ M D̄) · det (P_T M_S P_T + P_{Tᗮ})`,

`Π = P_R` the projection onto `R = (ran D̄)^⊥` (`LinearMap.det_mul_det_mul_det_projCompress`), the
identity `S-eq:top-split` between the second bracket of `S-eq:two-brackets` and the split of
`S-prop:top-level`.

## Main statements

* `LinearMap.det_adjoint_comp_comp_of_finrank_eq`: `det (Mᵀ A M) = det (Mᵀ M) det A` for
  `M : E → F` between spaces of the same dimension.
* `LinearMap.det_projCompress_add_starProjection_orthogonal`:
  `det (P_K A P_K + P_{Kᗮ}) = det (A|_K)`.
* `LinearMap.det_compress_eq_det_compress_starProjection_mul`:
  `det (X|_T) = det (P_R|_T) det (X|_R)` for `X` living on `R`, `dim T = dim R`.
* `LinearMap.det_eq_det_compress_mul_det_compress_schurComplement`: the block determinant
  `det A = det (A|_K) det (A_S|_{Kᗮ})`.
* `LinearMap.schurComplement_range_of_injective`: `M_S = M - M D (Dᵀ M D)⁻¹ Dᵀ M` on `K = ran D`.
* `LinearMap.ringInverse_equiv_comp_comp_equiv`: `(g c f)⁻¹ = f⁻¹ c⁻¹ g⁻¹` for isomorphisms.
* `LinearMap.det_mul_det_mul_det_projCompress`: the identity `S-eq:top-split`.
* `LinearMap.neg_log_det_sub_log_det_eq_log_det_projCompress`: its logarithmic form over `ℝ`.

## Implementation notes

A Mathlib candidate, with `ProjCompress.lean`, next to `Submodule.starProjection` in
`Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean`; the congruence lemmas
(`LinearMap.equiv_comp_comp_equiv_eq_mul` and the next two) are for
`Mathlib/Algebra/Module/Equiv/Basic.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:top-level` (a), `S-eq:top-split`,
  `S-eq:two-brackets`.
-/

@[expose] public section

open Function Module Submodule
open scoped InnerProductSpace Ring

namespace LinearMap

/-! ### Inverses of congruences by isomorphisms -/

section Equiv

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **A congruence by isomorphisms as a product in the operators of `M`**:
`g c f = (g f) (f⁻¹ c f)`. -/
theorem equiv_comp_comp_equiv_eq_mul (g : N ≃ₗ[R] M) (c : Module.End R N) (f : M ≃ₗ[R] N) :
    (g : N →ₗ[R] M) ∘ₗ c ∘ₗ (f : M →ₗ[R] N) =
      ((f.trans g : M ≃ₗ[R] M) : Module.End R M) * f.symm.conjRingEquiv c := by
  ext x
  simp

/-- **A congruence by isomorphisms is invertible exactly when the operator is.** -/
theorem isUnit_equiv_comp_comp_equiv_iff (g : N ≃ₗ[R] M) (c : Module.End R N) (f : M ≃ₗ[R] N) :
    IsUnit ((g : N →ₗ[R] M) ∘ₗ c ∘ₗ (f : M →ₗ[R] N)) ↔ IsUnit c := by
  rw [equiv_comp_comp_equiv_eq_mul,
    IsUnit.mul_left_iff ((Module.End.isUnit_iff _).2 (f.trans g).bijective), isUnit_map_iff]

/-- **The inverse of a congruence by isomorphisms**: `(g c f)⁻¹ = f⁻¹ c⁻¹ g⁻¹`, with
`Ring.inverse` on both sides, so that it holds also where `c` is not invertible. -/
theorem ringInverse_equiv_comp_comp_equiv (g : N ≃ₗ[R] M) (c : Module.End R N)
    (f : M ≃ₗ[R] N) :
    Ring.inverse ((g : N →ₗ[R] M) ∘ₗ c ∘ₗ (f : M →ₗ[R] N)) =
      (f.symm : N →ₗ[R] M) ∘ₗ Ring.inverse c ∘ₗ (g.symm : M →ₗ[R] N) := by
  have hu : IsUnit ((f.trans g : M ≃ₗ[R] M) : Module.End R M) :=
    (Module.End.isUnit_iff _).2 (f.trans g).bijective
  have hinv : Ring.inverse ((f.trans g : M ≃ₗ[R] M) : Module.End R M) =
      ((f.trans g).symm : M ≃ₗ[R] M) := by
    have h1 : (((f.trans g).symm : M ≃ₗ[R] M) : Module.End R M) * (f.trans g : M ≃ₗ[R] M) = 1 := by
      ext
      simp
    calc Ring.inverse ((f.trans g : M ≃ₗ[R] M) : Module.End R M)
        = ((((f.trans g).symm : M ≃ₗ[R] M) : Module.End R M) * (f.trans g : M ≃ₗ[R] M)) *
          Ring.inverse ((f.trans g : M ≃ₗ[R] M) : Module.End R M) := by rw [h1, one_mul]
      _ = _ := by rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  rw [equiv_comp_comp_equiv_eq_mul, Ring.inverse_mul (Or.inl hu), ← map_ringInverse, hinv]
  ext x
  simp

end Equiv

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The determinant of a congruence between spaces of the same dimension**:
`det (Mᵀ A M) = det (Mᵀ M) det A` for any `M : E → F` with `dim E = dim F`.  For `M` injective it
is an isomorphism (`LinearMap.det_adjoint_comp_comp`); otherwise both sides vanish, a nonzero
vector of the kernel of `M` lying in the kernels of `Mᵀ A M` and `Mᵀ M`. -/
theorem det_adjoint_comp_comp_of_finrank_eq (M : E →ₗ[𝕜] F) (A : F →ₗ[𝕜] F)
    (h : finrank 𝕜 E = finrank 𝕜 F) :
    LinearMap.det (M.adjoint ∘ₗ A ∘ₗ M) = LinearMap.det (M.adjoint ∘ₗ M) * LinearMap.det A := by
  by_cases hM : Injective M
  · have hb : Bijective M := ⟨hM, (M.injective_iff_surjective_of_finrank_eq_finrank h).1 hM⟩
    exact det_adjoint_comp_comp (LinearEquiv.ofBijective M hb) A
  · obtain ⟨x, hx, hx0⟩ : ∃ x, M x = 0 ∧ x ≠ 0 := by
      by_contra! hne
      exact hM ((injective_iff_map_eq_zero M).2 hne)
    have hdet (B : F →ₗ[𝕜] F) : LinearMap.det (M.adjoint ∘ₗ B ∘ₗ M) = 0 := by
      refine by_contra fun hne ↦ hx0 ?_
      have hu := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne)
      exact ((Module.End.isUnit_iff _).1 hu).1 (by simp [hx])
    have h1 := hdet LinearMap.id
    rw [LinearMap.id_comp] at h1
    rw [hdet A, h1, zero_mul]

/-- **The determinant of an operator completed by the identity off a subspace**:
`det (P_K A P_K + P_{Kᗮ}) = det (A|_K)`.  The operator is `A|_K` on `K`, read through
`ι_Kᵀ`, and the identity on `Kᗮ = ker ι_Kᵀ` (`LinearMap.det_eq_det_mul_det_of_surjective`). -/
theorem det_projCompress_add_starProjection_orthogonal (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) :
    LinearMap.det (A.projCompress K + (Kᗮ.starProjection : E →ₗ[𝕜] E)) =
      LinearMap.det (A.compress K) := by
  set q := K.subtype.adjoint
  have hq : Surjective q := fun k ↦ ⟨k, Submodule.adjoint_subtype_apply_coe K k⟩
  have hker : ker q = Kᗮ := Submodule.ker_adjoint_subtype K
  rw [det_eq_det_mul_det_of_surjective hq (e' := LinearMap.id) (f := A.compress K), det_id,
    one_mul]
  · ext ⟨x, hx⟩
    rw [hker] at hx
    simp [projCompress_apply, Submodule.starProjection_orthogonal_val,
      (Submodule.starProjection_apply_eq_zero_iff K).2 hx]
  · ext x
    simp [q, projCompress_apply, compress_apply, Submodule.adjoint_subtype,
      Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]

/-- **The compression of an operator living on `R` to a subspace `T` of the same dimension**:
if `P_R X P_R = X` and `dim T = dim R`, then `det (X|_T) = det (P_R|_T) det (X|_R)`.  With
`M = P_R|_T : T → R`, `X|_T = Mᵀ X|_R M` and `P_R|_T = Mᵀ M`
(`LinearMap.det_adjoint_comp_comp_of_finrank_eq`). -/
theorem det_compress_eq_det_compress_starProjection_mul {X : E →ₗ[𝕜] E} {R : Submodule 𝕜 E}
    (hX : X.projCompress R = X) {T : Submodule 𝕜 E} (h : finrank 𝕜 T = finrank 𝕜 R) :
    LinearMap.det (X.compress T) =
      LinearMap.det ((R.starProjection : E →ₗ[𝕜] E).compress T) *
        LinearMap.det (X.compress R) := by
  have hP : (R.starProjection : E →ₗ[𝕜] E) = R.subtype ∘ₗ R.subtype.adjoint := by
    ext x
    rw [comp_apply, Submodule.adjoint_subtype]
    rfl
  set M : T →ₗ[𝕜] R := R.subtype.adjoint ∘ₗ T.subtype
  have hM : M.adjoint = T.subtype.adjoint ∘ₗ R.subtype := by
    rw [adjoint_comp, adjoint_adjoint]
  have hXT : X.compress T = M.adjoint ∘ₗ X.compress R ∘ₗ M := by
    conv_lhs => rw [← hX]
    rw [hM, compress, compress, projCompress, hP]
    simp only [LinearMap.comp_assoc]
    rfl
  have hPT : (R.starProjection : E →ₗ[𝕜] E).compress T = M.adjoint ∘ₗ M := by
    rw [hM, compress, hP]
    simp only [LinearMap.comp_assoc]
    rfl
  rw [hXT, hPT, det_adjoint_comp_comp_of_finrank_eq M _ h]

/-- **`S-eq:top-split` for the operators living on a subspace**: if `P_R X P_R = X` and
`dim T = dim R`, then `det (P_T X P_T + P_{Tᗮ}) = det (X|_R) det (P_T P_R P_T + P_{Tᗮ})`
(`LinearMap.det_compress_eq_det_compress_starProjection_mul`,
`LinearMap.det_projCompress_add_starProjection_orthogonal`). -/
theorem det_projCompress_add_starProjection_of_projCompress_eq {X : E →ₗ[𝕜] E}
    {R : Submodule 𝕜 E} (hX : X.projCompress R = X) {T : Submodule 𝕜 E}
    (h : finrank 𝕜 T = finrank 𝕜 R) :
    LinearMap.det (X.projCompress T + (Tᗮ.starProjection : E →ₗ[𝕜] E)) =
      LinearMap.det (X.compress R) *
        LinearMap.det ((R.starProjection : E →ₗ[𝕜] E).projCompress T +
          (Tᗮ.starProjection : E →ₗ[𝕜] E)) := by
  rw [det_projCompress_add_starProjection_orthogonal,
    det_projCompress_add_starProjection_orthogonal,
    det_compress_eq_det_compress_starProjection_mul hX h, mul_comm]

/-! ### The block determinant -/

/-- **The block determinant on `K ⊕ Kᗮ`**: where the compression `A|_K` is invertible,
`det A = det (A|_K) · det (A_S|_{Kᗮ})`, `A_S` the Schur complement of `A|_K`
(`LinearMap.schurComplement`), whose compression to `Kᗮ` is the Schur complement
`A_{⊥⊥} - A_{⊥K} A_{KK}⁻¹ A_{K⊥}` of the block `A_{KK}` (`LinearMap.compress_schurComplement`).
With `R = 1 - ι_K (A|_K)⁻¹ ι_Kᵀ A P_{Kᗮ}`, unipotent, `A R` is block triangular: it maps `Kᗮ`
into `Kᗮ`, where it is `A_S`, and it induces `A|_K` on `E / Kᗮ ≅ K`
(`LinearMap.det_eq_det_mul_det_of_surjective`).  No symmetry of `A` is needed. -/
theorem det_eq_det_compress_mul_det_compress_schurComplement {A : E →ₗ[𝕜] E} {K : Submodule 𝕜 E}
    (hu : IsUnit (A.compress K)) :
    LinearMap.det A = LinearMap.det (A.compress K) *
      LinearMap.det ((A.schurComplement K).compress Kᗮ) := by
  set c := Ring.inverse (A.compress K)
  have hc (x : K) : c (A.compress K x) = x := by
    simpa using LinearMap.congr_fun (Ring.inverse_mul_cancel _ hu) x
  have hc' (x : K) : A.compress K (c x) = x := by
    simpa using LinearMap.congr_fun (Ring.mul_inverse_cancel _ hu) x
  set P := (Kᗮ.starProjection : E →ₗ[𝕜] E)
  set N : E →ₗ[𝕜] E := K.subtype ∘ₗ c ∘ₗ K.subtype.adjoint ∘ₗ A ∘ₗ P
  have hPK (x : E) (hx : x ∈ K) : P x = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 (K.le_orthogonal_orthogonal hx)
  -- `1 - N` is unipotent: the identity on `K` and modulo `K`
  have hR : LinearMap.det (1 - N) = 1 := by
    set q' := Kᗮ.subtype.adjoint
    have hq' : Surjective q' := fun k ↦ ⟨k, Submodule.adjoint_subtype_apply_coe Kᗮ k⟩
    have hker' : ker q' = K := by
      rw [Submodule.ker_adjoint_subtype, Submodule.orthogonal_orthogonal]
    rw [det_eq_det_mul_det_of_surjective hq' (e' := LinearMap.id) (f := LinearMap.id), det_id,
      det_id, mul_one]
    · ext ⟨x, hx⟩
      rw [hker'] at hx
      simp [N, hPK x hx]
    · ext x
      have hN : q' (N x) = 0 := by
        rw [← mem_ker, hker']
        exact (c _).2
      simp [map_sub, hN]
  -- `A (1 - N)` is `A_S` on `Kᗮ` and induces `A|_K` modulo `Kᗮ`
  set q := K.subtype.adjoint
  have hq : Surjective q := fun k ↦ ⟨k, Submodule.adjoint_subtype_apply_coe K k⟩
  have hker : ker q = Kᗮ := Submodule.ker_adjoint_subtype K
  have hS (x : E) : A.schurComplement K x ∈ ker q :=
    mem_ker.2 (LinearMap.congr_fun (adjoint_subtype_comp_schurComplement hu) x)
  set e' : ker q →ₗ[𝕜] ker q := (A.schurComplement K).restrict fun x _ ↦ hS x
  have he : (ker q).subtype ∘ₗ e' = (A * (1 - N)) ∘ₗ (ker q).subtype := by
    ext ⟨x, hx⟩
    rw [hker] at hx
    have hP : P x = x := Submodule.starProjection_eq_self_iff.2 hx
    simp [e', N, hP, schurComplement_apply, map_sub]
    rfl
  have hf : q ∘ₗ (A * (1 - N)) = A.compress K ∘ₗ q := by
    refine LinearMap.ext fun x ↦ ?_
    have hqAN : q (A (N x)) = q (A (P x)) := hc' _
    have hx : x - P x = K.subtype (q x) := by
      change x - Kᗮ.starProjection x = _
      rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel, Submodule.starProjection_apply,
        show q = _ from Submodule.adjoint_subtype K]
      rfl
    rw [comp_apply, comp_apply, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      map_sub, map_sub, hqAN, ← map_sub, ← map_sub, hx]
    rfl
  rw [← mul_one (LinearMap.det A), ← hR, ← map_mul,
    det_eq_det_mul_det_of_surjective hq he hf, mul_comm,
    ← det_conj e' (LinearEquiv.ofEq _ _ hker)]
  congr 2
  ext ⟨y, hy⟩
  have hm : A.schurComplement K y ∈ Kᗮ := hker ▸ hS y
  exact congrArg Subtype.val (Submodule.adjoint_subtype_apply_coe Kᗮ ⟨_, hm⟩).symm

/-! ### The Schur complement of the block on the range of an injective map -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  {M : E →ₗ[𝕜] E} {D : V →ₗ[𝕜] E}

/-- An injective `D` is `ι Φ` and `Dᵀ = Ψ ιᵀ`, for isomorphisms `Φ : V ≃ ran D` (the
corestriction) and `Ψ = Φᵀ`. -/
private theorem exists_eq_subtype_comp_and_adjoint_eq (hD : Injective D) :
    ∃ (Φ : V ≃ₗ[𝕜] range D) (Ψ : range D ≃ₗ[𝕜] V),
      D = (range D).subtype ∘ₗ (Φ : V →ₗ[𝕜] range D) ∧
      D.adjoint = (Ψ : range D →ₗ[𝕜] V) ∘ₗ (range D).subtype.adjoint := by
  set Φ := LinearEquiv.ofInjective D hD
  have hD' : D = (range D).subtype ∘ₗ (Φ : V →ₗ[𝕜] range D) := rfl
  refine ⟨Φ, LinearEquiv.ofLinearMap (Φ : V →ₗ[𝕜] range D).adjoint
    (Φ.symm : range D →ₗ[𝕜] V).adjoint ?_ ?_, hD', ?_⟩
  · rw [← adjoint_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, adjoint_id]
  · rw [← adjoint_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, adjoint_id]
  · conv_lhs => rw [hD', adjoint_comp]
    rfl

omit [FiniteDimensional 𝕜 V] in
/-- The orthogonal complements of the ranges of two injective maps on the same space have the same
dimension. -/
theorem finrank_orthogonal_range_eq (hD : Injective D) {D' : V →ₗ[𝕜] E} (hD' : Injective D') :
    finrank 𝕜 (range D)ᗮ = finrank 𝕜 (range D')ᗮ := by
  have h := (Submodule.finrank_add_finrank_orthogonal (range D)).trans
    (Submodule.finrank_add_finrank_orthogonal (range D')).symm
  rw [finrank_range_of_inj hD, finrank_range_of_inj hD'] at h
  exact Nat.add_left_cancel h

/-- **The Schur complement on the range of an injective map** is `M - M D (Dᵀ M D)⁻¹ Dᵀ M`: with
`Φ : V ≃ ran D` the corestriction of `D`, `Dᵀ M D = Φᵀ M|_{ran D} Φ` is a congruence by
isomorphisms (`LinearMap.ringInverse_equiv_comp_comp_equiv`), so that
`D (Dᵀ M D)⁻¹ Dᵀ = ι (M|_{ran D})⁻¹ ιᵀ`.  Both sides use `Ring.inverse`, so no invertibility is
needed. -/
theorem schurComplement_range_of_injective (M : E →ₗ[𝕜] E) (hD : Injective D) :
    M.schurComplement (range D) =
      M - M ∘ₗ D ∘ₗ Ring.inverse (D.adjoint ∘ₗ M ∘ₗ D) ∘ₗ D.adjoint ∘ₗ M := by
  obtain ⟨Φ, Ψ, hΦ, hΨ⟩ := exists_eq_subtype_comp_and_adjoint_eq hD
  have h : D.adjoint ∘ₗ M ∘ₗ D =
      (Ψ : range D →ₗ[𝕜] V) ∘ₗ M.compress (range D) ∘ₗ (Φ : V →ₗ[𝕜] range D) := by
    refine LinearMap.ext fun v ↦ ?_
    rw [comp_apply, comp_apply, hΨ, LinearMap.congr_fun hΦ v]
    rfl
  rw [h, ringInverse_equiv_comp_comp_equiv]
  refine LinearMap.ext fun x ↦ ?_
  rw [schurComplement_apply, LinearMap.sub_apply]
  simp only [comp_apply]
  rw [hΨ, LinearMap.congr_fun hΦ]
  simp only [comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]
  rfl

/-- **`Dᵀ M D` is invertible exactly when the compression of `M` to `ran D` is**, for `D`
injective: it is a congruence of `M|_{ran D}` by isomorphisms. -/
theorem isUnit_compress_range_iff (hD : Injective D) :
    IsUnit (M.compress (range D)) ↔ IsUnit (D.adjoint ∘ₗ M ∘ₗ D) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ⟩ := exists_eq_subtype_comp_and_adjoint_eq hD
  have h : D.adjoint ∘ₗ M ∘ₗ D =
      (Ψ : range D →ₗ[𝕜] V) ∘ₗ M.compress (range D) ∘ₗ (Φ : V →ₗ[𝕜] range D) := by
    refine LinearMap.ext fun v ↦ ?_
    rw [comp_apply, comp_apply, hΨ, LinearMap.congr_fun hΦ v]
    rfl
  rw [h, isUnit_equiv_comp_comp_equiv_iff]

/-- **The Schur complement of an invertible compression lives on the orthogonal complement**:
`P_{Kᗮ} A_S P_{Kᗮ} = A_S`, since `A_S` vanishes on `K` (`LinearMap.schurComplement_comp_subtype`)
and its values are orthogonal to `K` (`LinearMap.adjoint_subtype_comp_schurComplement`). -/
theorem projCompress_schurComplement {A : E →ₗ[𝕜] E} {K : Submodule 𝕜 E}
    (hu : IsUnit (A.compress K)) : (A.schurComplement K).projCompress Kᗮ = A.schurComplement K := by
  set X := A.schurComplement K
  have hXK (k : K) : X k = 0 := LinearMap.congr_fun (schurComplement_comp_subtype hu) k
  have hKX (x : E) : K.subtype.adjoint (X x) = 0 :=
    LinearMap.congr_fun (adjoint_subtype_comp_schurComplement hu) x
  ext x
  have hx : X (Kᗮ.starProjection x) = X x := by
    conv_rhs => rw [← K.starProjection_add_starProjection_orthogonal x, map_add,
      show X (K.starProjection x) = 0 from hXK ⟨_, K.starProjection_apply_mem x⟩, zero_add]
  have hmem : X x ∈ Kᗮ := by
    rw [← Submodule.ker_adjoint_subtype]
    exact hKX x
  rw [projCompress_apply, hx, Submodule.starProjection_eq_self_iff.2 hmem]

/-- **The block determinant on `ran D ⊕ (ran D)^⊥`**: for an injective `D` with `Dᵀ M D`
invertible,

`det M · det (Dᵀ D) = det (Dᵀ M D) · det (M_S|_{(ran D)^⊥})`,

`M_S` the Schur complement of `M|_{ran D}` (`LinearMap.schurComplement`, which is
`M - M D (Dᵀ M D)⁻¹ Dᵀ M` by `LinearMap.schurComplement_range_of_injective`)
(`LinearMap.det_eq_det_compress_mul_det_compress_schurComplement`), and
`det (Dᵀ M D) = det (Dᵀ D) det (M|_{ran D})` (`LinearMap.det_adjoint_comp_comp_of_injective`). -/
theorem det_mul_det_adjoint_comp_self (hD : Injective D) (hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D)) :
    LinearMap.det M * LinearMap.det (D.adjoint ∘ₗ D) =
      LinearMap.det (D.adjoint ∘ₗ M ∘ₗ D) *
        LinearMap.det ((M.schurComplement (range D)).compress (range D)ᗮ) := by
  rw [det_eq_det_compress_mul_det_compress_schurComplement ((isUnit_compress_range_iff hD).2 hu),
    det_adjoint_comp_comp_of_injective M hD]
  ring

/-- **`S-eq:top-split`**: for an injective `D` with `Dᵀ M D` invertible and a subspace `T` of the
dimension of `(ran D)^⊥`,

`det M · det (Dᵀ D) · det (P_T Π P_T + P_{Tᗮ}) = det (Dᵀ M D) · det (P_T M_S P_T + P_{Tᗮ})`,

with `Π` the projection onto `(ran D)^⊥` and `M_S = M - M D (Dᵀ M D)⁻¹ Dᵀ M` the Schur complement
of `M|_{ran D}` (`LinearMap.det_mul_det_adjoint_comp_self`,
`LinearMap.det_projCompress_add_starProjection_of_projCompress_eq`).  With `M = S⁻¹`, `D = D̄_V`
and `T = (ran D̄₀)^⊥`, `M_S` is the form `Δ_k` of the level, and the second bracket
`-½ log det S - ½ log det(D̄ᵀ S⁻¹ D̄)` of `S-eq:two-brackets` is
`½ log det_{T₀}(P_T Δ_k P_T) - ½ log det_{T₀}(P_T Π_V P_T) - ½ log det(D̄ᵀ D̄)` (Supplement
`S-prop:top-level` (a)). -/
theorem det_mul_det_mul_det_projCompress (hD : Injective D) (hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D))
    {T : Submodule 𝕜 E} (h : finrank 𝕜 T = finrank 𝕜 (range D)ᗮ) :
    LinearMap.det M * LinearMap.det (D.adjoint ∘ₗ D) *
        LinearMap.det (((range D)ᗮ.starProjection : E →ₗ[𝕜] E).projCompress T +
          (Tᗮ.starProjection : E →ₗ[𝕜] E)) =
      LinearMap.det (D.adjoint ∘ₗ M ∘ₗ D) *
        LinearMap.det ((M.schurComplement (range D)).projCompress T +
          (Tᗮ.starProjection : E →ₗ[𝕜] E)) := by
  rw [det_projCompress_add_starProjection_of_projCompress_eq
      (projCompress_schurComplement ((isUnit_compress_range_iff hD).2 hu)) h,
    det_mul_det_adjoint_comp_self hD hu]
  ring

end RCLike

section Real

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **`S-eq:top-split`, the logarithmic form** (Supplement `S-prop:top-level` (a)): for `S`
invertible, `D` injective with `Dᵀ S⁻¹ D` invertible, and a subspace `T` of the dimension of
`(ran D)^⊥` on which the compression of the projection `Π` onto `(ran D)^⊥` is invertible,

`-½ log det S - ½ log det (Dᵀ S⁻¹ D) = ½ log det A₁ - ½ log det A₂ - ½ log det (Dᵀ D)`

with `A₁ = P_T Δ P_T + P_{Tᗮ}`, `Δ` the Schur complement of `S⁻¹|_{ran D}`, and
`A₂ = P_T Π P_T + P_{Tᗮ}` (`LinearMap.det_mul_det_mul_det_projCompress`). -/
theorem neg_log_det_sub_log_det_eq_log_det_projCompress {S : E →ₗ[ℝ] E} {D : V →ₗ[ℝ] E}
    (hS : IsUnit S) (hD : Injective D) (hu : IsUnit (D.adjoint ∘ₗ S⁻¹ʳ ∘ₗ D))
    {T : Submodule ℝ E} (h : finrank ℝ T = finrank ℝ (range D)ᗮ)
    (hA : LinearMap.det (((range D)ᗮ.starProjection : E →ₗ[ℝ] E).projCompress T +
      (Tᗮ.starProjection : E →ₗ[ℝ] E)) ≠ 0) :
    -Real.log (LinearMap.det S) / 2 - Real.log (LinearMap.det (D.adjoint ∘ₗ S⁻¹ʳ ∘ₗ D)) / 2 =
      Real.log (LinearMap.det ((S⁻¹ʳ.schurComplement (range D)).projCompress T +
        (Tᗮ.starProjection : E →ₗ[ℝ] E))) / 2 -
      Real.log (LinearMap.det (((range D)ᗮ.starProjection : E →ₗ[ℝ] E).projCompress T +
        (Tᗮ.starProjection : E →ₗ[ℝ] E))) / 2 -
      Real.log (LinearMap.det (D.adjoint ∘ₗ D)) / 2 := by
  have key := det_mul_det_mul_det_projCompress (M := S⁻¹ʳ) hD hu h
  rw [det_ringInverse] at key
  have hS0 := (isUnit_det S hS).ne_zero
  have hG := (isUnit_det _ (isUnit_adjoint_comp_self_iff.2 hD)).ne_zero
  have hu0 := (isUnit_det _ hu).ne_zero
  have hA₁ : LinearMap.det ((S⁻¹ʳ.schurComplement (range D)).projCompress T +
      (Tᗮ.starProjection : E →ₗ[ℝ] E)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at key
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hS0) hG) hA key
  have hl := congrArg Real.log key
  rw [Real.log_mul (mul_ne_zero (inv_ne_zero hS0) hG) hA, Real.log_mul (inv_ne_zero hS0) hG,
    Real.log_inv, Real.log_mul hu0 hA₁] at hl
  linarith

end Real

end LinearMap
