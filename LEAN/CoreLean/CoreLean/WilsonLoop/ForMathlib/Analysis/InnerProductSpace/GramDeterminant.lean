module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SymmetricExt
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.TransverseDeterminant
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Determinant

/-!
# Determinants of Gram operators

Two facts on the Gram operators `Tᵀ T` of linear maps between finite-dimensional inner product
spaces, which compute the Jacobians of the gauge-fixed parametrisations of Supplement
`S-prop:current-terms`(b).

**Isometry invariance.**  If `‖T x‖ = ‖T' (R x)‖` for a linear isometry equivalence `R`, then
`Tᵀ T = Rᵀ (T'ᵀ T') R` and `det (Tᵀ T) = det (T'ᵀ T')`
(`LinearMap.adjoint_comp_self_eq_of_norm_eq`, `LinearMap.det_adjoint_comp_self_eq_of_norm_eq`):
a Gram operator is determined by its quadratic form `x ↦ ‖T x‖²`.  This makes the Faddeev–Popov
determinant of the gauge fixing constant along a family of fields related by rotations.

**The Jacobian of a graph parametrisation of a kernel.**  Let `E = j(S) ⊕ k(F')` be an
orthogonal decomposition of a finite-dimensional inner product space by two isometric embeddings
`j : S → E` and `k : F' → E`, and `M : E → F` a map whose block `M k : F' → F` on the second
factor is to be solved for.  The kernel of `M` is the graph
`C = j + k K` over the first factor, `K : S → F'` (`jᵀ C = 1`, `M C = 0`).  Then

`det (M Mᵀ) = det ((M k) (M k)ᵀ) · det (Cᵀ C)`

whenever `dim F' = dim F` (`LinearMap.det_comp_adjoint_eq_mul_det_adjoint_comp_self`): indeed
`M = (M k) (kᵀ - K jᵀ)`, so that `M Mᵀ = (M k) (1 + K Kᵀ) (M k)ᵀ` and `Cᵀ C = 1 + Kᵀ K`, and
Sylvester's identity `det (1 + K Kᵀ) = det (1 + Kᵀ K)` (`LinearMap.det_one_add_comp_comm`) ends
the proof.  For `F' = F`, `det ((M k) (M k)ᵀ) = |det (M k)|²`
(`LinearMap.det_comp_adjoint_eq_sq_det_mul_det_adjoint_comp_self`).

This is the Jacobian of a linear constraint `M x = 0` solved for some of the coordinates of `x`
(Supplement `S-prop:current-terms`(a), (b): the constraint `δ(L Q̃ B')` is solved by the
parametrisation `B' = 𝒫 B''` of Core `def:unit-average`(iii), the central bonds `c` in terms of
the star bonds, with the Jacobian `∏_c |det (L q_c)|⁻¹`): the Gaussian integral under the
constraint, `det (M Mᵀ)^{-1/2}`, is the Gaussian integral over the parameters, `det (Cᵀ C)^{-1/2}`,
times the Jacobian `|det (M k)|⁻¹` of the solved coordinates.

## Main statements

* `LinearMap.adjoint_comp_self_eq_of_norm_eq`: `Tᵀ T = T'ᵀ T'` when `‖T x‖ = ‖T' x‖`.
* `LinearMap.det_adjoint_comp_self_eq_of_norm_eq`: `det (Tᵀ T) = det (T'ᵀ T')` when
  `‖T x‖ = ‖T' (R x)‖` for a linear isometry equivalence `R`.
* `LinearMap.det_comp_adjoint_eq_mul_det_adjoint_comp_self`: `det (M Mᵀ) =
  det ((M k) (M k)ᵀ) det (Cᵀ C)`.
* `LinearMap.det_comp_adjoint_eq_norm_sq_det_mul_det_adjoint_comp_self`,
  `LinearMap.det_comp_adjoint_eq_sq_det_mul_det_adjoint_comp_self`: the same with `|det (M k)|²`.

## References

* Supplement `S-prop:current-terms`(a), (b).
* Core `def:unit-average`(iii).
-/

@[expose] public section

open Function Module

namespace LinearMap

variable {𝕜 E S F F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [FiniteDimensional 𝕜 F']

/-- **A Gram operator is determined by its quadratic form**: if `‖T x‖ = ‖T' x‖` for every `x`,
then `Tᵀ T = T'ᵀ T'` (`LinearMap.IsSymmetric.ext_of_inner_map_self`). -/
theorem adjoint_comp_self_eq_of_norm_eq {T : E →ₗ[𝕜] F} {T' : E →ₗ[𝕜] F'}
    (h : ∀ x, ‖T x‖ = ‖T' x‖) : T.adjoint ∘ₗ T = T'.adjoint ∘ₗ T' :=
  (isPositive_adjoint_comp_self T).isSymmetric.ext_of_inner_map_self
    (isPositive_adjoint_comp_self T').isSymmetric fun x ↦ by
      rw [comp_apply, comp_apply, adjoint_inner_left, adjoint_inner_left,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h]

/-- **The determinant of a Gram operator is invariant under isometries of its quadratic form**: if
`‖T x‖ = ‖T' (R x)‖` for a linear isometry equivalence `R : E ≃ E'`, then
`det (Tᵀ T) = det (T'ᵀ T')`, as `Tᵀ T = R⁻¹ (T'ᵀ T') R` (`adjoint_comp_self_eq_of_norm_eq`). -/
theorem det_adjoint_comp_self_eq_of_norm_eq {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] [FiniteDimensional 𝕜 E'] (R : E ≃ₗᵢ[𝕜] E') {T : E →ₗ[𝕜] F}
    {T' : E' →ₗ[𝕜] F'} (h : ∀ x, ‖T x‖ = ‖T' (R x)‖) :
    LinearMap.det (T.adjoint ∘ₗ T) = LinearMap.det (T'.adjoint ∘ₗ T') := by
  rw [adjoint_comp_self_eq_of_norm_eq (T' := T' ∘ₗ R.toLinearMap) h, adjoint_comp,
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm, comp_assoc, ← comp_assoc _ T',
    ← det_conj (T'.adjoint ∘ₗ T') R.symm.toLinearEquiv]
  rfl

/-- **The Jacobian of a graph parametrisation of a kernel**: for an orthogonal decomposition
`E = j(S) ⊕ k(F')` by isometric embeddings (`jᵀ j = 1`, `kᵀ k = 1`, `j jᵀ + k kᵀ = 1`, so
that `kᵀ j = 0`), a map `M : E → F` with `dim F' = dim F`, and a map `C : S → E` into its kernel
which is a graph over the first factor (`M C = 0`, `jᵀ C = 1`),
`det (M Mᵀ) = det ((M k) (M k)ᵀ) det (Cᵀ C)`. -/
theorem det_comp_adjoint_eq_mul_det_adjoint_comp_self {M : E →ₗ[𝕜] F} {C : S →ₗ[𝕜] E}
    {j : S →ₗ[𝕜] E} {k : F' →ₗ[𝕜] E} (hj : j.adjoint ∘ₗ j = 1) (hk : k.adjoint ∘ₗ k = 1)
    (hjk : j ∘ₗ j.adjoint + k ∘ₗ k.adjoint = 1)
    (hF : finrank 𝕜 F' = finrank 𝕜 F) (hMC : M ∘ₗ C = 0) (hjC : j.adjoint ∘ₗ C = 1) :
    LinearMap.det (M ∘ₗ M.adjoint) =
      LinearMap.det ((M ∘ₗ k) ∘ₗ (M ∘ₗ k).adjoint) * LinearMap.det (C.adjoint ∘ₗ C) := by
  set K := k.adjoint ∘ₗ C
  set T := M ∘ₗ k
  have hj' (s : S) : j.adjoint (j s) = s := LinearMap.congr_fun hj s
  have hk' (f : F') : k.adjoint (k f) = f := LinearMap.congr_fun hk f
  have hsum (y : E) : j (j.adjoint y) + k (k.adjoint y) = y := LinearMap.congr_fun hjk y
  -- `kᵀ = kᵀ (j jᵀ + k kᵀ) = kᵀ j jᵀ + kᵀ`, so `kᵀ j jᵀ = 0`, and `kᵀ j = kᵀ j jᵀ j = 0`
  have hkj' (s : S) : k.adjoint (j s) = 0 := by
    have h := congrArg k.adjoint (hsum (j s))
    rwa [map_add, hk', hj', add_eq_right] at h
  have hjk' (f : F') : j.adjoint (k f) = 0 := by
    refine ext_inner_left 𝕜 fun s ↦ ?_
    rw [adjoint_inner_right, ← adjoint_inner_left, hkj', inner_zero_left, inner_zero_right]
  have hCs (s : S) : C s = j s + k (K s) := by
    conv_lhs => rw [← hsum (C s)]
    rw [← comp_apply j.adjoint C, hjC]
    rfl
  have hMj (s : S) : M (j s) = -T (K s) := by
    have h := LinearMap.congr_fun hMC s
    rw [comp_apply, hCs, map_add, LinearMap.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left h
  set Nm := k.adjoint - K ∘ₗ j.adjoint
  have hM : M = T ∘ₗ Nm := by
    refine LinearMap.ext fun y ↦ ?_
    conv_lhs => rw [← hsum y]
    simp only [Nm, T, map_add, hMj, comp_apply, LinearMap.sub_apply, map_sub]
    abel
  have hNN : Nm ∘ₗ Nm.adjoint = 1 + K ∘ₗ K.adjoint := by
    refine LinearMap.ext fun f ↦ ?_
    simp only [Nm, map_sub, adjoint_comp, adjoint_adjoint, comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, one_apply_eq_self, hk', hkj', hjk', hj', map_zero, zero_sub,
      sub_neg_eq_add, sub_zero]
  have hCC : C.adjoint ∘ₗ C = 1 + K.adjoint ∘ₗ K := by
    have hC : C = j + k ∘ₗ K := LinearMap.ext fun s ↦ hCs s
    refine LinearMap.ext fun s ↦ ?_
    conv_lhs => rw [hC]
    simp only [map_add, adjoint_comp, comp_apply, LinearMap.add_apply, one_apply_eq_self, hj',
      hjk', hkj', hk', map_zero, add_zero, zero_add]
  have hMM : M ∘ₗ M.adjoint = T ∘ₗ (1 + K ∘ₗ K.adjoint) ∘ₗ T.adjoint := by
    rw [hM, adjoint_comp, comp_assoc, ← comp_assoc _ _ Nm, hNN]
  have hT := det_adjoint_comp_comp_of_finrank_eq T.adjoint (1 + K ∘ₗ K.adjoint) (by rw [hF])
  rw [adjoint_adjoint] at hT
  rw [hMM, hT, hCC, det_one_add_comp_comm]

/-- **The Jacobian of a graph parametrisation of a kernel, with the solved block square**: for
`F' = F`, `det (M Mᵀ) = |det (M k)|² det (Cᵀ C)`
(`det_comp_adjoint_eq_mul_det_adjoint_comp_self`). -/
theorem det_comp_adjoint_eq_norm_sq_det_mul_det_adjoint_comp_self {M : E →ₗ[𝕜] F}
    {C : S →ₗ[𝕜] E} {j : S →ₗ[𝕜] E} {k : F →ₗ[𝕜] E} (hj : j.adjoint ∘ₗ j = 1)
    (hk : k.adjoint ∘ₗ k = 1) (hjk : j ∘ₗ j.adjoint + k ∘ₗ k.adjoint = 1) (hMC : M ∘ₗ C = 0)
    (hjC : j.adjoint ∘ₗ C = 1) :
    LinearMap.det (M ∘ₗ M.adjoint) =
      (‖LinearMap.det (M ∘ₗ k)‖ ^ 2 : 𝕜) * LinearMap.det (C.adjoint ∘ₗ C) := by
  rw [det_comp_adjoint_eq_mul_det_adjoint_comp_self hj hk hjk rfl hMC hjC, det_comp,
    det_adjoint, RCLike.mul_conj]

/-- **The Jacobian of a graph parametrisation of a kernel, over `ℝ`**: for `F' = F`,
`det (M Mᵀ) = det (M k)² det (Cᵀ C)` (`det_comp_adjoint_eq_norm_sq_det_mul_det_adjoint_comp_self`).
-/
theorem det_comp_adjoint_eq_sq_det_mul_det_adjoint_comp_self
    {E S F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {M : E →ₗ[ℝ] F} {C : S →ₗ[ℝ] E} {j : S →ₗ[ℝ] E} {k : F →ₗ[ℝ] E}
    (hj : j.adjoint ∘ₗ j = 1) (hk : k.adjoint ∘ₗ k = 1)
    (hjk : j ∘ₗ j.adjoint + k ∘ₗ k.adjoint = 1) (hMC : M ∘ₗ C = 0) (hjC : j.adjoint ∘ₗ C = 1) :
    LinearMap.det (M ∘ₗ M.adjoint) =
      LinearMap.det (M ∘ₗ k) ^ 2 * LinearMap.det (C.adjoint ∘ₗ C) := by
  rw [det_comp_adjoint_eq_norm_sq_det_mul_det_adjoint_comp_self hj hk hjk hMC hjC]
  simp only [RCLike.ofReal_real_eq_id, _root_.id_eq, Real.norm_eq_abs, sq_abs]

end LinearMap
