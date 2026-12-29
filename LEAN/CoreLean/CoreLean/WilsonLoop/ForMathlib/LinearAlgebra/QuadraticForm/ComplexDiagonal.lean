module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.OrthonormalEigenbasisOn
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussian

/-!
# A complex form with positive definite real part is diagonal in a real basis

For a symmetric complex-valued form `Q` on a finite-dimensional real space with positive definite
real part, the forms `Re Q` and `Im Q` are diagonal in one real basis.

## Main statements

* `ContinuousLinearMap.IsSymmForm.exists_basis_diagonal`: a basis in which `Q` is diagonal with the
  entries `1 + i t_k`.

## Implementation notes

The predicates `ContinuousLinearMap.IsSymmForm` and `ContinuousLinearMap.IsRePosDef` are defined
with the complex Gaussian integrals, in `ForMathlib/Probability/ComplexGaussian.lean`.
-/

@[expose] public section

open Complex Module

noncomputable section

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : E →L[ℝ] E →L[ℝ] ℂ}

/-- **A symmetric complex form with positive definite real part is diagonal in a real basis**, with
the entries `1 + i t_k`: the basis is orthonormal for `Re Q` and orthogonal for `Im Q` (the spectral
theorem for `(Re Q)⁻¹ Im Q`). -/
theorem IsSymmForm.exists_basis_diagonal (hs : Q.IsSymmForm) (hp : Q.IsRePosDef) :
    ∃ (b : Basis (Fin (finrank ℝ E)) ℝ E) (t : Fin (finrank ℝ E) → ℝ),
      ∀ i j, Q (b i) (b j) = if i = j then 1 + t i * I else 0 := by
  let R : LinearMap.BilinForm ℝ E := QuadraticMap.associated Q.reForm
  let J : LinearMap.BilinForm ℝ E := (compL ℝ E ℂ ℝ imCLM ∘L Q).toBilinForm
  have hR : ∀ x y, R x y = (Q x y).re := hs.associated_reForm
  have hJ : ∀ x y, J x y = (Q x y).im := fun _ _ ↦ rfl
  have hRs : R.IsSymm := ⟨QuadraticMap.associated_isSymm ℝ Q.reForm⟩
  have hRp : R.toQuadraticMap.PosDef := by
    rw [QuadraticMap.toQuadraticMap_associated]
    exact hp.posDef_reForm
  have hRn : R.Nondegenerate := hp.posDef_reForm.nondegenerate_associated
  -- the map `T = (Re Q)⁻¹ Im Q`, self-adjoint for `Re Q`
  let T : E →ₗ[ℝ] E := (R.toDual hRn).symm ∘ₗ J
  have hT : ∀ x y, R (T x) y = J x y := fun x y ↦
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hRn) _ _
  obtain ⟨m, v, t, hv, hvo, hvs⟩ := LinearMap.IsSelfAdjoint.exists_orthonormal_eigenbasis hRs hRp
    (T := T) fun x y ↦ by rw [hT, hR, hs, ← hR, hT, hJ, hJ, hs]
  have hli : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
    simpa [hvo] using congrArg (R (v i)) hg
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := fun x _ ↦ by
    rw [← hvs x]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  let b := Basis.mk hli hsp
  obtain rfl : finrank ℝ E = m := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  refine ⟨b, t, fun i j ↦ ?_⟩
  have h₁ : (Q (v i) (v j)).re = if i = j then 1 else 0 := (hR _ _).symm.trans (hvo i j)
  have h₂ : (Q (v i) (v j)).im = t i * if i = j then 1 else 0 := by
    rw [← hvo i j, ← hJ, ← hT, hv, LinearMap.map_smul₂, smul_eq_mul]
  rw [Basis.mk_apply, Basis.mk_apply]
  split_ifs at h₁ h₂ ⊢ <;> apply Complex.ext <;> simp [h₁, h₂]

end ContinuousLinearMap
