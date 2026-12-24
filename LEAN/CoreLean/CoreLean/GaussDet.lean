module

public import CoreLean.SRSpec
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Determinant

@[expose] public section

/-!
# The Gaussian integral and the logarithm of the determinant of a form

On a finite-dimensional real space `V` with a symmetric positive definite bilinear form `B`, for an operator `T` which
is symmetric and positive definite for `B`:

* `logdet_eq`: if `A v = log(l/γ)v` for every eigenvector `v` of `T` with eigenvalue `l > 0`, then
  `log det T = tr A + dim V · log γ` (both sides in an eigenbasis: `det T = ∏ l_i`, `tr A = Σ log(l_i/γ)`);
* `gauss_coords`: for a `B`-orthonormal basis `(e_i)`, the integral over `ℝ^d` with the Lebesgue measure of
  `exp(-½B(Σx_ie_i, T(Σx_ie_i)))` is `(2π)^{d/2}(det T)^{-1/2}`, by `integral_exp_neg_inner_div_two` on the Euclidean
  space, where `T` becomes the operator `Φ⁻¹TΦ`, `Φx = Σx_ie_i`, which has the same determinant.
-/

open MeasureTheory Real Module
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean
namespace GaussDet

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **`log det T = tr A + dim V · log γ`.** -/
theorem logdet_eq (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ u v, B u v = B v u) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (T : V →ₗ[ℝ] V) (hT : ∀ u v, B (T u) v = B u (T v)) (hTpos : ∀ v, v ≠ 0 → 0 < B (T v) v) {γ : ℝ}
    (hγ : 0 < γ) (A : V →ₗ[ℝ] V) (hA : ∀ v (l : ℝ), 0 < l → T v = l • v → A v = Real.log (l / γ) • v) :
    Real.log (LinearMap.det T) = LinearMap.trace ℝ V A + finrank ℝ V * Real.log γ := by
  obtain ⟨n, e, l, he, hB⟩ := SRSpec.exists_eigenbasis_of_form B hsymm hpos T hT
  have hl : ∀ i, 0 < l i := fun i => by
    have h := hTpos (e i) (e.ne_zero i)
    rw [he i, map_smul, LinearMap.smul_apply, smul_eq_mul, hB i i] at h
    simpa using h
  have hAe : ∀ i, A (e i) = Real.log (l i / γ) • e i := fun i => hA (e i) (l i) (hl i) (he i)
  -- the matrices in the eigenbasis are diagonal
  have hTm : LinearMap.toMatrix e e T = Matrix.diagonal l := by
    ext i j
    rw [LinearMap.toMatrix_apply, he j, map_smul, e.repr_self, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hAm : LinearMap.toMatrix e e A = Matrix.diagonal fun i => Real.log (l i / γ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hAe j, map_smul, e.repr_self, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [← LinearMap.det_toMatrix e, hTm, Matrix.det_diagonal, LinearMap.trace_eq_matrix_trace ℝ e, hAm,
    Matrix.trace_diagonal, finrank_eq_card_basis e, Fintype.card_fin,
    Real.log_prod fun i _ => (hl i).ne']
  rw [show (n : ℝ) * Real.log γ = ∑ _i : Fin n, Real.log γ by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_div (hl i).ne' hγ.ne']
  ring

omit [FiniteDimensional ℝ V] in
/-- **The Gaussian integral in the coordinates of a `B`-orthonormal basis.** -/
theorem gauss_coords (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ u v, B u v = B v u)
    (T : V →ₗ[ℝ] V) (hT : ∀ u v, B (T u) v = B u (T v)) (hTpos : ∀ v, v ≠ 0 → 0 < B (T v) v) {d : ℕ}
    (e : Module.Basis (Fin d) ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) :
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(B (∑ i, x i • e i) (T (∑ i, x i • e i))) / 2) =
      (2 * π) ^ ((d : ℝ) / 2) / √(LinearMap.det T) := by
  -- the coordinates of the orthonormal basis
  set Φ : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] V := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).trans e.equivFun.symm
  have hΦ : ∀ x : EuclideanSpace ℝ (Fin d), Φ x = ∑ i, x i • e i := fun x => by
    simp [Φ, Module.Basis.equivFun_symm_apply]
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪x, y⟫ = B (Φ x) (Φ y) := fun x y => by
    rw [hΦ, hΦ, PiLp.inner_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, he, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, RCLike.inner_apply, conj_trivial]
  set A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := (Φ.symm : V →ₗ[ℝ] _) ∘ₗ T ∘ₗ (Φ : _ →ₗ[ℝ] V)
  have hΦA : ∀ x, Φ (A x) = T (Φ x) := fun x => by simp [A]
  have hxA : ∀ x, ⟪x, A x⟫ = B (Φ x) (T (Φ x)) := fun x => by rw [hinner, hΦA]
  have hdet : LinearMap.det A = LinearMap.det T := by
    have := LinearMap.det_conj T Φ.symm
    simpa [A] using this
  have hApos : A.IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [hinner, hinner, hΦA, hΦA, hT]
    · rw [real_inner_comm, hxA]
      simp only [RCLike.re_to_real]
      by_cases hx : Φ x = 0
      · rw [hx, map_zero, map_zero, LinearMap.zero_apply]
      · exact (hTpos _ hx).le.trans (le_of_eq (by rw [hT, hsymm]))
  have hAunit : IsUnit A := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have h1 : Φ x ≠ 0 := fun h => hne (Φ.injective (h.trans (map_zero Φ).symm))
    have h2 := hTpos _ h1
    rw [hT, ← hΦA, hx, map_zero, map_zero] at h2
    exact lt_irrefl _ h2
  have hint := LinearMap.IsPositive.integral_exp_neg_inner_div_two hApos hAunit
  rw [finrank_euclideanSpace, Fintype.card_fin, hdet] at hint
  rw [← hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hxA, hΦ]

end GaussDet
end CoreLean
