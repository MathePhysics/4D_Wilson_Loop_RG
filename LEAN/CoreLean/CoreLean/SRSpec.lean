module

public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-!
# The spectral decomposition for a positive definite form

`exists_eigenbasis_of_form`: on a finite-dimensional real vector space with a symmetric positive definite bilinear
form `B`, an operator `T` with `B(Tu, v) = B(u, Tv)` has a `B`-orthonormal basis of eigenvectors. The space carries no
norm of its own; the inner product space structure of `B` is used inside the proof only.
-/

namespace CoreLean
namespace SRSpec

theorem exists_eigenbasis_of_form {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ u v, B u v = B v u) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (T : V →ₗ[ℝ] V) (hT : ∀ u v, B (T u) v = B u (T v)) :
    ∃ (n : ℕ) (e : Module.Basis (Fin n) ℝ V) (l : Fin n → ℝ),
      (∀ i, T (e i) = l i • e i) ∧ ∀ i j, B (e i) (e j) = if i = j then 1 else 0 := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun u v => B u v
      conj_inner_symm := fun x y => by simp [hsymm]
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · subst hx; simp
        · exact (hpos x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra h
        exact (hpos x h).ne' hx }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hTs : T.IsSymmetric := fun u v => hT u v
  let b := hTs.eigenvectorBasis rfl
  refine ⟨_, b.toBasis, hTs.eigenvalues rfl, fun i => ?_, fun i j => ?_⟩
  · rw [OrthonormalBasis.coe_toBasis]
    have h := hTs.apply_eigenvectorBasis rfl i
    rw [RCLike.ofReal_real_eq_id, id_eq] at h
    exact h
  · rw [OrthonormalBasis.coe_toBasis]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j

/-- **The inverse square root through the eigenvectors**: for `T` symmetric and positive definite for `B`, an
operator `A` with `Av = l^{-1/2}v` for every eigenvector `v` of `T` with eigenvalue `l > 0` satisfies `A²T = I`,
`AT = TA`, is symmetric for `B`, and is positive definite. -/
theorem sqrt_of_eigen {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ u v, B u v = B v u) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (T : V →ₗ[ℝ] V) (hT : ∀ u v, B (T u) v = B u (T v)) (hTpos : ∀ v, v ≠ 0 → 0 < B (T v) v)
    (A : V →ₗ[ℝ] V) (hA : ∀ v (l : ℝ), 0 < l → T v = l • v → A v = (1 / Real.sqrt l) • v) :
    (∀ v, A (A (T v)) = v) ∧ (∀ v, A (T v) = T (A v)) ∧ (∀ u v, B (A u) v = B u (A v)) ∧
      ∀ v, v ≠ 0 → 0 < B (A v) v := by
  obtain ⟨n, e, l, he, hB⟩ := exists_eigenbasis_of_form B hsymm hpos T hT
  have hl : ∀ i, 0 < l i := fun i => by
    have h := hTpos (e i) (e.ne_zero i)
    simpa [he i, hB i i] using h
  have hAe : ∀ i, A (e i) = (1 / Real.sqrt (l i)) • e i := fun i => hA (e i) (l i) (hl i) (he i)
  have hsq : ∀ i, Real.sqrt (l i) ^ 2 = l i := fun i => Real.sq_sqrt (hl i).le
  have hs0 : ∀ i, 0 < Real.sqrt (l i) := fun i => Real.sqrt_pos.2 (hl i)
  -- `A²T = I`
  have h1 : A ∘ₗ A ∘ₗ T = LinearMap.id := e.ext fun i => by
    simp only [LinearMap.comp_apply, he i, map_smul, hAe i, smul_smul, LinearMap.id_apply]
    have : l i * (1 / Real.sqrt (l i)) * (1 / Real.sqrt (l i)) = 1 := by
      have := hs0 i
      field_simp
      rw [hsq i]
    rw [this, one_smul]
  -- `AT = TA`
  have h2 : A ∘ₗ T = T ∘ₗ A := e.ext fun i => by
    simp only [LinearMap.comp_apply, he i, map_smul, hAe i, smul_smul, mul_comm]
  -- the symmetric operators `A` and `C` with `C² = A`
  set q := fun i => Real.sqrt (Real.sqrt (l i)) with hqdef
  have hq0 : ∀ i, 0 < q i := fun i => Real.sqrt_pos.2 (hs0 i)
  have hqq : ∀ i, q i ^ 2 = Real.sqrt (l i) := fun i => Real.sq_sqrt (hs0 i).le
  let C := e.constr ℝ (fun i => (1 / q i) • e i)
  let D := e.constr ℝ (fun i => q i • e i)
  have hCe : ∀ i, C (e i) = (1 / q i) • e i := fun i => e.constr_basis ℝ _ i
  have hDe : ∀ i, D (e i) = q i • e i := fun i => e.constr_basis ℝ _ i
  have hDC : ∀ v, D (C v) = v := by
    have : D ∘ₗ C = LinearMap.id := e.ext fun i => by
      simp only [LinearMap.comp_apply, hCe i, map_smul, hDe i, smul_smul, LinearMap.id_apply]
      rw [one_div_mul_cancel (hq0 i).ne', one_smul]
    exact fun v => congrArg (fun F : V →ₗ[ℝ] V => F v) this
  have hAC : ∀ v, A v = C (C v) := by
    have : A = C ∘ₗ C := e.ext fun i => by
      simp only [LinearMap.comp_apply, hCe i, map_smul, hAe i, smul_smul]
      congr 1
      rw [← hqq i]
      have := hq0 i
      field_simp
    exact fun v => congrArg (fun F : V →ₗ[ℝ] V => F v) this
  have hsymmOf : ∀ (F : V →ₗ[ℝ] V) (c : Fin n → ℝ), (∀ i, F (e i) = c i • e i) →
      ∀ u v, B (F u) v = B u (F v) := by
    intro F c hF u v
    have : B.comp F = B.compl₂ F := LinearMap.ext_basis e e fun i j => by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, hF i, hF j, map_smul, LinearMap.smul_apply,
        smul_eq_mul, hB i j]
      split_ifs with h
      · subst h; rfl
      · simp
    exact congrArg (fun F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ => F u v) this
  refine ⟨fun v => congrArg (fun F : V →ₗ[ℝ] V => F v) h1, fun v => congrArg (fun F : V →ₗ[ℝ] V => F v) h2,
    hsymmOf A _ hAe, fun v hv => ?_⟩
  rw [hAC v, hsymmOf C _ hCe]
  refine hpos (C v) fun h => hv ?_
  rw [← hDC v, h, map_zero]

end SRSpec
end CoreLean
