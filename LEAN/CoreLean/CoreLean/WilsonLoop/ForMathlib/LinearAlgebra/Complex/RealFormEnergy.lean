module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedCovarianceBound
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormCoercive
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormConj
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPosDef

/-!
# Energy estimates of real operators at the complex vectors

For a real inner product space `E` with the complexification `V`, bounds by the form of a real
operator pass to the complex extensions in the inner product space `RealForm.WithInner`.

## Main statements

* `RealForm.isPositive_conj_extend`: the extension of a positive operator is positive.
* `RealForm.sq_norm_toWithInner_extendHom_le_of_inner`: if `‖A x‖² ≤ C ⟪x, T x⟫` on `E`, then the
  extensions satisfy the same bound.
* `RealForm.norm_toWithInner_conjₛₗ`: the conjugation is an isometry.
* `RealForm.norm_sesqExtend_constrainedCovariance_le`: the form of a constrained covariance at two
  complex sources which are bounded by the energy.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace

namespace RealForm

variable {E E' V V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup V]
  [Module ℂ V] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [AddCommGroup V'] [Module ℂ V']
  (e : RealForm E V) (e' : RealForm E' V')

/-- **The conjugation of a complexification is an isometry** of the extended inner product. -/
@[simp]
theorem norm_toWithInner_conjₛₗ (v : V) : ‖e.toWithInner (e.conjₛₗ v)‖ = ‖e.toWithInner v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.surjective v
  rw [conjₛₗ_equiv, norm_toWithInner_sq, norm_toWithInner_sq]
  simp

/-- **A bound by the energy passes to the complex extensions**: if `‖A x‖² ≤ C ⟪x, T x⟫` on the real
form, then `‖Ã v‖² ≤ C Re ⟪v, T̃ v⟫` for the extended inner products. -/
theorem sq_norm_toWithInner_extendHom_le_of_inner {A : E →ₗ[ℝ] E'} {T : Module.End ℝ E} {C : ℝ}
    (h : ∀ x, ‖A x‖ ^ 2 ≤ C * ⟪x, T x⟫) (v : V) :
    ‖e'.toWithInner (e.extendHom e' A v)‖ ^ 2 ≤
      C * (⟪e.toWithInner v, e.toWithInner (e.extend T v)⟫_ℂ).re := by
  rw [inner_toWithInner, re_sesqExtend_extend_apply, real_inner_comm, real_inner_comm (e.imHom v),
    norm_toWithInner_sq, mul_add]
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.surjective v
  rw [extendHom_equiv, reHom_equiv, reHom_equiv, imHom_equiv, imHom_equiv]
  exact add_le_add (h a) (h b)

/-- **The complex extension of a positive operator is positive** for the extended inner
product. -/
theorem isPositive_conj_extend [FiniteDimensional ℝ E] {T : Module.End ℝ E} (hT : T.IsPositive) :
    (e.toWithInner.conj (e.extend T)).IsPositive := by
  refine e.isPositive_conj_iff.2 ⟨?_, fun v ↦ ?_⟩
  · rw [← extendHom_self, adjoint_extendHom, hT.adjoint_eq]
  · rw [re_sesqExtend_extend_apply]
    exact add_nonneg (hT.re_inner_nonneg_left _) (hT.re_inner_nonneg_left _)

/-- **The form of a constrained covariance at two sources bounded by the energy**: let `C` be the
covariance of the positive precision `T` under a constraint.  If the source `X` satisfies
`|b(X, Y)| ≤ κ b(Y, T̃ Y)^{1/2}` at `Y = C̃ X`, and `X'` the same with `κ'`, then
`|b(C̃ X, X')| ≤ κ κ'`, for the sesquilinear extension `b` of the inner product
(`LinearMap.IsPositive.norm_inner_apply_le_of_energy`). -/
theorem norm_sesqExtend_constrainedCovariance_le [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {T : Module.End ℝ E} {Q : E →ₗ[ℝ] E'} (hT : T.IsPositive) (hu : IsUnit T)
    (hS : IsUnit (T.averageCovariance Q)) {X X' : V} {κ κ' : ℝ} (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ')
    (hX : ‖e.sesqExtend (innerₗ E) X (e.extend (T.constrainedCovariance Q) X)‖ ≤
      κ * √(⟪e.toWithInner (e.extend (T.constrainedCovariance Q) X),
        e.toWithInner (e.extend T (e.extend (T.constrainedCovariance Q) X))⟫_ℂ).re)
    (hX' : ‖e.sesqExtend (innerₗ E) X' (e.extend (T.constrainedCovariance Q) X')‖ ≤
      κ' * √(⟪e.toWithInner (e.extend (T.constrainedCovariance Q) X'),
        e.toWithInner (e.extend T (e.extend (T.constrainedCovariance Q) X'))⟫_ℂ).re) :
    ‖e.sesqExtend (innerₗ E) (e.extend (T.constrainedCovariance Q) X) X'‖ ≤ κ' * κ := by
  have hC := e.isPositive_conj_extend (hT.constrainedCovariance Q)
  have hCT : (e.toWithInner.conj (e.extend (T.constrainedCovariance Q))) ∘ₗ
      (e.toWithInner.conj (e.extend T)) ∘ₗ
        (e.toWithInner.conj (e.extend (T.constrainedCovariance Q))) =
      e.toWithInner.conj (e.extend (T.constrainedCovariance Q)) := by
    rw [← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp]
    congr 1
    conv_rhs => rw [← LinearMap.constrainedCovariance_comp_comp_self hu hS]
    simp only [← extendHom_self, extendHom_comp (e' := e)]
  have hc (v : V) : ‖e.sesqExtend (innerₗ E) v (e.extend (T.constrainedCovariance Q) v)‖ =
      ‖⟪e.toWithInner v, e.toWithInner (e.extend (T.constrainedCovariance Q) v)⟫_ℂ‖ := by
    rw [← inner_conj_symm, inner_toWithInner, RCLike.norm_conj]
  rw [hc] at hX hX'
  rw [← inner_toWithInner]
  have h := hC.norm_inner_apply_le_of_energy hCT (x := e.toWithInner X') (x' := e.toWithInner X)
    hκ' hκ (by simpa using hX') (by simpa using hX)
  simpa using h

end RealForm
