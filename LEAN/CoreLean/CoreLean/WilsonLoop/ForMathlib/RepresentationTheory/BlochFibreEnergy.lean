module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormEnergy
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibreNorm

/-!
# The Bloch fibres of a covariance between two sources

An operator `B'^* C̃ B` on the functions on a finite set, `C` the covariance of a positive precision
`T` under a constraint, has bounded Bloch fibres once the sources `B x` and `B' y` of the Bloch
fields `x` and `y` are bounded by the energy `⟨Y, T Y⟩^{1/2}` of the fields `Y` they generate.

## Main statements

* `RealForm.norm_blochFibre_adjoint_comp_constrainedCovariance_comp_le`.
-/

@[expose] public section

open AddAction Representation
open scoped InnerProductSpace

noncomputable section

namespace RealForm

variable {H D X E V W W' W₁ : Type*} [AddCommGroup H] [Fintype H] [AddAction H X]
  [Fintype D] [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [AddCommGroup W₁] [Module ℂ W₁]

/-- **The Bloch fibre of a covariance between two sources**: let `C` be the covariance of the
positive precision `T` under a constraint and `B`, `B'` two maps into its space.  If for the fields
`x` of the character `χ` the source `B x` satisfies
`|⟨B x, Y⟩| ≤ κ |H|^{1/2} ‖x‖_∞ ⟨Y, T̃ Y⟩^{1/2}` at `Y = C̃ B x`, and `B'` the same with `κ'` for
the fields of `χ'`, then the fibre of `B'^* C̃ B` at `χ` is bounded by `b² κ' κ`. -/
theorem norm_blochFibre_adjoint_comp_constrainedCovariance_comp_le (e : RealForm E V)
    (c : FundamentalChart H D X) (e' : RealForm W W₁) {T : Module.End ℝ W} {Q : W →ₗ[ℝ] W'}
    (hT : T.IsPositive) (hu : IsUnit T) (hS : IsUnit (T.averageCovariance Q)) {b κ κ' : ℝ}
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hb : ∀ v, ‖v‖ ≤ b * ‖e.toWithInner v‖) {χ χ' : AddChar H ℂ}
    {B B' : (X → V) →ₗ[ℂ] W₁}
    (hM : ∀ x ∈ (translation ℂ V H X).isotypic χ,
      (RealForm.piLp (fun _ : X ↦ e) 2).adjoint e' B'
        (e'.extendHom e' (T.constrainedCovariance Q) (B x)) ∈ (translation ℂ V H X).isotypic χ')
    (hB : ∀ x ∈ (translation ℂ V H X).isotypic χ,
      ‖e'.sesqExtend (innerₗ W) (B x) (e'.extend (T.constrainedCovariance Q) (B x))‖ ≤
        κ * (√(Fintype.card H) * ‖x‖) *
          √(⟪e'.toWithInner (e'.extend (T.constrainedCovariance Q) (B x)),
            e'.toWithInner (e'.extend T (e'.extend (T.constrainedCovariance Q) (B x)))⟫_ℂ).re)
    (hB' : ∀ y ∈ (translation ℂ V H X).isotypic χ',
      ‖e'.sesqExtend (innerₗ W) (B' y) (e'.extend (T.constrainedCovariance Q) (B' y))‖ ≤
        κ' * (√(Fintype.card H) * ‖y‖) *
          √(⟪e'.toWithInner (e'.extend (T.constrainedCovariance Q) (B' y)),
            e'.toWithInner (e'.extend T (e'.extend (T.constrainedCovariance Q) (B' y)))⟫_ℂ).re) :
    ‖LinearMap.toContinuousLinearMap (blochFibre c c χ
      ((RealForm.piLp (fun _ : X ↦ e) 2).adjoint e' B' ∘ₗ
        e'.extendHom e' (T.constrainedCovariance Q) ∘ₗ B))‖ ≤ b ^ 2 * (κ' * κ) := by
  refine e.norm_toContinuousLinearMap_blochFibre_le_of_sesqExtend c (by positivity) hb hM
    fun x hx y hy ↦ ?_
  have hH : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have h := e'.norm_sesqExtend_constrainedCovariance_le hT hu hS (by positivity) (by positivity)
    (hB x hx) (hB' y hy)
  have ha := (RealForm.piLp (fun _ : X ↦ e) 2).isAdjointPair_adjoint e' B' y
    (e'.extend (T.constrainedCovariance Q) (B x))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extendHom_self, ← conj_sesqExtend_inner, ← ha,
    norm_mul, RCLike.norm_conj, ← e'.conj_sesqExtend_inner, RCLike.norm_conj, norm_inv,
    Complex.norm_natCast, inv_mul_le_iff₀ hH]
  refine h.trans_eq ?_
  calc _ = (√(Fintype.card H) * √(Fintype.card H)) * (κ' * κ * ‖x‖ * ‖y‖) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hH.le]

end RealForm
