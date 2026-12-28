module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Mul
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The derivative of `S N⁻¹ R^*` for families of operators

In the derivative of `S N⁻¹ R^*`, for families `S`, `R`, `N` of operators of real Hilbert spaces
with a symmetric `N`, the operators `S` and `R` occur only next to `N⁻¹`.

## Main statements

* `HasFDerivAt.exists_comp_ringInverse_comp_adjoint`: the derivative of `S N⁻¹ R^*`, by its values.
* `DifferentiableAt.adjoint_comp_self`: a square `f^* f` is differentiable where `f` is.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/Calculus/FDeriv/Mul.lean`, next to
`HasFDerivAt.clm_comp`.
-/

@[expose] public section

open ContinuousLinearMap

noncomputable section

variable {P E H K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable [CompleteSpace E] [CompleteSpace H] [CompleteSpace K]

omit [CompleteSpace K] in
/-- A square `f^* f` is differentiable where `f` is. -/
theorem DifferentiableAt.adjoint_comp_self {f : P → E →L[ℝ] H} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ ContinuousLinearMap.adjoint (f y) ∘L f y) x :=
  hf.adjoint.clm_comp hf

omit [CompleteSpace H] in
/-- **The derivative of `S N⁻¹ R^*`** for a symmetric `N`, on a vector, in terms of `S N⁻¹` and
`R N⁻¹`. -/
theorem HasFDerivAt.exists_comp_ringInverse_comp_adjoint {S : P → E →L[ℝ] H} {R : P → E →L[ℝ] K}
    {N : P → E →L[ℝ] E} {S' : P →L[ℝ] E →L[ℝ] H} {R' : P →L[ℝ] E →L[ℝ] K}
    {N' : P →L[ℝ] E →L[ℝ] E} (hS : HasFDerivAt S S' x) (hR : HasFDerivAt R R' x)
    (hN : HasFDerivAt N N' x) (hNs : adjoint (N x) = N x) (hu : IsUnit (N x)) :
    ∃ h' : P →L[ℝ] K →L[ℝ] H,
      HasFDerivAt (fun y ↦ S y ∘L Ring.inverse (N y) ∘L adjoint (R y)) h' x ∧ ∀ v, h' v =
        S' v ∘L adjoint (R x ∘L Ring.inverse (N x)) +
          (S x ∘L Ring.inverse (N x)) ∘L adjoint (R' v) -
          (S x ∘L Ring.inverse (N x)) ∘L N' v ∘L adjoint (R x ∘L Ring.inverse (N x)) := by
  have hG : adjoint (Ring.inverse (N x)) = Ring.inverse (N x) := by
    rw [← star_eq_adjoint, ← Ring.inverse_star, star_eq_adjoint, hNs]
  refine ⟨_, hS.clm_comp ((hN.ringInverse hu).clm_comp hR.adjoint), fun v ↦ ?_⟩
  change S x ∘L (Ring.inverse (N x) ∘L adjoint (R' v) +
    -(Ring.inverse (N x) ∘L N' v ∘L Ring.inverse (N x)) ∘L adjoint (R x)) +
      S' v ∘L Ring.inverse (N x) ∘L adjoint (R x) = _
  rw [adjoint_comp, hG]
  simp only [comp_add, comp_neg, comp_assoc]
  abel
