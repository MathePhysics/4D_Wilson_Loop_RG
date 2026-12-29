module

public import CoreLean.WilsonLoop.Core.OneLoopTadpoleBubble
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.JetBoundsDeriv
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.JetBoundsMatrix
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension

/-!
# Bounds on the derivatives of the one-loop integrand from those of its vertices

Supplement `S-prop:bare-polarisation`, Step 3: "a derivative in `ξ` costs at most one factor
`a⁻¹`".  With the propagator `1`, the one-loop integrand `oneLoopSymbol 1 s₁ s₁' s₂ (p', p)` is the
trace of the vertex of second order `s₂(p', p)` minus the trace of the product of the vertices of
first order `s₁'(p' + p, p) s₁(p', p)` (`oneLoopSymbol_one`).  So if, as functions of the external
momentum `p`, the vertices have jet bounds with the weights `w₂`, `w₁'`, `w₁` and a common cost
`κ` of a derivative (`IsBigOJet`), the integrand has jet bounds with the weight
`|w₂| + |w₁' w₁|` and the cost `κ`: the trace is a continuous linear form and the product of the
vertices a bounded bilinear map (Leibniz's rule, `IsBigOJet.bilinear`).

## Main statements

* `isBigOJet_oneLoopSymbol_one`: the jet bounds of the one-loop integrand with the propagator `1`
  from those of its vertices.

## Implementation notes

The matrices carry the `L²` operator norm (`Matrix.Norms.L2Operator`), as in
`Core/OneLoopSymbolBounds.lean`; the vertices carry the operator norm of
`LinearMap.toContinuousLinearMap`.  The derivatives are real (`iteratedFDeriv ℝ`) in the momentum.
-/

@[expose] public section

open Asymptotics Filter Module
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {α P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ} {l : Filter α}
  {x : α → P} {κ : α → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- The trace of the endomorphisms of `W`, as a real continuous linear form on the operators. -/
private def traceCLM : (W →L[ℂ] W) →L[ℝ] ℂ :=
  (LinearMap.toContinuousLinearMap (LinearMap.trace ℂ W ∘ₗ
    (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := W) (F' := W)).symm.toLinearMap)).restrictScalars
      ℝ

private theorem traceCLM_apply (A : Module.End ℂ W) :
    traceCLM (LinearMap.toContinuousLinearMap A) = LinearMap.trace ℂ W A := by
  simp [traceCLM]

/-- **The jet bounds of the one-loop integrand with the propagator `1`** (Supplement
`S-prop:bare-polarisation`, Step 3: "a derivative in `ξ` costs at most one factor `a⁻¹`"): along a
filter on the pairs `(p', p) = (x' a, x a)`, if as functions of the external momentum `p` the
vertices `s₁(p', p)`, `s₁'(p' + p, p)` and `s₂(p', p)` have jet bounds of order `n` with the weights
`w₁`, `w₁'`, `w₂` and the cost `κ`, in operator norm, then so has the integrand
`oneLoopSymbol 1 s₁ s₁' s₂ p' p`, with the weight `|w₂| + |w₁' w₁|`: the tadpole and the bubble
(`oneLoopSymbol_one`). -/
theorem isBigOJet_oneLoopSymbol_one {s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W}
    {s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W} {x' : α → P} {w₁ w₁' w₂ : α → ℝ}
    (h₁ : ∀ ν X, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (s₁ (x' a) p ν X)) x w₁ κ)
    (h₁' : ∀ μ X, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (s₁' (x' a + p) p μ X)) x w₁' κ)
    (h₂ : ∀ μ ν X, IsBigOJet ℝ n l
      (fun a p ↦ LinearMap.toContinuousLinearMap (s₂ (x' a) p μ ν X)) x w₂ κ) :
    IsBigOJet ℝ n l (fun a p ↦ oneLoopSymbol (fun _ ↦ 1) s₁ s₁' s₂ (x' a) p) x
      (fun a ↦ ‖w₂ a‖ + ‖w₁' a * w₁ a‖) κ := by
  refine IsBigOJet.matrix_of_apply fun μ ν ↦ ?_
  simp only [oneLoopSymbol_one, Matrix.sub_apply, oneLoopTadpoleNumerator,
    oneLoopBubbleNumerator, Matrix.of_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  refine IsBigOJet.clm_comp (IsBigOJet.sum fun i _ ↦ ?_)
    ((ContinuousLinearMap.mul ℂ ℂ (finrank ℝ E : ℂ)⁻¹).restrictScalars ℝ)
  set X := stdOrthonormalBasis ℝ E i
  have hw : ∀ {w : α → ℝ}, (∀ a, ‖w a‖ ≤ ‖w₂ a‖ + ‖w₁' a * w₁ a‖) →
      w =O[l] fun a ↦ ‖w₂ a‖ + ‖w₁' a * w₁ a‖ := fun hle ↦
    isBigO_of_le l fun a ↦ (hle a).trans (le_abs_self _)
  have ht := ((h₂ μ ν X).clm_comp traceCLM).trans_isBigO
    (hw fun a ↦ le_add_of_nonneg_right (norm_nonneg _))
  have hb := (((h₁' μ X).compL (h₁ ν X)).clm_comp traceCLM).trans_isBigO
    (hw fun a ↦ le_add_of_nonneg_left (norm_nonneg _))
  refine (ht.sub hb).congr (Eventually.of_forall fun a ↦ Eventually.of_forall fun y ↦ ?_)
  simp only [traceCLM_apply, ← LinearMap.toContinuousLinearMap_comp, Module.End.mul_eq_comp]

end CoreLean.WilsonLoop
