module

public import CoreLean.WilsonLoop.Core.MinimiserChangeOfFrame
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeRow

/-!
# The gauge function of the derivative, as a function of its arguments

The derivative of a minimiser along its data is `ia₀(K - D_Wκ)W`, where `K` is the lift of the
derivative of the data and `W = (e^{ia₀A}U)^{gw}` is the minimiser in the frame `g`, with the
transformation `w` of the gauged move of `U` by `A` (Core, `eq:flow-derivative`).  The gauge function
`κ` is a function of the form `A`, the frame `g`, and the lift `K`.  It is holomorphic in these
arguments, and it has values in `𝔤` if they are real.

## Main definitions

* `CoreLean.RetainedVariational.moveGaugeFunction`: the gauge function `κ(A, g, K)`.

## Main statements

* `CoreLean.RetainedVariational.frameKappa_eq_moveGaugeFunction`.
* `CoreLean.RetainedVariational.analyticAt_moveGaugeFunction`.
* `CoreLean.RetainedVariational.moveGaugeFunction_mem_lie`.

## References

* Core `lem:complex-minimisers`, `eq:flow-derivative`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete WalkLocal
  BlockFormDirichlet RetainedGauge
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The gauge function `κ(A, g, K)`** (Core, `eq:flow-derivative`): the derivative of the
transformation of the gauged moves of `V = e^{ia₀A}U` in the direction `Ad_{gw}⁻¹K`, brought back by
`Ad_{gw}`, where `w` is the transformation of the gauged move of `U` by `A`. -/
def moveGaugeFunction (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S))
    (g : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (K : Form1 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Ad (g x * gaugedTransform S U (aC S • A) x)
    (moveGaugeDeriv S (AverageHolo.moveC U (aC S • A))
      (AdF1 (fun y ↦ (g y * gaugedTransform S U (aC S • A) y)⁻¹) K) x)

/-- The gauge function in the frame of the base is the function `κ(A, g, K)` at the lift `K`. -/
theorem frameKappa_eq_moveGaugeFunction {A K : Form1 N (SequenceAverages.N0 S)}
    {g : Site (SequenceAverages.N0 S) → (Mat)ˣ} {d : LBond S → Mat}
    (hK : K = AdF1 (fun x ↦ g x * gaugedTransform S U (aC S • A) x)
      (movedLift hG Ω U (aC S • A) d)) (x : Site (SequenceAverages.N0 S)) :
    frameKappa hG Ω U (aC S • A) g d x = moveGaugeFunction S U A g K x := by
  have h : AdF1 (fun y ↦ (g y * gaugedTransform S U (aC S • A) y)⁻¹) K =
      movedLift hG Ω U (aC S • A) d := by
    rw [hK]
    funext μ y
    simp only [AdF1, Ad_inv_Ad]
  rw [moveGaugeFunction, h, Ad_mul]
  rfl

/-- **The gauge function is holomorphic in the form, the frame and the lift** (Core,
`lem:gauged-bound`, `eq:flow-derivative`). -/
theorem analyticAt_moveGaugeFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A K : E → Form1 N (SequenceAverages.N0 S)}
    {g : E → Site (SequenceAverages.N0 S) → (Mat)ˣ} {e₀ : E} {C : ℝ}
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k j)
    (hcharts : HasMoveCharts G S U (A e₀) C) (hA : AnalyticAt ℂ A e₀)
    (hg : ∀ x, AnalyticAt ℂ (fun e ↦ (g e x : Mat)) e₀)
    (hK : ∀ μ x, AnalyticAt ℂ (fun e ↦ K e μ x) e₀) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun e ↦ moveGaugeFunction S U (A e) (g e) (K e) x) e₀ := by
  have hX : AnalyticAt ℂ (fun e ↦ aC S • A e) e₀ := hA.fun_const_smul
  have hV (μ : Fin 4) (y : Site (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun e ↦ (AverageHolo.moveC U (aC S • A e) μ y : Mat)) e₀ :=
    (RelativeAverage.moveC_analyticAt U (aC S • A e₀) μ y).comp_of_eq hX rfl
  have hw (y : Site (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun e ↦ (gaugedTransform S U (aC S • A e) y : Mat)) e₀ :=
    principalAdmissibleTransformation_analyticAt_on_determining_block S .mean
      (determiningBlockOfFine S y)
      (fun j hj ↦ hSize j (hj.trans_le (determiningBlockOfFine S y).property.1)) (fun _ ↦ U)
      (fun e ↦ AverageHolo.moveC U (aC S • A e)) e₀ (fun _ _ _ _ ↦ analyticAt_const)
      (fun μ z _ _ ↦ hV μ z) (hcharts.chart _) y (mem_determiningBlockOfFine S y)
  have hu (y : Site (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun e ↦ ((g e y * gaugedTransform S U (aC S • A e) y : (Mat)ˣ) : Mat)) e₀ := by
    simp only [Units.val_mul]
    exact (hg y).fun_mul (hw y)
  have hu' (y : Site (SequenceAverages.N0 S)) := RelativeAverage.inv_analyticAt (hu y)
  have hK' : AnalyticAt ℂ (fun e ↦
      AdF1 (fun y ↦ (g e y * gaugedTransform S U (aC S • A e) y)⁻¹) (K e)) e₀ := by
    refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun y ↦ ?_
    simp only [AdF1, Ad, inv_inv]
    exact ((hu' y).fun_mul (hK μ y)).fun_mul (hu y)
  have hmain := analyticAt_moveGaugeDeriv_family (U := U) (X := fun e ↦ aC S • A e) hSize hX
    hcharts.chart_move hK' x
  simp only [moveGaugeFunction, Ad]
  exact ((hu x).fun_mul hmain).fun_mul (hu' x)

/-- **The gauge function has values in `𝔤` at real arguments** (Core, `lem:complex-minimisers`). -/
theorem moveGaugeFunction_mem_lie {A K : Form1 N (SequenceAverages.N0 S)}
    {g : Site (SequenceAverages.N0 S) → (Mat)ˣ} {C : ℝ} (hcharts : HasMoveCharts G S U A C)
    (hreal : IsRealMove hG Ω U A) (hg : ∀ x, g x ∈ G.carrier) (hK : ∀ μ x, K μ x ∈ G.lie)
    (x : Site (SequenceAverages.N0 S)) : moveGaugeFunction S U A g K x ∈ G.lie := by
  have hu (y : Site (SequenceAverages.N0 S)) :
      g y * gaugedTransform S U (aC S • A) y ∈ G.carrier :=
    G.carrier.mul_mem (hg y) (hreal.transform_mem y)
  exact GaugeGroup.Ad_mem_lie (hu x) (hcharts.deriv_mem_lie hreal.form_mem _
    (fun μ y ↦ GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hu y)) (hK μ y)) x)

end CoreLean.RetainedVariational
