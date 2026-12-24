module

public import CoreLean.TacticBase
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

/-! # `lem:near-part-space`: the split

BALABAN_CORE.tex (`959793639893`), proof of `lem:near-part-space`, "The split": "By the linearity of the derivative and
the fundamental theorem of calculus along the segment from `B_Q` to `B(t) = B_Q + B_o`, which lies in `P_Q`,
`DΦ_□(B(t))[δB(t)] = DΦ_□(B_Q)[δB_Q] + DΦ_□(B(t))[δB_o] + ∫₀¹D²Φ_□(B_Q + sB_o)[B_o, δB_Q] ds`."

`split_bound`: in the form of the bound which the proof uses, for a function `f` twice differentiable at the points
`b_Q + sb_o`, `s ∈ [0, 1]`: `‖Df(b_Q + b_o)[d_Q + d_o] − Df(b_Q)[d_Q]‖ ⩽ A₁ + A₂` if `‖Df(b_Q + b_o)[d_o]‖ ⩽ A₁` and
`‖D²f(b_Q + sb_o)[b_o, d_Q]‖ ⩽ A₂` on the segment (the mean value inequality in the place of the integral). -/

open Set Metric

noncomputable section

namespace CoreLean
namespace NearPartSplit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The split, as a bound** (see the module documentation). -/
theorem split_bound (f : E → ℂ) (bQ bo dQ dO : E) {A₁ A₂ : ℝ}
    (hc : ∀ s ∈ segment ℝ (0 : ℂ) 1, ContDiffAt ℂ 2 f (bQ + s • bo))
    (h1 : ‖fderiv ℂ f (bQ + bo) dO‖ ≤ A₁)
    (h2 : ∀ s ∈ segment ℝ (0 : ℂ) 1, ‖iteratedFDeriv ℂ 2 f (bQ + s • bo) ![bo, dQ]‖ ≤ A₂) :
    ‖fderiv ℂ f (bQ + bo) (dQ + dO) - fderiv ℂ f bQ dQ‖ ≤ A₁ + A₂ := by
  -- `g(s) = Df(b_Q + sb_o)[d_Q]` and its derivative `D²f(b_Q + sb_o)[b_o, d_Q]`
  have hg : ∀ s ∈ segment ℝ (0 : ℂ) 1, HasDerivWithinAt (fun s : ℂ => fderiv ℂ f (bQ + s • bo) dQ)
      (iteratedFDeriv ℂ 2 f (bQ + s • bo) ![bo, dQ]) (segment ℝ (0 : ℂ) 1) s := fun s hs => by
    have hd : DifferentiableAt ℂ (fderiv ℂ f) (bQ + s • bo) :=
      ((hc s hs).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hl : HasDerivAt (fun s : ℂ => bQ + s • bo) bo s := by
      simpa using ((hasDerivAt_id s).smul_const bo).const_add bQ
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt s hl
    have happ : HasDerivAt (fun s : ℂ => fderiv ℂ f (bQ + s • bo) dQ) (fderiv ℂ (fderiv ℂ f) (bQ + s • bo) bo dQ) s := by
      exact (ContinuousLinearMap.apply ℂ ℂ dQ).hasFDerivAt.comp_hasDerivAt s hcomp
    rw [iteratedFDeriv_two_apply]
    exact happ.hasDerivWithinAt
  have h0 : (0 : ℂ) ∈ segment ℝ (0 : ℂ) 1 := left_mem_segment ℝ 0 1
  have h1' : (1 : ℂ) ∈ segment ℝ (0 : ℂ) 1 := right_mem_segment ℝ 0 1
  have hmv := (convex_segment (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg h2 h0 h1'
  simp only [one_smul, zero_smul, add_zero, sub_zero, norm_one, mul_one] at hmv
  have hd1 : DifferentiableAt ℂ f (bQ + bo) := by
    have := (hc 1 h1').differentiableAt (by norm_num); simpa using this
  rw [map_add]
  calc ‖fderiv ℂ f (bQ + bo) dQ + fderiv ℂ f (bQ + bo) dO - fderiv ℂ f bQ dQ‖
      = ‖fderiv ℂ f (bQ + bo) dO + (fderiv ℂ f (bQ + bo) dQ - fderiv ℂ f bQ dQ)‖ := by ring_nf
    _ ≤ ‖fderiv ℂ f (bQ + bo) dO‖ + ‖fderiv ℂ f (bQ + bo) dQ - fderiv ℂ f bQ dQ‖ := norm_add_le _ _
    _ ≤ A₁ + A₂ := add_le_add h1 hmv

end NearPartSplit
end CoreLean

end
