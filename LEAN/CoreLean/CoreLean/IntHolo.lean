module

public import CoreLean.TacticBase
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! # Holomorphy of an integral over `[0, 1]` with a parameter

`differentiableAt_integral_of_analyticAt`: for `G : ℂ × E → F` (`E` finite dimensional) analytic at every point
`(t, w₀)`, `t ∈ [0, 1]`, the function `w ↦ ∫₀¹ G(t, w) dt` is complex differentiable at `w₀`.

The set of the points of analyticity is open and contains the compact segment `[0, 1] × {w₀}`, hence a closed
`δ`-neighbourhood of it; on the compact set `[0, 1] × B̄(w₀, δ/2)` the derivative of `G`, continuous on the open set,
is bounded, and differentiation under the integral sign applies
(`intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`). This is used for the integrals over `t` of
`lem:cube-terms`. -/

open Set Metric Filter Topology
open scoped Interval

noncomputable section

namespace CoreLean
namespace IntHolo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **The integral over `[0, 1]` of an analytic family is complex differentiable** (see the module documentation). -/
theorem differentiableAt_integral_of_analyticAt (G : ℂ × E → F) (w₀ : E)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ G ((t : ℂ), w₀)) :
    DifferentiableAt ℂ (fun w => ∫ t in (0 : ℝ)..1, G ((t : ℂ), w)) w₀ := by
  set A := {p : ℂ × E | AnalyticAt ℂ G p} with hAdef
  have hAo : IsOpen A := isOpen_analyticAt ℂ G
  set γ : ℝ → ℂ × E := fun t => ((t : ℂ), w₀) with hγ
  have hγc : Continuous γ := (Complex.continuous_ofReal).prodMk continuous_const
  set K := γ '' Icc (0 : ℝ) 1 with hKdef
  have hKc : IsCompact K := isCompact_Icc.image hγc
  have hKA : K ⊆ A := by rintro _ ⟨t, ht, rfl⟩; exact hG t ht
  obtain ⟨δ, hδ, hδA⟩ := hKc.exists_cthickening_subset_open hAo hKA
  -- the points `(t, w)` with `t ∈ [0, 1]`, `‖w − w₀‖ ⩽ δ`
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall w₀ δ, ((t : ℂ), w) ∈ A := fun t ht w hw => by
    refine hδA (mem_cthickening_of_dist_le _ (γ t) δ K ⟨t, ht, rfl⟩ ?_)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact mem_closedBall.1 hw
  set F' : E → ℝ → E →L[ℂ] F := fun w t => (fderiv ℂ G ((t : ℂ), w)).comp (ContinuousLinearMap.inr ℂ ℂ E)
    with hF'
  -- the derivative of `G` is continuous on `A`
  have hcontA : ContinuousOn (fderiv ℂ G) A := by
    have hd : DifferentiableOn ℂ G A := fun p hp => (hp : AnalyticAt ℂ G p).differentiableAt.differentiableWithinAt
    have han : AnalyticOnNhd ℂ G A := fun p hp => hp
    exact (han.fderiv).continuousOn
  -- the bound on the compact set `[0, 1] × B̄(w₀, δ/2)`
  set K' := (fun p : ℝ × E => ((p.1 : ℂ), p.2)) '' (Icc (0 : ℝ) 1 ×ˢ closedBall w₀ (δ / 2)) with hK'def
  have hK'c : IsCompact K' :=
    (isCompact_Icc.prod (isCompact_closedBall w₀ (δ / 2))).image
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)
  have hK'A : K' ⊆ A := by
    rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    exact hmem t ht w (closedBall_subset_closedBall (by linarith) hw)
  obtain ⟨C, hC⟩ := hK'c.exists_bound_of_continuousOn (hcontA.mono hK'A)
  have hinr : ‖ContinuousLinearMap.inr ℂ ℂ E‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℂ ℂ E
  -- differentiation under the integral sign
  have hball : ∀ w ∈ ball w₀ (δ / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun w' => G ((t : ℂ), w')) (F' w t) w := fun w hw t ht => by
    have hA : AnalyticAt ℂ G ((t : ℂ), w) :=
      hmem t ht w (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw))
    have h1 : HasFDerivAt (fun w' : E => ((t : ℂ), w')) (ContinuousLinearMap.inr ℂ ℂ E) w :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id w)
    exact hA.differentiableAt.hasFDerivAt.comp w h1
  have hsub : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hpath : ∀ w : E, Continuous (fun s : ℝ => ((s : ℂ), w)) := fun w =>
    Complex.continuous_ofReal.prodMk continuous_const
  have hcontG : ∀ w ∈ closedBall w₀ δ, ContinuousOn (fun t : ℝ => G ((t : ℂ), w)) (Icc 0 1) := fun w hw t ht =>
    (ContinuousAt.comp (g := G) (f := fun s : ℝ => ((s : ℂ), w)) (x := t)
      (hmem t ht w hw : AnalyticAt ℂ G _).continuousAt ((hpath w).continuousAt)).continuousWithinAt
  have hcontF' : ContinuousOn (F' w₀) (Icc 0 1) := by
    intro t ht
    have h0 : ContinuousWithinAt (fderiv ℂ G) A ((t : ℂ), w₀) :=
      hcontA ((t : ℂ), w₀) (hmem t ht w₀ (mem_closedBall_self hδ.le))
    have h1 : ContinuousWithinAt (fun t : ℝ => fderiv ℂ G ((t : ℂ), w₀)) (Icc 0 1) t :=
      ContinuousWithinAt.comp (g := fderiv ℂ G) (f := fun s : ℝ => ((s : ℂ), w₀)) (x := t) h0
        (hpath w₀).continuousWithinAt (fun s hs => hmem s hs w₀ (mem_closedBall_self hδ.le))
    exact ((ContinuousLinearMap.compL ℂ E (ℂ × E) F).flip (ContinuousLinearMap.inr ℂ ℂ E)).continuous.continuousAt
      |>.comp_continuousWithinAt h1
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := MeasureTheory.volume)
    (F := fun w t => G ((t : ℂ), w)) (F' := F') (x₀ := w₀) (a := 0) (b := 1) (bound := fun _ => C)
    (s := ball w₀ (δ / 2)) (ball_mem_nhds w₀ (by positivity))
    (eventually_of_mem (ball_mem_nhds w₀ (by positivity : 0 < δ / 2)) fun w hw =>
      ((hcontG w (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw))).mono hsub).aestronglyMeasurable
        measurableSet_uIoc)
    ((hcontG w₀ (mem_closedBall_self hδ.le)).intervalIntegrable_of_Icc zero_le_one)
    ((hcontF'.mono hsub).aestronglyMeasurable measurableSet_uIoc) ?_ intervalIntegrable_const ?_
  · exact key.differentiableAt
  · refine MeasureTheory.ae_of_all _ fun t ht w hw => ?_
    have ht' := hsub ht
    have h1 := hC _ ⟨(t, w), ⟨ht', ball_subset_closedBall hw⟩, rfl⟩
    calc ‖F' w t‖ ≤ ‖fderiv ℂ G ((t : ℂ), w)‖ * ‖ContinuousLinearMap.inr ℂ ℂ E‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * 1 := mul_le_mul h1 hinr (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = C := mul_one C
  · exact MeasureTheory.ae_of_all _ fun t ht w hw => hball w hw t (hsub ht)

end IntHolo
end CoreLean

end
