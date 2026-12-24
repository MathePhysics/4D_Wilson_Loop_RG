module

public import CoreLean.RetainedCriticalSliceHessian
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! The derivative of the real physical gradient stays in the real Lie space. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- Difference quotients of a real physical ray lie in the closed real
Lie space, and so does their derivative. -/
theorem retainedCritical_slice_fderiv_real (hG : G.LieInput) (hGc : IsClosed G.mats)
    {F : Lie[hG] → Forms} {A : Lie[hG]} (hF : AnalyticAt ℂ F A) (Z : Lie[hG])
    (hA : ∀ i x, F A i x ∈ G.lie)
    (hReal : ∀ᶠ t : ℝ in 𝓝 0, ∀ i x, F (A + (t : ℂ) • Z) i x ∈ G.lie) :
    ∀ i x, fderiv ℂ F A Z i x ∈ G.lie := by
  let K : Set Forms := {B | ∀ i x, B i x ∈ G.lie}
  have hClosed : IsClosed K := by
    have hEq : K = ⋂ i : Fin 4, ⋂ x : Site (SequenceAverages.N0 S), (fun B : Forms => B i x) ⁻¹' G.lie := by
      ext
      simp [K]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_iInter fun x =>
      (G.isClosed_lie hGc).preimage ((continuous_apply x).comp (continuous_apply i))
  let u (t : ℝ) := F (A + (t : ℂ) • Z)
  have hL : HasDerivAt (fun t : ℂ => A + t • Z) Z 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const Z).const_add A
  have hC : HasDerivAt (fun t : ℂ => F (A+t • Z)) (fderiv ℂ F A Z) 0 :=
    hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp)
  have hR := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
  have hu : HasDerivAt u (fderiv ℂ F A Z) 0 := by
    have h := (hC.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hR (by simp)
    simpa only [u,Complex.ofRealCLM_apply,Complex.ofReal_one,ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply_one,Function.comp_def] using h
  have hU : u 0 = F A := by simp [u]
  have hLim := hu.tendsto_slope_zero
  simp only [zero_add] at hLim
  change ∀ i x, (fderiv ℂ F A Z : Forms) i x ∈ G.lie
  apply hClosed.mem_of_tendsto hLim
  filter_upwards [hReal.filter_mono nhdsWithin_le_nhds] with t ht
  intro i x
  change (t⁻¹ • (u t - u 0) : Forms) i x ∈ G.lie
  rw [hU]
  exact G.smul_mem_lie (by
    change u t i x - F A i x ∈ G.lie
    rw [sub_eq_add_neg]
    exact hG.add_mem _ (ht i x) _ (G.neg_mem_lie (hA i x))) _

/-- Apply the closed-space derivative argument inside the physical
value-norm ball where the gradient is real. -/
theorem retainedCritical_slice_gradient_fderiv_real (hG : G.LieInput) (hGc : IsClosed G.mats)
    {F : Lie[hG] → Forms} {A : Lie[hG]} {r : ℝ}
    (hF : AnalyticAt ℂ F A) (Z : Lie[hG])
    (hA : ∀ i x, A.val i x ∈ G.lie) (hZ : ∀ i x, Z.val i x ∈ G.lie)
    (hSize : landauValueNorm (fun _ => 1) (-1) A.val < r)
    (hReal : ∀ B : Lie[hG], (∀ i x, B.val i x ∈ G.lie) →
      landauValueNorm (fun _ => 1) (-1) B.val < r → ∀ i x, F B i x ∈ G.lie) :
    ∀ i x, fderiv ℂ F A Z i x ∈ G.lie := by
  apply retainedCritical_slice_fderiv_real hG hGc hF Z (hReal A hA hSize)
  let X := retainedLinearisingFineScale (N := N) S
  let u (t : ℝ) := A + (t : ℂ) • Z
  have hu : Continuous u :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hCont : Continuous (fun t : ℝ => ‖X (u t).val‖) :=
    (X.continuous.comp (continuous_subtype_val.comp hu)).norm
  have h₀ : ‖X (u 0).val‖ < r := by
    rw [show u 0 = A by simp [u],retainedLinearisingFineScale_norm]
    exact hSize
  filter_upwards [hCont.continuousAt.eventually_lt continuousAt_const h₀] with t ht
  exact hReal (u t) (fun i x => hG.add_mem _ (hA i x) _ (G.smul_mem_lie (hZ i x) t))
    ((retainedLinearisingFineScale_norm _).symm.trans_lt ht)

end

end CoreLean.WalkLocal
