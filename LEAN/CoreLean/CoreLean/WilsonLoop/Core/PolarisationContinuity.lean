module

public import CoreLean.WilsonLoop.Core.Polarisation

/-!
# Continuity of the polarisation and its coefficient in a parameter

## Main statements

* `continuousAt_polarisation_of_contDiffAt` gives continuity of the bilinear form in
  Core `def:polarisation`(i) for a family of functions jointly of class `C²`.
* `continuousAt_polarisationBeta_of_contDiffAt` gives continuity of the coefficient
  in [WL] `eq:polarisation-coefficient` on a fixed torus.

## Implementation notes

Differentiate twice in the field, retaining the parameter. The first derivative is
jointly of class `C¹` and the second at field zero depends continuously on the parameter.
The normalised trace and the weighted sum over the torus are finite sums.

## References

* Core `def:polarisation`, `eq:coefficient`, `prop:coupling-continuity`.
* [WL] `eq:polarisation-coefficient`, `prop:coefficients`(ii).
-/

@[expose] public section

open Filter

namespace CoreLean.WilsonLoop

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p₀ : E}

/-- The polarisation of a family of functions jointly of class `C²` at `(p₀, 0)` depends
continuously on the parameter at `p₀`, in the operator norm on bilinear maps (Core
`def:polarisation`(i), `prop:coupling-continuity`). -/
theorem continuousAt_polarisation_of_contDiffAt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V → W}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (p₀, 0)) :
    ContinuousAt (fun p ↦ polarisation (F p)) p₀ := by
  have hD : ContDiffAt ℝ 1 (Function.uncurry fun p ↦ fderiv ℝ (F p)) (p₀, 0) := by
    refine ContDiffAt.fderiv (f := fun q : E × V ↦ F q.1) (g := Prod.snd) (n := 2)
      ?_ contDiffAt_snd (by norm_num)
    exact hF.comp (f := fun q : (E × V) × V ↦ (q.1.1, q.2)) ((p₀, 0), 0)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (ContDiffAt.fderiv (f := fun p ↦ fderiv ℝ (F p)) (g := fun _ ↦ 0)
    (m := 0) hD contDiffAt_const (by norm_num)).continuousAt

/-- **Continuity of the coefficient on a torus** ([WL] `eq:polarisation-coefficient`,
Core `eq:coefficient`). The function of the bond field and parameter need only be
jointly of class `C²` at the parameter in question and the trivial field. -/
theorem continuousAt_polarisationBeta_of_contDiffAt {d n : ℕ} [NeZero n] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : E → (Fin (d + 2) × (Fin (d + 2) → ZMod n) → V) → W}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (p₀, 0)) :
    ContinuousAt (fun p ↦ polarisationBeta (F p)) p₀ := by
  have hpol := continuousAt_polarisation_of_contDiffAt hF
  unfold polarisationBeta polarisationMoment polarisationKernel polarisationCoeff
  refine tendsto_finsetSum _ fun x _ ↦ ContinuousAt.const_smul ?_ _
  refine ContinuousAt.const_smul ?_ _
  exact tendsto_finsetSum _ fun i _ ↦
    (hpol.clm_apply continuousAt_const).clm_apply continuousAt_const

end CoreLean.WilsonLoop
