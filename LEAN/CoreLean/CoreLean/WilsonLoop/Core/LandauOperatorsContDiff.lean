module

public import CoreLean.WilsonLoop.Core.UniformLandauGauge
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The Landau operators of a differentiable family

The operators `Δ'_𝖺`, `P G'² Pᵀ`, `R`, `λ` and `Δ_𝖺` (Core `def:operators`(ii)–(iv),
`def:landau-operators`(i)) of families `D(x)`, `P(x)`, `Q(x)`, `h(x)` of class `C^n` are of class
`C^n` where `Δ'_𝖺` and `P G'² Pᵀ` are invertible.

## Main statements

* `contDiffAt_constraintLaplacianL`, `contDiffAt_averageInverseSqL`, `contDiffAt_landauProjectionL`,
  `contDiffAt_landauGaugeParameterL`, `contDiffAt_landauOperatorL`, and
  `ContDiffAt.clm_ringInverse`.

## References

* Core `def:operators`(ii)–(iv), `def:landau-operators`(i).
-/

@[expose] public section

open ContinuousLinearMap

namespace CoreLean.WilsonLoop

variable {F X Y Yb Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Yb] [InnerProductSpace ℝ Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  {n : WithTop ℕ∞} {x : F} {T h : F → X →L[ℝ] X} {D : F → Y →L[ℝ] X} {P : F → Y →L[ℝ] Yb}
  {Q : F → X →L[ℝ] Z} {a : ℝ}

/-- The inverses of a `C^n` family are of class `C^n` at an invertible member. -/
theorem _root_.ContDiffAt.clm_ringInverse (hT : ContDiffAt ℝ n T x) (hu : IsUnit (T x)) :
    ContDiffAt ℝ n (fun y ↦ Ring.inverse (T y)) x := by
  obtain ⟨u, hu⟩ := hu
  exact ContDiffAt.comp (g := Ring.inverse) x (hu ▸ contDiffAt_ringInverse ℝ u) hT

theorem contDiffAt_constraintLaplacianL (hD : ContDiffAt ℝ n D x) (hP : ContDiffAt ℝ n P x) :
    ContDiffAt ℝ n (fun y ↦ constraintLaplacianL (D y) (P y) a) x :=
  (hD.adjoint.clm_comp hD).add ((hP.adjoint.clm_comp hP).const_smul _)

section Gauge

variable (hD : ContDiffAt ℝ n D x) (hP : ContDiffAt ℝ n P x)
  (hu : IsUnit (constraintLaplacianL (D x) (P x) a))
include hD hP hu

/-- `P G'² Pᵀ`, where `Δ'_𝖺` is invertible. -/
theorem contDiffAt_averageInverseSqL :
    ContDiffAt ℝ n (fun y ↦ averageInverseSqL (constraintLaplacianL (D y) (P y) a) (P y)) x := by
  have hG := (contDiffAt_constraintLaplacianL (a := a) hD hP).clm_ringInverse hu
  exact hP.clm_comp (hG.clm_comp (hG.clm_comp hP.adjoint))

variable (hu' : IsUnit (averageInverseSqL (constraintLaplacianL (D x) (P x) a) (P x)))
include hu'

/-- The projection `R`. -/
theorem contDiffAt_landauProjectionL :
    ContDiffAt ℝ n (fun y ↦ landauProjectionL (D y) (P y) a) x := by
  have hG := (contDiffAt_constraintLaplacianL (a := a) hD hP).clm_ringInverse hu
  exact contDiffAt_const.sub (hG.clm_comp (hP.adjoint.clm_comp
    (((contDiffAt_averageInverseSqL hD hP hu).clm_ringInverse hu').clm_comp (hP.clm_comp hG))))

/-- The gauge parameter `λ = G' R Dᵀ`. -/
theorem contDiffAt_landauGaugeParameterL :
    ContDiffAt ℝ n (fun y ↦ landauGaugeParameterL (D y) (P y) a) x :=
  ((contDiffAt_constraintLaplacianL (a := a) hD hP).clm_ringInverse hu).clm_comp
    ((contDiffAt_landauProjectionL hD hP hu hu').clm_comp hD.adjoint)

/-- The operator `Δ_𝖺 = h + D R Dᵀ + b QᵀQ`. -/
theorem contDiffAt_landauOperatorL (hh : ContDiffAt ℝ n h x) (hQ : ContDiffAt ℝ n Q x) (b : ℝ) :
    ContDiffAt ℝ n (fun y ↦ landauOperatorL (h y) (D y) (Q y) (P y) a b) x :=
  (hh.add (hD.clm_comp ((contDiffAt_landauProjectionL hD hP hu hu').clm_comp hD.adjoint))).add
    ((hQ.adjoint.clm_comp hQ).const_smul _)

end Gauge

end CoreLean.WilsonLoop
