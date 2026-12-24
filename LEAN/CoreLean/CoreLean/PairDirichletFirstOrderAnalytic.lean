module

public import CoreLean.PairDirichletGauge
public import CoreLean.SFAnalyticOps

@[expose] public section

/-! Holomorphy of the supported first-order inverse in the current. -/

namespace CoreLean.PairConcrete

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds CompressedInverse SFAnalytic
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- At fixed background the supported first-order inverse is analytic
in the current at every point where the compressed kernel is a unit. -/
theorem dirichletGpi_analyticAt_current {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N) {J : E → Forms} {p₀ : E}
    (hJ : AnalyticAt ℂ J p₀)
    (hK : IsUnit (ckern (piF1 hG d.ΩD)
      (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - dirichletDeltaPi S hG {d with J := J p₀})))
    (F : Forms) :
    AnalyticAt ℂ (fun p => dirichletGpi S hG {d with J := J p} F) p₀ := by
  let T := DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
  let P := piF1 hG d.ΩD
  let Λ := dirichletGaugeFunction S hG d
  have hΔ (A : Forms) : AnalyticAt ℂ (fun p => dirichletDeltaPi S hG {d with J := J p} A) p₀ := by
    have h := ((deltaPiCurrentL S d Λ A).toContinuousLinearMap.analyticAt (J p₀)).comp hJ
    exact h.congr (Filter.Eventually.of_forall fun p => deltaPiCurrentL_apply S d Λ A (J p))
  change AnalyticAt ℂ (fun p => cinv P (T - dirichletDeltaPi S hG {d with J := J p}) F) p₀
  have hT (A : Forms) : AnalyticAt ℂ (fun p => (T - dirichletDeltaPi S hG {d with J := J p}) A) p₀ := by
    simp only [LinearMap.sub_apply]
    exact analyticAt_const.sub (hΔ A)
  exact SFAnalytic.cinv_analyticAt (E := E) (V := Forms) P hT hK F

/-- Holomorphy in the current field itself on the supported invertible
domain. -/
theorem dirichletGpi_analyticAt_current_field {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hK : IsUnit (ckern (piF1 hG d.ΩD)
      (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - dirichletDeltaPi S hG d)))
    (F : Forms) :
    AnalyticAt ℂ (fun J : Forms => dirichletGpi S hG {d with J := J} F) d.J :=
  dirichletGpi_analyticAt_current S hG d (J := id) analyticAt_id hK F

end

end CoreLean.PairConcrete
