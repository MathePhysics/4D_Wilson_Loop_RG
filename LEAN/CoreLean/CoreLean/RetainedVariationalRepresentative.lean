import CoreLean.RetainedVariationalConstraintChart
import CoreLean.RetainedAdmissiblePairComplete

/-! The real axial representative and its local holomorphic extension. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages PairConcrete RetainedGauge LatticeKappa
  RetainedAdmissiblePair AverageHolo RelativeAverage Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- The physical principal representative is real and axial on the real
slice of the existing admissible-pair chart. -/
theorem constraintChartMove_real_axial (S : SeqDom) (G : GaugeGroup N) (U : Cfg[S]) (A : Forms[S])
    {c₄ C₁ C₂ : ℝ} (hPair : AdmissiblePairAt G S U 0 A c₄ C₁ C₂)
    (hU : IsGField G U) (hA : ∀ μ x, A μ x ∈ G.lie) :
    IsGField G (constraintChartMove S U A) ∧ InAxialGauge S .mean U (constraintChartMove S U A) := by
  let W := moveC U (aC S • A)
  let u := principalAdmissibleTransformation S .mean U W
  have hu (x : Site (SequenceAverages.N0 S)) : u x = pairTransformation S U 0 A x := by
    simpa only [W, u, smul_zero, RelativeAverage.moveC_zero] using hPair.principal x
  have huG (x : Site (SequenceAverages.N0 S)) : u x ∈ G.carrier := by
    rw [hu x]
    exact hPair.real (fun _ _ => G.zero_mem_lie) hA x
  have hW (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : W μ x ∈ G.carrier :=
    G.carrier.mul_mem (exp_mem_of_lie G (G.smul_mem_lie (hA μ x) (a0 S))) (hU μ x)
  refine ⟨fun μ x => G.carrier.mul_mem (G.carrier.mul_mem (huG x) (hW μ x))
    (G.carrier.inv_mem (huG (x + unit _ μ))), ?_⟩
  have h := hPair.defined.1
  change InAxialGauge S .mean (moveC U (aC S • (0 : Forms[S])))
    ((moveC (moveC U (aC S • (0 : Forms[S]))) (aC S • A)).gauge
      (pairTransformation S U 0 A)) at h
  rw [smul_zero, RelativeAverage.moveC_zero, ← funext hu] at h
  exact h

/-- The actual representative is holomorphic on the neighbourhood on
which the admissible-pair chart supplies the common formula. -/
theorem constraintChartMove_analyticAt (S : SeqDom) (G : GaugeGroup N) (U : Cfg[S]) (A : Forms[S])
    {c₄ C₁ C₂ : ℝ} (hNear : ∀ᶠ B in 𝓝 A, AdmissiblePairAt G S U 0 B c₄ C₁ C₂)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun B => (constraintChartMove S U B μ x : Mat)) A := by
  let W (B : Forms[S]) := moveC U (aC S • B)
  let u (B : Forms[S]) := principalAdmissibleTransformation S .mean U (W B)
  have hSlice : AnalyticAt ℂ (fun B : Forms[S] => ((0 : Forms[S]), B)) A :=
    analyticAt_const.prod analyticAt_id
  have hu (z : Site (SequenceAverages.N0 S)) : AnalyticAt ℂ (fun B => (u B z : Mat)) A := by
    have hSeries : AnalyticAt ℂ (fun B => (pairTransformation S U 0 B z : Mat)) A :=
      (hNear.self_of_nhds.holomorphic z).comp_of_eq hSlice rfl
    refine hSeries.congr ?_
    filter_upwards [hNear] with B hB
    have he := congrArg (fun w : Matˣ => (w : Mat)) (hB.principal z)
    simpa only [W, u, smul_zero, RelativeAverage.moveC_zero] using he.symm
  have hW : AnalyticAt ℂ (fun B => (W B μ x : Mat)) A := by
    simp only [W, moveC, Pi.smul_apply, Units.val_mul, expU_val]
    have hCoord := analyticAt_coord μ x A
    have hExp := NormedSpace.exp_analytic
      (Complex.I • ((aC S) • A μ x : Mat))
    exact (hExp.comp ((hCoord.fun_const_smul (c := aC S)).fun_const_smul
      (c := Complex.I))).fun_mul analyticAt_const
  change AnalyticAt ℂ (fun B => ((W B).gauge (u B) μ x : Mat)) A
  simp only [Config.gauge, Units.val_mul]
  exact ((hu x).fun_mul hW).fun_mul (inv_analyticAt (hu (x + unit _ μ)))

end

end CoreLean.RetainedVariational
