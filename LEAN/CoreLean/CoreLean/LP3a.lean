module

public import CoreLean.LayerPairMainStatement
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import CoreLean.P3B8
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(iii), LP3a: the chart at `A' = 0`

At `𝐔 = U` the deviation `B` vanishes (`M^i(U)(c)M^i(U)(c)⁻¹ = id`, `log id = 0`), so that `𝓗(𝔟_0) = 0`, `𝐔^Y = U₀`,
and `w_0 = id` (the first two clauses of `RetainedSupportMovedMinimiserAt`); the transport is then `W(y, x)` of `U`.
* `supportMove_zero`, `supportDeviation_self`, `chart_field_self`, `chart_critical_self`, `chart_wB_self`,
  `chart_transport_self`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `e^{ia₀·0}U = U`. -/
theorem supportMove_zero {T : SeqDom} {W : Set (Site (SequenceAverages.N0 T))} (U : SupportedConfig T W N) :
    supportMove U (fun _ => 0) = U := by
  funext b
  simp only [supportMove, smul_zero]
  rw [show expU (0 : Mat) = 1 from Units.ext (by simp [expU])]
  exact one_mul _

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- The deviation of `U` from its own data is `0`. -/
theorem supportDeviation_self (U : SupportedConfig T Yf N) : supportDeviation hG Q P hm Y U U = 0 := by
  classical
  funext c
  simp only [supportDeviation, Pi.zero_apply]
  split_ifs
  · have h1 : supportDeviationMatrix hG Q P hm Y U U c = 1 := by
      simp only [supportDeviationMatrix, supportData]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [h1, principalLog_one, smul_zero]
  · rfl

/-- `𝓗(𝔟_0) = 0`. -/
theorem chart_field_self {U : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U U) : d.field = 0 := by
  have h := d.move.1
  simp only [SupportChart.field, supportDeviation_self]
  exact h

/-- `𝐔^Y = U₀` at `𝐔 = U`. -/
theorem chart_critical_self {U : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U U) :
    d.critical = supportedConfigValue T Yf d.U₀ := by
  rw [SupportChart.critical, chart_field_self, smul_zero, AverageHolo.moveC_zero]

/-- `w_0 = id`. -/
theorem chart_wB_self {U : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U U) : d.wB = fun _ => 1 := by
  have h := d.move.2.1
  simp only [SupportChart.wB, SupportChart.wBAt, SupportChart.criticalAt, SupportChart.fieldAt,
    supportDeviation_self]
  exact h

/-- `T(x) = W(y, x)` at `𝐔 = U`. -/
theorem chart_transport_self {U : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U U) (x : Site (SequenceAverages.N0 T)) :
    d.transport x = blockChainTransport T (supportedConfigValue T Yf U) x := by
  have h := congrFun (chart_wB_self d) x
  simp only [SupportChart.wB] at h
  simp only [SupportChart.transport, SupportChart.transportAt, h, inv_one, one_mul]

end RetainedSmallField
end CoreLean

end
