module

public import CoreLean.LayerPairMainStatement
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import CoreLean.P3B8
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4m: holomorphy on `𝖲_□` in a parameter

For a gauge field `U` on the bonds of a support and a form `A(z)` holomorphic in a parameter `z`, the data
`M^i(e^{ia₀A(z)}U)(c)`, the chain transports `W(y, x)` of `e^{ia₀A(z)}U`, and the deviation of the data of
`e^{ia₀A(z)}U` from those of `U` are holomorphic in `z`, where `A(z)` satisfies the bounds of `supported_data_analyticAt`
and `supported_W_analyticAt` (compositions with those lemmata, and with the principal logarithm for the deviation).
* `data_param_analyticAt`, `W_param_analyticAt`, `deviation_param_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Classical in
theorem data_param_analyticAt (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (U : SupportedConfig T W N)
    (A : E → supportBondSet T W → Mat) (z : E) (hA : AnalyticAt ℂ A z)
    (hD : ∀ cb : LBond T, AnalyticAt ℂ (fun A'' : supportBondSet T W → Mat =>
      ((layerData T (supportedConfigValue T W (supportMove U A'')) cb : Matˣ) : Mat)) (A z)) (cb : LBond T) :
    AnalyticAt ℂ (fun z' => ((layerData T (supportedConfigValue T W (supportMove U (A z'))) cb : Matˣ) : Mat)) z :=
  (hD cb).comp_of_eq hA rfl

open Classical in
theorem W_param_analyticAt (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (U : SupportedConfig T W N)
    (A : E → supportBondSet T W → Mat) (z : E) (hA : AnalyticAt ℂ A z)
    (hW : ∀ x, AnalyticAt ℂ (fun A'' : supportBondSet T W → Mat =>
      ((blockChainTransport T (supportedConfigValue T W (supportMove U A'')) x : Matˣ) : Mat)) (A z))
    (x : Site (SequenceAverages.N0 T)) :
    AnalyticAt ℂ (fun z' => ((blockChainTransport T (supportedConfigValue T W (supportMove U (A z'))) x : Matˣ) : Mat))
      z :=
  (hW x).comp_of_eq hA rfl

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

open Classical in
/-- **The deviation is holomorphic in the parameter**, where it is defined. -/
theorem deviation_param_analyticAt (U : SupportedConfig T Yf N) (A : E → supportBondSet T Yf → Mat) (z : E)
    (hA : AnalyticAt ℂ A z) (hdef : SupportDeviationDefined hG Q P hm Y U (supportMove U (A z)))
    (hD : ∀ cb : LBond T, AnalyticAt ℂ (fun A'' : supportBondSet T Yf → Mat =>
      ((layerData T (supportedConfigValue T Yf (supportMove U A'')) cb : Matˣ) : Mat)) (A z)) :
    AnalyticAt ℂ (fun z' => supportDeviation hG Q P hm Y U (supportMove U (A z'))) z := by
  rw [analyticAt_pi_iff]
  intro cb
  unfold supportDeviation
  by_cases hcb : cb ∈ retainedLayerBonds T ((T).ef '' Yf)
  · simp only [if_pos hcb]
    refine AnalyticAt.fun_const_smul ?_
    have hM : AnalyticAt ℂ (fun z' => supportDeviationMatrix hG Q P hm Y U (supportMove U (A z')) cb) z := by
      unfold supportDeviationMatrix
      exact (data_param_analyticAt T Yf U A z hA hD cb).mul analyticAt_const
    exact AnalyticAt.comp_of_eq (g := principalLog)
      (f := fun z' => supportDeviationMatrix hG Q P hm Y U (supportMove U (A z')) cb)
      (principalLog_analyticAt (hdef cb hcb)) hM rfl
  · simp only [if_neg hcb]
    exact analyticAt_const

end RetainedSmallField
end CoreLean

end
