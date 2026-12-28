module

public import CoreLean.LAChartDefs

@[expose] public section

/-! # The objects of a chart along an equality of the configurations

A chart of `lem:layer-pair` is a chart of a pair `(U, V)` of supported configurations; the chart of the restriction to
`Y` of a pair `q'` on `Z'` is one of `(U', V')` with `V'` the restriction of the configuration of `q'`. When it equals the
restriction `V` of another pair (the two pairs having one restriction to `Y`), the chart is cast to a chart of
`(U', V)`; the cast does not change its critical configuration, transports, real part, or form (`chart*_cast`).
* `chartCritical_cast`, `chartTransport_cast`, `chartReal_cast`, `chartField_cast`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages WalkLocal RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable {hG : G.LieInput} (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
  (hC : RetainedBaseCells (oldSeq S n) mw) (Q : RetainedSmallField.PairSetting hG S) (hn : n < S.k)
  (hmc : Q.mc ≤ S.mM) (hRS : 27 ≤ S.R) (Yt : Set (Tor (ellT S.L S.mT))) {Ys : Set (Tor (ellT S.L S.mT))}

local notation "SYc" => RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS
local notation "TYc" => retainedBaseReblock (SYc) Q.P.m₁ Q.m₁_le (retained_base_cells (S := SYc) Q.m₁_le)

theorem chartCritical_cast {U V V' : SupportedConfig (TYc) (SeqDom.ef (TYc) ⁻¹' Ys) N} (h : V' = V)
    (d : RetainedSmallField.SupportChart hG (SYc) Q.P Q.m₁_le Ys U V') :
    chartCritical S n mw hmw' hC Q hn hmc hRS Yt (h ▸ d) = chartCritical S n mw hmw' hC Q hn hmc hRS Yt d := by
  subst h; rfl

theorem chartTransport_cast {U V V' : SupportedConfig (TYc) (SeqDom.ef (TYc) ⁻¹' Ys) N} (h : V' = V)
    (d : RetainedSmallField.SupportChart hG (SYc) Q.P Q.m₁_le Ys U V') :
    chartTransport S n mw hmw' hC Q hn hmc hRS Yt (h ▸ d) = chartTransport S n mw hmw' hC Q hn hmc hRS Yt d := by
  subst h; rfl

theorem chartReal_cast {U V V' : SupportedConfig (TYc) (SeqDom.ef (TYc) ⁻¹' Ys) N} (h : V' = V)
    (d : RetainedSmallField.SupportChart hG (SYc) Q.P Q.m₁_le Ys U V') :
    chartReal S n Q hn hmc hRS Yt (h ▸ d) = chartReal S n Q hn hmc hRS Yt d := by
  subst h; rfl

theorem chartField_cast {U V V' : SupportedConfig (TYc) (SeqDom.ef (TYc) ⁻¹' Ys) N} (h : V' = V)
    (d : RetainedSmallField.SupportChart hG (SYc) Q.P Q.m₁_le Ys U V') :
    chartField S n Q hn hmc hRS Yt (h ▸ d) = chartField S n Q hn hmc hRS Yt d := by
  subst h; rfl

end RetainedUnit
end CoreLean
