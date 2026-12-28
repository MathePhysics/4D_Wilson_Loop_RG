module

public import CoreLean.UnitFormLocal
public import CoreLean.LayerPairMainStatement
public import CoreLean.P3B8
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # The objects of a chart of `lem:layer-pair`, read in the walk sequence of the step

A chart `d` of `lem:layer-pair` for the set `Y` lives on the base reblock `T_Y` of the sequence localised to `Y`; its
critical configuration `𝐔^Y`, its transports `T`, its real part `U₀`, and its form `𝓗(𝔟_B)` are configurations, gauge
transformations, and forms of the fine lattice, which is the fine lattice of the walk sequence `T` of the step as well
(both have the length, the scale and the block size of `S`). `chartCritical`, `chartTransport`, `chartReal`,
`chartField`, `chartRatio` (`v = w'^{−1}_Bw_B` for two charts) are these objects with their types in the walk sequence.
* `chartCritical`, `chartTransport`, `chartReal`, `chartField`, `chartRatio`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages WalkLocal RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
  (hC : RetainedBaseCells (oldSeq S n) mw) (Q : RetainedSmallField.PairSetting hG S) (hn : n < S.k)
  (hmc : Q.mc ≤ S.mM) (hRS : 27 ≤ S.R) (Yt : Set (Tor (ellT S.L S.mT))) {Ys : Set (Tor (ellT S.L S.mT))}

local notation "SYc" => RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS
local notation "TYc" => retainedBaseReblock (SYc) Q.P.m₁ Q.m₁_le (retained_base_cells (S := SYc) Q.m₁_le)
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The critical configuration of a chart** in the walk sequence. -/
def chartCritical {U V : SupportedConfig (TYc) (SeqDom.ef (TYc) ⁻¹' Ys) N}
    (d : RetainedSmallField.SupportChart hG (SYc) Q.P Q.m₁_le Ys U V) : Config N (SequenceAverages.N0 (TT)) :=
  d.critical

/-- **The transports of a chart** in the walk sequence. -/
def chartTransport {U V : SupportedConfig (TYc) (SeqDom.ef (TYc) ⁻¹' Ys) N}
    (d : RetainedSmallField.SupportChart hG (SYc) Q.P Q.m₁_le Ys U V) : Site (SequenceAverages.N0 (TT)) → Mat ˣ :=
  d.transport

/-- **The real part `U₀` of a chart** on the fine lattice of `S`. -/
def chartReal {U V : SupportedConfig (TYc) (SeqDom.ef (TYc) ⁻¹' Ys) N}
    (d : RetainedSmallField.SupportChart hG (SYc) Q.P Q.m₁_le Ys U V) : Config N (SequenceAverages.N0 S) :=
  supportedConfigValue (TYc) (SeqDom.ef (TYc) ⁻¹' Ys) d.U₀

/-- **The form `𝓗(𝔟_B)` of a chart** on the fine lattice of `S`. -/
def chartField {U V : SupportedConfig (TYc) (SeqDom.ef (TYc) ⁻¹' Ys) N}
    (d : RetainedSmallField.SupportChart hG (SYc) Q.P Q.m₁_le Ys U V) : Form1 N (SequenceAverages.N0 S) :=
  d.field

/-- **`v = w'^{−1}_Bw_B`** for two charts, in the walk sequence. -/
def chartRatio {U V U' : SupportedConfig (TYc) (SeqDom.ef (TYc) ⁻¹' Ys) N}
    (d : RetainedSmallField.SupportChart hG (SYc) Q.P Q.m₁_le Ys U V)
    (d' : RetainedSmallField.SupportChart hG (SYc) Q.P Q.m₁_le Ys U' V) : Site (SequenceAverages.N0 (TT)) → Mat ˣ :=
  fun x => (d'.wB x)⁻¹ * d.wB x

end RetainedUnit
end CoreLean
