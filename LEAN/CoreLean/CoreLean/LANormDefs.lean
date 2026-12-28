module

public import CoreLean.NearDerivChart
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
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # Named numbers of the smallness conditions of the potential at a pair

The smallness conditions of `prop:localised-action` at the critical pairs involve two numbers: the operator norm `‖P‖` of
the projection onto `𝔤^c` (the factor of the bound of the rows, `rows_quad_data`) and the size `‖gA^T‖` of the transported
function. They are named here (`lieCProjNorm`, `gFormNorm`) so that the statements which carry the conditions are read
with these numbers.
* `lieCProjNorm`, `gFormNorm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **`‖P‖`**, the operator norm of the projection onto `𝔤^c`. -/
def lieCProjNorm (hG : G.LieInput) : ℝ :=
  ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖

/-- **`‖gA‖`** for a `1`-form of the lattice of scale `n`. -/
def gFormNorm (S : Lattices.SeqDom) (n : ℕ) (g : ℝ) (A : Form1 N (MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k n)) : ℝ :=
  ‖(g : ℂ) • A‖

end RetainedUnit
end CoreLean
