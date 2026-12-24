module

public import CoreLean.BGC1
public import CoreLean.HoloOsgood5
public import CoreLean.LACentres
public import CoreLean.LACubeChartConfig
public import CoreLean.LACubeScaleSites
public import CoreLean.LACubeSplit
public import CoreLean.LAFieldCongrLocal
public import CoreLean.LAFieldNear
public import CoreLean.LAFieldQBounds
public import CoreLean.LAIVReal
public import CoreLean.LAKActionSum
public import CoreLean.LAKDirectFull
public import CoreLean.LAPairCurrent
public import CoreLean.LAPairGeom
public import CoreLean.LAPairQY
public import CoreLean.LAScaleSmall
public import CoreLean.LASmallFamily
public import CoreLean.LATripleTransport
public import CoreLean.LAVgCongr
public import CoreLean.LAZGeom
public import CoreLean.ParameterContinuity
public import CoreLean.SecondEntry10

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
