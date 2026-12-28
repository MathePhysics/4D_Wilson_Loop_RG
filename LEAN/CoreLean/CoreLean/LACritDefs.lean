module

public import CoreLean.RetainedPairGeometry
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.WalkSupportSet
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.LocalUnitsUnits
public import CoreLean.P3B8
public import CoreLean.BGA5
public import CoreLean.RemainderTaylor
public import CoreLean.RemWeightAlg
public import CoreLean.WilsonLoop.Lattice.PlaqIn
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

@[expose] public section

/-! # The second entry of the critical quadruple and the transported function

BALABAN_CORE.tex, `def:domain-pair` and the proof of `prop:localised-action`, "(c)": the quadruple of the critical pair
`q^Y` is `(𝐔^Y, 0, 0, p)` with `p = J(𝐔^Y)` at the interior bonds of `Y` and `0` elsewhere (`critP`, as in
`domain_pair_admissible`), and `A^T(b) = Ad_{T(b₋)}A(b)` (`transA`). By `lem:layer-pair`(v) the current of the second
critical pair is the transform of the first at the interior bonds, so `p' = Ad_vp` (`critP_cov`), and the transports
satisfy `T' = vT`, so `A^{T'} = Ad_vA^T` (`transA_cov`).
* `critP`, `critP_cov`, `transA`, `transA_cov`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The second entry `p` of the critical quadruple**: the current at the interior bonds of `W`, `0` elsewhere. -/
def critP (T : SeqDom) (hG : G.LieInput) (W : Set (Site (SequenceAverages.N0 T))) (U : Config N (SequenceAverages.N0 T)) :
    Form1 N (SequenceAverages.N0 T) :=
  fun μ x => if RetainedSmallField.IsInteriorBond T W μ x then current (aC T) hG U μ x else 0

omit [NeZero N] in
/-- **`p' = Ad_vp`** when the currents are covariant at the interior bonds. -/
theorem critP_cov (T : SeqDom) (hG : G.LieInput) (W : Set (Site (SequenceAverages.N0 T)))
    {U U' : Config N (SequenceAverages.N0 T)} {v : Site (SequenceAverages.N0 T) → Mat ˣ}
    (hcur : ∀ μ x, RetainedSmallField.IsInteriorBond T W μ x →
      current (aC T) hG U' μ x = Ad (v x) (current (aC T) hG U μ x)) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    critP T hG W U' μ x = Ad (v x) (critP T hG W U μ x) := by
  unfold critP
  by_cases h : RetainedSmallField.IsInteriorBond T W μ x
  · rw [if_pos h, if_pos h, hcur μ x h]
  · rw [if_neg h, if_neg h]; simp [Ad]

/-- **The transported function `A^T(b) = Ad_{T(b₋)}A(b)`** on the bonds of the lattice of scale `n`. -/
def transA (S : SeqDom) (n : ℕ) (Tr : Site (SequenceAverages.N0 S) → Mat ˣ) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    Form1 N (nn (hS S) S.mT S.k n) :=
  RelativeAverage.AdF (Tr ∘ SFCov.ups (hS S) S.mT S.k n) A

omit [NeZero N] in
/-- **`A^{T'} = Ad_vA^T`** for `T' = vT`. -/
theorem transA_cov (S : SeqDom) (n : ℕ) {Tr Tr' v : Site (SequenceAverages.N0 S) → Mat ˣ}
    (h : ∀ x, Tr' x = v x * Tr x) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    transA S n Tr' A = RelativeAverage.AdF (v ∘ SFCov.ups (hS S) S.mT S.k n) (transA S n Tr A) := by
  funext μ z
  simp only [transA, RelativeAverage.AdF, Function.comp_apply, h, Ad_mul]

end RetainedUnit
end CoreLean
