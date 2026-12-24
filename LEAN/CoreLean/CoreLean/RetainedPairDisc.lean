module

public import CoreLean.PairDisc
public import CoreLean.PairDirichletBackgroundDisc
public import CoreLean.RetainedAverageWeightedStatement
public import CoreLean.WalkVectorDirichletHolderValue

@[expose] public section

/-! The exact configuration and local hypotheses on the pair disc. -/
namespace CoreLean.WalkLocal

open Lattices LatticePaths SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBounds
  PairConcrete RegularAverages BlockFormDirichlet.LayerBump SequenceIndex BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-- The manuscript radius for the complex multiple of the relative field. -/
def retainedPairDiscRadius (L : ℕ) (abar c4 : ℝ) : ℝ :=
  min (abar / 2) (min (c4 / (L : ℝ)) (1 / (512 * (L : ℝ)^2)))

/-- Lift the physical relative field to the fine lattice units. -/
def retainedPairDiscRelative (S : SeqDom) (X : Forms) (z : ℂ) : Forms := aC S • (z • X)

/-- The actual positive-bond configuration \(e^{ia_0 z A'}U\). -/
def retainedPairDiscField (S : SeqDom) (U : Cfg) (X : Forms) (z : ℂ) : Cfg :=
  AverageHolo.moveC U (retainedPairDiscRelative S X z)

/-- The exact three local bounds on the two blocks of a positive layer
bond before applying the relative-average and kernel estimates. -/
structure RetainedPairDiscLayerBounds (U : Cfg) (X : Forms) (z : ℂ)
    (εp cz : ℝ) (c : LBond S) : Prop where
  plaquettes : PlaqBoundHS U (rowBox S c) ((S.L : ℝ)^2 * εp * (a0 S / c.ac)^2)
  values : ∀ (μ : Fin 4) (x : Fine), x ∈ rowBox S c → x + unit _ μ ∈ rowBox S c →
    c.ac * ‖(z • X) μ x‖ ≤ S.L * cz
  differences : ∀ (μ ν : Fin 4) (x : Fine), PlaqIn (rowBox S c) μ ν x →
    c.ac^2 * ‖MovedPlaquette.Dcov U (z • X) (a0 S) μ ν x‖ ≤ (S.L : ℝ)^2 * cz

/-- The three clauses at the actual moved field, before the analytic
theorems are instantiated on the sequence and domain. -/
structure RetainedPairDiscClauses {G : GaugeGroup N} (U : Cfg) (X : Forms)
    (α₀ α₁ εp abar c4 : ℝ) (z : ℂ) : Prop where
  regular : RegCovFieldOn S Set.univ U (retainedPairDiscRelative S X z) (retainedPairDiscRadius S.L abar c4)
  lie : ∀ μ x, retainedPairDiscRelative S X z μ x ∈ G.lieC
  total : (S.L : ℝ)^S.mM * α₀ + retainedPairDiscRadius S.L abar c4 ≤ abar
  transports : ∀ y : Bp S, VectorBlockTransports S (retainedPairDiscField S U X z) y 2
  plaquettes : ∀ j ≤ S.k,
    PlaqBound (retainedPairDiscField S U X z) (S.toDomSeq.Ω j)
      ((Real.sqrt N * εp + 10 * ((S.L : ℝ)^2 * (‖z‖ * α₁))) * (a0 S / sp S.L S.k j)^2) ∧
    PlaqBound (retainedPairDiscField S U X z) (S.toDomSeq.Ω j) (1 / 4 * (a0 S / sp S.L S.k j)^2)
  layer_thresholds : (S.L : ℝ)^2 * εp ≤ c4 ∧ S.L * retainedPairDiscRadius S.L abar c4 ≤ c4
  layer_bounds : ∀ c : LBond S, 0 < c.scale →
    RetainedPairDiscLayerBounds U X z εp (retainedPairDiscRadius S.L abar c4) c

end

end CoreLean.WalkLocal
