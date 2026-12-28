module

public import CoreLean.CubeTerms1
public import CoreLean.GridSupT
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
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The transformations `Θ` and the forms `𝐀'` of corresponding cubes

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the transformation of a cube is
`Θ = wT_𝐔` (`cubeTheta`, `def:covariant-gauge`), the gauge `w` of the cube times the transport `T_𝐔` along the
chains of the minimal sequence of `□₀` (`blockChainTransport`); the form entering the cube's term is
`𝐀' = Ad_Θ 𝓗` on the bonds of `□^{∼4}` (`cubeAp`). Both are carried where their ingredients are
(`cubeTheta_map_of`, `cubeAp_map_of`): `w` by `w_map_of` (LACubeW) and the chart identity `g.w = c.w`, `T_𝐔` by
`blockChainTransport_map` (LAChain1), and the bonds of `□^{∼4}` by the correspondence of the cubes.
* `cubeTheta_map_of`, `cubeAp_map_of`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational RelativeAverage WalkLocal PairConcrete
  BlockFormDirichlet.LayerBump SequenceOperators StepCubes

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N] {n : ℕ}
  {k : Fin 4 → Fin (stepQ G.S n)} {k' : Fin 4 → Fin (stepQ G.S' n)}
  {Q : PairSetting hG G.S} {Q' : PairSetting hG G.S'} {hn : n + 1 ≤ G.S.k} {hn' : n + 1 ≤ G.S'.k}

/-- **`Θ = wT_𝐔` is carried** where the gauge `w` and the chain transport are. -/
lemma cubeTheta_map_of {α₀ α₁ : ℝ} {xb : Site (SequenceAverages.N0 G.S)} {xb' : Site (SequenceAverages.N0 G.S')}
    (g : CubeGauge Q n hn k α₀ α₁ xb) (g' : CubeGauge Q' n hn' k' α₀ α₁ xb')
    (q : PairOn (N := N) G.S (cube0 G.S n k)) (q' : PairOn (N := N) G.S' (cube0 G.S' n k'))
    (U : SupportedConfig G.S (fineSet G.S (cube0 G.S n k)) N)
    (U' : SupportedConfig G.S' (fineSet G.S' (cube0 G.S' n k')) N)
    (A' : XBonds G.S (cube0 G.S n k) → Mat) (A'' : XBonds G.S' (cube0 G.S' n k') → Mat)
    {x : Site (SequenceAverages.N0 G.T)}
    (hw : g'.w q' U' A'' (G.τ.map x) = g.w q U A' x)
    (hT : blockChainTransport (derivedSeq G.S' hG Q'.P Q'.mc (n + 1) hn' Q'.mc_le (cube0 G.S' n k'))
        (pairConfig G.S' q') (G.τ.map x) =
      blockChainTransport (derivedSeq G.S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 G.S n k)) (pairConfig G.S q) x) :
    cubeTheta g' q' U' A'' (G.τ.map x) = cubeTheta g q U A' x := by
  unfold cubeTheta
  rw [hw, hT]

/-- **`𝐀' = Ad_Θ 𝓗` on the bonds of `□^{∼4}` is carried** where `Θ` and `𝓗` are and the bonds of `□^{∼4}` and of
`□'^{∼4}` correspond. -/
lemma cubeAp_map_of (Θ : Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (Θ' : Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 G.S)) (H' : Form1 N (SequenceAverages.N0 G.S'))
    {x : Site (SequenceAverages.N0 G.T)} (μ : Fin 4)
    (hb : G.τ.map x ∈ bondsOf (fineSet G.S' (cube4 G.S' n k')) μ ↔ x ∈ bondsOf (fineSet G.S (cube4 G.S n k)) μ)
    (hΘ : Θ' (G.τ.map x) = Θ x) (hH : H' μ (G.τ.map x) = H μ x) :
    cubeAp G.S' n k' Θ' H' μ (G.τ.map x) = cubeAp G.S n k Θ H μ x := by
  unfold cubeAp
  split_ifs with h1 h2 h2
  · rw [hΘ, hH]
  · exact absurd (hb.1 h1) h2
  · exact absurd (hb.2 h2) h1
  · rfl

end WGrid
end GridMaps
end CoreLean

end
