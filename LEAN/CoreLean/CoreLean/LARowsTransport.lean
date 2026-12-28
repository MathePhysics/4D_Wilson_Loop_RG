module

public import CoreLean.RemVQuadDef
public import CoreLean.GridQStar
public import CoreLean.GridU3
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-! # The data `𝔟` of the field under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "the unit maps near `Y` are formed from the
configuration there, so `𝔟` is carried". The data `𝔟 = rowsQ(q, A)` at a row `c` of the walk sequence are the projection
onto `𝔤^c` of `a_c^{-1}B'(μ, c₋)` at the rows of the scale `n` (`constraintRowL`, `rowsProj`), with `B'` the data of the
unit maps of the frame at the averaged configuration `V^{(n)}` and `gA` (`BprimeW`), and `0` at the other rows. The
image row `τc = (j, τc₋, μ)` has the scale and the spacing of `c` (`ac_lbMap`), and at the scale `n` its coarse site is
`τₙ` of that of `c` (`crd_lbMap`: the first end of a row of the scale `n` lies on the lattice of the scale `n`,
`initialFine_inLat`, `upN_crd`). So `rowsQ` at `τc` is `rowsQ` at `c` when `B'` at `(μ, τₙz)` is `B'` at `(μ, z)`
(`rowsQ_lbMap`), which `BprimeW_corr` gives on agreeing boxes.
* `crd_lbMap`, `rowsQ_lbMap`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths RelativeAverage RetainedUnit MultiscaleAverages SequenceAverages SequenceIndex
  BlockFormDirichlet.LayerBump WalkFamilies

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **The coarse site of an image row of the scale `n`** is the image under `τₙ` of that of the row. -/
lemma crd_lbMap (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) (hsc : c.scale = G.n) :
    crd G.T' G.n (G.lbMap c hc).1.2.1 = G.τn (crd G.T G.n c.1.2.1) := by
  have hlat : Blocks.InLat G.T.L G.n (initialFine G.T c) := by rw [← hsc]; exact initialFine_inLat G.T c
  have hup : upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1) = initialFine G.T c := by
    have := upN_crd G.T G.n G.n_le_kT (initialFine G.T c) hlat
    rwa [ef_initialFine] at this
  show crd G.T' G.n (G.T'.ef (G.τ.map (initialFine G.T c))) =
    crd G.T' G.n (G.T'.ef (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.1.2.1))))
  rw [hup]

/-- **`rowsQ` at an image row** is `rowsQ` at the row when the data `B'` agree at the coarse sites. -/
theorem rowsQ_lbMap (hG : GG.LieInput) (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n)) (rM g : ℝ) (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (A : Form1 N (nn (hS G.S) G.S.mT G.S.k G.n)) (A' : Form1 N (nn (hS G.S') G.S'.mT G.S'.k G.n))
    (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    (hB : c.scale = G.n → BprimeW cset' bset' rM (Vq (hS G.S') G.S'.mT G.S'.k Φ'.U G.n) ((g : ℂ) • A') (G.τ.σ c.1.2.2)
        (G.τn (crd G.T G.n c.1.2.1)) =
      BprimeW cset bset rM (Vq (hS G.S) G.S.mT G.S.k Φ.U G.n) ((g : ℂ) • A) c.1.2.2 (crd G.T G.n c.1.2.1)) :
    rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g Φ' A' (G.lbMap c hc) =
      rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ A c := by
  have key : constraintRowL G.S' G.n (BprimeW cset' bset' rM (Vq (hS G.S') G.S'.mT G.S'.k Φ'.U G.n) ((g : ℂ) • A'))
      ⟨G.lbMap c hc, Set.mem_univ _, Set.mem_univ _⟩ =
      constraintRowL G.S G.n (BprimeW cset bset rM (Vq (hS G.S) G.S.mT G.S.k Φ.U G.n) ((g : ℂ) • A))
        ⟨c, Set.mem_univ _, Set.mem_univ _⟩ := by
    rw [constraintRowL_apply, constraintRowL_apply]
    split_ifs with h1 h2 h2
    · have hsc : c.scale = G.n := h2
      have hac : (G.lbMap c hc).ac = c.ac := G.ac_lbMap c hc
      have hμ : (G.lbMap c hc).1.2.2 = G.τ.σ c.1.2.2 := rfl
      have hz : crd G.S' G.n (G.lbMap c hc).1.2.1 = G.τn (crd G.T G.n c.1.2.1) := crd_lbMap c hc hsc
      show (((G.lbMap c hc).ac : ℝ) : ℂ)⁻¹ • BprimeW cset' bset' rM (Vq (hS G.S') G.S'.mT G.S'.k Φ'.U G.n)
          ((g : ℂ) • A') (G.lbMap c hc).1.2.2 (crd G.S' G.n (G.lbMap c hc).1.2.1) =
        ((c.ac : ℝ) : ℂ)⁻¹ • BprimeW cset bset rM (Vq (hS G.S) G.S.mT G.S.k Φ.U G.n) ((g : ℂ) • A) c.1.2.2
          (crd G.S G.n c.1.2.1)
      rw [hac, hμ, hz, hB hsc]
      rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  unfold rowsQ rowsAll
  exact congrArg (fun M => ((RetainedSmallField.lieCProj hG M : GG.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ)) key

end WGrid
end GridMaps
end CoreLean
