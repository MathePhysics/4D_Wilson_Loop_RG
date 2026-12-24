module

public import CoreLean.CubeGeometry
public import CoreLean.RetainedPairGeometry
public import CoreLean.LAReach

@[expose] public section

/-! # Touching cells under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the operation `Y₀ ↦ Y₀^{∼2}` is formed from the cubes of `π_n`
and their adjacency, and `τ` carries it. The distance of two sites of `X̂` is that of their images (`dinf_map`), so the
distance of two good cells is that of their images (`norm_cellMap_sub`), and two good cells touch iff their images do
(`touch_map_iff`, from `cells_touch_iff`).
* `dinf_map`, `norm_cellMap_sub`, `touch_map_iff`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

namespace WGrid

variable {G : WGrid}

/-- **The distance of two sites of `X̂` is that of their images.** -/
lemma dinf_map {x y : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (hy : y ∈ G.X) :
    Blocks.dinf (G.τ.map y) (G.τ.map x) = Blocks.dinf y x := by
  unfold Blocks.dinf Blocks.cd
  conv_lhs => rw [← Finset.map_univ_equiv G.τ.σ, Finset.sup_map]
  congr 1
  funext ν
  show (G.τ.map y (G.τ.σ ν) - G.τ.map x (G.τ.σ ν)).valMinAbs.natAbs = _
  rw [G.τ.valMinAbs_sub hy hx ν]

/-- **The distance of two good cells is that of their images.** -/
lemma norm_cellMap_sub {c c' : Tor (ellT G.T.L G.T.mT)} (hc : GoodCell c) (hc' : GoodCell c') :
    ‖G.cellMap c' - G.cellMap c‖ = ‖c' - c‖ := by
  unfold cellMap
  rw [norm_ef_sub, dinf_map hc.2 hc'.2, a0_eq_real, ← norm_ef_sub, hc.1, hc'.1]

/-- **Two good cells touch iff their images touch.** -/
lemma touch_map_iff {c c' : Tor (ellT G.T.L G.T.mT)} (hc : GoodCell c) (hc' : GoodCell c') (s : ℝ) :
    RetainedSmallField.Touch G.T' s (G.cellMap c) (G.cellMap c') ↔ RetainedSmallField.Touch G.T s c c' := by
  unfold RetainedSmallField.Touch
  rw [CubeGeometry.cells_touch_iff, CubeGeometry.cells_touch_iff, norm_cellMap_sub hc hc']

end WGrid
end GridMaps
end CoreLean
