module

public import CoreLean.LAVcons
public import CoreLean.NearCubeGeom
public import CoreLean.GridDG31
public import CoreLean.WilsonLoop.Lattice.PlaqIn

@[expose] public section

/-! # A union `Y₀` lies in `(Y₀^{∼2})^{∼−2}`

BALABAN_CORE.tex, proof of `prop:localised-action`: "In the fourth term `□₀ ⊂ Y₀ ⊂ Y^{∼−2}`", for the connected unions
`Y₀` with `Y₀^{∼2} = Y`. `centre_sub_tildeNeg_enl2`: the union of the cubes of `π_n` about the points of `Y₀` lies in
`Y^{∼−2}` for `Y = enl2Cells Y₀`, the cubes of `π_n` in `Y₀^{∼2}`. A cube about a point `c` of `Y₀` lies in `Y^{∼−2}` iff
the cubes about the points `c + s r`, `|r_ν| ⩽ 2`, lie in `Y` (`cell_sub_tildeNeg_iff`); these cubes lie in `Y₀^{∼2}`
(`cells_steps_subset_tildeIter`), so their points belong to `enl2Cells Y₀`.
* `centre_sub_tildeNeg_enl2`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ}

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`Y₀ ⊂ (Y₀^{∼2})^{∼−2}`** for a set `Y₀` of points of the grid `π_n` (see the module documentation). -/
theorem centre_sub_tildeNeg_enl2 (hmn : S.mM + n ≤ (TT).mT + (TT).k) (Y₀ : Finset (Tor (ellT (TT).L (TT).mT)))
    (hY₀ : Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) :
    centreYc S n mw hmw' hC Y₀ ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2
      (centreYc S n mw hmw' hC (enl2Cells S n mw hmw' hC hmn Y₀)) := by
  have hs : 0 < piSide (S := TT) S.mM n := piSide_pos S.mM n
  have hK : 0 < 2 * (TT).L ^ ((TT).mT + (TT).k - (S.mM + n)) := by have := (TT).Lpos; positivity
  have hp := GridMaps.ellT_eq_piSide (TT) hmn
  intro x hx
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
  have hcL : c ∈ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n) :=
    (Set.Finite.mem_toFinset _).1 (hY₀ hc)
  have hcG : c ∈ RetainedSmallField.gridCentres (TT) (piSide (S := TT) S.mM n) (centreYc S n mw hmw' hC Y₀) :=
    ⟨hcL, fun y hy => mem_iUnion₂.2 ⟨c, hc, hy⟩⟩
  refine ((GridMaps.cell_sub_tildeNeg_iff (TT) hs hK (by exact_mod_cast hp) hcL 2).2 fun r hr => ?_) hxc
  have hcrL := Lattices.add_latVec_mem_lat hcL r
  have hsub := RetainedSmallField.cells_steps_subset_tildeIter (TT) hs.le hcG 2 r hr
  intro y hy
  refine mem_iUnion₂.2 ⟨_, ?_, hy⟩
  simp only [enl2Cells, Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨hcrL, hsub⟩

end RetainedUnit
end CoreLean
