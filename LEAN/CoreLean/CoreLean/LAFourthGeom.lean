module

public import CoreLean.LP4y
public import CoreLean.P3B15
public import CoreLean.LAHatCube

@[expose] public section

/-! # The geometry of the cubes of the fourth term

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair", for a step cube with
`□₀ ⊂ Y^{∼−2}`, with the operations of `π_n` (in the walk sequence `T` of the step, whose torus and grid are those of
the sequence `S`):
* `tildeNeg_two_sub_walk`: `Y^{∼−2} ⊂ Y` (`tildeNeg_subset`, `Y^{∼−2} ⊂ Y^{∼−1}`);
* `interior_of_tildeNeg_two_walk`: the bonds of a set in `Y^{∼−2}` are interior bonds of `Y` (`interior_of_tildeNeg_two`),
  so the currents of the two critical pairs are transforms of each other there.
* `tildeNeg_two_sub_walk`, `interior_of_tildeNeg_two_walk`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`Y^{∼−2} ⊂ Y`** with the operations of `π_n`. -/
theorem tildeNeg_two_sub_walk (hmn : S.mM + n ≤ (TT).mT + (TT).k) (Y : Set (Tor (ellT (TT).L (TT).mT))) :
    RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 Y ⊆ Y := by
  have hs : 0 < piSide (S := TT) S.mM n := piSide_pos S.mM n
  have hK : 0 < 2 * (TT).L ^ ((TT).mT + (TT).k - (S.mM + n)) := by have := (TT).Lpos; positivity
  have hp := GridMaps.ellT_eq_piSide (TT) hmn
  exact (RetainedSmallField.cubeCompl_anti (TT) (RetainedSmallField.tildeIter_mono (TT) _ _ (by norm_num))).trans
    (RetainedSmallField.tildeNeg_subset (TT) hs hK (by exact_mod_cast hp) Y)

/-- **The bonds of a set in `Y^{∼−2}` are interior bonds of `Y`**, in the walk sequence of the step. -/
theorem interior_of_tildeNeg_two_walk (hn : n ≤ S.k) (hmM : 1 ≤ S.mM) {X Y : Set (Tor (ellT S.L S.mT))}
    (hX : X ⊆ RetainedSmallField.tildeNeg S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) 2 Y)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hx : x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ) :
    RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Y) μ x :=
  RetainedSmallField.interior_of_tildeNeg_two S hn hmM Y μ x ⟨hX hx.1, hX hx.2⟩

end RetainedUnit
end CoreLean
