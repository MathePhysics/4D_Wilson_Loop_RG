module

public import CoreLean.WilsonLoop.Core.ArtefactIncrementSums
public import CoreLean.WilsonLoop.Core.LocalisedArtefactStepCube
public import CoreLean.WilsonLoop.Core.TwoRunFields

/-!
# Cube weights on the two lattices of a step

## Main statements

* `Lattices.SeqDom.IsLocalShift.ef_firstGrid_centre` identifies the torus points of the
  first block centres with those of their indices.
* `WilsonLoop.TwoRunStep.cubeZeta_fine_centre` identifies the weights in the two sums of
  `eq:localised-artefact` at the centres of the first blocks of run B.

## References

* Supplement `def:two-run-step`, `eq:localised-artefact`, `lem:localised-artefact`,
  `prop:two-run-remainder`(ii).
* Core `def:step-cubes`, `eq:cube-partition`, `lem:remainder-local`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages MultiscaleAverages WalkFamilies WilsonLoop

/-! ### Weights at the centres of the first blocks -/

/-- In `eq:localised-artefact` the centre of the first block indexed by `y` lies at the
same torus point as `y` in run A. This holds for every local shift. -/
theorem Lattices.SeqDom.IsLocalShift.ef_firstGrid_centre {A : SeqDom} (sh : A.IsLocalShift)
    (y : Site (SequenceAverages.N0 A)) :
    sh.fine.ef ((firstGrid (hS A) A.mT A.k).centre y) = A.ef y := by
  obtain ⟨z, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) y
  rw [firstGrid_centre_cast, sh.ef_up]

open StepCubes in
/-- The cube weight of run B at the centre of the first block equals that of run A at its
index (`def:two-run-step`, `eq:localised-artefact`). Both use the block exponent of the step. -/
theorem WilsonLoop.TwoRunStep.cubeZeta_fine_centre {N : ℕ} [NeZero N] {G : GaugeGroup N}
    {hG : G.LieInput} {ν : TwoRunNumbers} (T : TwoRunStep hG ν) {q : ℕ}
    (k : Fin 4 → Fin q) (y : Site (SequenceAverages.N0 T.A)) :
    cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.shift.fine) T.m (T.n + 1)) k
        (T.shift.fine.ef ((firstGrid (hS T.A) T.A.mT T.A.k).centre y)) =
      cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k (T.A.ef y) := by
  rw [piSide_fine_succ, T.shift.ef_firstGrid_centre]

end CoreLean

end
