module

public import CoreLean.GridHol
public import CoreLean.WilsonLoop.Core.LevelBlochTranslations

/-!
# The translations of the tower below a level

The iterated embeddings `L^j` of the levels of the tower in the fine lattice (upstream's
`GridMaps.upN`) carry the translations of the level `j` to those of the fine lattice (Supplement
`S-sec:symbols`, "Cosets").

## Main statements

* `ZeroCouplingSetting.upN_towerTranslationHom`: `L^j ψ_j = ψ_0`.

## References

* Supplement `S-sec:symbols` ("Cosets").
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **`L^j ψ_j = ψ_0`** (Supplement `S-sec:symbols`, "Cosets"): the fine site below a cell centre of
the level `j` is the centre of the same cell on the fine lattice (`up_towerTranslationHom`). -/
theorem upN_towerTranslationHom {n m j : ℕ} (hj : j ≤ n + 1)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    GridMaps.upN (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j
      (P.towerTranslationHom n m j a) = P.towerTranslationHom n m 0 a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [GridMaps.upN, P.up_towerTranslationHom (Nat.le_of_succ_le_succ hj),
      ih (Nat.le_of_succ_le hj)]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
