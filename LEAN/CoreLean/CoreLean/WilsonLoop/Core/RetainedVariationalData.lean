module

public import CoreLean.RetainedVariationalProblem

/-!
# Upstream's data of the variational problem on and off the layers

Upstream's data at the level `j` (`CoreLean.RetainedVariational.dataAtLevel`,
`RetainedVariationalProblem.lean`), which enters its regular data
(`CoreLean.RetainedVariational.RegularData`, Core `def:regular-data`), is the datum on the bonds
of the layer `Γ_j` and, at the level `j + 1`, the holomorphic average of the configuration of the
data of `Γ_j` (`CoreLean.RetainedGauge.layerConfig`) off them.  This file records the two cases
as equations.  All statements are about upstream's definitions only, and can be offered upstream
as they are.

## Main statements

* `CoreLean.RetainedVariational.layerConfig_of_isLayerBond`,
  `CoreLean.RetainedVariational.dataAtLevel_of_isLayerBond`: on a bond of the layer, the datum.
* `CoreLean.RetainedVariational.dataAtLevel_succ_of_not_isLayerBond`: off the layer, the
  holomorphic average of the data of the layer below.

## Implementation notes

Upstream has `dataAtLevel_of_isLayerBond`, in the form `dataAtLevel = layerConfig` on the bonds
of the layer, as the private `dataExtension_dataAtLevel_on_layer` (`RetainedDataExtension.lean`),
and the dependence of `layerConfig` on the data of its layer only as the public
`CoreLean.RetainedGauge.layerConfig_congr_of_layer` (`RetainedLandauConstraintInjectivity.lean`).

## References

* Core, `def:regular-data`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices SequenceIndex MultiscaleAverages RetainedGauge

namespace RetainedVariational

/-- On a bond of the layer `Γ_j`, upstream's configuration of the data of the layer is the
datum. -/
theorem layerConfig_of_isLayerBond (S : SeqDom) (V : LBond S → GLN) {j : ℕ} (μ : Fin 4)
    (x : Site (nn (SequenceAverages.hS S) S.mT S.k j))
    (hq : IsLayerBond S (j, levelPoint S j x, μ)) :
    layerConfig S V j μ x = V ⟨_, hq⟩ := by
  simp only [layerConfig, dite_eq_left_of_eq_true (eq_true hq)]

/-- On a bond of the layer `Γ_j`, upstream's data at the level `j` is the datum (upstream's private
`dataExtension_dataAtLevel_on_layer`). -/
theorem dataAtLevel_of_isLayerBond (S : SeqDom) (V : LBond S → GLN) {j : ℕ} (μ : Fin 4)
    (x : Site (nn (SequenceAverages.hS S) S.mT S.k j))
    (hq : IsLayerBond S (j, levelPoint S j x, μ)) :
    dataAtLevel S V j μ x = V ⟨_, hq⟩ := by
  cases j with
  | zero => exact layerConfig_of_isLayerBond S V μ x hq
  | succ j => simp only [dataAtLevel, dite_eq_left_of_eq_true (eq_true hq)]

/-- Off the bonds of the layer `Γ_{j+1}`, upstream's data at the level `j + 1` is the holomorphic
average of the data of the layer `Γ_j`. -/
theorem dataAtLevel_succ_of_not_isLayerBond (S : SeqDom) (V : LBond S → GLN) {j : ℕ} (μ : Fin 4)
    (x : Site (nn (SequenceAverages.hS S) S.mT S.k (j + 1)))
    (hq : ¬ IsLayerBond S (j + 1, levelPoint S (j + 1) x, μ)) :
    dataAtLevel S V (j + 1) μ x =
      Mcfg (SequenceAverages.hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) j
        (layerConfig S V j) μ x := by
  simp only [dataAtLevel, dite_eq_right_of_eq_false (eq_false hq)]

end RetainedVariational

end CoreLean
