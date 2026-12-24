module

public import CoreLean.RetainedStepFamily

@[expose] public section

/-! # `prop:action-fluctuation`, RAF1: the data of the old sequence

The remark after `def:step-setting`: the old sequence `oldSeq S n` has the data which equals `V` on the layers `j < n`
and a gauge field `V_n` on the bonds of `T^{(n)}` in `Ω_n` (`oldData`).
* `isLayerBond_of_oldSeq_lt`, `scale_oldSeq_le`: the layer bonds of the old sequence are those of the new one below `n`,
  and have scales `≤ n`.
* `oldData`.
* `layerData_oldSeq` (R5): the averages of `U` for the old sequence are the old data with `V_n = M^n(U)`.
* (R2), a regular field of the new sequence is regular for the old one, is `regularField_oldSeq`
  (RetainedUnitLatticeStageC). -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Level[" S "," j "]" => Site (MultiscaleAverages.nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- A layer bond of the old sequence of scale `< n` is a layer bond of the new one. -/
theorem isLayerBond_of_oldSeq_lt (S : SeqDom) {n : ℕ} (q : ℕ × Tor (ellT S.L S.mT) × Fin 4)
    (hq : IsLayerBond (oldSeq S n) q) (hlt : q.1 < n) : IsLayerBond S q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  have e1 : (oldSeq S n).Ω q.1 = S.Ω q.1 := oldSeq_Ω_le S hlt.le
  have e2 : (oldSeq S n).Ω (q.1 + 1) = S.Ω (q.1 + 1) := oldSeq_Ω_le S hlt
  rw [e1] at h3
  rw [e2] at h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The layer bonds of the old sequence have scales at most `n`. -/
theorem scale_oldSeq_le (S : SeqDom) {n : ℕ} (c : LBond (oldSeq S n)) : c.scale ≤ n := by
  by_contra h
  have e : (oldSeq S n).Ω c.scale = ∅ := oldSeq_Ω_gt S (by omega)
  have h3 := c.property.2.2.1
  change _ ∈ (oldSeq S n).Ω c.scale ∨ _ ∈ (oldSeq S n).Ω c.scale at h3
  rw [e] at h3
  rcases h3 with h3 | h3 <;> exact h3

open Classical in
/-- **The data of the old sequence**: `V` on the layers `j < n`, the gauge field `V_n` at scale `n`. -/
def oldData (S : SeqDom) (n : ℕ) (V : LBond S → GLN) (Vn : Config N (nn (hS S) S.mT S.k n))
    (c : LBond (oldSeq S n)) : GLN :=
  if h : c.scale < n then V ⟨c.val, isLayerBond_of_oldSeq_lt S c.val c.property h⟩
  else Vn c.val.2.2 (crd S n c.val.2.1)

/-- **(R5)** The averages of `U` for the old sequence are the old data with `V_n = M^n(U)`. -/
theorem layerData_oldSeq (S : SeqDom) (n : ℕ) (U : Config N (SequenceAverages.N0 S)) :
    layerData (oldSeq S n) U = oldData S n (layerData S U) (averaged S U n) := by
  classical
  funext c
  unfold oldData
  split_ifs with h
  · rfl
  · have hj : c.scale = n := le_antisymm (scale_oldSeq_le S c) (by omega)
    obtain ⟨⟨j, y, μ⟩, hc⟩ := c
    change j = n at hj
    subst hj
    rfl

end

end RetainedUnit
end CoreLean
