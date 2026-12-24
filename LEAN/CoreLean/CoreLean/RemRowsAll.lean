module

public import CoreLean.ParamLocalisationD
public import CoreLean.RemEf

@[expose] public section

/-! # The data of the field with parameters from the rows on the torus

The constraint field `𝔟` of the step is a function on the rows of the layers on the torus (`retainedLayerBonds S univ`,
all the bonds of the layers); the field with parameters reads it on the rows of `Z(σ)` (`rowsOf`). With `rowsAll` (the
rows as a function on all the bonds of the layers), the layer norm on `Z(σ)` is at most the layer norm on the torus
(`tripleLayerNorm_rowsOf_le`), and the projection onto the `𝔤^c`-valued rows multiplies the layer norm by at most the
norm of the projection (`layerNorm_rowsProj_le`).
* `rowsAll`, `rowsOf_rowsAll_apply`, `tripleLayerNorm_rowsOf_le`, `layerNorm_rowsProj_le`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal BlockFormDirichlet

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The rows on the torus as a function on all the bonds of the layers. -/
def rowsAll (r : retainedLayerBonds S (Set.univ : Set Torus) → Mat) : LBond S → Mat :=
  fun c => r ⟨c, Set.mem_univ _, Set.mem_univ _⟩

lemma rowsOf_rowsAll_apply (Z : Set Torus) (r : retainedLayerBonds S (Set.univ : Set Torus) → Mat)
    (c : retainedTripleSetRows (S := S) Z) : rowsOf Z (rowsAll r) c = r ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩ := rfl

/-- **The layer norm on `Z` of the rows is at most the layer norm on the torus.** -/
theorem tripleLayerNorm_rowsOf_le (Z : Set Torus) (r : retainedLayerBonds S (Set.univ : Set Torus) → Mat) :
    retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z (rowsAll r)) ≤
      retainedLinearisingLayerNorm Set.univ (fun _ => 1) r := by
  refine Real.sSup_le (fun t ⟨c, hc⟩ => ?_) (retainedLinearisingLayerNorm_nonneg _ _ (fun _ => zero_le_one) r)
  rw [hc, rowsOf_rowsAll_apply]
  exact le_csSup (Set.finite_range _).bddAbove ⟨⟨c.val, Set.mem_univ _, Set.mem_univ _⟩, rfl⟩

/-- **The projection onto the `𝔤^c`-valued rows multiplies the layer norm by at most its norm.** -/
theorem layerNorm_rowsProj_le {G : GaugeGroup N} (hG : G.LieInput) (r : retainedLayerBonds S (Set.univ : Set Torus) → Mat) :
    retainedLinearisingLayerNorm Set.univ (fun _ => 1) (RetainedUnit.rowsProj hG r) ≤
      ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
        retainedLinearisingLayerNorm Set.univ (fun _ => 1) r := by
  set K := ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖
  have hK : 0 ≤ K := norm_nonneg _
  have hr := retainedLinearisingLayerNorm_nonneg (S := S) Set.univ (fun _ => 1) (fun _ => zero_le_one) r
  refine Real.sSup_le (fun t ⟨c, hc⟩ => ?_) (mul_nonneg hK hr)
  rw [← hc]
  have hw : 0 ≤ retainedAverageLayerWeight S (fun _ => 1) (-1) c.val :=
    mul_nonneg zero_le_one (Real.rpow_nonneg c.val.ac_pos.le _)
  have h1 : ‖RetainedUnit.rowsProj hG r c‖ ≤ K * ‖r c‖ :=
    ((G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)).le_opNorm (r c)
  have h2 : retainedAverageLayerWeight S (fun _ => 1) (-1) c.val * ‖r c‖ ≤
      retainedLinearisingLayerNorm Set.univ (fun _ => 1) r :=
    le_csSup (Set.finite_range _).bddAbove ⟨c, rfl⟩
  calc retainedAverageLayerWeight S (fun _ => 1) (-1) c.val * ‖RetainedUnit.rowsProj hG r c‖
      ≤ retainedAverageLayerWeight S (fun _ => 1) (-1) c.val * (K * ‖r c‖) := mul_le_mul_of_nonneg_left h1 hw
    _ = K * (retainedAverageLayerWeight S (fun _ => 1) (-1) c.val * ‖r c‖) := by ring
    _ ≤ K * retainedLinearisingLayerNorm Set.univ (fun _ => 1) r := mul_le_mul_of_nonneg_left h2 hK

end WalkFamilies
end CoreLean
