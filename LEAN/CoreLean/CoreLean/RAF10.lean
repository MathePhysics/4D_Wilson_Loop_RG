module

public import CoreLean.RetainedUnitLatticeStageC
public import CoreLean.RAF8

@[expose] public section

/-! # `prop:action-fluctuation`, RAF10: the moved data are `G`-valued

* `oldData_mem_G`: the data `V_o` have values in `G`, for a field `B'` with values in `𝔤`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RetainedInteriorStraddling WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The data `V_o` are `G`-valued.** -/
theorem oldData_mem_G {G : GaugeGroup N} (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (U : Config N (SequenceAverages.N0 S))
    (B' : Form1 N (nn (hS S) S.mT S.k n)) (hBl : ∀ μ x, B' μ x ∈ G.lie)
    (hV : ∀ c, layerData S U c ∈ G.carrier)
    (hAvg : ∀ μ x, levelPoint S n x ∈ S.Ω n ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω n →
      averaged S U n μ x ∈ G.carrier) (c : LBond (oldSeq S n)) :
    oldData S n (layerData S U) (AverageHolo.moveC (averaged S U n) B') c ∈ G.carrier := by
  by_cases hlt : c.scale < n
  · rw [oldData_scale_lt S n _ _ c hlt]
    exact hV _
  · rw [oldData_scale_n S n _ _ c hlt]
    have hsc : c.scale = n := le_antisymm (scale_oldSeq_le S c) (by omega)
    obtain ⟨⟨j, y, μ⟩, hc⟩ := c
    change j = n at hsc
    subst hsc
    have hyT : y ∈ S.TL j := hc.2.1
    have hy : levelPoint S j (crd S j y) = y := levelPoint_crd S hn hyT
    have hIn : levelPoint S j (crd S j y) ∈ S.Ω j ∨ levelPoint S j (crd S j y + unit _ μ) ∈ S.Ω j := by
      rw [levelPoint_step S hn, hy]
      have h3 := hc.2.2.1
      dsimp only at h3
      rw [oldSeq_Ω_le S le_rfl] at h3
      exact h3
    exact G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (hBl _ _)) (hAvg μ _ hIn)

end

end RetainedUnit
end CoreLean
