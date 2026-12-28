module

public import CoreLean.ZoneFull
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # The minimal form on the torus of the zone, transported to momentum space

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:action-coefficient`(iii): "We dilate by the factor `a_j^{−1}`. … the
constraint `a_jQ_jX = B` becomes the constraint of Proposition `prop:momentum-space`(iv), the averages being means."

The minimal sequence of `𝕋` of the order `j` has the single layer `j`: every fine site has the scale `j`
(`zone_univ_sc`), the hypothesis of the transport of `SFOneLayerFine`.
* `zone_univ_sc`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **Every fine site of the minimal sequence of `𝕋` of the order `j` has the scale `j`.** -/
lemma zone_univ_sc (x : Site (SequenceAverages.N0 (zoneT S Q univ j hj))) :
    ((zoneT S Q univ j hj).toDomSeq).sc x = j := by
  classical
  unfold Blocks.DomSeq.sc
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hj, fun _ => ?_, fun n hjn _ => ?_⟩
  · show (zoneT S Q univ j hj).ef x ∈ (zoneT S Q univ j hj).Ω j
    rw [zone_univ_Ω_eq]; simp only [fullSeq, le_refl, ↓reduceIte]; exact Set.mem_univ _
  · show (zoneT S Q univ j hj).ef x ∉ (zoneT S Q univ j hj).Ω n
    rw [zone_univ_Ω_eq]
    have : ¬ n ≤ j := by omega
    simp only [fullSeq, this, ↓reduceIte]
    exact Set.notMem_empty _

end RetainedSmallField
end CoreLean

end
