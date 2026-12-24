module

public import CoreLean.WalkEnds0
public import CoreLean.WalkLemmaStatements

@[expose] public section

/-!
# The values in `𝔤^c` of the operators with parameters

F593: the series `K(s)f = Σ_ι s_ιK_ιf` of a family with values in `𝔤^c` takes values in `𝔤^c`, since `𝔤^c` is a
closed subspace (finite-dimensional) and the evaluation at a bond is continuous; a series which does not converge is
`0` by the convention of `tsum`.
* `lieC_tsum_mem`, `opParam_lie`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)

/-- A series of elements of `𝔤^c` has its sum in `𝔤^c`. -/
lemma lieC_tsum_mem {G : GaugeGroup N} (hG : G.LieInput) {I : Type*} (g : I → Matrix (Fin N) (Fin N) ℂ)
    (hg : ∀ i, g i ∈ G.lieC) : (∑' i, g i) ∈ G.lieC := by
  by_cases hs : Summable g
  · exact (G.lieCSubmodule hG).closed_of_finiteDimensional.mem_of_tendsto hs.hasSum
      (Filter.Eventually.of_forall fun t => (G.lieCSubmodule hG).sum_mem fun i _ => hg i)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact (G.lieCSubmodule hG).zero_mem

/-- **The operators with parameters of a family with values in `𝔤^c` take values in `𝔤^c`.** -/
lemma opParam_lie {G : GaugeGroup N} (hG : G.LieInput) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : Type*} (m n : ℕ) (Yc : Set Torus) (ω : I → RWalk hD RW)
    {K : I → Quad S N → E →L[ℂ] Form1 N (SequenceAverages.N0 S)} (hK : LieValued G K) (s : Torus → ℂ)
    (Φ : Quad S N) (f : E) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    opParam m n Yc ω K s Φ f μ x ∈ G.lieC := by
  unfold opParam
  by_cases hs : Summable fun ι => walkParam m n Yc s (ω ι) • K ι Φ f
  · have hs1 := Pi.summable.1 hs μ
    rw [Pi.tsum_apply hs, Pi.tsum_apply hs1]
    exact lieC_tsum_mem hG _ fun ι => (G.lieCSubmodule hG).smul_mem _ (hK ι Φ f μ x)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact (G.lieCSubmodule hG).zero_mem

end WalkFamilies
end CoreLean

end
