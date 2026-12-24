module

public import CoreLean.NearPairsStatement
public import CoreLean.LP4c

@[expose] public section

/-! # `prop:near-pairs`, NP1: the minimal sequences of `□₀` of the orders `j ⩽ n + 1`

The proof of `prop:near-pairs` uses the minimal sequence of `□₀` of every order `j ⩽ n + 1` ("they agree in the domains
of the indices `l ⩽ j`, they have the block size `M_c`, the separation `27`, the support `□₀`"). The facts of
`cube_seq_facts`, stated there for the order `n + 1`, hold for every order `j ⩽ k`: `□₀` is a union of cubes of
`π^{M_c}` at the index `m_M − m_c + n` (`cube_isCubeUnion`), so that the minimal sequence of every order has the wide
collar (`minimal_support_collar`, which does not depend on the order), the reblocked sequence has the support collar
and `2L ⩽ RL^{m_M}`, and the domains of the indices above the order are empty: `near_seq_facts`.
* `near_seq_facts`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The minimal sequence of `□₀` of the order `j`.** -/
theorem near_seq_facts {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (hR₂2 : 2 ≤ Q.P.R₂)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) :
    SupportCollar (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) ∧
      2 * (nearT S Q n k j hj).L ≤ (nearT S Q n k j hj).R * (nearT S Q n k j hj).L ^ (nearT S Q n k j hj).mM ∧
      ∀ i, j < i → (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).Ω i = ∅ := by
  obtain ⟨hMesh, -, hmc1, hmcM, -, -⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hmcM' : Q.mc ≤ S.mM := by omega
  -- `□₀` is a union of cubes of `π^{M_c}` at the index `m_M − m_c + n`
  have hX := cube_isCubeUnion S hmcM' (l := n + 1) (isScaleCube_stepCube S n k) 5
  have hj1 : 1 ≤ S.mM - Q.mc + (n + 1 - 1) := by omega
  have hjk : Q.mc + (S.mM - Q.mc + (n + 1 - 1)) ≤ S.mT + S.k := by have := S.mM_le; omega
  have hWide := minimal_support_collar S (m₁ := Q.P.m₁) hj1 hjk hj Q.mc_le hX hMesh
  refine ⟨WalkFamilies.supportCollar_of_wide _ Q.m₁_le _ hWide hR₂2, ?_, fun i hi => minimalSeq_Ω_of_lt hj Q.mc_le hi⟩
  exact WalkFamilies.reblock_two_L_le _ Q.m₁_le _ (by change 2 ≤ 27; norm_num) hmc1

end RetainedSmallField
end CoreLean

end
