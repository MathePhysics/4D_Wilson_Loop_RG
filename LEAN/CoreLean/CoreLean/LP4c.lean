module

public import CoreLean.P3B13b
public import CoreLean.LP4b

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4c: the minimal sequence of `□₀`

For a cube `□` at scale `l − 1` and `□₀ = □^{∼5}` (operation of `π_{l−1}`): the grid `π_{l−1}` of the block size `M` is
the grid `π^{M_c}_j`, `j = m_M − m_c + l − 1` (`Ma_{l−1} = M_ca_j`), so that `□₀` is a union of cubes of `π^{M_c}_j`
(LP4b) and a support of its minimal sequences (`minimal_support_collar`, `M_c ≥ LR₂M₁`). Hence the reblocked minimal
sequence `𝖲_□` of `□₀` of the order `l` has the collar of the supports and `2L ≤ RM₁`, and its domains of index `> l` are
empty.
* `gridSide_eq_mc`, `cube_isCubeUnion`, `cube_seq_facts`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

theorem gridSide_eq_mc (S : SeqDom) {mc m : ℕ} (hmc : mc ≤ S.mM) :
    gridSide S (S.L ^ S.mM) m = gridSide S (S.L ^ mc) (S.mM - mc + m) := by
  unfold gridSide sp
  push_cast
  have e : S.mM = mc + (S.mM - mc) := by omega
  conv_lhs => rw [e]
  rw [pow_add, pow_add]
  ring

/-- **`□₀` is a union of cubes of `π^{M_c}_j`.** -/
theorem cube_isCubeUnion (S : SeqDom) {mc : ℕ} (hmc : mc ≤ S.mM) {l : ℕ} {Qc : Set (Tor (ellT S.L S.mT))}
    (hQc : IsScaleCube S (l - 1) Qc) (r : ℕ) :
    IsCubeUnion S (gridSide S (S.L ^ mc) (S.mM - mc + (l - 1)))
      (tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) r Qc) := by
  rw [← gridSide_eq_mc S hmc]
  obtain ⟨y, hy, rfl⟩ := hQc
  exact isCubeUnion_tildeIter S (isCubeUnion_scaleCube S (gridSide_pos S S.mM (l - 1)) y hy) r

/-- **The minimal sequence of `□₀`** (see the module documentation). -/
theorem cube_seq_facts {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (hR₂2 : 2 ≤ Q.P.R₂)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) {l : ℕ} (hl1 : 1 ≤ l)
    (hl : l ≤ S.k) {Qc : Set (Tor (ellT S.L S.mT))} (hQc : IsScaleCube S (l - 1) Qc) :
    let Q0 := tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc
    let T := derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0
    SupportCollar T (SeqDom.ef T ⁻¹' Q0) ∧ 2 * T.L ≤ T.R * T.L ^ T.mM ∧
      ∀ i, l < i → (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0).Ω i = ∅ := by
  intro Q0 T
  obtain ⟨hMesh, -, hmc1, hmcM, -, -⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hmcM' : Q.mc ≤ S.mM := by omega
  have hX := cube_isCubeUnion S hmcM' hQc 5
  have hj : 1 ≤ S.mM - Q.mc + (l - 1) := by omega
  have hjk : Q.mc + (S.mM - Q.mc + (l - 1)) ≤ S.mT + S.k := by have := S.mM_le; omega
  have hWide := minimal_support_collar S (m₁ := Q.P.m₁) hj hjk hl Q.mc_le hX hMesh
  refine ⟨WalkFamilies.supportCollar_of_wide _ Q.m₁_le _ hWide hR₂2, ?_, fun i hi => minimalSeq_Ω_of_lt hl Q.mc_le hi⟩
  exact WalkFamilies.reblock_two_L_le _ Q.m₁_le _ (by change 2 ≤ 27; norm_num) hmc1

end RetainedSmallField
end CoreLean

end
