module

public import CoreLean.MW2e10
public import CoreLean.MW4b1

@[expose] public section

/-! **`Δ^{(2)}` on a wide Dirichlet domain.** The averaging row of a layer bond with both ends in `Ω_D` lies in `Ω_D`
(`support_row_inside`), and `Δ^{(2)}` is formed with data on these bonds. So `Δ^{(2)}` reads a form on the bonds of `Ω_D`
only, and its values vanish off them: `Δ^{(2)}1_D = Δ^{(2)} = 1_DΔ^{(2)}`, with `1_D = retainedDirichletBondCut Ω_D`. -/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete MultiscaleAverages SequenceOperators WalkBridge
  WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput) {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

omit [NeZero N] in
/-- The fine bonds in the row of a layer bond with both ends in `Ω_D` are bonds of `Ω_D`. -/
lemma row_mem_bondsOf (hWide : S.IsWide ΩD) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {c : LBond S}
    (hc : c ∈ BlockFormDirichlet.retainedLayerBonds S (S.ef '' (S.ef ⁻¹' ΩD))) {x : Site (SequenceAverages.N0 S)}
    {i : Fin 4} (hx : (x, i) ∈ WalkLocal.layerAverageSupport S c) : x ∈ bondsOf (S.ef ⁻¹' ΩD) i := by
  have h := hx
  simp only [WalkLocal.layerAverageSupport, SFBounds.Bq, Finset.mem_filter] at h
  have hW : RetainedVariational.SupportCollar S (S.ef ⁻¹' ΩD) := fun x y hy hd =>
    WalkLocal.retained_nested_wide_margin ΩD hWide y hy (S.ef x) hd
  exact ⟨RetainedVariational.support_row_inside S hW hRM c hc h.2.1, RetainedVariational.support_row_inside S hW hRM c hc h.2.2⟩

/-- **The averages are twice differentiable at the retained bonds** at a quadruple admissible for `𝔔_X`: the first end of
such a bond lies in `Ω_D`, hence in a cube of `𝒟(Ω_D)`, at which the configuration is small. -/
lemma remMap_contDiff_retained {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {RW : ℕ} (hD : GridDirichlet S hM hR ΩD)
    (hM3 : 3 ≤ S.mM) (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {cC2 KC2 : ℝ} (hC2 : C2Small G S cC2 KC2)
    {ccube cE γ β : ℝ} {RX : ℕ} (hcE : cE ≤ cC2) {Φ : Quad S N}
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) Set.univ Φ) {c : LBond S}
    (hc : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD) :
    ContDiffAt ℂ 2 (remMap S (fun _ => True) logM Φ.U c) 0 := by
  classical
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  -- a cube with the first end of `c`
  obtain ⟨q, hq, hcq⟩ : ∃ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q ∧ cm c ∈ enl q 0 := by
    by_contra h
    push Not at h
    have h1 := hWDir_sum_D hD (cm_mem_of_retained hc)
    rw [Finset.sum_eq_zero fun q _ => by rw [hWDir_zero_of_not_mem0 hD (h q.1 q.2), zero_pow two_ne_zero]] at h1
    exact zero_ne_one h1
  obtain ⟨α, α₁, hα, hα₁, hαs, U0, B, hUB, hSW⟩ :=
    qxt_first_small (Or.inl rfl) (hadm q 0 hq (Nat.zero_le _) (Set.subset_univ _))
  have hscale := layer_scale_cube hD hM3 hRM2 hq c (by norm_num) hcq
  refine (hC2 hα hα₁ (le_trans hαs.le hcE) hSW Φ.U hUB c hscale fun x hx => ?_).1
  apply enl_mono q (by norm_num : 1 ≤ 9)
  apply enl_succ_of_dinf hM3 hcq
  refine (layer_region_dinf c x hx).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by norm_num)

/-- **`Δ^{(2)}1_D = Δ^{(2)}` and `1_DΔ^{(2)} = Δ^{(2)}`** on a wide domain, where the averages are twice differentiable. -/
theorem delta2D_cut (hWide : S.IsWide ΩD) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (Φ : Quad S N)
    (h2 : ∀ c ∈ BlockFormDirichlet.retainedLayerBonds S (S.ef '' (S.ef ⁻¹' ΩD)),
      ContDiffAt ℂ 2 (remMap S (fun _ => True) logM Φ.U c) 0) (A : Form1 N (SequenceAverages.N0 S)) :
    delta2D hG (S.ef ⁻¹' ΩD) Φ (WalkLocal.retainedDirichletBondCut ΩD A) = delta2D hG (S.ef ⁻¹' ΩD) Φ A ∧
      WalkLocal.retainedDirichletBondCut ΩD (delta2D hG (S.ef ⁻¹' ΩD) Φ A) = delta2D hG (S.ef ⁻¹' ΩD) Φ A := by
  rw [delta2D_eq hG (S.ef ⁻¹' ΩD) Φ]
  set w := CompressedInverse.cinv (BlockFormDirichlet.piRet hG S (S.ef '' (S.ef ⁻¹' ΩD)))
      (Qseq S (fun _ => True) logM Φ.U ∘ₗ gpiD hG (S.ef ⁻¹' ΩD) Φ ∘ₗ QseqStar S (fun _ => True) logM Φ.U)
      (Qseq S (fun _ => True) logM Φ.U (gpiD hG (S.ef ⁻¹' ΩD) Φ Φ.J)) with hw
  have hret : ∀ c, w c ≠ 0 → c ∈ BlockFormDirichlet.retainedLayerBonds S (S.ef '' (S.ef ⁻¹' ΩD)) := fun c hc => by
    by_contra h
    exact hc (by rw [hw, CompressedInverse.cinv_apply]; exact BlockFormDirichlet.piRet_of_notMem hG h _)
  constructor
  · refine delta2w_congr hn Φ.U w (fun c hc => h2 c (hret c hc)) _ _ fun c hc b hb => ?_
    exact Set.indicator_of_mem (row_mem_bondsOf hWide hRM (hret c hc) (x := b.1) (i := b.2) hb) (A b.2)
  · funext i x
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) i
    · exact Set.indicator_of_mem hx _
    · refine (Set.indicator_of_notMem hx _).trans (delta2w_entry_zero hn Φ.U w (fun c hc => h2 c (hret c hc)) A i x ?_).symm
      exact fun c hc h => hx (row_mem_bondsOf hWide hRM (hret c hc) h)

end WalkFamilies
end CoreLean

end
