module

public import CoreLean.GridDG15

@[expose] public section

/-! # `lem:derived-grid-maps`, DG7b: the retained layer bonds and their data correspond

* `WGrid.layerData_push`: the data of the push-forward of a supported field at the image of a layer bond with its ends
  in `X` are the data of the field at the bond.
* `WGrid.rlb_preimage`, `WGrid.rlb_image`: the retained layer bonds of `τ(W)` are the images of those of `W`.
* `WGrid.data_mem_iff`: the data of a supported field lie in `G` at every layer bond iff those of its push-forward do,
  on the reblocked minimal sequences; at the bonds which are not retained both are `1` (`layerData_not_rlb`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
  (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
  (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
  (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
  (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'

/-- The offsets `L^j e_μ`, `j ≤ m`, are small in both tori. -/
lemma singleL_small (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T') (μ : Fin 4) {j : ℕ} (hj : j ≤ m) (i : Fin 4) :
    2 * |(Pi.single μ ((G.S.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T : ℤ) ∧
      2 * |(Pi.single μ ((G.S.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T' : ℤ) := by
  have hLj : G.S.L ^ j ≤ G.S.L ^ m := Nat.pow_le_pow_right G.S.Lpos hj
  by_cases hi : i = μ
  · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (by positivity)]
    exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩
  · rw [Pi.single_eq_of_ne hi, abs_zero, mul_zero]
    exact ⟨by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _), by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)⟩

include hW in
/-- **The data of the push-forward at the image of a layer bond are the data at the bond.** -/
theorem layerData_push [NeZero N]
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T')
    (U : SupportedConfig G.T W N) (c : LBond (M))
    (hc : BlockFormDirichlet.LayerBump.initialFine (M) c ∈ G.X)
    (hend : ofs (BlockFormDirichlet.LayerBump.initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈
      G.X) :
    layerData (M') (supportedConfigValue (M') (G.τ.map '' W) (G.pushSupp hW U))
      (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) =
      layerData (M) (supportedConfigValue (M) W U) c := by
  have hj := G.minSeq_scale_le hm hmc Z c
  have hA : AgreeP G.τ.σ (supportedConfigValue (M) W U)
      (supportedConfigValue (M') (G.τ.map '' W) (G.pushSupp hW U))
      (BlockFormDirichlet.LayerBump.initialFine (M) c)
      (G.τ.map (BlockFormDirichlet.LayerBump.initialFine (M) c))
      (radL (SequenceAverages.hS (M)) c.1.1 0) :=
    G.supported_agree hW U _ (fun μ y hy => G.scv_push hW U hy) hc (hrad _ hj).1 (hrad _ hj).2
  exact G.layerData_minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' _ _ c hc hend
    (by rw [G.initialFine_minLbMap]; exact hA)

include hW in
/-- **A retained layer bond of `τ(W)` is the image of a retained layer bond of `W`.** -/
theorem rlb_preimage (c' : LBond (M'))
    (hc' : c' ∈ BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' (G.τ.map '' W))) :
    ∃ (c : LBond (M)) (hc : BlockFormDirichlet.LayerBump.initialFine (M) c ∈ G.X)
      (hend : ofs (BlockFormDirichlet.LayerBump.initialFine (M) c)
        (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈ G.X),
      G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend = c' ∧
        c ∈ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' W) := by
  obtain ⟨h1, h2⟩ := rlb_ends (M') (L₀ := G.S.L) G.hL hc'
  obtain ⟨x, hxW, hxe⟩ := h1
  have hj := minSeqG_scale_le G.T' hm' hmc' Z' c'
  have hs1 := fun i => (G.singleL_small hsm hsm' (G.τ.σ.symm c'.1.2.2) hj i).1
  have hs2 := fun i => (G.singleL_small hsm hsm' (G.τ.σ.symm c'.1.2.2) hj i).2
  have hsc : (Pi.single (G.τ.σ.symm c'.1.2.2) ((G.S.L ^ c'.1.1 : ℕ) : ℤ) : Fin 4 → ℤ) ∘ G.τ.σ.symm =
      Pi.single c'.1.2.2 ((G.S.L ^ c'.1.1 : ℕ) : ℤ) := by rw [single_comp_symm, Equiv.apply_symm_apply]
  have hw : ofs x (Pi.single (G.τ.σ.symm c'.1.2.2) ((G.S.L ^ c'.1.1 : ℕ) : ℤ)) ∈ W :=
    (G.τ.ofs_mem_image_iff hW (hW hxW) hs1 hs2).1 (by rw [hsc, hxe]; exact h2)
  obtain ⟨c, hc, hend, rfl⟩ := G.minLbMap_surj hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c' (hW hxW) hxe.symm
    (hW hw) (by rw [← hxe]; exact ((G.τ.map_ofs (hW hxW) (hW hw) hs1 hs2).trans (congrArg (ofs _) hsc)).symm)
  have hdir : G.τ.σ.symm (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend).1.2.2 = c.1.2.2 :=
    G.τ.σ.symm_apply_apply _
  rw [hdir] at hw
  have hcx : BlockFormDirichlet.LayerBump.initialFine (M) c = x := by
    have e := G.initialFine_minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend
    rw [← hxe] at e
    exact (G.τ.injOn (hW hxW) hc e).symm
  refine ⟨c, hc, hend, rfl, ?_⟩
  exact rlb_of_ends (M) (L₀ := G.S.L) rfl (by rw [hcx]; exact hxW) (by rw [hcx]; exact hw)

include hW in
/-- **The image of a retained layer bond of `W` is a retained layer bond of `τ(W)`.** -/
theorem rlb_image (c : LBond (M))
    (hcR : c ∈ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' W))
    (hc : BlockFormDirichlet.LayerBump.initialFine (M) c ∈ G.X)
    (hend : ofs (BlockFormDirichlet.LayerBump.initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈
      G.X) :
    G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend ∈
      BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' (G.τ.map '' W)) := by
  obtain ⟨h1, h2⟩ := rlb_ends (M) (L₀ := G.S.L) rfl hcR
  have hj := G.minSeq_scale_le hm hmc Z c
  have hs1 := fun i => (G.singleL_small hsm hsm' c.1.2.2 hj i).1
  have hs2 := fun i => (G.singleL_small hsm hsm' c.1.2.2 hj i).2
  refine rlb_of_ends (M') (L₀ := G.S.L) G.hL ?_ ?_
  · rw [G.initialFine_minLbMap]; exact ⟨_, h1, rfl⟩
  · rw [G.initialFine_minLbMap]
    exact ⟨_, h2, (G.τ.map_ofs (hW h1) (hW h2) hs1 hs2).trans (congrArg (ofs _) (single_comp_symm G.τ.σ _ _))⟩

end WGrid

end GridMaps
end CoreLean
