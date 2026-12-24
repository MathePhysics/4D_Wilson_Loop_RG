module

public import CoreLean.GridDG6
public import CoreLean.GridDG14

@[expose] public section

/-! # `lem:derived-grid-maps`, DG6e: regular fields, the fibres and minimality

* A supported field and its push-forward are regular together (`WGrid.regularField_iff`): the values lie in `G` together
  (`WGrid.pull_push`), and the bounds hold together (`WGrid.fieldBounds_iff`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal

variable {N : ℕ}

/-- **The ends of a retained layer bond of `S.ef '' W` are sites of `W`.** -/
lemma rlb_ends (S : SeqDom) {L₀ : ℕ} (hL : S.L = L₀) {W : Set (Site (SequenceAverages.N0 S))} {c : LBond S}
    (hc : c ∈ BlockFormDirichlet.retainedLayerBonds S (S.ef '' W)) :
    BlockFormDirichlet.LayerBump.initialFine S c ∈ W ∧
      ofs (BlockFormDirichlet.LayerBump.initialFine S c) (Pi.single c.1.2.2 ((L₀ ^ c.1.1 : ℕ) : ℤ)) ∈ W := by
  obtain ⟨h1, h2⟩ := hc
  have hinj : ∀ {s : Site (SequenceAverages.N0 S)}, S.ef s ∈ S.ef '' W → s ∈ W := fun {s} hs => by
    obtain ⟨y, hy, he⟩ := hs; exact ef_inj he ▸ hy
  have e0 := BlockFormDirichlet.LayerBump.ef_initialFine S c
  have e1 : S.ef (ofs (BlockFormDirichlet.LayerBump.initialFine S c) (Pi.single c.1.2.2 ((L₀ ^ c.1.1 : ℕ) : ℤ))) =
      S.bend c.scale c.1.2.1 c.1.2.2 := by
    rw [ef_ofs_single S hL, e0, CoreLean.SFBounds.bend_eq_step]; rfl
  exact ⟨hinj (by rw [e0]; exact h1), hinj (by rw [e1]; exact h2)⟩

/-- A layer bond whose ends are sites of `W` is a retained layer bond of `S.ef '' W`. -/
lemma rlb_of_ends (S : SeqDom) {L₀ : ℕ} (hL : S.L = L₀) {W : Set (Site (SequenceAverages.N0 S))} {c : LBond S}
    (h1 : BlockFormDirichlet.LayerBump.initialFine S c ∈ W)
    (h2 : ofs (BlockFormDirichlet.LayerBump.initialFine S c) (Pi.single c.1.2.2 ((L₀ ^ c.1.1 : ℕ) : ℤ)) ∈ W) :
    c ∈ BlockFormDirichlet.retainedLayerBonds S (S.ef '' W) := by
  have e0 := BlockFormDirichlet.LayerBump.ef_initialFine S c
  have e1 : S.ef (ofs (BlockFormDirichlet.LayerBump.initialFine S c) (Pi.single c.1.2.2 ((L₀ ^ c.1.1 : ℕ) : ℤ))) =
      S.bend c.scale c.1.2.1 c.1.2.2 := by
    rw [ef_ofs_single S hL, e0, CoreLean.SFBounds.bend_eq_step]; rfl
  exact ⟨e0 ▸ ⟨_, h1, rfl⟩, e1 ▸ ⟨_, h2, rfl⟩⟩

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

include hW in
/-- **A supported field and its push-forward are regular together.** -/
theorem regularField_iff [NeZero N] {Gg : GaugeGroup N} (hG : Gg.LieInput)
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (U : SupportedConfig G.T W N) (ε : ℝ) :
    SupportedRegularField (minimalSeq G.T m₁ mc Z m hm hmc) hG W U ε ↔
      SupportedRegularField (minimalSeq G.T' m₁ mc Z' m hm' hmc') hG (G.τ.map '' W) (G.pushSupp hW U) ε := by
  unfold SupportedRegularField
  refine and_congr ?_ (G.fieldBounds_iff hm hm' hmc hmc' Z Z' hW hG hΩ hΩX U ε)
  constructor
  · intro h b'
    exact h _
  · intro h b
    rw [← G.pull_push hW U]
    exact h _

end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

include hW in
/-- **A supported field lies in the fibre of data `V` iff its push-forward lies in the fibre of corresponding data.** -/
theorem fibre_iff [NeZero N]
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) j 0 + 1) <
      SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) j 0 + 1) < SequenceAverages.N0 G.T')
    (V : LBond (minimalSeq G.T m₁ mc Z m hm hmc) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (V' : LBond (minimalSeq G.T' m₁ mc Z' m hm' hmc') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hVV : ∀ c hc hend, V' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V c)
    (U : SupportedConfig G.T W N) :
    U ∈ SupportedDataFibre (minimalSeq G.T m₁ mc Z m hm hmc) W V ↔
      G.pushSupp hW U ∈ SupportedDataFibre (minimalSeq G.T' m₁ mc Z' m hm' hmc') (G.τ.map '' W) V' := by
  -- the data of corresponding bonds
  have hdata : ∀ c hc hend, layerData (minimalSeq G.T' m₁ mc Z' m hm' hmc')
      (supportedConfigValue (minimalSeq G.T' m₁ mc Z' m hm' hmc') (G.τ.map '' W) (G.pushSupp hW U))
      (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) =
      layerData (minimalSeq G.T m₁ mc Z m hm hmc) (supportedConfigValue (minimalSeq G.T m₁ mc Z m hm hmc) W U) c := by
    intro c hc hend
    have hj := G.minSeq_scale_le hm hmc Z c
    have hA : AgreeP G.τ.σ (supportedConfigValue (minimalSeq G.T m₁ mc Z m hm hmc) W U)
        (supportedConfigValue (minimalSeq G.T' m₁ mc Z' m hm' hmc') (G.τ.map '' W) (G.pushSupp hW U))
        (BlockFormDirichlet.LayerBump.initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c)
        (G.τ.map (BlockFormDirichlet.LayerBump.initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c))
        (radL (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) c.1.1 0) :=
      G.supported_agree hW U _ (fun μ y hy => G.scv_push hW U hy) hc (hrad _ hj).1 (hrad _ hj).2
    exact G.layerData_minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' _ _ c hc hend
      (by rw [G.initialFine_minLbMap]; exact hA)
  -- the offsets of the second ends are small
  have hsmall : ∀ (μ : Fin 4) (j : ℕ), j ≤ m → ∀ i,
      2 * |(Pi.single μ ((G.S.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T : ℤ) ∧
      2 * |(Pi.single μ ((G.S.L ^ j : ℕ) : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T' : ℤ) := by
    intro μ j hj i
    have hLj : G.S.L ^ j ≤ G.S.L ^ m := Nat.pow_le_pow_right G.S.Lpos hj
    by_cases hi : i = μ
    · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (by positivity)]
      exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩
    · rw [Pi.single_eq_of_ne hi, abs_zero, mul_zero]
      exact ⟨by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _), by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)⟩
  constructor
  · intro hU c' hc'
    obtain ⟨h1, h2⟩ := rlb_ends (minimalSeq G.T' m₁ mc Z' m hm' hmc') (L₀ := G.S.L) G.hL hc'
    obtain ⟨x, hxW, hxe⟩ := h1
    have hj := minSeqG_scale_le G.T' hm' hmc' Z' c'
    have hs1 := fun i => (hsmall (G.τ.σ.symm c'.1.2.2) c'.1.1 hj i).1
    have hs2 := fun i => (hsmall (G.τ.σ.symm c'.1.2.2) c'.1.1 hj i).2
    have hsc : (Pi.single (G.τ.σ.symm c'.1.2.2) ((G.S.L ^ c'.1.1 : ℕ) : ℤ) : Fin 4 → ℤ) ∘ G.τ.σ.symm =
        Pi.single c'.1.2.2 ((G.S.L ^ c'.1.1 : ℕ) : ℤ) := by rw [single_comp_symm, Equiv.apply_symm_apply]
    have hw : ofs x (Pi.single (G.τ.σ.symm c'.1.2.2) ((G.S.L ^ c'.1.1 : ℕ) : ℤ)) ∈ W :=
      (G.τ.ofs_mem_image_iff hW (hW hxW) hs1 hs2).1 (by rw [hsc, hxe]; exact h2)
    obtain ⟨c, hc, hend, rfl⟩ := G.minLbMap_surj hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c' (hW hxW) hxe.symm
      (hW hw) (by rw [← hxe]; exact ((G.τ.map_ofs (hW hxW) (hW hw) hs1 hs2).trans (congrArg (ofs _) hsc)).symm)
    have hdir : G.τ.σ.symm (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend).1.2.2 = c.1.2.2 :=
      G.τ.σ.symm_apply_apply _
    rw [hdir] at hw
    have hcx : BlockFormDirichlet.LayerBump.initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c = x := by
      have e := G.initialFine_minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend
      rw [← hxe] at e
      exact (G.τ.injOn (hW hxW) hc e).symm
    have hcR : c ∈ BlockFormDirichlet.retainedLayerBonds (minimalSeq G.T m₁ mc Z m hm hmc) ((minimalSeq G.T m₁ mc Z m hm hmc).ef '' W) :=
      rlb_of_ends (minimalSeq G.T m₁ mc Z m hm hmc) (L₀ := G.S.L) rfl (by rw [hcx]; exact hxW) (by rw [hcx]; exact hw)
    rw [hdata, hU c hcR, hVV]
  · intro hU c hc
    obtain ⟨h1, h2⟩ := rlb_ends (minimalSeq G.T m₁ mc Z m hm hmc) (L₀ := G.S.L) rfl hc
    have hj := G.minSeq_scale_le hm hmc Z c
    have hs1 := fun i => (hsmall c.1.2.2 c.1.1 hj i).1
    have hs2 := fun i => (hsmall c.1.2.2 c.1.1 hj i).2
    have hc'R : G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c (hW h1) (hW h2) ∈
        BlockFormDirichlet.retainedLayerBonds (minimalSeq G.T' m₁ mc Z' m hm' hmc') ((minimalSeq G.T' m₁ mc Z' m hm' hmc').ef '' (G.τ.map '' W)) := by
      refine rlb_of_ends (minimalSeq G.T' m₁ mc Z' m hm' hmc') (L₀ := G.S.L) G.hL ?_ ?_
      · rw [G.initialFine_minLbMap]; exact ⟨_, h1, rfl⟩
      · rw [G.initialFine_minLbMap]
        exact ⟨_, h2, (G.τ.map_ofs (hW h1) (hW h2) hs1 hs2).trans (congrArg (ofs _) (single_comp_symm G.τ.σ _ _))⟩
    have e := hU _ hc'R
    rw [hdata, hVV] at e
    exact e
end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

include hW in
/-- **A supported field is a supported minimal field of data `V` iff its push-forward is one of corresponding data.** -/
theorem minimalField_iff [NeZero N] {Gg : GaugeGroup N} (hG : Gg.LieInput)
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) j 0 + 1) <
      SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) j 0 + 1) < SequenceAverages.N0 G.T')
    (V : LBond (minimalSeq G.T m₁ mc Z m hm hmc) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (V' : LBond (minimalSeq G.T' m₁ mc Z' m hm' hmc') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hVV : ∀ c hc hend, V' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V c)
    (ε : ℝ) (U : SupportedConfig G.T W N) :
    SupportedMinimalField (minimalSeq G.T m₁ mc Z m hm hmc) hG W ε V U ↔
      SupportedMinimalField (minimalSeq G.T' m₁ mc Z' m hm' hmc') hG (G.τ.map '' W) ε V' (G.pushSupp hW U) := by
  have hF := fun U => G.fibre_iff hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hrad V V' hVV U
  have hR := fun U => G.regularField_iff hm hm' hmc hmc' Z Z' hW hG hΩ hΩX U ε
  have hA : ∀ U : SupportedConfig G.T W N,
      supportAction (minimalSeq G.T' m₁ mc Z' m hm' hmc') (G.τ.map '' W) (G.pushSupp hW U) =
        supportAction (minimalSeq G.T m₁ mc Z m hm hmc) W U := fun U => G.supportAction_push hW U
  unfold SupportedMinimalField
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(hF U).1 h1, (hR U).1 h2, fun U'' g1 g2 => ?_⟩
    have e := G.push_pull hW U''
    have k1 := (hF (G.pullSupp hW U'')).2 (e.symm ▸ g1)
    have k2 := (hR (G.pullSupp hW U'')).2 (e.symm ▸ g2)
    have k := h3 _ k1 k2
    have a1 := hA U
    have a2 := hA (G.pullSupp hW U'')
    rw [e] at a2
    linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(hF U).2 h1, (hR U).2 h2, fun U'' g1 g2 => ?_⟩
    have k := h3 _ ((hF U'').1 g1) ((hR U'').1 g2)
    have a1 := hA U
    have a2 := hA U''
    linarith
end WGrid

end GridMaps
end CoreLean
