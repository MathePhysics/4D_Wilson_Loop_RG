module

public import CoreLean.GridDG5
public import CoreLean.GridDG13

@[expose] public section

/-! # `lem:derived-grid-maps`, DG6e: the bounds of the supported fields

The grid map carries `W ∩ Ω_j` onto `τ(W) ∩ Ω'_j` for the domains of the minimal sequences (`WGrid.image_inter_Ω`).
The plaquettes of these sets, the bonds with both ends in them and the six plaquettes of a bond in the supports
correspond (`WGrid.plaqIn_map`, `WGrid.plaqIn_ofs_map`), and the plaquette values and the currents of a configuration
and of its push-forward are equal (`plaq_agree`, `current_agree`), so the bounds of `RetainedBaseFieldBounds` hold
together (`WGrid.fieldBounds_iff`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

include hW in
/-- **`τ(W ∩ Ω_j) = τ(W) ∩ Ω'_j`** for the domains of the minimal sequences. -/
lemma image_inter_Ω
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X) (j : ℕ) :
    G.τ.map '' (W ∩ (minimalSeq G.T m₁ mc Z m hm hmc).toDomSeq.Ω j) =
      G.τ.map '' W ∩ (minimalSeq G.T' m₁ mc Z' m hm' hmc').toDomSeq.Ω j := by
  ext y'
  constructor
  · rintro ⟨x, ⟨hxW, hxΩ⟩, rfl⟩
    exact ⟨⟨x, hxW, rfl⟩, (G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX (hW hxW) j).1 hxΩ⟩
  · rintro ⟨⟨x, hxW, rfl⟩, hΩ'⟩
    exact ⟨x, ⟨hxW, (G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX (hW hxW) j).2 hΩ'⟩, rfl⟩

end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

include hW in
/-- **The bounds of a supported field and of its push-forward hold together.** -/
theorem fieldBounds_iff [NeZero N] {Gg : GaugeGroup N} (hG : Gg.LieInput)
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (U : SupportedConfig G.T W N) (α : ℝ) :
    RetainedBaseFieldBounds (S := minimalSeq G.T m₁ mc Z m hm hmc) hG W (supportedConfigValue (minimalSeq G.T m₁ mc Z m hm hmc) W U) α ↔
      RetainedBaseFieldBounds (S := minimalSeq G.T' m₁ mc Z' m hm' hmc') hG (G.τ.map '' W)
        (supportedConfigValue (minimalSeq G.T' m₁ mc Z' m hm' hmc') (G.τ.map '' W) (G.pushSupp hW U)) α := by
  have hA4 : ∀ x ∈ G.X, AgreeP G.τ.σ (supportedConfigValue G.T W U)
      (supportedConfigValue G.T' (G.τ.map '' W) (G.pushSupp hW U)) x (G.τ.map x) 4 := fun x hx =>
    G.supported_agree hW U _ (fun μ y hy => G.scv_push hW U hy) hx
      (by have := G.N0_gt.1; omega) (by have := G.N0_gt.2; omega)
  have hA4A : ∀ x ∈ G.X, AgreeP G.τ.σ (supportedConfigValue (minimalSeq G.T m₁ mc Z m hm hmc) W U)
      (supportedConfigValue (minimalSeq G.T' m₁ mc Z' m hm' hmc') (G.τ.map '' W) (G.pushSupp hW U)) x (G.τ.map x) 4 := hA4
  have ha0 : SequenceAverages.a0 (minimalSeq G.T' m₁ mc Z' m hm' hmc') =
      SequenceAverages.a0 (minimalSeq G.T m₁ mc Z m hm hmc) := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  have hsp : ∀ j, sp (minimalSeq G.T' m₁ mc Z' m hm' hmc').L (minimalSeq G.T' m₁ mc Z' m hm' hmc').k j =
      sp (minimalSeq G.T m₁ mc Z m hm hmc).L (minimalSeq G.T m₁ mc Z m hm hmc).k j := fun j => by
    show sp G.S'.L G.S'.k j = sp G.S.L G.S.k j
    rw [G.hL, G.hk]
  have hk : (minimalSeq G.T' m₁ mc Z' m hm' hmc').k = (minimalSeq G.T m₁ mc Z m hm hmc).k := G.hk
  have hWΩ : ∀ j, W ∩ (minimalSeq G.T m₁ mc Z m hm hmc).toDomSeq.Ω j ⊆ G.X := fun j x hx => hW hx.1
  have himg := G.image_inter_Ω hm hm' hmc hmc' Z Z' hW hΩ hΩX
  -- the bonds of `W ∩ Ω_j` at `x` and of `τW ∩ Ω'_j` at `τx`
  have hend : ∀ j μ {x}, x ∈ W → (x + unit _ μ ∈ W ∩ (minimalSeq G.T m₁ mc Z m hm hmc).toDomSeq.Ω j ↔
      G.τ.map x + unit _ (G.τ.σ μ) ∈ G.τ.map '' W ∩ (minimalSeq G.T' m₁ mc Z' m hm' hmc').toDomSeq.Ω j) := by
    intro j μ x hxW
    rw [← himg]
    have e : ∀ {M : ℕ} [NeZero M] (κ : Fin 4) (y : Site M), y + unit M κ = ofs y (Pi.single κ 1) := fun κ y => by
      have := ofs_add_single y 0 κ 1
      rwa [zero_add, GridMaps.ofs_zero, one_smul, eq_comm] at this
    have hsi : ∀ i, |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| ≤ 3 := fun i => by
      by_cases h : i = μ
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    rw [e μ, e (G.τ.σ μ), ← single_comp_symm G.τ.σ μ 1]
    exact G.ofs_mem_iff3 (hWΩ j) (hW hxW) _ hsi
  -- the six plaquettes
  have hsix : ∀ μ {x}, x ∈ G.X → (SupportCont.Six (PlaqIn W) μ x ↔
      SupportCont.Six (PlaqIn (G.τ.map '' W)) (G.τ.σ μ) (G.τ.map x)) := by
    intro μ x hx
    have hm1 : ∀ ν (i : Fin 4), |(Pi.single ν (-1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun ν i => by
      by_cases h : i = ν
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    unfold SupportCont.Six
    refine Iff.trans (forall_congr' fun ν => ?_) (G.τ.σ.forall_congr_right (q := fun ν => ν ≠ G.τ.σ μ →
      PlaqIn (G.τ.map '' W) ν (G.τ.σ μ) (G.τ.map x) ∧ PlaqIn (G.τ.map '' W) ν (G.τ.σ μ) (G.τ.map x - unit _ ν)))
    refine imp_congr G.τ.σ.injective.ne_iff.symm ?_
    rw [sub_unit_eq_ofs, sub_unit_eq_ofs, G.plaqIn_map hW hx, G.plaqIn_ofs_map hW hx (hm1 ν), single_comp_symm]
  unfold RetainedBaseFieldBounds
  constructor
  · intro h j hj
    obtain ⟨hpl, hcur⟩ := h j (by rw [← hk]; exact hj)
    refine ⟨fun μ' ν' x' hx' => ?_, fun μ' x' hx'1 hx'2 hs => ?_⟩
    · obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
      obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
      have hx0 : x' ∈ G.τ.map '' (W ∩ (minimalSeq G.T m₁ mc Z m hm hmc).toDomSeq.Ω j) := by
        rw [himg]; exact hx'.1
      obtain ⟨x, hxW, rfl⟩ := hx0
      have hp : PlaqIn (W ∩ (minimalSeq G.T m₁ mc Z m hm hmc).toDomSeq.Ω j) μ ν x :=
        (G.plaqIn_map (hWΩ j) (hW hxW.1) μ ν).2 (by rw [himg]; exact hx')
      rw [plaq_agreeP ((hA4A x (hW hxW.1)).mono (by norm_num)) μ ν, ha0, hsp]
      exact hpl μ ν x hp
    · have hx0 : x' ∈ G.τ.map '' (W ∩ (minimalSeq G.T m₁ mc Z m hm hmc).toDomSeq.Ω j) := by
        rw [himg]; exact hx'1
      obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
      obtain ⟨x, hxW, rfl⟩ := hx0
      have hb := hcur μ x hxW ((hend j μ hxW.1).2 hx'2) ((hsix μ (hW hxW.1)).2 hs)
      rw [ha0, hsp, current_agreeP hG _ (hA4A x (hW hxW.1)) μ]
      exact hb
  · intro h j hj
    obtain ⟨hpl, hcur⟩ := h j (by rw [hk]; exact hj)
    refine ⟨fun μ ν x hx => ?_, fun μ x hx1 hx2 hs => ?_⟩
    · have hxX : x ∈ G.X := hWΩ j hx.1
      have hp := (G.plaqIn_map (hWΩ j) hxX μ ν).1 hx
      rw [himg] at hp
      have hb := hpl (G.τ.σ μ) (G.τ.σ ν) _ hp
      rw [plaq_agreeP ((hA4A x hxX).mono (by norm_num)) μ ν, ha0, hsp] at hb
      exact hb
    · have hb := hcur (G.τ.σ μ) (G.τ.map x) ((himg j) ▸ ⟨x, hx1, rfl⟩) ((hend j μ hx1.1).1 hx2)
        ((hsix μ (hW hx1.1)).1 hs)
      rw [ha0, hsp, current_agreeP hG _ (hA4A x (hW hx1.1)) μ] at hb
      exact hb

end WGrid

end GridMaps
end CoreLean
