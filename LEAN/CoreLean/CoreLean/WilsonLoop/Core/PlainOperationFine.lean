module

public import CoreLean.WilsonLoop.Core.PlainOperationCut

/-!
# The third setting on the finer grid

Core, `def:chain-pair`, `lem:third-sequence` and `lem:chain-far`.
The grid of side `(M/L)a_n` is the grid of order `n - 1`. Use the grid
of order `h` for the hole. The domains and the layers of the refinement
are unchanged. Its enlarged set of sites uses the finer grid.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open CubeGrid

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {Y : Finset (Site C.size)}

/-- The side required by the example after (G2) on the finer grid. -/
theorem plainFine_side (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (hn : n ≤ C.k) :
    12 * C.L ^ 𝔟.eMc * C.L ^ n ≤ (C.pi (n - 1) ((Nat.sub_le _ _).trans hn)).side := by
  rw [CubeSystem.pi_side]
  have h₁ : 12 * C.L ^ 𝔟.eMc * C.L ≤ C.M := by
    have h := Nat.pow_le_pow_right C.L_pos 𝔟.eMc_add_two_le
    rw [pow_add, sq] at h
    exact le_trans (by rw [mul_comm 12, mul_assoc]; gcongr; omega) h
  have h₂ : C.L ^ n ≤ C.L * C.L ^ (n - 1) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right C.L_pos (by omega)
  exact (Nat.mul_le_mul_left _ h₂).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h₁)

variable (h𝒳 𝔟 hL Y) in
/-- The setting with the enlargement of `Y₁` on its own grid. -/
def plainFineSetting : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27 :=
  ℓ.toDomainSeq.holeSetting 𝔟.eMc 𝔟.M₁ (P.oldOrder n) Y (ℓ.chainNbhd P 𝒳 2)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) 𝔟.M₁_le 𝔟.eMc_le_eM
    ((P.oldOrder_le n).trans ℓ.ord_le)
    ((h𝒳.distGE_compl_chainOuterRegion hL 𝔟.eMc_add_two_le).mono
      le_rfl subset_rfl (h𝒳.Ω_subset_chainOldΩ _)) n ℓ.ord_le
    (ℓ.Ω_of_lt _ n.lt_succ_self) (C.pi (n - 1) ((Nat.sub_le _ _).trans ℓ.ord_le))
    (le_trans (Nat.mul_le_mul_right _
      (le_trans (by decide : 2 ≤ 12) (Nat.le_mul_of_pos_right 12 (pow_pos C.L_pos _))))
      (plainFine_side 𝔟 hL ℓ.ord_le))

/-- In particular all weighted distances and block centres in the
localised sequence are those of the third setting. -/
theorem plainFineSetting_D' :
    (h𝒳.plainFineSetting 𝔟 hL Y).D' = (h𝒳.thirdSetting 𝔟 hL Y).D' := rfl

/-- The example after (G2) for a third domain of the finer grid.
The boxes of the hole are a whole coarse layer inside their components. -/
theorem plainFine_refinement (h₁ : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY : Y ∈ (C.pi (n - 1) ((Nat.sub_le _ _).trans ℓ.ord_le)).domainSites)
    (hall : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y) :
    (h𝒳.plainFineSetting 𝔟 hL Y).IsHoleRefinement 𝔟.M₁ n
      (C.pi (n - 1) ((Nat.sub_le _ _).trans ℓ.ord_le)) Y (P.oldOrder n)
      (ℓ.chainNbhd P 𝒳 2) := by
  have hh := hn.le.trans ℓ.ord_le
  have hpred := (Nat.sub_le n 1).trans ℓ.ord_le
  have hu : ∀ X ∈ 𝒳, (C.pi (P.oldOrder n) hh).IsUnion (ℓ.oldNbhd X (P.oldOrder n) 2) :=
    fun X hX ↦ (isUnion_oldNbhd (h𝒳 X hX).oldOrder_lt 2).of_dvd
      ((C.pi_side_dvd_pi_of_le (Nat.le_succ _) (Nat.le_trans hn ℓ.ord_le)).trans
        (C.pi_side_dvd_r _))
  refine DomainSeq.isHoleRefinement_holeSetting h₁ hn (CubeGrid.domainSites_subset_nonemptyUnions _ hY)
    ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 12)).trans
      ((mul_assoc 12 _ _).symm.trans_le (plainFine_side 𝔟 hL ℓ.ord_le)))
    ⟨C.pi (P.oldOrder n) hh, ?_, ?_, ?_, ?_, ?_⟩ fun i hi _ ↦
      (h𝒳.distGE_chainOldΩ_chainNbhd hL 𝔟.eMc_add_two_le hi).mono
        le_rfl (h𝒳.Ω_subset_chainOldΩ _) subset_rfl
  · rw [CubeSystem.pi_side]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ 𝔟.eMc_le_eM) dvd_rfl
  · rw [CubeSystem.pi_side, CubeSystem.pi_side,
      show C.L ^ n = C.L * C.L ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
    exact le_of_eq (by ring)
  · rw [CubeSystem.pi_side, CubeSystem.pi_side]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (by omega))
  · obtain ⟨Q, hQ⟩ := isUnion_iff_exists.1 (IsUnion.biUnion hu)
    refine ⟨Q, hQ, fun q hq ↦ ?_⟩
    obtain ⟨w, hw⟩ := unionSites_nonempty.2 (singleton_nonempty q)
    have hwW : w ∈ ℓ.chainNbhd P 𝒳 2 :=
      hQ.subset (unionSites_mono (singleton_subset_iff.2 hq) hw)
    obtain ⟨X, hX, hwX⟩ := mem_chainNbhd.1 hwW
    have hqX : (C.pi (P.oldOrder n) hh).unionSites {q} ⊆ ℓ.componentInterior X := by
      rw [unionSites_singleton, ← mem_singleton.1 (mem_unionSites.1 hw)]
      exact (hu X hX w hwX).trans ((h𝒳 X hX).oldNbhd_subset_componentInterior
        le_rfl hn (by decide))
    have hside : (C.pi (n - 1) hpred).side ≤ 1 * (C.M * C.R n * C.L ^ n) := by
      rw [CubeSystem.pi_side, one_mul]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
        (Nat.pow_le_pow_right C.L_pos (Nat.sub_le _ _))
    have hd := (ℓ.distGE_componentInterior X 1).mono hside hqX subset_rfl
    by_cases hx : ((C.pi n ℓ.ord_le).unionSites X ∩ Y).Nonempty
    · have hsub := hall X hX hx
      exact .inl ⟨hqX.trans ((componentInterior_subset X).trans hsub),
        hd.mono le_rfl subset_rfl (compl_subset_compl.2 hsub)⟩
    · exact .inr (hd.mono le_rfl subset_rfl fun z hz ↦
        mem_compl.2 fun h ↦ hx ⟨z, mem_inter.2 ⟨h, hz⟩⟩)
  · intro x hx hw
    have hs : (C.pi (P.oldOrder n) hh).side ≤ chainWidth C n P := by
      rw [CubeSystem.pi_side, chainWidth]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
        (Nat.pow_le_pow_right C.L_pos (Nat.le_succ _))
    have h := mem_sdiff.1 (h𝒳.mem_sdiff_of_mem_siteNbhd_chainNbhd
      (mem_sdiff.1 hx).2 (siteNbhd_mono subset_rfl hs hw))
    rw [chainOldΩ_of_le_oldOrder le_rfl] at h
    exact mem_sdiff.2 ⟨h.1, fun h' ↦ h.2 (h𝒳.Ω_subset_chainOldΩ _ h')⟩

/-- The refinement and support properties used at the finer third
domain. The grid side is at least `12 M_c a_n` already under
`eq:block-size`. -/
theorem plainFine_support (h₁ : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY : Y ∈ (C.pi (n - 1) ((Nat.sub_le _ _).trans ℓ.ord_le)).domainSites)
    (hall : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y)
    {eM₁ R₂ : ℕ} (he : eM₁ ≤ C.eM) (hM₁ : 0 < 𝔟.M₁)
    (hR : R₂ * C.L ^ eM₁ ≤ C.L ^ 𝔟.eMc) :
    let D := h𝒳.plainFineSetting 𝔟 hL Y
    D.IsRefinement 𝔟.M₁ n (C.pi (n - 1) ((Nat.sub_le _ _).trans ℓ.ord_le)) Y ∧
    D.IsSupport eM₁ (he.trans (C.eM_le_mT.trans (Nat.le_add_right _ _))) R₂ := by
  have H := plainFine_refinement (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) h₁ hn hY hall
  have hu {e : ℕ} (he : e ≤ C.eM) :
      (C.grid e (he.trans (C.eM_le_mT.trans (Nat.le_add_right _ _)))).IsUnion Y :=
    (CubeGrid.IsUnion.of_mem_domainSites hY).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hmc : 𝔟.eMc + 1 ≤ C.eM := by have := 𝔟.eMc_add_two_le; omega
  exact ⟨H.isRefinement (by omega) 𝔟.M₁_le ℓ.ord_le (plainFine_side 𝔟 hL ℓ.ord_le) (by
      rw [CubeSystem.pi_side, CubeSystem.M, ← pow_add]
      exact pow_dvd_pow C.L (by omega)),
    H.isSupport ℓ.ord_le ((hu he).sdiff (h𝒳.isUnion_chainNbhd he 2)) (hu he) (hu hmc) (h𝒳.isUnion_chainNbhd he 2)
      (h𝒳.isUnion_chainNbhd hmc 2) hM₁ hR⟩

end CoreLean.WilsonLoop.Label.AreSmallOld

end
