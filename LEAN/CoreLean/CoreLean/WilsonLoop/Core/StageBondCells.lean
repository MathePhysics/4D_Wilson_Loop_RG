module

public import CoreLean.WilsonLoop.Core.StageDeviation
public import CoreLean.WilsonLoop.Core.StageOuterNear
public import CoreLean.WilsonLoop.Core.WilsonLocalComplexData

/-!
# The blocks of the stage bonds

Core, the proof of `prop:third-configuration`: the bonds of the stages of a component are far from the set `𝒲₂`, and the blocks of such a bond lie in the outer region.

* `Label.AreSmallOld.notMem_siteNbhd_of_mem_stageFineBonds`: a block of a stage bond is farther than `9M_c a_h` from `𝒲₂`.
* `Label.bondCells_subset_supportPlus`: the blocks of a bond of the label with both ends in `W⁺` lie in `W⁺`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open Finset Cubes Blocks

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The blocks of a bond of the label in `W⁺`** (Core, `def:density`(i)): for a positive scale `W⁺` contains a collar of the first domain, and it is a union of sites for the scale zero. -/
theorem bondCells_subset_supportPlus {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi ℓ.supportPlus) : C.bondCells hi b ⊆ ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · have hu := (ℓ.supportPlusSupport (eM₁ := 0) (R₂ := 0) (Nat.zero_le _) (Nat.zero_le _) (by simp)).isUnion
    exact C.bondCells_subset hi (hu.of_dvd (Scales.grid_side_dvd _ _ (Nat.zero_le _))) (Scales.mem_bondsWithin.1 hbW).1 (Scales.mem_bondsWithin.1 hbW).2
  · exact ℓ.hasCollar_supportPlus.bondCells_subset C.two_mul_L_le_mul_pow_eM hi hi₀ le_rfl (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1)

/-- **The blocks of a stage bond are far from `𝒲₂`** (Core, `lem:preparatory-geometry`(iii), `prop:third-configuration`): for the scales up to `h + 2` by the distance of the bond from `W_h^{∼2}`, and for the larger scales since the blocks lie in `Ω_{j-1}`, which does not meet `W_h^{∼10}`. -/
theorem AreSmallOld.notMem_siteNbhd_of_mem_stageFineBonds {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eMc : ℕ} (he : 1 ≤ eMc) (heMc : eMc + 2 ≤ C.eM) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {m : ℕ}
    (hm : P.oldOrder n + m < n) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))} (hb : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) (hbℓ : b ∈ ℓ.toDomainSeq.layerBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le) {x : Site C.size}
    (hx : x ∈ C.bondCells (hm.trans_le ℓ.ord_le).le b) (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) : x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * C.L ^ eMc * C.L ^ P.oldOrder n) := fun h ↦ by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 (h𝒳.mem_siteNbhd_oldNbhd hL heMc hX hxX h)
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = C.L ^ eMc * C.L ^ P.oldOrder n := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ, σ = C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := ⟨_, rfl⟩
  have hL₀ : 0 < C.L := by omega
  have hu₀ : 0 < u := hu ▸ Nat.mul_pos (Nat.pow_pos hL₀) (Nat.pow_pos hL₀)
  have hLu : 28 * u ≤ C.L * u := Nat.mul_le_mul_right _ hL
  have hσu : 784 * (C.L * u) ≤ σ := by
    have h₁ : C.L ^ (eMc + 2) ≤ C.M := Nat.pow_le_pow_right hL₀ heMc
    have h₂ : 1 ≤ C.R (P.oldOrder n + 1) := Nat.one_le_pow _ _ hL₀
    calc 784 * (C.L * u) = 28 * 28 * (C.L * u) := by norm_num
      _ ≤ C.L * C.L * (C.L * u) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hL hL)
      _ = C.L ^ (eMc + 2) * 1 * C.L ^ (P.oldOrder n + 1) := by
        rw [hu]
        ring
      _ ≤ σ := hσ ▸ Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂)
  have hxw' : dinf x w ≤ 9 * u := by rwa [hu, ← mul_assoc]
  rcases Nat.lt_or_ge m 3 with hm₃ | hm₃
  · have h₁ := (h𝒳 X hX).le_two_mul_dinf_centre_of_mem_stageFineBonds hL (Nat.le_add_right _ m) hm hb hw
    rw [← hσ] at h₁
    have h₂ : dinf x ((C.cells (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).centre b.2) ≤ 2 * C.L ^ (P.oldOrder n + m) := Scales.dinf_le_two_mul_of_mem_bondCells hx (C.centre_mem_bondCells_left _ b)
    have h₃ : C.L ^ (P.oldOrder n + m) ≤ C.L * u := by
      rw [hu, ← pow_add, ← pow_succ']
      exact Nat.pow_le_pow_right hL₀ (by omega)
    have h₄ := dinf_triangle w x ((C.cells (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).centre b.2)
    rw [dinf_comm w x] at h₄
    omega
  · have hRM : 2 * C.L ≤ 27 * C.L ^ C.eM := C.two_mul_L_le_mul_pow_eM
    have h₁ : x ∈ ℓ.Ω (P.oldOrder n + m - 1) := ℓ.toDomainSeq.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM _ (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hbℓ).1) hx
    have h₂ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 10 := by
      by_contra h₃
      have h₄ := distGE_oldNbhd (ℓ := ℓ) (X := X) (h𝒳 X hX).oldOrder_lt 2 8 w hw x (mem_compl.2 h₃)
      rw [← hσ, dinf_comm] at h₄
      omega
    exact (h𝒳 X hX).notMem_Ω_of_mem_oldNbhd le_rfl (h𝒳 X hX).oldOrder_lt h₂ (ℓ.toDomainSeq.Ω_anti (by omega) h₁)

end Label

end CoreLean.WilsonLoop

end
