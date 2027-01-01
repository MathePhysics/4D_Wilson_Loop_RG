module

public import CoreLean.WilsonLoop.Core.ChainFirstSetting
public import CoreLean.WilsonLoop.Core.SiteCutoff

/-!
# A cut-off at the boundary with bounded second differences

Core, `lem:chain-link`, `def:chain-entries`: the cut-off `χ₂` of the second link equals one near the boundary layer of its domain, vanishes far from the complement, and has first and second differences at most one in the unit `a_n`.

* `LocalisedSetting.exists_isUnitCutoff_isBoundaryCutoff`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Lattices Blocks SequenceAverages

/-- **There is a cut-off as in `lem:chain-link` whose second differences are bounded, too** (Core, `def:chain-entries`), for `L ≥ 11` and `M_c ≥ L`: the twofold mean over cubes of the size `2a_n`, which decreases from one to zero between the distances `2a_n` and `6a_n` from the boundary layer. -/
theorem exists_isUnitCutoff_isBoundaryCutoff {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} (𝔖 : LocalisedSetting he R he' R') {M₁ n : ℕ} (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ e') (h1 : 1 ≤ e') (hn : n ≤ S.k) (Y : Finset (Site S.size)) :
    ∃ χ, IsUnitCutoff S n 1 χ ∧ 𝔖.IsBoundaryCutoff M₁ n Y χ := by
  have hL₀ : 0 < S.L ^ n := pow_pos S.L_pos n
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := by exact_mod_cast hL₀
  have hm : 2 * S.L ^ n ≠ 0 := (Nat.mul_pos two_pos hL₀).ne'
  have hq : (S.L : ℝ) ^ n * ((2 * S.L ^ n : ℕ) : ℝ)⁻¹ = 1 / 2 := by
    push_cast
    field_simp
  obtain ⟨W, hW⟩ : ∃ W : Finset (Site S.size), W = Y \ minimalΩ S e' M₁ Y n n := ⟨_, rfl⟩
  have hd (x : Site S.size) (μ : Fin 4) : (S.L : ℝ) ^ n * |siteCutoff W (2 * S.L ^ n) (2 * S.L ^ n) (x + unit _ μ) - siteCutoff W (2 * S.L ^ n) (2 * S.L ^ n) x| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (abs_siteCutoff_add_sub_le (A := W) (r := 2 * S.L ^ n) hm x μ) hLn.le).trans ?_
    rw [hq]
    norm_num
  refine ⟨siteCutoff W (2 * S.L ^ n) (2 * S.L ^ n), ⟨siteCutoff_mem_Icc hm, hd, fun x μ ν ↦ ?_⟩, ⟨fun x _ ↦ siteCutoff_mem_Icc hm x, fun x _ hx ↦ siteCutoff_eq_one hm (hW ▸ hx), fun x _ hx ↦ siteCutoff_eq_zero hm fun h ↦ hx ?_, fun b _ ↦ hd b.2 b.1⟩⟩
  · refine (mul_le_mul_of_nonneg_left (abs_siteCutoff_second_diff_le (A := W) (r := 2 * S.L ^ n) hm x μ ν) (sq_nonneg _)).trans ?_
    rw [mul_left_comm, ← mul_pow, hq]
    norm_num
  · obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 h
    rw [hW, minimalΩ_of_le le_rfl, mem_sdiff] at hy
    obtain ⟨z, hz, hzy⟩ := exists_dinf_le_of_not_distGE fun h ↦ hy.2 (mem_minimalDomain_of_distGE (by omega) h)
    refine mem_siteNbhd.2 ⟨z, hz, (dinf_triangle x y z).trans ?_⟩
    rw [dinf_comm] at hzy
    have h₁ := hzy.trans (minimalDepth_le_four_mul hL hM₁ n)
    have h₂ : 7 * S.L ^ n ≤ 2 * S.L ^ e' * S.L ^ n := by
      have h₃ : S.L ≤ S.L ^ e' := Nat.le_self_pow (by omega) _
      exact Nat.mul_le_mul_right _ (by omega)
    have h₃ : 6 * S.L ^ e' * S.L ^ n = 4 * S.L ^ e' * S.L ^ n + 2 * S.L ^ e' * S.L ^ n := by ring
    change _ ≤ 6 * S.L ^ e' * S.L ^ n - 1
    omega

end CoreLean.WilsonLoop.LocalisedSetting

end
