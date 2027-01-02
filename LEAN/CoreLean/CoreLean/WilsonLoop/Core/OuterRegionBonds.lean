module

public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.InnerRegionBonds
public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceLayers

@[expose] public section

/-!
# The distance of the bonds of the boundary fields from the treated components

Core, `lem:chain-boundary-fields`(iii), `lem:distance`(ii): a bond of `𝖲_{m+1}` outside of the treated components of an operation of the order `n` has a weighted distance from them which is at least `M R_n` and which grows with `n - m`, since the layers between `m` and `n` lie between the bond and the components or the distance is large in the unit of the bond.

* `CubeSystem.dinf_centre_le_of_mem_bondCells`: the sites of the two cells of a bond are near its first end.
* `Label.Formation.le_siteDist_region_of_mem_boundaryBonds`: the distance.
* `Label.Formation.bondCells_subset_linkSupport_of_mem_boundaryBonds`: the position of the two cells.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

/-- The sites of the two cells of a bond of `T^{(m)}` are within `2 a_m` of its first end. -/
theorem CubeSystem.dinf_centre_le_of_mem_bondCells {C : CubeSystem} {m : ℕ} (hm : m ≤ C.k) {b : Fin 4 × Site (C.cellNum m)} {x : Site C.size} (hx : x ∈ C.bondCells hm b) : dinf ((C.cells m hm).centre b.2) x ≤ 2 * C.L ^ m := by
  have hside : (C.cells m hm).side = C.L ^ m := C.cells_side m hm
  have h₁ : dinf x ((C.cells m hm).centre ((C.cells m hm).cubeOf x)) ≤ C.L ^ m := ((C.cells m hm).dinf_centre_cubeOf_le x).trans (by rw [hside]; omega)
  have h₂ : dinf ((C.cells m hm).centre b.2) ((C.cells m hm).centre ((C.cells m hm).cubeOf x)) ≤ C.L ^ m := by
    rcases Scales.mem_bondCells.1 hx with h | h
    · rw [h, dinf_self]
      exact Nat.zero_le _
    · rw [h]
      exact ((C.cells m hm).dinf_centre_add_unit_le b.2 b.1).trans_eq hside
  have h₃ : dinf ((C.cells m hm).centre b.2) x ≤ dinf ((C.cells m hm).centre b.2) ((C.cells m hm).centre ((C.cells m hm).cubeOf x)) + dinf ((C.cells m hm).centre ((C.cells m hm).cubeOf x)) x := dinf_triangle _ _ _
  rw [dinf_comm ((C.cells m hm).centre ((C.cells m hm).cubeOf x)) x] at h₃
  omega

/-- **A bond of `𝖲_{m+1}` outside of the treated components is far from them** (Core, `lem:chain-boundary-fields`(iii), `lem:distance`(ii)): its two cells do not meet them, and in the weighted distance of the new sequence they are at a distance of at least `M R_n - 2 + 26 M (n - m - 2)`. -/
theorem Label.Formation.le_siteDist_region_of_mem_boundaryBonds {C : CubeSystem} (hL : 28 ≤ C.L) (hM : (C.L + 9) * C.M₂ ≤ C.M) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {P : OperationParams} (ρ : ℓ.RChoice) (h𝒳 : ℓ.AreSmallOld P ρ.treated) {m : ℕ} (hmn : m + 1 ≤ n) (hm : m + 1 ≤ C.k)
    {b : Fin 4 × Site (C.cellNum m)} (hb : C.fineBond m (Nat.le_of_succ_le hm) b ∈ f.boundaryBonds (m + 1)) (hbρ : (C.cells m (Nat.le_of_succ_le hm)).centre b.2 ∉ ρ.region) {x : Site C.size} (hx : x ∈ C.bondCells (Nat.le_of_succ_le hm) b) :
    x ∉ ρ.region ∧ ∀ v ∈ ρ.region, (C.M * C.R n : ℝ) - 2 + 26 * (C.M * ((n - m - 2 : ℕ) : ℝ)) ≤ (h𝒳.chainNewSeq hL).siteDist x v := by
  have hLp : 0 < C.L := C.L_pos
  obtain ⟨p, hp⟩ : ∃ p : Site C.size, p = (C.cells m (Nat.le_of_succ_le hm)).centre b.2 := ⟨_, rfl⟩
  obtain ⟨-, -, hreg, -⟩ := f.exists_fineBond_of_mem_boundaryBonds hL hM hmn hm hb
  change (C.cells m (Nat.le_of_succ_le hm)).centre b.2 ∈ ℓ.boundaryRegion m at hreg
  rw [← hp] at hreg hbρ
  have hpx : dinf p x ≤ 2 * C.L ^ m := hp ▸ CubeSystem.dinf_centre_le_of_mem_bondCells (Nat.le_of_succ_le hm) hx
  have hpow : C.L ^ m ≤ C.L ^ n := Nat.pow_le_pow_right hLp (by omega)
  have hpΛ : p ∉ ℓ.Λ (m + 1) := (mem_boundaryRegion.1 hreg).2
  have hMR (j : ℕ) : 3 ≤ C.M * C.R j := by
    have h₁ : 0 < C.R j := pow_pos hLp _
    have h₂ : 0 < C.M₂ := pow_pos hLp _
    have h₃ : 3 ≤ C.M := ((by omega : 3 ≤ C.L + 9).trans (Nat.le_mul_of_pos_right _ h₂)).trans hM
    exact h₃.trans (Nat.le_mul_of_pos_right _ h₁)
  -- the distance from the components
  have hfar (v : Site C.size) (hv : v ∈ ρ.region) : C.M * C.R n * C.L ^ n ≤ dinf x v + 2 * C.L ^ n := by
    have h₁ : C.M * C.R n * C.L ^ n ≤ dinf v p - 1 := ρ.distGE_region v hv p (Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 fun h ↦ hpΛ (ℓ.Λ_anti hmn h), hbρ⟩)
    have h₂ : dinf v p ≤ dinf v x + dinf x p := dinf_triangle v x p
    rw [dinf_comm v x, dinf_comm x p] at h₂
    omega
  have hxρ : x ∉ ρ.region := fun h ↦ by
    have h₁ := hfar x h
    rw [dinf_self, zero_add] at h₁
    have h₂ : 3 * C.L ^ n ≤ C.M * C.R n * C.L ^ n := Nat.mul_le_mul_right _ (hMR n)
    have h₃ : 0 < C.L ^ n := pow_pos hLp _
    omega
  refine ⟨hxρ, fun v hv ↦ ?_⟩
  -- the layer of the site
  have hxΩ : x ∉ (h𝒳.chainNewSeq hL).Ω (m + 1 + 1) := by
    rw [h𝒳.chainNewSeq_Ω hL, chainNewΩ]
    split_ifs with h
    · rw [Finset.mem_union, mem_chainOldΩ_of_notMem_treatedRegion hxρ]
      rintro (h' | h')
      · have h₁ : C.M * C.R (m + 1 + 1) * C.L ^ (m + 1 + 1) ≤ dinf x p - 1 := f.distGE_Ω_succ_compl_Λ h x h' p (Finset.mem_compl.2 hpΛ)
        rw [dinf_comm x p] at h₁
        have h₂ : 3 * C.L ^ (m + 1 + 1) ≤ C.M * C.R (m + 1 + 1) * C.L ^ (m + 1 + 1) := Nat.mul_le_mul_right _ (hMR _)
        have h₃ : C.L ^ m ≤ C.L ^ (m + 1 + 1) := Nat.pow_le_pow_right hLp (by omega)
        have h₄ : 0 < C.L ^ (m + 1 + 1) := pow_pos hLp _
        omega
      · exact hxρ h'
    · exact Finset.notMem_empty _
  have hkey := (h𝒳.chainNewSeq hL).dinf_div_pow_add_le_siteDist (A := ρ.regionᶜ) (j := m + 1) (n := n) ℓ.ord_le (h𝒳.chainNewSeq_Ω_succ (hL := hL)) (fun u _ w hw _ ↦ by
      have hw' : w ∈ ℓ.treatedRegion ρ.treated := Finset.notMem_compl.1 hw
      rw [h𝒳.chainNewSeq_Ω hL, chainNewΩ, ite_eq_left_of_eq_true _ _ (eq_true (le_refl n))]
      exact Finset.mem_union_right _ hw') (x := x) (y := v) (Finset.mem_compl.2 hxρ) (Finset.notMem_compl.2 hv) hxΩ
  refine le_trans (add_le_add ?_ ?_) hkey
  · have h₁ : (0 : ℝ) < (C.L : ℝ) ^ n := pow_pos (Nat.cast_pos.2 hLp) _
    rw [le_div_iff₀ h₁, sub_mul, sub_le_iff_le_add]
    exact_mod_cast hfar v hv
  · have hL' : (28 : ℝ) ≤ C.L := by exact_mod_cast hL
    have h₁ : (C.L : ℝ)⁻¹ ≤ 1 / 28 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hL'
    have h₂ : (0 : ℝ) ≤ C.M * ((n - m - 2 : ℕ) : ℝ) := by positivity
    have h₃ : n - (m + 1) - 1 = n - m - 2 := by omega
    have h₄ : ((27 * C.L ^ C.eM : ℕ) : ℝ) = 27 * (C.M : ℝ) := by
      rw [Nat.cast_mul]
      rfl
    rw [h₃, h₄]
    calc 26 * (C.M * ((n - m - 2 : ℕ) : ℝ)) ≤ (1 - 1 / 28) * 27 * (C.M * ((n - m - 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) h₂
      _ ≤ (1 - (C.L : ℝ)⁻¹) * 27 * (C.M * ((n - m - 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right (by linarith only [h₁]) h₂
      _ = (1 - (C.L : ℝ)⁻¹) * (27 * (C.M : ℝ) * ((n - m - 2 : ℕ) : ℝ)) := by ring

/-- **The two cells of a bond of `𝖲_{m+1}` lie in the support of the links** (Core, `lem:chain-boundary-fields`, hypothesis (a)), its first end lies in the support of the label, and it is a bond of `T^{(m)}` at `Ω_m`. -/
theorem Label.Formation.bondCells_subset_linkSupport_of_mem_boundaryBonds {C : CubeSystem} (hL : 28 ≤ C.L) (hM : (C.L + 9) * C.M₂ ≤ C.M) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {m : ℕ} (hmn : m + 1 ≤ n) (hm : m + 1 ≤ C.k)
    {b : Fin 4 × Site (C.cellNum m)} (hb : C.fineBond m (Nat.le_of_succ_le hm) b ∈ f.boundaryBonds (m + 1)) :
    b ∈ C.bondsMeeting m (Nat.le_of_succ_le hm) (ℓ.Ω m) ∧ C.bondCells (Nat.le_of_succ_le hm) b ⊆ ℓ.linkSupport ∧ (C.cells m (Nat.le_of_succ_le hm)).centre b.2 ∈ ℓ.support := by
  have hLp : 0 < C.L := C.L_pos
  have hn : 1 ≤ n := (Nat.succ_pos m).trans_le hmn
  have hmk : m ≤ C.k := Nat.le_of_succ_le hm
  obtain ⟨-, -, hreg, -⟩ := f.exists_fineBond_of_mem_boundaryBonds hL hM hmn hm hb
  change (C.cells m hmk).centre b.2 ∈ ℓ.boundaryRegion m at hreg
  have hpΛ : (C.cells m hmk).centre b.2 ∈ ℓ.Λ m := ℓ.boundaryRegion_subset m hreg
  -- an end in the next domain
  obtain ⟨u, hu, hpu⟩ : ∃ u ∈ ℓ.Ω (m + 1), dinf ((C.cells m hmk).centre b.2) u ≤ C.L ^ m := by
    obtain ⟨b', hb', he⟩ : ∃ b' : Fin 4 × Site (C.cellNum m), b' ∈ C.bondsMeeting m hmk (ℓ.Ω (m + 1)) ∧ C.fineBond m hmk b' = C.fineBond m hmk b := by
      obtain ⟨-, -, hk', b', hb', he⟩ := f.exists_of_mem_boundaryBonds hb
      exact ⟨b', hb', he⟩
    obtain rfl : b' = b := C.fineBond_injective m hmk he
    rcases Scales.mem_bondsMeeting.1 hb' with h | h
    · exact ⟨_, h, (dinf_self _).trans_le (Nat.zero_le _)⟩
    · exact ⟨_, h, ((C.cells m hmk).dinf_centre_add_unit_le b'.2 b'.1).trans_eq (C.cells_side m hmk)⟩
  have hcell {x : Site C.size} (hx : x ∈ C.bondCells hmk b) : dinf x u ≤ 3 * C.L ^ m := by
    have h₁ : dinf ((C.cells m hmk).centre b.2) x ≤ 2 * C.L ^ m := CubeSystem.dinf_centre_le_of_mem_bondCells hmk hx
    have h₂ : dinf x u ≤ dinf x ((C.cells m hmk).centre b.2) + dinf ((C.cells m hmk).centre b.2) u := dinf_triangle _ _ _
    rw [dinf_comm x ((C.cells m hmk).centre b.2)] at h₂
    omega
  refine ⟨Scales.mem_bondsMeeting.2 (.inl (ℓ.Λ_subset_Ω m hpΛ)), fun x hx ↦ ?_, ?_⟩
  · have hxu := hcell hx
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have hpos : 3 ≤ C.L ^ C.eM * C.L := (by omega : 3 ≤ C.L).trans (Nat.le_mul_of_pos_left _ (pow_pos hLp _))
      exact ℓ.mem_linkSupport_of_dinf_le hn hu (hxu.trans (by rw [pow_zero, mul_one]; exact hpos))
    · refine ℓ.Ω_one_subset_linkSupport hn (ℓ.Λ_subset_Ω_one h ?_)
      by_contra hxΛ
      have h₁ : C.M * C.R (m + 1) * C.L ^ (m + 1) ≤ dinf u x - 1 := f.distGE_Ω_succ_compl_Λ hmn u hu x (Finset.mem_compl.2 hxΛ)
      rw [dinf_comm] at h₁
      have h₂ : 3 ≤ C.M * C.R (m + 1) := ((by omega : 3 ≤ C.L + 9).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp C.eM₂))).trans (hM.trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _)))
      have h₃ : 3 * C.L ^ m ≤ C.M * C.R (m + 1) * C.L ^ (m + 1) := Nat.mul_le_mul h₂ (Nat.pow_le_pow_right hLp m.le_succ)
      have h₄ : 0 < C.L ^ m := pow_pos hLp _
      omega
  · rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have hpos : 1 ≤ C.L ^ C.eM * C.L := Nat.mul_pos (pow_pos hLp _) hLp
      exact ℓ.mem_support_of_dinf_le hn hu (hpu.trans (by rw [pow_zero]; exact hpos))
    · exact ℓ.Ω_one_subset_support hn (ℓ.Λ_subset_Ω_one h hpΛ)

end CoreLean.WilsonLoop

end
