module

public import CoreLean.WilsonLoop.Core.BoundaryBondBlocks
public import CoreLean.WilsonLoop.Core.BoundaryChangeTests

@[expose] public section

/-!
# The distance of the bonds of the boundary fields from the complement of their region

Core, `def:boundary-field`(ii), and the proof of `lem:chain-boundary-fields`: the bonds `𝖲_i` lie deep in the region `𝖸 = cl(Λ_{i-1} ∖ Λ_i)`, on which the localised minimiser of the boundary field of the scale `i` is formed. The estimate
holds for the step which forms the regions of the index `i` (`Label.side_le_dinf_add_of_mem_enlargedS`), and it is kept by all later steps and operations.

* `Label.Formation.side_le_dinf_add_of_mem_boundaryBonds`: the distance of a bond of `𝖲_i` from the complement of `𝖸`.
* `Label.Formation.side_le_dinf_add_of_mem_component`: the distance from the complement of the part of `𝖸` in a treated component of an operation.
* `Label.Formation.distGE_Λ_compl_Ω`, `Label.Formation.distGE_Ω_succ_compl_Λ`: the boundary of `Ω_i` lies deep in `𝖸`.
-/

open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks Cubes CubeGrid

variable {C : CubeSystem}

namespace Label

/-- **The bonds of `𝖲_i` lie deep in the region `𝖸` of their boundary field** (Core, `def:boundary-field`(ii)): a site outside `cl(Λ_{i-1} ∖ Λ_i)` is at a distance of at least `M R_i a_i - 3 M₂ R_i a_i - a_i` from the first end. -/
theorem Formation.side_le_dinf_add_of_mem_boundaryBonds (hM : (C.L + 9) * C.M₂ ≤ C.M) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site C.size} (hb : b ∈ f.boundaryBonds i) {z : Site C.size}
    (hz : z ∉ ℓ.boundaryRegion (i - 1)) : (C.r i hi).side ≤ dinf b.2 z + 3 * (C.m i hi).side + C.L ^ i := by
  induction f with
  | zero => exact absurd hb (Set.notMem_empty _)
  | @step n ℓ f hk σ hLR ih =>
    by_cases h : i = n + 1
    · subst h
      rw [Formation.boundaryBonds_step_self, boundaryBonds_of_one_le _ (Nat.succ_pos n) hk] at hb
      obtain ⟨b', hb', rfl⟩ := hb.2
      have h₁ : dinf ((C.cells n (Nat.le_of_succ_le hk)).centre b'.2) ((C.cells n (Nat.le_of_succ_le hk)).centre (b'.2 + unit _ b'.1)) ≤ C.L ^ n :=
        ((C.cells n (Nat.le_of_succ_le hk)).dinf_centre_add_unit_le b'.2 b'.1).trans_eq (C.cells_side n (Nat.le_of_succ_le hk))
      have h₂ : C.L ^ n ≤ C.L ^ (n + 1) := Nat.pow_le_pow_right C.L_pos n.le_succ
      obtain ⟨q, hq, hqb⟩ : ∃ q ∈ (ℓ.step σ hLR).enlargedS (n + 1) hk, dinf q ((C.cells n (Nat.le_of_succ_le hk)).centre b'.2) ≤ C.L ^ n := by
        rcases Scales.mem_bondsMeeting.1 (Finset.mem_coe.1 hb') with h | h
        · exact ⟨_, h, (dinf_self _).trans_le (Nat.zero_le _)⟩
        · exact ⟨_, h, (dinf_comm _ _).trans_le h₁⟩
      have h₃ : (C.r (n + 1) hk).side ≤ dinf q z + 3 * (C.m (n + 1) hk).side := Label.side_le_dinf_add_of_mem_enlargedS σ hLR hq hz
      have h₄ : dinf q z ≤ dinf q ((C.cells n (Nat.le_of_succ_le hk)).centre b'.2) + dinf ((C.cells n (Nat.le_of_succ_le hk)).centre b'.2) z := dinf_triangle _ _ _
      change (C.r (n + 1) hk).side ≤ dinf ((C.cells n (Nat.le_of_succ_le hk)).centre b'.2) z + 3 * (C.m (n + 1) hk).side + C.L ^ (n + 1)
      omega
    · rw [Formation.boundaryBonds_step_of_ne f hk σ hLR h] at hb
      obtain ⟨i₁, i₂, -⟩ := f.exists_of_mem_boundaryBonds hb
      refine ih hb fun h' ↦ hz ?_
      obtain ⟨⟨z₁, z₂⟩, z₃⟩ := mem_boundaryRegion.1 h'
      refine mem_boundaryRegion.2 ⟨⟨?_, ?_⟩, ?_⟩
      · rwa [step_Λ_of_ne σ hLR (by omega : i - 1 ≠ n + 1)]
      · rwa [step_Ω_of_ne σ hLR (by omega : 1 ≠ n + 1)]
      · rwa [Nat.sub_add_cancel i₁, step_Λ_of_ne σ hLR h, ← Nat.sub_add_cancel i₁]
  | @operation n ℓ f ρ hLR ih =>
    obtain ⟨i₁, i₂, -⟩ := f.exists_of_mem_boundaryBonds hb.1
    by_cases hzρ : z ∈ ρ.region
    · -- the treated components are far from the rest of the region of large fields
      have hbZ : b.2 ∈ ℓ.Z n \ ρ.region := Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 fun h ↦ (f.ends_notMem_Λ hM hb.1).1 (ℓ.Λ_anti i₂ h), hb.2⟩
      have h₁ : C.M * C.R n * C.L ^ n ≤ dinf z b.2 - 1 := ρ.distGE_region z hzρ b.2 hbZ
      have h₂ : C.M * C.R i * C.L ^ i ≤ C.M * C.R n * C.L ^ n := C.M_mul_R_mul_pow_le i₂ ℓ.ord_le
      rw [dinf_comm] at h₁
      rw [C.r_side hi]
      omega
    · refine ih hb.1 fun h' ↦ hz ?_
      obtain ⟨⟨z₁, z₂⟩, z₃⟩ := mem_boundaryRegion.1 h'
      refine mem_boundaryRegion.2 ⟨⟨?_, ?_⟩, ?_⟩
      · rw [rLabel_Λ_of_lt ρ hLR (by omega : i - 1 < n)]
        exact Finset.mem_union_left _ z₁
      · rw [rLabel_Ω_of_le ρ hLR (i₁.trans i₂)]
        have h1k : 1 ≤ C.k := i₁.trans hi
        rw [CubeSystem.enlargeROne_of_one_le h1k] at z₂ ⊢
        exact enlargeSites_mono _ 1 Finset.subset_union_left z₂
      · rw [Nat.sub_add_cancel i₁] at z₃ ⊢
        rcases i₂.lt_or_eq with hlt | rfl
        · rw [rLabel_Λ_of_lt ρ hLR hlt]
          exact fun h ↦ (Finset.mem_union.1 h).elim z₃ hzρ
        · rw [rLabel_Λ_self]
          exact fun h ↦ (Finset.mem_union.1 h).elim z₃ fun h ↦ hzρ (ρ.firstRegion_subset_region h)

/-- **The bonds of `𝖲_i` in a treated component `X` of an operation lie deep in the part of `𝖸` in `X`** (Core, the proof of `lem:chain-boundary-fields`, for the connected components of `𝖸`): `X` is at a distance of at least `M R_n a_n` from the rest of `Z_n`. -/
theorem Formation.side_le_dinf_add_of_mem_component (hM : (C.L + 9) * C.M₂ ≤ C.M) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (ρ : ℓ.RChoice) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site C.size} (hb : b ∈ f.boundaryBonds i) (hbX : b.2 ∈ (C.pi n ℓ.ord_le).unionSites X) {z : Site C.size} (hz : z ∉ ℓ.boundaryRegion (i - 1) ∩ (C.pi n ℓ.ord_le).unionSites X) :
    (C.r i hi).side ≤ dinf b.2 z + 3 * (C.m i hi).side + C.L ^ i := by
  obtain ⟨i₁, i₂, -⟩ := f.exists_of_mem_boundaryBonds hb
  by_cases hzY : z ∈ ℓ.boundaryRegion (i - 1)
  · have hzX : z ∉ (C.pi n ℓ.ord_le).unionSites X := fun h ↦ hz (Finset.mem_inter.2 ⟨hzY, h⟩)
    have hzΛ : z ∉ ℓ.Λ i := Nat.sub_add_cancel i₁ ▸ (mem_boundaryRegion.1 hzY).2
    have hzZ : z ∈ ℓ.Z n \ (C.pi n ℓ.ord_le).unionSites X := Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 fun h ↦ hzΛ (ℓ.Λ_anti i₂ h), hzX⟩
    have h₁ : C.M * C.R n * C.L ^ n ≤ dinf b.2 z - 1 := ρ.distGE X hX b.2 hbX z hzZ
    have h₂ : C.M * C.R i * C.L ^ i ≤ C.M * C.R n * C.L ^ n := C.M_mul_R_mul_pow_le i₂ ℓ.ord_le
    rw [C.r_side hi]
    omega
  · exact f.side_le_dinf_add_of_mem_boundaryBonds hM hi hb hzY

/-- **`Λ_i` is at a distance of at least `M R_i a_i` from the complement of `Ω_i`** in a formed label (Core, `def:step-regions`(vi)): a step has the distance `2M R_i a_i`, and an operation keeps the distance `M R_i a_i`. -/
theorem Formation.distGE_Λ_compl_Ω {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {i : ℕ} (h₁ : 1 ≤ i) (hi : i ≤ n) : DistGE (C.M * C.R i * C.L ^ i) (ℓ.Λ i) (ℓ.Ω i)ᶜ := by
  induction f with
  | zero => omega
  | @step n ℓ f hk σ hLR ih =>
    by_cases h : i = n + 1
    · subst h
      refine (distGE_step_Λ_succ_compl_Ω_succ (σ := σ) (hLR := hLR)).mono ?_ Finset.Subset.rfl Finset.Subset.rfl
      rw [C.r_side hk]
      exact Nat.le_mul_of_pos_left _ (by norm_num)
    · rw [step_Λ_of_ne σ hLR h, step_Ω_of_ne σ hLR h]
      exact ih (by omega)
  | @operation n ℓ f ρ hLR ih =>
    intro x hx y hy
    rw [rLabel_Ω_of_le ρ hLR hi, Finset.mem_compl, Finset.mem_union, not_or] at hy
    have hx' : x ∈ ℓ.Λ i ∨ x ∈ ρ.region := by
      rcases hi.lt_or_eq with hlt | rfl
      · rwa [rLabel_Λ_of_lt ρ hLR hlt, Finset.mem_union] at hx
      · rw [rLabel_Λ_self, Finset.mem_union] at hx
        exact hx.imp_right fun h ↦ ρ.firstRegion_subset_region h
    rcases hx' with hx' | hx'
    · exact ih hi x hx' y (Finset.mem_compl.2 hy.1)
    · exact (C.M_mul_R_mul_pow_le hi ℓ.ord_le).trans (ρ.distGE_region x hx' y (Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 fun h ↦ hy.1 (ℓ.Λ_subset_Ω i (ℓ.Λ_anti hi h)), hy.2⟩))

/-- **`Ω_{i+1}` is at a distance of at least `M R_{i+1} a_{i+1}` from the complement of `Λ_i`** in a formed label (Core, `def:step-regions`): a step has the distance `8M R_{i+1} a_{i+1}`, and an operation keeps the distance `M R_{i+1} a_{i+1}`. -/
theorem Formation.distGE_Ω_succ_compl_Λ {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {i : ℕ} (hi : i + 1 ≤ n) : DistGE (C.M * C.R (i + 1) * C.L ^ (i + 1)) (ℓ.Ω (i + 1)) (ℓ.Λ i)ᶜ := by
  induction f with
  | zero => omega
  | @step n ℓ f hk σ hLR ih =>
    by_cases h : i = n
    · subst h
      refine (distGE_step_Ω_succ_compl_Λ (σ := σ) (hLR := hLR)).mono ?_ Finset.Subset.rfl Finset.Subset.rfl
      rw [C.r_side hk]
      exact Nat.le_mul_of_pos_left _ (by norm_num)
    · rw [step_Ω_of_ne σ hLR (by omega : i + 1 ≠ n + 1), step_Λ_of_ne σ hLR (by omega : i ≠ n + 1)]
      exact ih (by omega)
  | @operation n ℓ f ρ hLR ih =>
    intro x hx y hy
    rw [rLabel_Λ_of_lt ρ hLR (by omega : i < n), Finset.mem_compl, Finset.mem_union, not_or] at hy
    rw [rLabel_Ω_of_le ρ hLR hi, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ih hi x hx y (Finset.mem_compl.2 hy.1)
    · exact (C.M_mul_R_mul_pow_le hi ℓ.ord_le).trans (ρ.distGE_region x hx y (Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 fun h ↦ hy.1 (ℓ.Λ_anti (by omega : i ≤ n) h), hy.2⟩))

end Label

end CoreLean.WilsonLoop

end
