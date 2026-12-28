module

public import CoreLean.WilsonLoop.Core.History
public import CoreLean.WilsonLoop.Core.OldTermsLink

@[expose] public section

/-!
# The labels of a density are nested

Core, the paragraphs after `def:label`, `lem:relic-reach`(i), and `def:old-terms`: the labels which the steps and the operations form have confined relic
regions, and `Ω_{j+1} ⊂ Λ_j^{∼-1}` for `j < n`, with the operation of `𝗋_j`.

* `Label.Formation.confinedRelics`: the relic regions are confined, and the sets `Λ_j` are unions of cubes of `𝗋_j`.
* `Label.step_isNested`, `Label.rLabel_isNested`, `Label.Formation.isNested`.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The labels which the steps and the operations form have confined relic regions** (Core, `lem:relic-reach`(i)). -/
theorem Formation.confinedRelics : ∀ {n : ℕ} {ℓ : Label C n}, ℓ.Formation → ℓ.ConfinedRelics
  | _, _, .zero => ⟨fun j hj hj1 => by omega, fun r hr => absurd hr (notMem_empty r)⟩
  | _, _, .step f _ σ hLR => step_confinedRelics σ hLR f.confinedRelics
  | _, _, .operation f ρ hLR => rLabel_confinedRelics ρ hLR f.confinedRelics

/-- A step forms a nested label from a nested label. -/
theorem step_isNested {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (h : ℓ.IsNested) : (ℓ.step σ hLR).IsNested := fun j hj =>
  (step_Ω_succ_subset_innerΛ h σ hLR (Nat.lt_succ_iff.1 hj)).trans
    (congrArg (fun s => (C.r j (hj.le.trans (ℓ.step σ hLR).ord_le)).shrinkSites s 1) (step_Λ_of_ne σ hLR (Nat.ne_of_lt hj))).symm.subset

/-- **An operation forms a nested label from a nested label**, if the sets `Λ_j` are unions of cubes of `𝗋_j`: a treated component and the rest of `Z_j` are
unions of cubes of `𝗋_j` at a positive distance, so no cube of the one touches a cube of the other. -/
theorem rLabel_isNested (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) (hc : ℓ.ConfinedRelics) (h : ℓ.IsNested) : (ℓ.rLabel ρ hLR).IsNested := by
  intro j hj
  have hjk := hj.le.trans ℓ.ord_le
  rw [rLabel_Ω_of_le _ _ hj, innerΛ, rLabel_Λ_of_lt _ _ hj]
  refine union_subset ((h j hj).trans (shrinkSites_mono subset_union_left 1)) fun x hx => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · refine mem_unionSites.2 (mem_shrink.2 fun c' _ => mem_inner.2 fun y _ => mem_union_left _ ?_)
    rw [ℓ.Λ_zero]
    exact mem_univ y
  have hreg : (C.r j hjk).IsUnion ρ.region :=
    (ρ.isUnion_r_region (hc.1 n le_rfl (hj1.trans hj))).of_dvd (C.r_side_dvd_r_of_le hj.le ℓ.ord_le)
  refine mem_unionSites.2 (mem_shrink.2 fun c' hc' => mem_inner.2 fun y hy => ?_)
  by_contra hyΛ
  rw [mem_union, not_or] at hyΛ
  -- neighbouring sites of the two cubes
  obtain ⟨x₁, hx₁, y₁, hy₁, hd⟩ := exists_dinf_le_one_of_touch hc'
  have h1 : x₁ ∈ ρ.region := hreg x hx hx₁
  have h2 : y₁ ∉ ρ.region := fun h' => hyΛ.2 (hreg y₁ h' ((mem_sites.1 hy₁).symm ▸ hy))
  have h3 : y₁ ∉ ℓ.Λ j := fun h' => hyΛ.1 (hc.1 j hj.le hj1 y₁ h' ((mem_sites.1 hy₁).symm ▸ hy))
  have h4 := ρ.distGE_one_region x₁ h1 y₁ (mem_sdiff.2 ⟨ℓ.Z_mono hj.le (mem_compl.2 h3), h2⟩)
  omega

/-- **The labels which the steps and the operations form are nested.** -/
theorem Formation.isNested : ∀ {n : ℕ} {ℓ : Label C n}, ℓ.Formation → ℓ.IsNested
  | _, _, .zero => fun j hj => absurd hj (Nat.not_lt_zero j)
  | _, _, .step f _ σ hLR => step_isNested σ hLR f.isNested
  | _, _, .operation f ρ hLR => rLabel_isNested ρ hLR f.confinedRelics f.isNested

end Label

end WilsonLoop

end CoreLean
