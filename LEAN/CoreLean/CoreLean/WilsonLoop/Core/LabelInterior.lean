module

public import CoreLean.WilsonLoop.Core.BoundaryBondBlocks
public import CoreLean.WilsonLoop.Core.StepVanishing
public import CoreLean.WilsonLoop.Core.DensityRTermsDomain

@[expose] public section

/-!
# The domains in `Λ_j` are interior for a formed label

Core, `def:density`(ii): the domains in `Λ_j` are interior for the label when the points within the distance `20Ma_j` of `Λ_j` lie in `Ω_j`, which is the case for the labels which the
construction forms. For a step this is `Λ_{n+1} ⊂ Ω_{n+1}^{∼-2}` (`lem:region-cascade`(i)); for an operation the treated components have the distance `MR_na_n` from the rest of `Z_n`.

* `Label.Formation.mem_Ω_of_dinf_le`: on the sites.
* `Label.Formation.mem_Ω_of_dist_le`: on the torus of a sequence.
-/

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom Blocks Cubes CubeGrid

variable {C : CubeSystem}

namespace Label

/-- **The points within the distance `21Ma_j` of `Λ_j` lie in `Ω_j`** for a formed label with `R_j ≥ 24`. -/
theorem Formation.mem_Ω_of_dinf_le {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (hR : ∀ j ≤ n, 24 ≤ C.R j) {j : ℕ} (hj : j ≤ n) {x y : Site C.size} (hx : x ∈ ℓ.Λ j)
    (h : dinf x y ≤ 21 * (C.M * C.L ^ j)) : y ∈ ℓ.Ω j := by
  have hr : ∀ {m i : ℕ}, i ≤ m → 24 ≤ C.R m → 21 * (C.M * C.L ^ i) < C.M * C.R m * C.L ^ m := fun {m i} him hm => by
    have h1 : 0 < C.M * C.L ^ m := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
    have h2 : C.M * C.L ^ i ≤ C.M * C.L ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos him)
    have h3 : 24 * (C.M * C.L ^ m) ≤ C.R m * (C.M * C.L ^ m) := Nat.mul_le_mul_right _ hm
    have h4 : C.R m * (C.M * C.L ^ m) = C.M * C.R m * C.L ^ m := by ring
    omega
  induction f with
  | zero =>
    obtain rfl := Nat.le_zero.1 hj
    rw [Label.Ω_zero]
    exact Finset.mem_univ _
  | @step n ℓ f hk σ hLR ih =>
    by_cases hi : j = n + 1
    · subst hi
      rw [step_Λ_succ] at hx
      rw [step_Ω_succ]
      refine CubeGrid.mem_unionSites_of_mem_shrink (CubeGrid.unionSites_mono (σ.newΛ_subset_shrink_two.trans (shrink_anti_left one_le_two _)) hx) (h.trans ?_)
      rw [C.r_side]
      exact (hr le_rfl (hR _ le_rfl)).le
    · rw [step_Λ_of_ne σ hLR hi] at hx
      rw [step_Ω_of_ne σ hLR hi]
      exact ih (fun i hin => hR i (hin.trans (Nat.le_succ n))) (Nat.le_of_lt_succ (lt_of_le_of_ne hj hi)) hx
  | @operation n ℓ f ρ hLR ih =>
    rw [rLabel_Ω_of_le ρ hLR hj, Finset.mem_union]
    have hx' : x ∈ ℓ.Λ j ∨ x ∈ ρ.region := by
      rcases hj.lt_or_eq with hlt | rfl
      · rwa [rLabel_Λ_of_lt ρ hLR hlt, Finset.mem_union] at hx
      · rw [rLabel_Λ_self, Finset.mem_union] at hx
        exact hx.imp_right fun h => ρ.firstRegion_subset_region h
    rcases hx' with hx' | hx'
    · exact .inl (ih hR hj hx')
    · by_cases hy : y ∈ ρ.region
      · exact .inr hy
      · by_cases hZ : y ∈ ℓ.Λ n
        · exact .inl (ℓ.Λ_subset_Ω _ (ℓ.Λ_anti hj hZ))
        · have h1 := ρ.distGE_region x hx' y (Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 hZ, hy⟩)
          have h2 := hr hj (hR n le_rfl)
          omega

/-- **A set of the torus in `Λ_j` is interior in `Ω_j`**: the points within the distance `20Ma_j` lie in `Ω_j`. -/
theorem Formation.mem_Ω_of_dist_le {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (hR : ∀ j ≤ n, 24 ≤ C.R j) {j : ℕ} (hj : j ≤ n) {R₀ : ℕ} [NeZero R₀] (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀)
    {p z : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)} (hp : p ∈ C.toScales.toTorus (ℓ.Λ j))
    (hz : dist p z ≤ 20 * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k j)) : z ∈ C.toScales.toTorus (ℓ.Ω j) := by
  obtain ⟨x, hx, w, hd, hw⟩ := CoreTerm.exists_dinf_le_of_dist hp hz
  exact hw _ (f.mem_Ω_of_dinf_le hR hj hx hd)

end Label

end CoreLean.WilsonLoop

end
