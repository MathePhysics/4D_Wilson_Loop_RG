module

public import CoreLean.WilsonLoop.Core.NestedLabels
public import CoreLean.WilsonLoop.Core.BoundaryGeometry

@[expose] public section

/-!
# The relic regions and their anchors lie in one layer

Core, `sec:labels`, `lem:relic-reach`(i), and the proof of `cor:boundary-membership`. A relic region `(X, m)` which an operation leaves is a connected component of `Z_m` with a distance of
at least `MR_ma_m` from the rest of `Z_m`; so the points near `X` lie in `Ω_m`, and the later steps and operations keep this. The domains `Ω_i`, `i > m`, keep away from `X`, the label having
confined relic regions. So the anchors of the region lie in the layer `m`.

* `Label.Formation.distGE_relic_compl`: the distance of a relic region `(X, m)` from the complement of `Ω_m`.
* `Label.Formation.anchor_layer`: the anchors lie in `Ω_m` and not in `Ω_{m+1}`.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid Blocks

namespace Label

variable {C : CubeSystem}

/-- **A relic region `(X, m)` of a label which the steps and the operations form has a distance of at least `MR_ma_m` from the complement of `Ω_m`.** -/
theorem Formation.distGE_relic_compl : ∀ {n : ℕ} {ℓ : Label C n}, ℓ.Formation → ∀ r ∈ ℓ.relics, DistGE (C.M * C.R r.1 * C.L ^ r.1) (ℓ.Ω r.1)ᶜ r.2
  | _, _, .zero => fun r hr => absurd hr (notMem_empty r)
  | _, _, @Formation.step _ n ℓ f _ σ hLR => fun r hr => by
    have hr' : r ∈ ℓ.relics := hr
    rw [step_Ω_of_ne σ hLR (Nat.ne_of_lt (Nat.lt_succ_of_le (ℓ.relic_scale r hr').2))]
    exact f.distGE_relic_compl r hr'
  | _, _, @Formation.operation _ n ℓ f ρ hLR => fun r hr => by
    rcases (mem_rLabel_relics ρ hLR).1 hr with ⟨X, hX, rfl⟩ | ⟨hr', -⟩
    · intro x hx y hy
      have h1 : x ∉ ℓ.Ω n ∪ ρ.region := fun h => mem_compl.1 hx ((rLabel_Ω_of_le ρ hLR le_rfl).symm.subset h)
      have hXt := (mem_sdiff.1 hX).1
      have h2 := ρ.distGE X hXt y hy x (mem_sdiff.2 ⟨mem_compl.2 fun h => h1 (mem_union_left _ (ℓ.Λ_subset_Ω n h)),
        fun h => h1 (mem_union_right _ (ρ.unionSites_subset_region hXt h))⟩)
      rwa [dinf_comm] at h2
    · rw [rLabel_Ω_of_le ρ hLR (ℓ.relic_scale r hr').2]
      exact (f.distGE_relic_compl r hr').mono le_rfl (compl_subset_compl.2 subset_union_left) Subset.rfl

/-- **The anchors of a relic region `(X, m)` lie in the layer `m`.** -/
theorem Formation.anchor_layer {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics) {y : Site C.size} (hy : y ∈ C.relicAnchors r) :
    y ∈ ℓ.Ω r.1 ∧ y ∉ ℓ.Ω (r.1 + 1) := by
  obtain ⟨-, x, hx, hyx⟩ : y ∈ Set.range (C.cells r.1 (ℓ.relic_scale_le_k hr)).centre ∧ ∃ x ∈ r.2, dinf y x ≤ C.L ^ r.1 := by
    have h1 := hy
    rw [CubeSystem.relicAnchors, dite_eq_left (ℓ.relic_scale_le_k hr)] at h1
    exact (mem_filter.1 h1).2
  have hMR : ∀ i, 1 ≤ C.M * C.R i := fun i => Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
  have hL : 1 ≤ C.L ^ r.1 := Nat.pow_pos C.L_pos
  constructor
  · by_contra h
    have h1 := f.distGE_relic_compl r hr y (mem_compl.2 h) x hx
    have h2 : C.L ^ r.1 ≤ C.M * C.R r.1 * C.L ^ r.1 := Nat.le_mul_of_pos_left _ (hMR _)
    omega
  · intro h
    rcases Nat.lt_or_ge n (r.1 + 1) with h0 | h0
    · rw [ℓ.Ω_of_lt _ h0] at h
      exact notMem_empty _ h
    · have h1 := f.confinedRelics.2 r hr (r.1 + 1) (Nat.lt_succ_self _) h0 y h x hx
      have h2 : C.L ^ r.1 ≤ C.M * C.R (r.1 + 1) * C.L ^ (r.1 + 1) :=
        (Nat.pow_le_pow_right C.L_pos (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (hMR _))
      omega

end Label

end WilsonLoop

end CoreLean

end
