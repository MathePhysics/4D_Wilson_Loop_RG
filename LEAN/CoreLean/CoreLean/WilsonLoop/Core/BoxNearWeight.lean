module

public import CoreLean.WilsonLoop.Core.BoxLayerPoints
public import CoreLean.WilsonLoop.Core.BoxShellWeight

/-!
# The layers and the weight of the action next to the box

Next to the box `Λ_X` of a small and old component, up to a distance of `7 M R_n a_n`, the sites outside `Q_i` lie in the domain `i` of the last sequence, and the weight `ζ` of the
Wilson terms is `1` outside `Q_{h+1} = W_h^{∼3}` (Core, the proof of `lem:box-test-action`).

* `Label.boxNbhd`: the sites next to the box.
* `Label.IsSmallOld.mem_stageLocalSeq_Ω_of_mem_boxNbhd`: the domains.
* `Label.IsSmallOld.boxShellActionWeight_eq_one_of_boxNbhd`: the weight.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

namespace Label

/-- The sites within the distance `ρ` of the box `Λ_X`. -/
noncomputable def boxNbhd {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (ρ : ℕ) : Finset (Site C.size) := by
  classical
  exact univ.filter fun x => ∃ y ∈ ℓ.treatedBox P X, dinf y x ≤ ρ

theorem mem_boxNbhd {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {ρ : ℕ} {x : Site C.size} :
    x ∈ ℓ.boxNbhd P X ρ ↔ ∃ y ∈ ℓ.treatedBox P X, dinf y x ≤ ρ := by
  classical
  simp [boxNbhd]

namespace IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {ρ : ℕ}

omit hX in
theorem treatedBox_subset_boxNbhd : ℓ.treatedBox P.toOperationParams X ⊆ ℓ.boxNbhd P.toOperationParams X ρ := fun x hx =>
  mem_boxNbhd.2 ⟨x, hx, (dinf_self x).trans_le (Nat.zero_le _)⟩

include hX in
theorem oldOrder_add_one_lt : P.oldOrder n + 1 < n := by
  have := hX.isActive.oldOrder_lt_baseOrder
  have := hX.isActive.baseOrder_add_one_lt
  omega

/-- **The domains next to the box**: a site next to the box outside `Q_i`, `h ≤ i ≤ n`, lies in the domain `i` of the last sequence. -/
theorem mem_stageLocalSeq_Ω_of_mem_boxNbhd (hρ : ρ ≤ 7 * (C.M * C.R n * C.L ^ n)) {x : Site C.size} (hx : x ∈ ℓ.boxNbhd P.toOperationParams X ρ) {i : ℕ} (hh : P.oldOrder n ≤ i) (hi : i ≤ n)
    (hxQ : x ∉ ℓ.boxQ P.toOperationParams X i) : x ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i := by
  obtain ⟨y, hy, hyx⟩ := mem_boxNbhd.1 hx
  have h1 := hX.mem_componentInterior_of_dinf_le hy (hyx.trans hρ)
  rw [hX.mem_stageLocalSeq_depth_Ω_iff_mem_reducedΩ hL 𝔫 hi h1]
  by_cases hΛ : x ∈ ℓ.treatedBox P.toOperationParams X
  · exact hX.mem_reducedΩ_of_notMem_boxQ hΛ hh hi hxQ
  · exact hX.mem_reducedΩ_of_notMem_treatedBox (componentInterior_subset _ h1) hΛ hi

include hX in
/-- **The weight of the action next to the box** is `1` on the plaquettes outside `Q_{h+1}`. -/
theorem boxShellActionWeight_eq_one_of_boxNbhd (hρ : ρ ≤ 7 * (C.M * C.R n * C.L ^ n)) {T : Finset (Site C.size)} (hT : T ⊆ ℓ.boxNbhd P.toOperationParams X ρ)
    (hTQ : Disjoint T (ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1))) {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn T) :
    p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) ∧ ℓ.boxShellActionWeight P.toOperationParams X p = 1 := by
  obtain ⟨hlt, hc⟩ := mem_plaquettesIn.1 hp
  have h0 : 0 < C.M * C.R n * C.L ^ n := by have := (C.r n ℓ.ord_le).side_pos; rwa [C.r_side] at this
  have hX' : ∀ c ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∉ (C.pi n ℓ.ord_le).unionSites X, 3 * (C.M * C.R n * C.L ^ n) ≤ dinf c y := fun c hcp y hy => by
    obtain ⟨z, hz, hzc⟩ := mem_boxNbhd.1 (hT (hc hcp))
    have h1 := hX.distGE_treatedBox_compl z hz y (mem_compl.2 hy)
    have h2 := dinf_triangle z c y
    omega
  refine ⟨mem_plaquettesIn.2 ⟨hlt, fun c hcp => ?_⟩, ?_⟩
  · by_contra hy
    have h1 := hX' c hcp c hy
    rw [dinf_self] at h1
    omega
  · have h1 : ℓ.boxActionWeight X p = 1 := boxActionWeight_eq_one_of_forall_le fun c hcp y hy => by
      have h2 : ((3 * (C.M * C.R n * C.L ^ n) : ℕ) : ℝ) ≤ dinf c y := by exact_mod_cast hX' c hcp y hy
      push_cast at h2 ⊢
      have h3 : (0 : ℝ) < C.M * C.R n * C.L ^ n := by exact_mod_cast h0
      linarith only [h2, h3]
    have h2 : ℓ.boxOldActionWeight P.toOperationParams X p = 0 := by
      by_contra h
      have h3 := plaqCorners_subset_reducedRegion h (mem_plaqCorners_self ..)
      rw [← boxShell_succ_sub_eq_reducedRegion (Nat.lt_succ_self _) hX.oldOrder_add_one_lt.le] at h3
      exact disjoint_left.1 hTQ (hc (mem_plaqCorners_self ..)) h3
    rw [boxShellActionWeight, h1, h2, sub_zero, one_mul]

end IsSmallOld

end Label

end CoreLean.WilsonLoop
