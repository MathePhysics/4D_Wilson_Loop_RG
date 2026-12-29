module

public import CoreLean.WilsonLoop.Core.NearOldRegion
public import CoreLean.WilsonLoop.Core.OldRegionCollar

/-!
# The old region at half the distance — `prop:wilson-local-complex`, Steps 0 and A

Let `X` be a small and old component with the old region `W_h`, and let `σ = M R_{h+1} a_{h+1}`, the
width of `W_h^{∼1}`.  The test `f_{h,1/2}` reads the plaquettes of `W_h^{∼2}` with every corner at
the distance of at least `½ σ` from `W_h` (`def:box-fluctuation`(v)).  The proof of
`prop:wilson-local-complex` splits `Y_h = W_h^{∼3}` accordingly: at the plaquettes of the *outer
part*, the sites of `Y_h` at this distance, the configurations are small by the test, and at the
others the moves are exponentially small, since their sources lie outside `W_h^{∼1}`, at the
distance of at least `½ σ`.

## Main definitions

* `CoreLean.WilsonLoop.Label.oldOuter`: the outer part of `W_h^{∼3}`.
* `CoreLean.WilsonLoop.Label.oldInnerPart`: the sites of `W_h^{∼3}` within `½ (σ + a₀)` of `W_h`.

## Main statements

* `Label.mem_boxHalfRegion_of_mem_oldOuter`: in `W_h^{∼2}` the outer part is the region of the test.
* `Label.mem_plaquettesIn_oldOuter`: a plaquette of `W_h^{∼3}` based outside the inner part is one
  of the outer part.
* `Label.IsSmallOld.half_mul_le_siteDist_of_mem_oldInnerPart`: the inner part has the weighted
  distance `½ L M R_{h+1}` from the complement of `W_h^{∼1}`.

## References

* Core, `def:box-fluctuation`(v), `prop:wilson-local-complex` (Steps 0 and A), `lem:distance`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex

namespace Label

section Definitions

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The outer part of `W_h^{∼3}`** (Core, `prop:wilson-local-complex`, Step 0): the sites at the
distance of at least `½ M R_{h+1} a_{h+1}` from `W_h`. -/
def oldOuter : Finset (Site C.size) :=
  {x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 | ∀ w ∈ ℓ.oldNbhd X (P.oldOrder n) 0,
    C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ 2 * Blocks.dinf x w}

/-- **The inner part of `W_h^{∼3}`** (Core, `prop:wilson-local-complex`, Step A): the sites within
`½ (M R_{h+1} a_{h+1} + a₀)` of `W_h`. -/
def oldInnerPart : Finset (Site C.size) :=
  {x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 | ∃ w ∈ ℓ.oldNbhd X (P.oldOrder n) 0,
    2 * Blocks.dinf x w ≤ C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) + 1}

end Definitions

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

theorem oldOuter_subset : ℓ.oldOuter P X ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 := filter_subset _ _

theorem oldInnerPart_subset : ℓ.oldInnerPart P X ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 :=
  filter_subset _ _

/-- The outer part does not meet `W_h`. -/
theorem notMem_oldNbhd_of_mem_oldOuter {x : Site C.size} (hx : x ∈ ℓ.oldOuter P X) :
    x ∉ ℓ.oldNbhd X (P.oldOrder n) 0 := fun h ↦ by
  have h₁ := (mem_filter.1 hx).2 x h
  have h₂ := C.one_le_M_mul_R_mul_pow (P.oldOrder n + 1)
  rw [Blocks.dinf_self] at h₁
  omega

/-- `W_h` lies in the inner part. -/
theorem oldNbhd_zero_subset_oldInnerPart :
    ℓ.oldNbhd X (P.oldOrder n) 0 ⊆ ℓ.oldInnerPart P X := fun x hx ↦
  mem_filter.2 ⟨oldNbhd_mono (Nat.zero_le _) hx, x, hx, by rw [Blocks.dinf_self]; omega⟩

/-- **In `W_h^{∼2}` the outer part is the region of the test `f_{h,1/2}`** (Core,
`def:box-fluctuation`(v)). -/
theorem mem_boxHalfRegion_of_mem_oldOuter {P : ROperationParams} {x : Site C.size}
    (hx : x ∈ ℓ.oldOuter P.toOperationParams X) (hx₂ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 2) :
    x ∈ ℓ.boxHalfRegion P X :=
  mem_filter.2 ⟨hx₂, (mem_filter.1 hx).2⟩

/-- **A plaquette of `W_h^{∼3}` based outside the inner part has all corners in the outer part**, as
they are within one lattice step of its base point. -/
theorem mem_plaquettesIn_oldOuter {p : Site C.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) 3)) (hp₁ : p.1 ∉ ℓ.oldInnerPart P X) :
    p ∈ plaquettesIn (ℓ.oldOuter P X) := by
  obtain ⟨hlt, hc⟩ := mem_plaquettesIn.1 hp
  refine mem_plaquettesIn.2 ⟨hlt, fun z hz ↦ mem_filter.2 ⟨hc hz, fun w hw ↦ ?_⟩⟩
  by_contra h
  refine hp₁ (mem_filter.2 ⟨hc (mem_plaqCorners_self ..), w, hw, ?_⟩)
  have h₁ := dinf_le_one_of_mem_plaqCorners hlt.ne (mem_plaqCorners_self ..) hz
  have h₂ := Blocks.dinf_triangle p.1 z w
  omega

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {N : ℕ} {G : GaugeGroup N}
  (𝔫 : StageNumbers C G)

/-- **The weighted distance of the inner part from the complement of `W_h^{∼1}`** (Core,
`prop:wilson-local-complex`, Step A: "before reaching the other bonds a path crosses … in layer
`h`"): at least `½ L M R_{h+1}`. -/
theorem half_mul_le_siteDist_of_mem_oldInnerPart {x y : Site C.size} (hx : x ∈ ℓ.oldInnerPart P X)
    (hy : y ∉ ℓ.oldNbhd X (P.oldOrder n) 1) :
    (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) / 2 ≤ (hX.stageLocalSeq hL 𝔫 0).siteDist x y := by
  have hh := hX.oldOrder_lt
  obtain ⟨hx₃, w, hw, hxw⟩ := mem_filter.1 hx
  have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) hh 0 1 w hw y (mem_compl.2 hy)
  have h₂ := Blocks.dinf_triangle w x y
  rw [Blocks.dinf_comm w x] at h₂
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := ⟨_, rfl⟩
  rw [← hσ] at hxw h₁
  have hσ₁ : 1 ≤ σ := hσ ▸ C.one_le_M_mul_R_mul_pow (P.oldOrder n + 1)
  have key := (hX.stageLocalSeq hL 𝔫 0).div_pow_le_siteDist_of_ball (m := P.oldOrder n)
    (r := (σ + 1) / 2) (x := y) (y := x)
    (fun v hv ↦ hX.notMem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hh (oldNbhd_mono (by norm_num)
      (mem_oldNbhd_succ_of_dinf_le hh hx₃ (hv.trans (by omega)))))
    (by rw [Blocks.dinf_comm]; omega)
  rw [DomainSeq.siteDist_comm]
  refine le_trans ?_ key
  have hL₀ : (0 : ℝ) < (C.L : ℝ) ^ P.oldOrder n := by
    have : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    positivity
  rw [le_div_iff₀ hL₀]
  have h₃ : (σ : ℝ) ≤ 2 * ((σ + 1) / 2 : ℕ) := by
    exact_mod_cast (by omega : σ ≤ 2 * ((σ + 1) / 2))
  have h₄ : (σ : ℝ) = C.M * C.R (P.oldOrder n + 1) * (C.L ^ P.oldOrder n * C.L) := by
    rw [hσ, pow_succ]
    push_cast
    ring
  linarith

/-- **`W_h^{∼3} \ W_h` lies in the layer `h` of the sequence of the last stage** (Core, the proof of
`lem:last-tests-supports`(ii)). -/
theorem oldNbhd_sdiff_zero_subset_stageLocalSeq_depth_Ω {P : ROperationParams}
    (hX : ℓ.IsSmallOld P.toOperationParams X) :
    ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 0 ⊆
      (hX.stageLocalSeq hL 𝔫 P.depth).Ω (P.oldOrder n) := by
  intro x hx
  obtain ⟨hx₃, hx₀⟩ := mem_sdiff.1 hx
  refine (hX.mem_stageLocalSeq_depth_Ω_iff hL 𝔫 le_rfl hx₃).2 ?_
  by_contra h
  exact hx₀ (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
    ⟨hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) hx₃, h⟩))

end IsSmallOld

end Label

end CoreLean.WilsonLoop

end

end
