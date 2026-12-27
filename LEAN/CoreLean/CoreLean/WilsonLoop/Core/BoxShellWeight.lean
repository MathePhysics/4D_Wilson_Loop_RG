module

public import CoreLean.WilsonLoop.Core.ComponentInterior
public import CoreLean.WilsonLoop.Core.NormalisedWeight

/-!
# The weight of the plaquettes of a treated component outside of its old region

`prop:wilson-terms` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:normalised-weight`)
compares the action of the background of the box of a small and old component `X` with that of the
treated term.  The weight `ζ_X` of the plaquettes of `X` (`Label.boxActionWeight`) is split there
into a function `ζ₁` of the old region of large fields and the rest `ζ = ζ_X (1 - ζ₁)`.  This file
defines the two weights and proves what step (0) of the proof says of their supports.

## Main definitions

* `CoreLean.WilsonLoop.Label.boxOldActionWeight`: `ζ₁`, formed as `ζ_X` with `Z''_{h+1}` in the
  place of `X` and the unit `a_h` in the place of `M R_n a_n`.
* `CoreLean.WilsonLoop.Label.boxShellActionWeight`: `ζ = ζ_X (1 - ζ₁)`.
* `CoreLean.WilsonLoop.Label.boxShellRegion`: `X^{∼-1} \ W_h^{∼2}`, with the operations of `𝗋_n`
  and `𝗋_{h+1}`.

## Main statements

In the namespace `CoreLean.WilsonLoop.Label.IsSmallOld`:

* `plaqCorners_subset_reducedRegion`: `ζ₁` is supported in `Z''_{h+1}`.
* `boxActionWeight_eq_add`: `ζ_X = ζ₁ + ζ`.
* `boxOldActionWeight_eq_one`: `ζ₁ = 1` on the plaquettes with a corner in `W_h^{∼2}`.
* `plaqCorners_subset_boxShellRegion`: the plaquettes of the support of `ζ` have their corners in
  `X^{∼-1} \ W_h^{∼2}`.

## References

* Core, `prop:wilson-terms`, step (0) and the text before the proposition; `sec:normalised-weight`;
  `def:reduced-regions`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

/-- Two corners of a plaquette are at the `ℓ^∞`-distance at most `1`. -/
theorem dinf_le_one_of_mem_plaqCorners {m : ℕ} [NeZero m] {x c w : Site m} {μ ν : Fin 4}
    (hμν : μ ≠ ν) (hc : c ∈ plaqCorners x μ ν) (hw : w ∈ plaqCorners x μ ν) : dinf c w ≤ 1 :=
  dinf_le_iff.2 <| Cubes.near_iff.1 <| touch_of_corners hμν (by simpa [plaqCorners] using hc)
    (by simpa [plaqCorners] using hw)

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The weight `ζ₁` of the old region** (Core, the text before `prop:wilson-terms`): the function
of the plaquettes in `Z''_{h+1} = W_h^{∼3}` which is formed as `ζ_X` with `Z''_{h+1}` in the place
of `X` and with the unit `a_h` in the place of `M R_n a_n`; `h` is the old order. -/
noncomputable def boxOldActionWeight (p : Site C.size × Fin 4 × Fin 4) : ℝ :=
  plaqCutoff boxWeightStep (ℓ.reducedRegion P X (P.oldOrder n + 1))
    ((C.L ^ P.oldOrder n : ℕ) : ℝ) p

/-- **The weight `ζ = ζ_X (1 - ζ₁)`** of the plaquettes of the component outside of its old region
(Core, the text before `prop:wilson-terms`). -/
noncomputable def boxShellActionWeight (p : Site C.size × Fin 4 × Fin 4) : ℝ :=
  ℓ.boxActionWeight X p * (1 - ℓ.boxOldActionWeight P X p)

/-- **The region `X^{∼-1} \ W_h^{∼2}`** which contains the support of `ζ` (Core,
`prop:wilson-terms`, step (0)), with the operations of `𝗋_n` and of `𝗋_{h+1}`. -/
def boxShellRegion : Finset (Site C.size) :=
  ℓ.componentInterior X \ ℓ.oldNbhd X (P.oldOrder n) 2

variable {ℓ P X} {p : Site C.size × Fin 4 × Fin 4}

theorem boxOldActionWeight_mem_Icc : ℓ.boxOldActionWeight P X p ∈ Set.Icc (0 : ℝ) 1 :=
  plaqCutoff_mem_Icc boxWeightStep_mem_Icc

theorem boxShellActionWeight_mem_Icc : ℓ.boxShellActionWeight P X p ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := boxActionWeight_mem_Icc (ℓ := ℓ) (X := X) p
  obtain ⟨k₀, k₁⟩ := boxOldActionWeight_mem_Icc (ℓ := ℓ) (P := P) (X := X) (p := p)
  exact ⟨mul_nonneg h₀ (sub_nonneg.2 k₁),
    (mul_le_of_le_one_left (sub_nonneg.2 k₁) h₁).trans (sub_le_self _ k₀)⟩

/-- The unit `a_h` of `ζ₁`, in units of `a₀`, is positive. -/
theorem boxOldActionWeight_unit_pos : (0 : ℝ) < (C.L ^ P.oldOrder n : ℕ) :=
  Nat.cast_pos.2 (pow_pos C.L_pos _)

/-- **`ζ₁` is supported in `Z''_{h+1}`** (Core, the proof of `prop:wilson-terms`): the corners of a
plaquette with `ζ₁(p) ≠ 0` lie in `Z''_{h+1}`. -/
theorem plaqCorners_subset_reducedRegion (h : ℓ.boxOldActionWeight P X p ≠ 0) :
    plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.reducedRegion P X (P.oldOrder n + 1) := fun c hc ↦ by
  by_contra hcZ
  refine h (plaqCutoff_eq_zero_of_dinf_le (fun _ ↦ boxWeightStep_eq_zero_of_le)
    boxOldActionWeight_unit_pos hc hcZ ?_)
  rw [dinf_self, Nat.cast_zero]
  positivity

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)
include hX

/-- **`ζ_X = 1` on the plaquettes of `Z''_{h+1}`** (Core, the proof of `prop:wilson-terms`): the set
lies in `W_{n-1}`, at the distance `10 M R_n a_n` from the complement of `X`. -/
theorem boxActionWeight_eq_one_of_subset_reducedRegion
    (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.reducedRegion P X (P.oldOrder n + 1)) :
    ℓ.boxActionWeight X p = 1 := by
  refine boxActionWeight_eq_one_of_forall_le fun c hc y hy ↦ ?_
  have hlt : P.oldOrder n + 1 < n := by
    have := hX.isActive.oldOrder_lt_baseOrder
    have := hX.isActive.baseOrder_add_one_lt
    omega
  have h := hX.distGE_oldNbhd_last_compl c
    (hX.reducedRegion_subset_oldNbhd_last (Nat.le_succ _) hlt (hp hc)) y (mem_compl.2 hy)
  have h' : 5 * (C.M * C.R n * C.L ^ n) ≤ dinf c y * 2 := by omega
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  exact_mod_cast h'

/-- **`ζ_X = ζ₁ + ζ`** (Core, the proof of `prop:wilson-terms`), since `ζ_X = 1` on the support of
`ζ₁`. -/
theorem boxActionWeight_eq_add :
    ℓ.boxActionWeight X p = ℓ.boxOldActionWeight P X p + ℓ.boxShellActionWeight P X p := by
  rw [boxShellActionWeight]
  by_cases h : ℓ.boxOldActionWeight P X p = 0
  · rw [h]; ring
  · rw [hX.boxActionWeight_eq_one_of_subset_reducedRegion (plaqCorners_subset_reducedRegion h)]
    ring

/-- **`ζ₁ = 1` on the plaquettes with a corner in `W_h^{∼2}`** (Core, `prop:wilson-terms`, step
(0)): the width of `W_h^{∼3} \ W_h^{∼2}` is `M R_{h+1} a_{h+1} > (5/2) a_h`. -/
theorem boxOldActionWeight_eq_one (hp : p.2.1 ≠ p.2.2) {c : Site C.size}
    (hc : c ∈ plaqCorners p.1 p.2.1 p.2.2) (hcW : c ∈ ℓ.oldNbhd X (P.oldOrder n) 2) :
    ℓ.boxOldActionWeight P X p = 1 := by
  refine plaqCutoff_eq_one_of_forall_le (fun _ ↦ boxWeightStep_eq_one_of_le)
    boxOldActionWeight_unit_pos fun w hw y hy ↦ ?_
  rw [reducedRegion_of_le_baseOrder (Nat.lt_add_one _) hX.isActive.oldOrder_lt_baseOrder
    hX.oldOrder_lt, Nat.add_sub_cancel] at hy
  have h := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 2 1 c hcW y (mem_compl.2 hy)
  have hcw := dinf_le_one_of_mem_plaqCorners hp hc hw
  have hside :
      3 * C.L ^ P.oldOrder n ≤ C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
    calc 3 * C.L ^ P.oldOrder n ≤ C.L * C.L ^ P.oldOrder n := Nat.mul_le_mul_right _ C.three_le_L
      _ = C.L ^ (P.oldOrder n + 1) := by ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
  have htri := dinf_triangle c w y
  have hpos := pow_pos C.L_pos (P.oldOrder n)
  have h' : 5 * C.L ^ P.oldOrder n ≤ dinf w y * 2 := by omega
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  exact_mod_cast h'

/-- **The support of `ζ_X` lies in `X^{∼-1}`** (Core, `prop:wilson-terms`, step (0)), the operation
`∼` being that of `𝗋_n`: `ζ_X` vanishes within `(3/2) M R_n a_n` of the complement of `X`. -/
theorem plaqCorners_subset_componentInterior (h : ℓ.boxActionWeight X p ≠ 0) :
    plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.componentInterior X := fun c hc ↦ by
  rw [componentInterior, hX.isUnion_r.shrinkSites_one_eq_deep]
  refine CubeGrid.subset_deep_of_distGE (D := (C.r n ℓ.ord_le).side) (by omega)
    (C.r n ℓ.ord_le).side_pos (A := {c}) (fun y hy z hz ↦ ?_) (mem_singleton_self c)
  rw [mem_singleton.1 hz, dinf_comm]
  by_contra hlt
  refine h (boxActionWeight_eq_zero_of_dinf_le hc (mem_compl.1 hy) ?_)
  rw [CubeSystem.r_side] at hlt
  have h₁ : dinf c y ≤ C.M * C.R n * C.L ^ n := by omega
  have h₂ : (dinf c y : ℝ) ≤ (C.M * C.R n * C.L ^ n : ℕ) := by exact_mod_cast h₁
  have h₃ := boxActionWeight_unit_pos (C := C) (n := n)
  linarith

/-- **The support of `ζ` lies in `X^{∼-1}` and outside of `W_h^{∼2}`** (Core, `prop:wilson-terms`,
step (0)). -/
theorem plaqCorners_subset_boxShellRegion (hp : p.2.1 ≠ p.2.2)
    (h : ℓ.boxShellActionWeight P X p ≠ 0) :
    plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.boxShellRegion P X := fun c hc ↦
  mem_sdiff.2 ⟨hX.plaqCorners_subset_componentInterior (left_ne_zero_of_mul h) hc, fun hcW ↦
    right_ne_zero_of_mul h (by rw [hX.boxOldActionWeight_eq_one hp hc hcW, sub_self])⟩

end IsSmallOld

end Label

end CoreLean.WilsonLoop
