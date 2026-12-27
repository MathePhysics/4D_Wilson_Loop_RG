module

public import CoreLean.WilsonLoop.Core.LieFormComplex

/-!
# Functions on sets of bonds with values in `𝔤^c`

The functions of the fluctuation of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:remainder-local`) are holomorphic functions of the `𝔤^c`-valued functions `A` on a finite set
`T` of bonds, which at real `A` are functions of the form `lieForm T A` of the lattice.  This file
gives the complex counterpart of `lieForm`: the extension by zero of a `𝔤^c`-valued function on
`T` to a form, a complex continuous linear map, which is `lieForm` at the real functions.

## Main definitions

* `CoreLean.WilsonLoop.lieCForm hG T`: a function on a finite set `T` of bonds with values in
  `𝔤^c`, extended by zero to a form, a complex continuous linear map.

## Main statements

* `CoreLean.WilsonLoop.lieCForm_toLieC`: at a real function `A`, `lieCForm T A = lieForm T A`.
* `CoreLean.WilsonLoop.norm_lieCForm`: the supremum norm of `lieCForm T A` is that of `A`.

## References

* Core, `def:group`(i), `lem:remainder-local`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

open GaugeGroup

namespace WilsonLoop

variable {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ} {T : Finset (Fin 4 × Site n)}

variable (hG T) in
/-- **A function on a finite set `T` of bonds with values in `𝔤^c`, extended by zero to a form**
(the complex counterpart of `lieForm`), a complex continuous linear map. -/
def lieCForm : (T → G.lieCSubmodule hG) →L[ℂ] Form1 N n :=
  .pi fun μ ↦ .pi fun x ↦
    if h : (μ, x) ∈ T then (G.lieCSubmodule hG).subtypeL ∘L .proj ⟨(μ, x), h⟩ else 0

theorem lieCForm_apply_of_mem (A : T → G.lieCSubmodule hG) {μ : Fin 4} {x : Site n}
    (h : (μ, x) ∈ T) : lieCForm hG T A μ x = A ⟨(μ, x), h⟩ := by
  simp [lieCForm, h]

theorem lieCForm_apply_of_notMem (A : T → G.lieCSubmodule hG) {μ : Fin 4} {x : Site n}
    (h : (μ, x) ∉ T) : lieCForm hG T A μ x = 0 := by
  simp [lieCForm, h]

/-- The values of `lieCForm T A` lie in `𝔤^c`. -/
theorem lieCForm_apply_mem_lieC (A : T → G.lieCSubmodule hG) (μ : Fin 4) (x : Site n) :
    lieCForm hG T A μ x ∈ G.lieC := by
  by_cases h : (μ, x) ∈ T
  · rw [lieCForm_apply_of_mem A h]
    exact (A _).2
  · rw [lieCForm_apply_of_notMem A h]
    exact Submodule.zero_mem (G.lieCSubmodule hG)

/-- **At a real function, `lieCForm` is `lieForm`**: `lieCForm T A = lieForm T A` for a function `A`
with values in `𝔤`, read in `𝔤^c` (`LieSpace.toLieC`). -/
@[simp]
theorem lieCForm_toLieC (A : T → LieSpace hG) :
    lieCForm hG T (fun b ↦ LieSpace.toLieC hG (A b)) = lieForm hG T A := by
  funext μ x
  by_cases h : (μ, x) ∈ T
  · rw [lieCForm_apply_of_mem _ h, lieForm_apply_of_mem _ h, LieSpace.coe_toLieC]
  · rw [lieCForm_apply_of_notMem _ h, lieForm_apply_of_notMem _ h]

/-- **The supremum norm of `lieCForm T A` is that of `A`.** -/
@[simp]
theorem norm_lieCForm [NeZero n] (A : T → G.lieCSubmodule hG) : ‖lieCForm hG T A‖ = ‖A‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b ↦ ?_)
  · by_cases h : (μ, x) ∈ T
    · rw [lieCForm_apply_of_mem A h]
      exact norm_le_pi_norm A _
    · rw [lieCForm_apply_of_notMem A h, norm_zero]
      exact norm_nonneg _
  · calc ‖A b‖ = ‖lieCForm hG T A b.1.1 b.1.2‖ := by rw [lieCForm_apply_of_mem A b.2]; rfl
      _ ≤ ‖lieCForm hG T A‖ := Form1.norm_apply_le _ _ _

end WilsonLoop

end CoreLean
