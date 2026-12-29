module

public import CoreLean.WilsonLoop.Core.LieFormComplex
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ExtendByZero

/-!
# Functions on sets of bonds with values in `𝔤^c`

The functions of the fluctuation of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:remainder-local`) are holomorphic functions of the `𝔤^c`-valued functions `A` on a finite set
`T` of bonds, which at real `A` are functions of the form `lieForm T A` of the lattice.  This file
gives the complex counterpart of `lieForm`: the extension by zero of a `𝔤^c`-valued function on
`T` to a form, a complex continuous linear map, which is `lieForm` at the real functions.

## Main definitions

* `CoreLean.GaugeGroup.extendLieC hG s`: a function on a finite subset `s` of an index type with
  values in `𝔤^c`, extended by zero to a function of matrices, a complex continuous linear map.
* `CoreLean.WilsonLoop.lieCForm hG T`: a function on a finite set `T` of bonds with values in
  `𝔤^c`, extended by zero to a form, a complex continuous linear map.

## Main statements

* `CoreLean.GaugeGroup.norm_extendLieC`: the supremum norm of `extendLieC s A` is that of `A`.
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

namespace GaugeGroup

section Extend

variable {G : GaugeGroup N} {ι : Type*} (hG : G.LieInput) (s : Finset ι)

/-- **The extension by zero of a field `s → 𝔤^c`**, as a field of matrices on all bonds (Core
`prop:box-denominator`, "The exponent"), a continuous complex linear map. -/
def extendLieC : (↥s → G.lieCSubmodule hG) →L[ℂ] (ι → Matrix (Fin N) (Fin N) ℂ) :=
  (ContinuousLinearMap.piMap fun _ : ι ↦ (G.lieCSubmodule hG).subtypeL).comp
    (ContinuousLinearMap.extendByZero ℂ (G.lieCSubmodule hG) Subtype.val)

variable {hG s}

theorem extendLieC_apply (A : ↥s → G.lieCSubmodule hG) (i : ι) :
    extendLieC hG s A i = (Function.extend Subtype.val A 0 i : G.lieCSubmodule hG) :=
  rfl

theorem extendLieC_apply_of_mem (A : ↥s → G.lieCSubmodule hG) {i : ι} (hi : i ∈ s) :
    extendLieC hG s A i = A ⟨i, hi⟩ := by
  rw [extendLieC_apply, Function.extend_val_apply hi]

theorem extendLieC_apply_of_notMem (A : ↥s → G.lieCSubmodule hG) {i : ι} (hi : i ∉ s) :
    extendLieC hG s A i = 0 := by
  rw [extendLieC_apply, Function.extend_val_apply' hi]
  rfl

theorem extendLieC_mem_lieC (A : ↥s → G.lieCSubmodule hG) (i : ι) :
    extendLieC hG s A i ∈ G.lieC :=
  Subtype.prop _

/-- On the fields with values in `𝔤` it is the extension by zero of these. -/
theorem extendLieC_toLieC (B : ↥s → LieSpace hG) (i : ι) :
    extendLieC hG s (fun b ↦ LieSpace.toLieC hG (B b)) i =
      LieSpace.val (Function.extend Subtype.val B 0 i) := by
  by_cases hi : i ∈ s
  · rw [extendLieC_apply_of_mem _ hi, Function.extend_val_apply hi]
    rfl
  · rw [extendLieC_apply_of_notMem _ hi, Function.extend_val_apply' hi, Pi.zero_apply, map_zero]

/-- **The supremum norm of the extension by zero is that of the field.** -/
@[simp]
theorem norm_extendLieC [Fintype ι] (A : ↥s → G.lieCSubmodule hG) :
    ‖extendLieC hG s A‖ = ‖A‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b ↦ ?_)
  · by_cases hi : i ∈ s
    · rw [extendLieC_apply_of_mem _ hi]
      exact norm_le_pi_norm A ⟨i, hi⟩
    · rw [extendLieC_apply_of_notMem _ hi, norm_zero]
      exact norm_nonneg _
  · calc ‖A b‖ = ‖extendLieC hG s A b‖ := by rw [extendLieC_apply_of_mem A b.2]; rfl
      _ ≤ ‖extendLieC hG s A‖ := norm_le_pi_norm _ _

theorem norm_extendLieC_le [Fintype ι] (A : ↥s → G.lieCSubmodule hG) :
    ‖extendLieC hG s A‖ ≤ ‖A‖ :=
  (norm_extendLieC A).le
end Extend

end GaugeGroup

open GaugeGroup

namespace WilsonLoop

variable {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ} {T : Finset (Fin 4 × Site n)}

variable (hG T) in
/-- **A function on a finite set `T` of bonds with values in `𝔤^c`, extended by zero to a form**
(the complex counterpart of `lieForm`), a complex continuous linear map: `extendLieC` read as a
form. -/
def lieCForm : (T → G.lieCSubmodule hG) →L[ℂ] Form1 N n :=
  .pi fun μ ↦ .pi fun x ↦ .proj (μ, x) ∘L extendLieC hG T

theorem lieCForm_apply (A : T → G.lieCSubmodule hG) (μ : Fin 4) (x : Site n) :
    lieCForm hG T A μ x = extendLieC hG T A (μ, x) :=
  rfl

theorem lieCForm_apply_of_mem (A : T → G.lieCSubmodule hG) {μ : Fin 4} {x : Site n}
    (h : (μ, x) ∈ T) : lieCForm hG T A μ x = A ⟨(μ, x), h⟩ :=
  extendLieC_apply_of_mem A h

theorem lieCForm_apply_of_notMem (A : T → G.lieCSubmodule hG) {μ : Fin 4} {x : Site n}
    (h : (μ, x) ∉ T) : lieCForm hG T A μ x = 0 :=
  extendLieC_apply_of_notMem A h

/-- The values of `lieCForm T A` lie in `𝔤^c`. -/
theorem lieCForm_apply_mem_lieC (A : T → G.lieCSubmodule hG) (μ : Fin 4) (x : Site n) :
    lieCForm hG T A μ x ∈ G.lieC :=
  extendLieC_mem_lieC A (μ, x)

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
  rw [← norm_extendLieC A]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b ↦ ?_)
  · rw [lieCForm_apply]
    exact norm_le_pi_norm (extendLieC hG T A) (μ, x)
  · rw [← lieCForm_apply]
    exact Form1.norm_apply_le _ _ _

end WilsonLoop

end CoreLean
