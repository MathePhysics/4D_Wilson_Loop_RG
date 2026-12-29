module

public import CoreLean.WilsonLoop.Core.LieCForm

/-!
# Functions on all bonds with values in `𝔤^c` as forms

The constraint fields `B'` of the moves of the Core (`prop:action-fluctuation`, the proof of
`lem:remainder-local`) are functions on all the bonds of a lattice with values in `𝔤^c`; the field
with parameters reads them as forms.  This file gives that reading, the case of all bonds of
`lieCForm` without the extension by zero: a complex continuous linear map which keeps the supremum
norm.

## Main definitions

* `CoreLean.WilsonLoop.lieCBondForm hG n`: a function on the bonds of the lattice of side `n` with
  values in `𝔤^c`, read as a form.

## Main statements

* `CoreLean.WilsonLoop.norm_lieCBondForm`: the supremum norm of `lieCBondForm B` is that of `B`.
* `CoreLean.WilsonLoop.lieCForm_univ_eq_lieCBondForm`: it is `lieCForm` at the selection of all
  bonds.

## References

* Core, `def:group`(i), `prop:action-fluctuation`, `lem:remainder-local`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) (n : ℕ)

/-- **A function on the bonds with values in `𝔤^c`, read as a form**: the form whose value at the
bond `(μ, x)` is the matrix of `B (μ, x)`, a complex continuous linear map. -/
def lieCBondForm : (Fin 4 × Site n → G.lieCSubmodule hG) →L[ℂ] Form1 N n :=
  .pi fun μ ↦ .pi fun x ↦ (G.lieCSubmodule hG).subtypeL ∘L .proj (μ, x)

variable {hG n}

@[simp]
theorem lieCBondForm_apply (B : Fin 4 × Site n → G.lieCSubmodule hG) (μ : Fin 4) (x : Site n) :
    lieCBondForm hG n B μ x = B (μ, x) :=
  rfl

/-- **The supremum norm of the form of a function on the bonds is that of the function.** -/
@[simp]
theorem norm_lieCBondForm [NeZero n] (B : Fin 4 × Site n → G.lieCSubmodule hG) :
    ‖lieCBondForm hG n B‖ = ‖B‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x ↦ norm_le_pi_norm B (μ, x))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b ↦ ?_)
  calc ‖B b‖ = ‖lieCBondForm hG n B b.1 b.2‖ := rfl
    _ ≤ ‖lieCBondForm hG n B b.1‖ := norm_le_pi_norm _ _
    _ ≤ ‖lieCBondForm hG n B‖ := norm_le_pi_norm _ _

/-- **The form of a function on all bonds is that of `lieCForm` at the selection of all bonds**:
the two readings of a function on the bonds with values in `𝔤^c` agree. -/
theorem lieCForm_univ_eq_lieCBondForm [NeZero n] (A : Fin 4 × Site n → G.lieCSubmodule hG) :
    lieCForm hG Finset.univ (A ∘ Equiv.subtypeUnivEquiv Finset.mem_univ) = lieCBondForm hG n A := by
  funext μ x
  rw [lieCForm_apply_of_mem _ (Finset.mem_univ _)]
  rfl

end CoreLean.WilsonLoop
