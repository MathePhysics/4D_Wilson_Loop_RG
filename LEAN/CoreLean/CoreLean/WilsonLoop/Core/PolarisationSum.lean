module

public import CoreLean.WilsonLoop.Core.Polarisation

/-!
# The polarisation is linear

The polarisation `Π_F = D²F(0)` (`polarisation`) is linear in `F` on the functions of class `C²` at
`0`: it vanishes on the constants, changes sign with `F`, and is additive
(`polarisation_add`), hence additive over finite sums.  The functionals of the window identity of
Supplement `S-prop:one-loop-window` are sums over the levels and over the Bloch cosets, and their
polarisations are the sums of the polarisations of the terms.

## Main statements

* `polarisation_const`, `polarisation_neg`: `Π_c = 0`, `Π_{-F} = -Π_F`.
* `polarisation_sum`: `Π_{Σ_i F_i} = Σ_i Π_{F_i}` for functions `F_i` of class `C²` at `0`.
* `polarisationBeta_const`, `polarisationBeta_zero`: the coefficient `β` of a constant is `0`.

## References

* Core `def:polarisation`; Supplement `S-prop:one-loop-window`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A constant has no polarisation. -/
@[simp]
theorem polarisation_const (c : W) : polarisation (fun _ : V ↦ c) = 0 := by
  have h : fderiv ℝ (fun _ : V ↦ c) = fun _ ↦ 0 := funext fun _ ↦ fderiv_const_apply c
  rw [polarisation, h]
  exact fderiv_const_apply 0

/-- **`Π_{-F} = -Π_F`**, for every `F`. -/
@[simp]
theorem polarisation_neg (F : V → W) : polarisation (fun B ↦ -F B) = -polarisation F := by
  have h : fderiv ℝ (fun B ↦ -F B) = fun B ↦ -fderiv ℝ F B := funext fun _ ↦ fderiv_neg
  rw [polarisation, h, fderiv_fun_neg, polarisation]

/-- **The polarisation of a finite sum is the sum of the polarisations** of its terms, of class
`C²` at `0` (`polarisation_add`). -/
theorem polarisation_sum {ι : Type*} (s : Finset ι) {F : ι → V → W}
    (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) 0) :
    polarisation (fun B ↦ ∑ i ∈ s, F i B) = ∑ i ∈ s, polarisation (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [← ih fun j hj ↦ hF j (mem_insert_of_mem hj)]
    exact polarisation_add (hF i (mem_insert_self i s))
      (ContDiffAt.sum fun j hj ↦ hF j (mem_insert_of_mem hj))

section Torus

variable {d n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **The coefficient `β` of a constant vanishes.** -/
@[simp]
theorem polarisationBeta_const (w : W) :
    polarisationBeta (fun _ : Fin (d + 2) × (Fin (d + 2) → ZMod n) → E ↦ w) = 0 := by
  simp [polarisationBeta, polarisationMoment, polarisationKernel, polarisationCoeff]

/-- **The coefficient `β` of `0` vanishes.** -/
@[simp]
theorem polarisationBeta_zero :
    polarisationBeta (0 : (Fin (d + 2) × (Fin (d + 2) → ZMod n) → E) → W) = 0 :=
  polarisationBeta_const 0

end Torus

end CoreLean.WilsonLoop
