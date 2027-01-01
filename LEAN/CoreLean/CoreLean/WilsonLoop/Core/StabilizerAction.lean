module

public import CoreLean.Potentials
import CoreLean.WilsonLoop.GaugeGroup.ExpAnalytic

/-!
# First variation of the action for links stabilizing the complex Lie algebra

## Main statements

* `D1_mem_of_mem_lieCStabilizer` and `Ds2_mem_of_mem_lieCStabilizer` show that the
  covariant curl and divergence preserve Lie values. So do the Hessian and cubic gradient.
* `hasDerivAt_action_curve_of_D1_mem` pairs the velocity with the current when its
  covariant curl is Lie-valued.
* `hasDerivAt_action_add_of_mem_lieCStabilizer` differentiates the action on an exponential ray.

## Implementation notes

The trace projection tests only the curl at the perturbed configuration. Both the background
links in `G` and their exponential perturbations stabilize `𝔤ᶜ`, even for disconnected `G`.

## References

* Core `def:group`, `def:differences`, `eq:current`, `lem:hessian`, `lem:cubic-gradient`.
* Supplement `prop:two-run-gradients`, `eq:gradient-representation`.
-/

public section

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} (a : ℂ) {G : GaugeGroup N}

/-- The covariant curl preserves Lie values on stabilizing links
(Core `def:differences`, `lem:norms`(iii)). -/
theorem D1_mem_of_mem_lieCStabilizer (hG : G.LieInput) {U : Config N n}
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lieC) (μ ν : Fin 4) (x : Site n) :
    D1 a U A μ ν x ∈ G.lieC := by
  have hd (i j : Fin 4) : Dfw a U i (A j) x ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
      (GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (hU i x) (hA j _)) (hA j x))
  exact (G.lieCSubmodule hG).sub_mem (hd μ ν) (hd ν μ)

/-- The divergence preserves Lie values since the inverse links also stabilize `𝔤ᶜ`
(Core `def:differences`, `lem:norms`(iii)). -/
theorem Ds2_mem_of_mem_lieCStabilizer (hG : G.LieInput) {U : Config N n}
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) {F : Form2 N n}
    (hF : ∀ μ ν x, F μ ν x ∈ G.lieC) (μ : Fin 4) (x : Site n) :
    Ds2 a U F μ x ∈ G.lieC := by
  refine (G.lieCSubmodule hG).sum_mem fun ν _ ↦ ?_
  split_ifs
  · exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
      (GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (inv_mem (hU ν _)) (hF ν μ _)) (hF ν μ x))
  · exact (G.lieCSubmodule hG).zero_mem

/-- The perturbed background of Core `lem:cubic-gradient` still stabilizes the Lie algebra. -/
theorem expMul_mem_lieCStabilizer (hG : G.LieInput) {U : Config N n}
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lieC) (μ : Fin 4) (x : Site n) :
    expMul a A U μ x ∈ G.lieCStabilizer := by
  rw [expMul, mul_smul]
  exact mul_mem (GaugeGroup.complexified_le_lieCStabilizer hG
    (GaugeGroup.expU_I_smul_mem_complexified ((G.lieCSubmodule hG).smul_mem a (hA μ x)))) (hU μ x)

/-- The current in Core `eq:current` takes Lie values. -/
theorem current_mem_of_mem_lieCStabilizer (hG : G.LieInput) {U : Config N n}
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (μ : Fin 4) (x : Site n) :
    current a hG U μ x ∈ G.lieC :=
  Ds2_mem_of_mem_lieCStabilizer a hG hU
    (fun _ _ _ ↦ (G.lieCSubmodule hG).smul_mem _ (proj_mem hG _)) μ x

variable [NeZero n] [NeZero N]

/-- The Hessian preserves Lie values by the splitting in Core `lem:hessian`(ii). -/
theorem hessOp_mem_of_mem_lieCStabilizer (hG : G.LieInput) {U : Config N n}
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer)
    {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lieC) (μ : Fin 4) (x : Site n) :
    hessOp a hG U A μ x ∈ G.lieC :=
  (G.lieCSubmodule hG).add_mem (Ds2_mem_of_mem_lieCStabilizer a hG hU
    (D1_mem_of_mem_lieCStabilizer a hG hU hA) μ x) (hessOp'_mem a hG U A μ x)

/-- The cubic gradient of Core `lem:cubic-gradient` takes Lie values on stabilizing links. -/
theorem N0_mem_of_mem_lieCStabilizer (hG : G.LieInput) {U : Config N n}
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer)
    {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lieC) (μ : Fin 4) (x : Site n) :
    N0 a hG U A μ x ∈ G.lieC := by
  have hw := expMul_mem_lieCStabilizer a hG hU hA
  have hz := (G.lieCSubmodule hG).neg_mem
    ((G.lieCSubmodule hG).smul_mem (I * a) (hA μ x))
  exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem
    (Eop_mem hG hz (current_mem_of_mem_lieCStabilizer a hG hw μ x))
    (current_mem_of_mem_lieCStabilizer a hG hU μ x))
    (hessOp_mem_of_mem_lieCStabilizer a hG hU hA μ x)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Core `lem:hessian`(i) for a curve. The trace only tests the Lie value of its curl. -/
theorem hasDerivAt_action_curve_of_D1_mem (hG : G.LieInput) (ha : a ≠ 0)
    (Γ : ℂ → Config N n) (B : Form1 N n)
    (hDB : ∀ μ ν x, D1 a (Γ 0) B μ ν x ∈ G.lieC)
    (hΓ : ∀ μ x, HasDerivAt (fun t ↦ ((Γ t μ x : GLN) : Mat))
      (((I * a) • B μ x) * ((Γ 0 μ x : GLN) : Mat)) 0) :
    HasDerivAt (fun t : ℂ ↦ action (Γ t)) (pair1 a B (current a hG (Γ 0))) 0 := by
  have hterm : ∀ (x : Site n) (μ ν : Fin 4), HasDerivAt
      (fun t : ℂ ↦ if μ < ν then actionTerm (Γ t) μ ν x else 0)
      (if μ < ν then a ^ 4 * ntr (D1 a (Γ 0) B μ ν x * curv a hG (Γ 0) μ ν x) else 0) 0 := by
    intro x μ ν
    split_ifs
    · have h1 := (hasDerivAt_ntr_reW_curve a ha Γ B hΓ μ ν x).const_sub 1
      refine h1.congr_deriv ?_
      simp only [neg_neg, curv, Matrix.mul_smul, ntr_smul]
      rw [ntr_mul_proj hG (hDB μ ν x), ntr_mul_comm]
      field_simp
    · exact hasDerivAt_const _ _
  have hsum := HasDerivAt.sum (u := Finset.univ) fun x _ ↦
    HasDerivAt.sum (u := Finset.univ) fun μ _ ↦
      HasDerivAt.sum (u := Finset.univ) fun ν _ ↦ hterm x μ ν
  refine hsum.congr_deriv ?_ |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [action, Finset.sum_apply])
  rw [current, ← pair2_D1 a (Γ 0) B (curv a hG (Γ 0)) (fun μ ν _ ↦ curv_antisymm a hG (Γ 0) μ ν)]
  unfold pair2 pair0
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs <;> simp

/-- On stabilizing links the action derivative along a Lie-valued exponential ray pairs the
direction with `gradAction`, as in the proof of Core `lem:cubic-gradient`. -/
theorem hasDerivAt_action_add_of_mem_lieCStabilizer (hG : G.LieInput) (ha : a ≠ 0)
    {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer)
    {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lieC)
    {δ : Form1 N n} (hδ : ∀ μ x, δ μ x ∈ G.lieC) :
    HasDerivAt (fun t : ℂ ↦ action (expMul a (A + t • δ) U))
      (pair1 a δ (gradAction a hG U A)) 0 := by
  let Γ : ℂ → Config N n := fun t ↦ expMul a (A + t • δ) U
  have hΓ : Γ 0 = expMul a A U := by simp [Γ]
  let B : Form1 N n := fun μ x ↦ Eop ((I * a) • A μ x) (δ μ x)
  have hB : ∀ μ x, B μ x ∈ G.lieC := fun μ x ↦
    Eop_mem hG ((G.lieCSubmodule hG).smul_mem _ (hA μ x)) (hδ μ x)
  have hw : ∀ μ x, Γ 0 μ x ∈ G.lieCStabilizer := by
    rw [hΓ]
    exact expMul_mem_lieCStabilizer a hG hU hA
  have h := hasDerivAt_action_curve_of_D1_mem a hG ha Γ B
    (D1_mem_of_mem_lieCStabilizer a hG hw hB) fun μ x ↦ by
      rw [hΓ]
      exact hasDerivAt_expMul_add a A δ U μ x
  rw [hΓ] at h
  refine h.congr_deriv ?_
  unfold pair1 pair0
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [B, gradAction, ntr_Eop_mul]

end CoreLean.WilsonLoop
