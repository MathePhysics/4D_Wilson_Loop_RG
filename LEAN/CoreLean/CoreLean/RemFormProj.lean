module

public import CoreLean.NearDerivChart
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

/-! # The projection onto the forms with values in `𝔤^c`, and `Ad` on forms

`lem:remainder-local`(ii), invariance: the functions `A` of the lemma have values in `𝔤^c`. The projection `P` of the
forms onto those with values in `𝔤^c`, value by value (`formProjC`), is a continuous linear map with values in `𝔤^c`
(`formProjC_mem`) which fixes the forms with values in `𝔤^c` (`formProjC_of_mem`) and has the norm of `lieCProj` at most
(`norm_formProjC_le`). For a gauge transformation `w` with values in `G`, `Ad_w` on forms is an isometry
(`norm_AdF_G`).
* `formProjC`, `formProjC_apply`, `formProjC_mem`, `formProjC_of_mem`, `norm_formProjC_le`, `norm_AdF_G`. -/

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open RelativeAverage

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {n : ℕ} [NeZero n]

/-- **The projection of the forms onto those with values in `𝔤^c`**, value by value. -/
def formProjC (hG : G.LieInput) : Form1 N n →L[ℂ] Form1 N n :=
  ContinuousLinearMap.pi fun μ => ContinuousLinearMap.pi fun z =>
    (G.lieCSubmodule hG).subtypeL.comp ((RetainedSmallField.lieCProj hG).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Mat) z).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Mat) μ)))

lemma formProjC_apply (hG : G.LieInput) (A : Form1 N n) (μ : Fin 4) (z : Site n) :
    formProjC hG A μ z = ((RetainedSmallField.lieCProj hG (A μ z) : G.lieCSubmodule hG) : Mat) := rfl

/-- `PA` has values in `𝔤^c`. -/
lemma formProjC_mem (hG : G.LieInput) (A : Form1 N n) (μ : Fin 4) (z : Site n) : formProjC hG A μ z ∈ G.lieC := by
  rw [formProjC_apply]
  exact (RetainedSmallField.lieCProj hG (A μ z)).2

/-- `PA = A` for `A` with values in `𝔤^c`. -/
lemma formProjC_of_mem (hG : G.LieInput) {A : Form1 N n} (hA : ∀ μ z, A μ z ∈ G.lieC) : formProjC hG A = A := by
  funext μ z
  rw [formProjC_apply, RetainedSmallField.lieCProj_coe hG (hA μ z)]

/-- `‖PA‖ ≤ ‖P_{𝔤^c}‖‖A‖`. -/
lemma norm_formProjC_le (hG : G.LieInput) (A : Form1 N n) :
    ‖formProjC hG A‖ ≤ ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ‖A‖ := by
  have hP := norm_nonneg ((G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z => ?_
  rw [formProjC_apply]
  have h := ((G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)).le_opNorm (A μ z)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hP)
  exact (norm_le_pi_norm (A μ) z).trans (norm_le_pi_norm A μ)

/-- **`Ad_w` on forms is an isometry** for `w` with values in `G`. -/
lemma norm_AdF_G {w : Site n → GLN} (hw : ∀ z, w z ∈ G.carrier) (A : Form1 N n) : ‖AdF w A‖ = ‖A‖ := by
  have e' : ∀ μ z, ‖AdF w A μ z‖ = ‖A μ z‖ := fun μ z => GaugeGroup.opNorm_Ad (hw z) (A μ z)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun z => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun z => ?_)
  · rw [e']
    exact (norm_le_pi_norm (A μ) z).trans (norm_le_pi_norm A μ)
  · rw [← e']
    exact (norm_le_pi_norm (AdF w A μ) z).trans (norm_le_pi_norm (AdF w A) μ)

end RetainedUnit
end CoreLean
