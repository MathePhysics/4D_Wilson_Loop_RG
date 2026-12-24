module

public import CoreLean.RemLocalI
public import CoreLean.RemRealForms
public import CoreLean.NearDerivChart

@[expose] public section

/-! # `E_g = Ẽ` at the `𝔤^c`-valued `A`

F598 for `E_g`: `EgF_eq` gives `E_g = Ẽ = −½g⁻²uQuad + g⁻²gBracket` at the `𝔤`-valued `A` (where the action expansion
holds); both are holomorphic along the `𝔤^c`-valued forms, so after composition with a projection `P` of the forms onto
the `𝔤^c`-valued forms (`lieProjF`, the identity on them) both are holomorphic on a ball, agree at the `𝔤`-valued
forms, and hence at the `𝔤^c`-valued forms (`eq_of_real_forms`).
* `lieProjF`, `lieProjF_of_mem`, `lieProjF_mem`, `eq_lie_of_real`. -/

open scoped Matrix.Norms.L2Operator
open Metric

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

/-- **A projection of the `1`-forms onto the `𝔤^c`-valued forms**, value by value. -/
def lieProjF (hG : G.LieInput) : Form1 N n →L[ℂ] Form1 N n :=
  ContinuousLinearMap.pi fun μ => ContinuousLinearMap.pi fun x =>
    (G.lieCSubmodule hG).subtypeL.comp ((RetainedSmallField.lieCProj hG).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Matrix (Fin N) (Fin N) ℂ) x).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Matrix (Fin N) (Fin N) ℂ) μ)))

lemma lieProjF_apply (hG : G.LieInput) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    lieProjF hG A μ x = ((RetainedSmallField.lieCProj hG (A μ x) : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) := rfl

lemma lieProjF_of_mem (hG : G.LieInput) {A : Form1 N n} (hA : A ∈ lieForms hG) : lieProjF hG A = A := by
  funext μ x
  rw [lieProjF_apply]
  exact RetainedSmallField.lieCProj_coe hG (hA μ x)

lemma lieProjF_mem (hG : G.LieInput) (A : Form1 N n) : lieProjF hG A ∈ lieForms hG := fun μ x => by
  rw [lieProjF_apply]
  exact (RetainedSmallField.lieCProj hG (A μ x)).2

/-- **Two functions holomorphic along the `𝔤^c`-valued forms which agree at the `𝔤`-valued forms of a ball agree at
the `𝔤^c`-valued forms of the ball.** -/
theorem eq_lie_of_real (hG : G.LieInput) {r : ℝ} {f g : Form1 N n → ℂ}
    (hf : AnalyticOnNhd ℂ (fun A => f (lieProjF hG A)) (ball 0 r))
    (hg : AnalyticOnNhd ℂ (fun A => g (lieProjF hG A)) (ball 0 r))
    (hreal : ∀ A : Form1 N n, (∀ μ x, A μ x ∈ G.lie) → ‖A‖ < r → f A = g A)
    (A : Form1 N n) (hA : A ∈ lieForms hG) (hAr : ‖A‖ < r) : f A = g A := by
  have hlie : ∀ A : Form1 N n, (∀ μ x, A μ x ∈ G.lie) → A ∈ lieForms hG := fun A hA μ x =>
    G.lie_subset_lieC (hA μ x)
  have h := eq_of_real_forms hG (f := fun A => f (lieProjF hG A)) (g := fun A => g (lieProjF hG A)) hf hg
    (fun A hAl hAb => by
      show f (lieProjF hG A) = g (lieProjF hG A)
      rw [lieProjF_of_mem hG (hlie A hAl)]
      exact hreal A hAl (mem_ball_zero_iff.1 hAb)) A hA (mem_ball_zero_iff.2 hAr)
  simpa only [lieProjF_of_mem hG hA] using h

end RemainderLocal
end CoreLean
