module

public import CoreLean.RealFormIdentity

@[expose] public section

/-! # The identity of holomorphic functions of the `1`-forms from the `𝔤`-valued forms

F598 (`lem:remainder-local`(i) holds for complex `A` by holomorphy) for functions of the `1`-forms
`Fin 4 → sites → matrices`: `eq_of_real_polydisc` with the index of the bonds in two coordinates. A `𝔤^c`-valued form is
`a + ib` with `𝔤`-valued `a`, `b`, `‖a‖ ≤ ‖a + ib‖`, and the holomorphic function of `z` along `a + zb` vanishes at the
real `z` near `0` (`zero_of_real_line`).
* `eq_of_real_forms`. -/

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RemainderLocal

/-- **Holomorphic functions on a ball of the `1`-forms which agree at the `𝔤`-valued forms agree at the `𝔤^c`-valued
forms.** -/
theorem eq_of_real_forms {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℝ}
    {f g : (ι → κ → Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hg : AnalyticOnNhd ℂ g (ball 0 r))
    (hreal : ∀ A : ι → κ → Matrix (Fin N) (Fin N) ℂ, (∀ i j, A i j ∈ G.lie) → A ∈ ball 0 r → f A = g A)
    (A : ι → κ → Matrix (Fin N) (Fin N) ℂ) (hA : ∀ i j, A i j ∈ G.lieC) (hAr : A ∈ ball 0 r) : f A = g A := by
  have hdec : ∀ X : Matrix (Fin N) (Fin N) ℂ, X ∈ G.lieC → ∃ a ∈ G.lie, ∃ b ∈ G.lie, X = a + Complex.I • b ∧ ‖a‖ ≤ ‖X‖ := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, ha, b, hb, rfl, ?_⟩
    have hs : (a + Complex.I • b).conjTranspose = a - Complex.I • b := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ha.1, hb.1, Complex.star_def, Complex.conj_I,
        neg_smul, ← sub_eq_add_neg]
    have e : a = (1 / 2 : ℂ) • ((a + Complex.I • b) + (a + Complex.I • b).conjTranspose) := by
      rw [hs]; module
    calc ‖a‖ = ‖(1 / 2 : ℂ) • ((a + Complex.I • b) + (a + Complex.I • b).conjTranspose)‖ := by rw [← e]
      _ ≤ ‖(1 / 2 : ℂ)‖ * (‖a + Complex.I • b‖ + ‖(a + Complex.I • b).conjTranspose‖) := by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = ‖a + Complex.I • b‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]; norm_num; ring
  choose a ha b hb hab hna using fun i j => hdec (A i j) (hA i j)
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) (mem_ball_zero_iff.1 hAr)
  have hAe : A = (fun i j => a i j) + Complex.I • (fun i j => b i j) := funext fun i => funext fun j => hab i j
  have haB : (fun i j => a i j) ∈ ball (0 : ι → κ → Matrix (Fin N) (Fin N) ℂ) r := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
    intro i
    rw [pi_norm_lt_iff hr]
    intro j
    exact lt_of_le_of_lt (hna i j)
      ((pi_norm_lt_iff hr).1 ((pi_norm_lt_iff hr).1 (mem_ball_zero_iff.1 hAr) i) j)
  have h := zero_of_real_line (h := fun X => f X - g X) isOpen_ball (convex_ball 0 r)
    (hf.sub hg) haB (by rw [← hAe]; exact hAr) (fun t ht => by
      show f _ - g _ = 0
      rw [hreal ((fun i j => a i j) + (t : ℂ) • fun i j => b i j)
        (fun i j => hG.add_mem _ (ha i j) _ (GaugeGroup.smul_mem_lie G (hb i j) t)) ht, sub_self])
  rw [hAe]
  exact sub_eq_zero.1 h

end RemainderLocal
end CoreLean
