module

public import CoreLean.PhiBox

@[expose] public section

/-! # `Φ_□` reads the field on the plaquettes of its weight only

The proof of `lem:remainder-local`: "`Φ_□(𝐀) ≔ Σ_pζ_□(x_p)(a(e^{ia₀𝐀}𝐔(∂p)) − a(𝐔(∂p)))`" with `𝐀 = ℋ_n(s; 𝔟)|_□`:
the term of a plaquette with `ζ_□(x_p) ≠ 0` reads `𝐀` at the four bonds of the plaquette only, so two forms which
agree there give the same `Φ_□` (`phiBox_congr`).
* `phiBox_congr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace DirectAction

variable {N n : ℕ} [NeZero N] [NeZero n]

omit [NeZero N] in
/-- **`Φ_□(𝐀) = Φ_□(𝐀')`** if `𝐀` and `𝐀'` agree at the bonds of the plaquettes `p` with `ζ(x_p) ≠ 0`. -/
theorem phiBox_congr (ζ : Site n → ℝ) (U : Config N n) (η : ℝ) (A A' : Form1 N n)
    (h : ∀ x, ζ x ≠ 0 → ∀ μ ν : Fin 4, μ < ν → A μ x = A' μ x ∧ A ν (x + unit n μ) = A' ν (x + unit n μ) ∧
      A μ (x + unit n ν) = A' μ (x + unit n ν) ∧ A ν x = A' ν x) :
    phiBox ζ U η A = phiBox ζ U η A' := by
  have h' : actionW ζ (expMul (η : ℂ) A U) = actionW ζ (expMul (η : ℂ) A' U) := by
    unfold actionW
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    by_cases hμν : μ < ν
    · rw [if_pos hμν, if_pos hμν]
      by_cases hζ : ζ x = 0
      · rw [hζ]; simp
      · obtain ⟨h1, h2, h3, h4⟩ := h x hζ μ ν hμν
        have hp : plaq (expMul (η : ℂ) A U) μ ν x = plaq (expMul (η : ℂ) A' U) μ ν x := by
          rw [plaq_eq, plaq_eq]
          simp only [expMul, h1, h2, h3, h4]
        unfold actionTerm
        rw [hp]
    · rw [if_neg hμν, if_neg hμν]
  unfold phiBox
  rw [h']

end DirectAction
end CoreLean
