import CoreLean.WilsonLoop.Proof.Reduction
import CoreLean.WilsonLoop.Proof.Parameters

/-!
# The RG construction of [WL] and its results

This file holds the statement which remains to be proved for [WL] Theorem 1.5 and its
Nonvanishing proposition, `CoreLean.WilsonLoop.exists_parameters_flow`: there is an RG
construction, with the stopping index and the level threshold of [WL], with the coupling flow
([WL] `thm:coupling-flow`), the uniform bound ([WL] `thm:uniform-bound`), the comparison of two
cutoffs ([WL] `thm:cauchy`), and the nonvanishing ([WL] `prop:nonvanishing`).
`CoreLean.WilsonLoop.existsBalabanRG` follows from it by
`CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- The statement which remains to be proved.  For `L ≥ L₀(Λ_*)` ([WL]
`eq:blocking-factor-condition`) there are constants of the construction, running couplings
([WL] `def:construction`), and step coefficients ([WL] `def:step-factor`) such that the RG
construction which they form, with the stopping index of [WL] `def:stopping-index` and the level
threshold of [WL] `eq:level-threshold`, has the four results from which Theorem 1.5 and the
Nonvanishing proposition follow. -/
theorem exists_parameters_flow (G : GaugeGroup N) [CompactSpace G.carrier]
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple) :
    ∃ L₀ : ℝ → ℕ, ∀ (Λstar : ℝ) (L : ℕ) [NeZero L],
      2 ≤ Λstar → Odd L → L₀ Λstar ≤ L →
      ∃ (P : Parameters L) (g : ℕ → ℕ → ℝ → ℕ → ℝ)
        (μ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
        (ζ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ),
        (P.rgConstruction G g μ ζ).CouplingFlow ∧
        (P.rgConstruction G g μ ζ).UniformBound Λstar ∧
        (P.rgConstruction G g μ ζ).CutoffComparison Λstar ∧
        Nonvanishing (P.rgConstruction G g μ ζ) Λstar := by
  sorry

/-- The RG construction of [WL] with the four results from which Theorem 1.5 and the
Nonvanishing proposition follow. -/
theorem exists_rgConstruction (G : GaugeGroup N) [CompactSpace G.carrier]
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple) :
    ∃ L₀ : ℝ → ℕ, ∀ (Λstar : ℝ) (L : ℕ) [NeZero L],
      2 ≤ Λstar → Odd L → L₀ Λstar ≤ L →
      ∃ rg : RGConstruction G L,
        rg.CouplingFlow ∧ rg.UniformBound Λstar ∧ rg.CutoffComparison Λstar ∧
          Nonvanishing rg Λstar := by
  obtain ⟨L₀, h⟩ := exists_parameters_flow G hconn hsimple
  refine ⟨L₀, fun Λstar L _ hΛ hOdd hL ↦ ?_⟩
  obtain ⟨P, g, μ, ζ, h'⟩ := h Λstar L hΛ hOdd hL
  exact ⟨P.rgConstruction G g μ ζ, h'⟩

end WilsonLoop

end CoreLean
