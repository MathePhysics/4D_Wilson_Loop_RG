import CoreLean.WilsonLoop.Proof.Reduction

/-!
# The RG construction of [WL] and its results

This file holds the statement which remains to be proved for [WL] Theorem 1.5 and its
Nonvanishing proposition: there is an RG construction with the coupling flow
([WL] `thm:coupling-flow`), the uniform bound ([WL] `thm:uniform-bound`), the comparison of two
cutoffs ([WL] `thm:cauchy`), and the nonvanishing ([WL] `prop:nonvanishing`).
`CoreLean.WilsonLoop.existsBalabanRG` follows from it by
`CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- The RG construction of [WL] (`def:construction`) with the four results from which Theorem 1.5
and the Nonvanishing proposition follow.  The function `L₀` is that of
[WL] `eq:blocking-factor-condition`. -/
theorem exists_rgConstruction (G : GaugeGroup N) [CompactSpace G.carrier]
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple) :
    ∃ L₀ : ℝ → ℕ, ∀ (Λstar : ℝ) (L : ℕ) [NeZero L],
      2 ≤ Λstar → Odd L → L₀ Λstar ≤ L →
      ∃ rg : RGConstruction G L,
        rg.CouplingFlow ∧ rg.UniformBound Λstar ∧ rg.CutoffComparison Λstar ∧
          Nonvanishing rg Λstar := by
  sorry

end WilsonLoop

end CoreLean
