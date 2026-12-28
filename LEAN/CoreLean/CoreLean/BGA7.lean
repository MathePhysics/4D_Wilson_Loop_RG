module

public import CoreLean.BGA6

@[expose] public section

/-! # `lem:background-admissible`, BGA7: the background is a configuration as in `thm:walks`

The last conclusion of `lem:background-admissible`: the background, regular for the new sequence with `α` on a support
of the step, is a
configuration as in `thm:walks` for the walk sequence (`WalkConfig`, with the real part `U`, the form `0`, and the
constants `B₂L³α` (the regularity on the wide class, `regWide_background`) and `0`), when `M_wB₂L³α ≤ a_w`.
* `walkConfig_background`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal LatticePaths PairConcrete RetainedUnit RetainedGauge
  SFBounds

variable {N : ℕ} [NeZero N]

/-- **The background is a configuration as in `thm:walks`** for the walk sequence (see the module documentation). -/
theorem walkConfig_background (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ (c₅ B₂ : ℝ) (m₁ : ℕ), 0 < c₅ ∧ 0 ≤ B₂ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L →
    ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw), m₁ ≤ mw →
      6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      6 * (S.L : ℝ) * (21 * S.L : ℕ) * (S.L : ℝ) ^ mw ≤
        (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ) →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))) [Fact (S.IsWide ΩD)] (W : Set (Site (SequenceAverages.N0 S))),
      IsWalkSupport S n mw RW ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α aw : ℝ), 0 ≤ α → (∀ μ x, U μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG W U α →
      20 * (S.L : ℝ) * (S.L : ℝ) ^ mw * ((S.L : ℝ) ^ 3 * α) ≤ c₅ →
      (S.L : ℝ) ^ mw * (B₂ * ((S.L : ℝ) ^ 3 * α)) ≤ aw →
      WalkConfig G (walkSeq S n mw hmw hC) ΩD aw U := by
  obtain ⟨c₅, B₂, m₁, hc₅, hB₂, hReg⟩ := regWide_background G hG hGc hconn R₀
  refine ⟨c₅, B₂, m₁, hc₅, hB₂, ?_⟩
  intro S n hSL mw RW hmw hC hm₁ h126 hRM ΩD hWD W hW U α aw hα hUG hreg hbud haw
  refine ⟨U, B₂ * ((S.L : ℝ) ^ 3 * α), 0, 0, by positivity, hUG,
    hReg S n hSL mw RW hmw hC hm₁ h126 hRM ΩD W hW U α hα hUG hreg hbud, fun _ _ _ => (G.lieCSubmodule hG).zero_mem, le_rfl,
    regCovFieldOn_zero (S := walkSeq S n mw hmw hC) _ U, fun μ x _ => ?_, ?_,
    fun μ x => AverageHolo.carrier_le_complexified G hGc hconn (hUG μ x)⟩
  · simp [expU]
  · rw [add_zero]
    exact haw

end WalkFamilies
end CoreLean
