module

public import CoreLean.WilsonLoop.Core.MinimiserTests
public import CoreLean.WilsonLoop.Core.StageData

/-!
# The numbers of the stages at the numbers of `thm:minimiser`

If the plaquette tests are formed with the numbers `K` of `thm:minimiser` and the block size
`M_c = L^{eMc}` (`HistoryTests.UsesMinimiserConstants`; Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:cube-minimiser`(ii)), then so are the numbers of the
boundary fields of the stages.  A statement about them, such as `thm:minimiser`, `lem:collar-flow`
or `lem:chain-link` for a localised sequence of a label, follows from the statement at `K` and
`eMc`.

## Main statements

* `StageNumbers.toBoundaryParams_induction`: what holds at the numbers `K` and `eMc`, for every
  transport rule, holds at the numbers of the stages.

## References

* Core, `def:cube-minimiser`(ii), `eq:block-size`, `eq:layer-condition`, `thm:minimiser`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {C : CubeSystem}

/-- **What holds at the numbers of `thm:minimiser` holds at the numbers of the stages** (Core,
`def:cube-minimiser`(ii)): for tests formed with the numbers `K` and the block size `M_c = L^{eMc}`,
a property of the numbers of the boundary fields holds for those of the stages if it holds for those
of `K` and `eMc`, with every transport rule. -/
theorem StageNumbers.toBoundaryParams_induction {p : BoundaryParams C G → Prop}
    (𝔫 : StageNumbers C G) (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc)
    (h : ∀ (hmT : eMc ≤ C.mT) (𝔱 : TransportRule G C.toScales) (heM : eMc + 2 ≤ C.eM)
      (hM₁ : K.M₁ ≤ C.L ^ eMc), p ⟨K.cubeTestParams hr hG C eMc hmT, 𝔱, heM, hM₁⟩) :
    p 𝔫.toBoundaryParams := by
  obtain ⟨⟨T, _, _, _, _, _, _⟩, heM, hM₁, _, _⟩ := 𝔫
  obtain ⟨-, hmT, hT⟩ := h𝔫
  dsimp only at hT
  subst hT
  exact h hmT _ heM hM₁

end CoreLean.WilsonLoop
