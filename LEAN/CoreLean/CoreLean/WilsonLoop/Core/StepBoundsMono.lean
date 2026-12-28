module

public import CoreLean.WilsonLoop.Core.DensityPartsNums
public import CoreLean.WilsonLoop.Core.StepWeightTerms

@[expose] public section

/-!
# The Bounds of the Terms of a Region for a Smaller Room of the Arguments

The statements `StepPartsHold` and `UncutTermsHold` on the terms of the numbers `P(X)` contain a number `c₂`, the bound of the radii of the arguments. Both hold for every smaller number (`StepPartsHold.mono`,
`UncutTermsHold.mono`), so that one number serves for both.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks
open HistoryTests.BoundaryChangeStep


variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

theorem StepPartsHold.mono {R₀ : SeqDom} {rM : ℝ} {m₁ : ℕ} {D : ThresholdData} {F : WalkNums} {e mw : ℕ} {γF κp c₁₂ C₁₉ K₂ κ₀ KD f cρ βw B₀ ct τ cζ c₂ c₂' γ : ℝ} {hγ : 0 < γ}
    (hS : StepPartsHold G R₀ rM m₁ D F e mw γF κp c₁₂ C₁₉ K₂ κ₀ KD f cρ βw B₀ ct τ cζ c₂ γ hγ) (hc : c₂' ≤ c₂) :
    StepPartsHold G R₀ rM m₁ D F e mw γF κp c₁₂ C₁₉ K₂ κ₀ KD f cρ βw B₀ ct τ cζ c₂' γ hγ := by
  intro s C z1 z2 z3 H n hk eM₁ R₂ t σ S c Dc Sp P₀ ν κ mm B₃ εBF cloc ε₁ hst hLR Q hQ OD hNt ρr α₀ α₁ E₀ 𝔫 𝒞 hj hmw' hC Bv a₃ a₅ αb C₁₇ O Λ Λ₀ Sb Tc Bw Bo Rb An Nb δ t₀ n' γ₀ θ φ₁ φ₂ ϑ E X 𝒜r a1 h a2 hL hRn hΩ lam Ωb a3 a4 a5 a6 a7 Sbb a8 a9 a10 a11 a12 a13 a14 a15 a16 m₂ R₁ CS δ₀ a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 c₀ C₀ αm r a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 ts a50 Kb a51 a52
  exact hS z1 z2 z3 hst hLR Q hQ OD hNt a1 h a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 (a49.trans hc) a50 a51 a52

theorem UncutTermsHold.mono.{u, v} [ConnectedSpace G.carrier] {r : ℝ} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ} {C₂ c₁ : ℝ} {D : ThresholdData} {F : ActNums} {e mw : ℕ}
    {γF CD κ K₂ Cr cR β ch c₂ c₂' γ : ℝ} {hγ : 0 < γ} (h : UncutTermsHold.{u, v} hG K eMc C₂ c₁ D F e mw γF CD κ K₂ Cr cR β ch c₂ γ hγ) (hc : c₂' ≤ c₂) :
    UncutTermsHold.{u, v} hG K eMc C₂ c₁ D F e mw γF CD κ K₂ Cr cR β ch c₂' γ hγ := by
  intro s C z1 z2 z3 H n hk eM₁ R₂ ℓ σ Ωs S ω₀ Pb p1 p2 p3 p4 p5 p6 p7 p8 rM hj hmw hC _ A βd b1 b2 α t n' γ₀ E a1 a2 a3 a4 a5 a6 a7
  exact h z1 z2 z3 S ω₀ Pb p1 p2 p3 p4 p5 p6 p7 p8 A b1 b2 a1 a2 a3 a4 a5 a6 (a7.trans hc)

end CoreLean.WilsonLoop

end
