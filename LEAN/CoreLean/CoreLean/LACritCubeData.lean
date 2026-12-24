module

public import CoreLean.LACritKFamily

@[expose] public section

/-! # The data of the cube at a restricted critical pair

`critCubeData_of`: the data `CritCubeData` of a cube at the restriction of a critical pair to `□₀` follow from the
representative property of the restriction, the bounds of the gauge at every representative (`cube_data_rep`), and the
derived configuration of the restriction being a transform fixing the determining set (`lem:layer-pair`(iv),
`critPair_derived`) — the inputs of `critK_charts`.
* `critCubeData_of`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The data of the cube at a restricted critical pair** from the representative property of the restriction,
the bounds of the gauge (`cube_data_rep`), and the derived configuration being a transform (`lem:layer-pair`(iv)). -/
theorem critCubeData_of {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) {n : ℕ} (m : Fin (n + 1))
    (hm : (m : ℕ) + 1 ≤ S.k) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) {α₀' α₁' : ℝ} (C₁₇ : ℝ)
    (g : CubeGauge Q m hm k.1 α₀' α₁' (baseSite S m k.1)) (U₀ UY : Config N (SequenceAverages.N0 S))
    (F : Form1 N (SequenceAverages.N0 S))
    (hq : CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F))
    (hb : ∀ q U' A', CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' q U' A' →
        sp S.L S.k (m + 1) * sup1On S (cube4 S m k.1) (g.h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        sp S.L S.k (m + 1) ^ 2 * supGradOn S (cube4 S m k.1) (fun _ _ => 1) (g.h q U' A') ≤
          C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        sp S.L S.k (m + 1) ^ 2 * holderGradOn S (cube4 S m k.1) (m + 1) (fun _ _ => 1) Q.βd (g.h q U' A') ≤
          C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k.1)) (fun _ _ => 1)
          (fun _ => 1) (g.h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        ((∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ y : BPt (derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k.1)), g' (crd S 0 y.val.2) = 1) ∧
            ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ →
              cubeDerived Q m hm k.1 q U' μ x = (pairConfig S q).gauge g' μ x) →
          ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ →
            (pairConfig S q).gauge (cubeTheta g q U' A') μ x = expU ((Complex.I * aC S) • g.h q U' A' μ x)))
    (hder : ∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
        (∀ y : BPt (derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k.1)), g' (crd S 0 y.val.2) = 1) ∧
        ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ →
          derivedMinimiser S hG Q.P Q.mc (m + 1) hm Q.mc_le Q.m₁_le (cube0 S m k.1) U₀ UY μ x = (UY.gauge g') μ x) :
    CritCubeData Q m hm k C₁₇ g U₀ UY F := by
  obtain ⟨h1, h2, h3, h4, hg⟩ := hb _ _ _ hq
  exact ⟨hq, h1, h2, h3, h4, hg (critPair_derived Q m hm k.1 U₀ UY _ hder)⟩

end RetainedSmallField
end CoreLean
