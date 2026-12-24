module

public import CoreLean.RetainedLinearisingPairStatement

@[expose] public section

/-! The moving-background clause of the retained linearising transformation. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockHolonomies Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Rows[" S "," ΩD "]" => (retainedLayerBonds S ΩD → Mat)

/-- Joint analyticity in the relative background coordinate, all holomorphic
operator parameters, and the argument of the linearising map. -/
def RetainedLinearisingPairJointTheorem (G : GaugeGroup N) (L : ℕ) : Prop :=
  ∃ a c₄ C₂ C₃ : ℝ, 0 < a ∧ 0 < c₄ ∧ 0 < C₂ ∧ 0 < C₃ ∧
  ∀ (S : SeqDom), S.L = L → 2 ≤ S.mM → 21 * S.L ≤ S.R → 4 * S.L^2 ≤ S.R * S.L^S.mM →
  ∀ (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
  ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ εp : ℝ),
    0 ≤ α₀ → 0 ≤ εp → LatticeKappa.IsGField G U →
    S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
    (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
  ∀ α₁ δ B θ : ℝ, 0 ≤ α₁ → 0 < δ → 1 ≤ B → 0 < θ → θ ≤ δ / 8 →
    (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a → (S.L : ℝ)^2 * εp ≤ c₄ → (S.L : ℝ) * α₁ ≤ c₄ →
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
  ∀ (p₀ : E) (X : E → Forms[S]) (H : E → Rows[S,ΩD] →L[ℂ] Forms[S]),
    AnalyticAt ℂ X p₀ → AnalyticAt ℂ H p₀ →
    let V := fun p => AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (X p))
    (∀ᶠ p in 𝓝 p₀, (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X p i x ∈ G.lieC) ∧
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U (X p) α₁ ∧
      RetainedLinearisingHBound ΩD (V p) (H p).toLinearMap B θ) →
    let κ := C₂ * (S.L : ℝ)^2
    let κ' := C₃ * (S.L : ℝ) * retainedAverageWeightLoss S δ
    let a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
    ∃ D : E × Forms[S] → Rows[S,ΩD],
      (∀ᶠ p in 𝓝 p₀, ∀ A : Forms[S], landauValueNorm (fun _ => 1) (-1) A ≤ a₃ →
        retainedLinearisingLayerNorm ΩD (fun _ => 1) (D (p,A)) ≤ a₃ ∧
        D (p,A) = retainedConstraintRemainder ΩD (V p) (A - H p (D (p,A)))) ∧
      ∀ A : Forms[S], landauValueNorm (fun _ => 1) (-1) A ≤ a₃ → AnalyticAt ℂ D (p₀,A)

end

end CoreLean.WalkLocal
