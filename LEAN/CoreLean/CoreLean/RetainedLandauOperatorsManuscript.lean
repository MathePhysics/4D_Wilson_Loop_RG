module

public import CoreLean.RetainedLandauOperatorsStatement
public import CoreLean.WideDomain

@[expose] public section

/-! The Landau theorem on the global wide class and a continuously wide domain. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds WalkBridge
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

/-- The manuscript-wide formulation of the four retained Landau clauses.
The global pair regularity restricts to the support of the Dirichlet chart. -/
def RetainedLandauOperatorsManuscriptTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L m₁ R₁ : ℕ) (ϱb ā₀ cPair c₄ cRS cDiv : ℝ) : Prop :=
  ∃ a₂ δ B : ℝ, 0 < a₂ ∧ 0 < δ ∧ 0 ≤ B ∧
    a₂ ≤ ā₀ / 2 ∧ a₂ ≤ 1 / (320 * (L : ℝ)) ∧
    a₂ ≤ cPair / (30 * Real.sqrt N * (L : ℝ)^3) ∧
    a₂ ≤ c₄ / (30 * Real.sqrt N * (L : ℝ)^5) ∧
    a₂ ≤ cRS / (30 * (N : ℝ) * (L : ℝ)^3) ∧ a₂ ≤ cDiv / (4 * (L : ℝ)^3) ∧
    ∃ (Bβ : ℝ → ℝ) (Bmix : ℝ → ℝ → ℝ),
      (∀ β ε : ℝ, 0 ≤ β → β < 1 → 0 < ε → ε ≤ 1 →
        0 ≤ Bβ β ∧ 0 ≤ Bmix ε 0 ∧ 0 ≤ Bmix ε β) ∧
      ∀ S : SeqDom, S.L = L → m₁ ≤ S.mM → R₁ ≤ S.R →
        ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      ∀ (X J : Form1 N (SequenceAverages.N0 S)) (α₁ γ : ℝ),
        0 ≤ α₁ → 0 ≤ γ → RegCovFieldOn S Set.univ U X α₁ →
        (∀ i x, X i x ∈ G.lieC) → (∀ i x, J i x ∈ G.lieC) →
        (∀ i x, vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ) →
        (S.L : ℝ)^S.mM * α₀ + α₁ + γ ≤ a₂ →
        RetainedLandauOperatorsAt hG ΩD U X J γ δ B Bβ Bmix

/-- The manuscript-wide walk formulation, including the inherited
`20 M a_k < ℓ_T` condition for the walk expansions. The size threshold
is expressed as a bound on the physical block-size multiplier. -/
def RetainedLandauOperatorsLargeTorusTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L M₁ R₁ : ℕ) (ϱb ā₀ cPair c₄ cRS cDiv : ℝ) : Prop :=
  ∃ a₂ δ B : ℝ, 0 < a₂ ∧ 0 < δ ∧ 0 ≤ B ∧
    a₂ ≤ ā₀ / 2 ∧ a₂ ≤ 1 / (320 * (L : ℝ)) ∧
    a₂ ≤ cPair / (30 * Real.sqrt N * (L : ℝ)^3) ∧
    a₂ ≤ c₄ / (30 * Real.sqrt N * (L : ℝ)^5) ∧
    a₂ ≤ cRS / (30 * (N : ℝ) * (L : ℝ)^3) ∧ a₂ ≤ cDiv / (4 * (L : ℝ)^3) ∧
    ∃ (Bβ : ℝ → ℝ) (Bmix : ℝ → ℝ → ℝ),
      (∀ β ε : ℝ, 0 ≤ β → β < 1 → 0 < ε → ε ≤ 1 →
        0 ≤ Bβ β ∧ 0 ≤ Bmix ε 0 ∧ 0 ≤ Bmix ε β) ∧
      ∀ S : SeqDom, S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R →
        ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      ∀ (X J : Form1 N (SequenceAverages.N0 S)) (α₁ γ : ℝ),
        0 ≤ α₁ → 0 ≤ γ → RegCovFieldOn S Set.univ U X α₁ →
        (∀ i x, X i x ∈ G.lieC) → (∀ i x, J i x ∈ G.lieC) →
        (∀ i x, vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ) →
        (S.L : ℝ)^S.mM * α₀ + α₁ + γ ≤ a₂ →
        RetainedLandauOperatorsAt hG ΩD U X J γ δ B Bβ Bmix

end CoreLean.WalkLocal
