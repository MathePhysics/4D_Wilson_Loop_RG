module

public import CoreLean.RetainedLinearisingPairJointStatement
public import CoreLean.RetainedLandauOperatorsManuscript

@[expose] public section

/-! The linearising transformation of a regular Landau pair, using its actual minimiser. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet WalkBridge Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "Rows[" ΩD "]" => (Layer[ΩD] → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- The fixed-background conclusions for the actual supported lift `Hπ`. -/
def RetainedLinearisingAt {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X J : Forms) (a₃ δ₂ C₅ : ℝ) (D : Forms → Rows[ΩD]) : Prop :=
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
  let H := dirichletHpi hG ΩD V J ∘ₗ retainedLayerExtendL ΩD
  let T := fun A => A - H (D A)
  let C := retainedConstraintRemainder ΩD V
  let D₃ := fun A => D A - retainedConstraintQuadratic ΩD V A A
  let FineLie := fun A : Forms => ∀ i x, A i x ∈ G.lieC
  let RowsLie := fun ν : Rows[ΩD] => ∀ c, ν c ∈ G.lieC
  (∀ A, FineLie A → V[A] ≤ a₃ →
    (∃! ν : Rows[ΩD], retainedLinearisingLayerNorm ΩD (fun _ => 1) ν ≤ a₃ ∧ ν = C (A - H ν)) ∧
    retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A) ≤ a₃ ∧ D A = C (T A) ∧
    RowsLie (D A) ∧ FineLie (T A) ∧
    retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A) ≤ C₅ * V[A]^2 ∧
    (∀ c : Layer[ΩD], c.val.scale = 0 → D A c = 0)) ∧
  AnalyticOnNhd ℂ D {A | V[A] ≤ a₃} ∧
  (∀ A, FineLie A → V[A] ≤ a₃ →
    retainedLinearisingConstraint ΩD V (T A) = retainedLinearisingAverage ΩD V A ∧
    landauFieldNorm V (fun _ => 1) (T A - A) ≤ C₅ * V[A]^2) ∧
  Set.InjOn T {A | FineLie A ∧ V[A] ≤ a₃} ∧
  (∀ A, FineLie A → V[A] ≤ a₃ / 4 → ∃ A', FineLie A' ∧ V[A'] ≤ a₃ ∧ T A' = A ∧
    V[A'] ≤ 2 * V[A] ∧ landauFieldNorm V (fun _ => 1) A' ≤ 2 * landauFieldNorm V (fun _ => 1) A) ∧
  ∀ A, FineLie A → V[A] ≤ a₃ → ∀ (y : Bp S) (B : Forms),
    FineLie B → RetainedLinearisingCellSupport y B → ∀ c : Layer[ΩD],
    let e := Real.exp (-(δ₂ * dB S (layerInitialCenter c.val) y)) * vectorBlockSpacing S y.val * ‖B‖
    c.val.ac * ‖fderiv ℂ D A B c‖ ≤ C₅ * V[A] * e ∧
    c.val.ac * ‖fderiv ℂ D₃ A B c‖ ≤ C₅ * V[A]^2 * e

/-- The linearising proposition on the same globally regular large-torus
pairs as the retained Landau theorem. -/
def RetainedLinearisingTheorem {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) (δ₁ : ℝ) : Prop :=
  ∃ (M₁ R₁ : ℕ) (ϱ a₂ a₃ δ₂ C₅ : ℝ), 10 ≤ M₁ ∧ 21 * L ≤ R₁ ∧
    0 < a₂ ∧ 0 < a₃ ∧ 0 < δ₂ ∧ δ₂ ≤ δ₁ ∧ 0 ≤ C₅ ∧
    ∀ (S : SeqDom), S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
    ∀ (X J : Form1 N (SequenceAverages.N0 S)) (α₁ γ : ℝ),
      0 ≤ α₁ → 0 ≤ γ → RegCovFieldOn S Set.univ U X α₁ →
      (∀ i x, X i x ∈ G.lieC) → (∀ i x, J i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ) →
      (S.L : ℝ)^S.mM * α₀ + α₁ + γ ≤ a₂ →
    ∃ D, RetainedLinearisingAt hG ΩD U X J a₃ δ₂ C₅ D ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        (p₀ : E) (Xf Jf : E → Form1 N (SequenceAverages.N0 S)),
        Xf p₀ = X → Jf p₀ = J → AnalyticAt ℂ Xf p₀ → AnalyticAt ℂ Jf p₀ →
        (∀ᶠ p in 𝓝 p₀, RegCovFieldOn S Set.univ U (Xf p) α₁ ∧
          (∀ i x, Xf p i x ∈ G.lieC) ∧ (∀ i x, Jf p i x ∈ G.lieC) ∧
          (∀ i x, vectorBlockSpacing S x ^ 3 * ‖Jf p i x‖ ≤ γ)) →
        ∃ Df : E × Form1 N (SequenceAverages.N0 S) → (retainedLayerBonds S ΩD → Mat),
          (∀ᶠ p in 𝓝 p₀, ∀ A : Form1 N (SequenceAverages.N0 S), V[A] ≤ a₃ →
            let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (Xf p))
            let H := dirichletHpi hG ΩD V (Jf p) ∘ₗ retainedLayerExtendL ΩD
            retainedLinearisingLayerNorm ΩD (fun _ => 1) (Df (p,A)) ≤ a₃ ∧
              Df (p,A) = retainedConstraintRemainder ΩD V (A - H (Df (p,A)))) ∧
          ∀ A : Form1 N (SequenceAverages.N0 S), V[A] ≤ a₃ → Df (p₀,A) = D A ∧ AnalyticAt ℂ Df (p₀,A)

end

end CoreLean.WalkLocal
