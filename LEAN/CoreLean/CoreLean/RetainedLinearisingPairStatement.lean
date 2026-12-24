module

public import CoreLean.RetainedConstraintRemainderStatement

@[expose] public section

/-! Physical statements for the retained linearising transformation. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockHolonomies
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "Rows[" ΩD "]" => (Layer[ΩD] → Mat)
local notation "logUnit" => (fun U : Matˣ => LogM (U : Mat))
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- The weighted layer norm, including the empty layer. -/
def retainedLinearisingLayerNorm (ΩD : Set Torus) (w : Bp S → ℝ) (ν : Rows[ΩD]) : ℝ :=
  sSup (Set.range fun c : Layer[ΩD] => retainedAverageLayerWeight S w (-1) c.val * ‖ν c‖)

/-- The physical linear average over the retained rows. -/
def retainedLinearisingAverage (ΩD : Set Torus) (U : Cfg) : Forms →ₗ[ℂ] Rows[ΩD] :=
  LinearMap.pi fun c => (LinearMap.proj c.val).comp (Qseq S (fun _ => True) logUnit U)

/-- The constraint field of Definition 95, expressed by its linear and nonlinear terms. -/
def retainedLinearisingConstraint (ΩD : Set Torus) (U : Cfg) (A : Forms) : Rows[ΩD] :=
  retainedLinearisingAverage ΩD U A + retainedConstraintRemainder ΩD U A

/-- The weighted bound of a candidate linearising operator. -/
def RetainedLinearisingHBound (ΩD : Set Torus) (U : Cfg)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (B θ : ℝ) : Prop :=
  ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ν : Rows[ΩD],
    landauFieldNorm U w (H ν) ≤ B * retainedLinearisingLayerNorm ΩD w ν

/-- The physical radius of the fixed-point ball. -/
def retainedLinearisingRadius (L : ℕ) (c₄ κ κ' B : ℝ) : ℝ :=
  min (c₄ / (2 * L * (1 + B)))
    (min (1 / (κ * (1 + B)^2)) (1 / (2 * κ' * (1 + B)^2)))

/-- A field supported on the positive bonds starting in a determining cell. -/
def RetainedLinearisingCellSupport (y : Bp S) (A : Forms) : Prop :=
  ∀ i x, bc S.toDomSeq x ≠ y.val → A i x = 0

/-- Fixed point, change of variables, and the derivative bounds at a regular pair. -/
structure RetainedLinearisingPairAt (ΩD : Set Torus) (U : Cfg) (H : Rows[ΩD] →ₗ[ℂ] Forms)
    (B θ c₄ κ κ' : ℝ) (D : Forms → Rows[ΩD]) : Prop where
  fixed : ∀ A', V[A'] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
    ∃! ν : Rows[ΩD], retainedLinearisingLayerNorm ΩD (fun _ => 1) ν ≤
      retainedLinearisingRadius S.L c₄ κ κ' B ∧ ν = retainedConstraintRemainder ΩD U (A' - H ν)
  solves : ∀ A', V[A'] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
    retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A') ≤ retainedLinearisingRadius S.L c₄ κ κ' B ∧
      D A' = retainedConstraintRemainder ΩD U (A' - H (D A'))
  analytic : AnalyticOnNhd ℂ D {A' | V[A'] ≤ retainedLinearisingRadius S.L c₄ κ κ' B}
  zero_layer : ∀ A', V[A'] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
    ∀ c : Layer[ΩD], c.val.scale = 0 → D A' c = 0
  value_bound : ∀ A', V[A'] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
    retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A') ≤ 2 * κ * V[A'] ^ 2
  constraint : (∀ ν, retainedLinearisingAverage ΩD U (H ν) = ν) →
    ∀ A', V[A'] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
      retainedLinearisingConstraint ΩD U (A' - H (D A')) = retainedLinearisingAverage ΩD U A'
  transform_bound : ∀ A', V[A'] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
    landauFieldNorm U (fun _ => 1) ((A' - H (D A')) - A') ≤
      ((1 + κ') * (1 + B) * (2 * κ + 18 * κ' + 72 * S.L / c₄)) * V[A'] ^ 2 ∧
      V[A' - H (D A')] ≤ 3 * V[A']
  injective : Set.InjOn (fun A' => A' - H (D A')) {A' | V[A'] ≤ retainedLinearisingRadius S.L c₄ κ κ' B}
  preimage : ∀ A, V[A] ≤ retainedLinearisingRadius S.L c₄ κ κ' B / 4 →
    ∃ A', V[A'] ≤ retainedLinearisingRadius S.L c₄ κ κ' B ∧
      A' - H (D A') = A ∧ V[A'] ≤ 2 * V[A] ∧
      landauFieldNorm U (fun _ => 1) A' ≤ 2 * landauFieldNorm U (fun _ => 1) A
  weighted_derivative : ∀ A', V[A'] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
    ∀ (w : Bp S → ℝ), landauWeightOfRate θ w → ∀ A : Forms,
    let d := fderiv ℂ D A' A
    retainedLinearisingLayerNorm ΩD w d ≤ 6 * κ' * V[A'] * landauValueNorm w (-1) A ∧
    landauFieldNorm U w (A - H d) ≤ 4 * landauFieldNorm U w A
  local_derivative : ∀ A', V[A'] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
    ∀ (y : Bp S) (A : Forms), RetainedLinearisingCellSupport y A → ∀ c : Layer[ΩD],
    let C₅ := (1 + κ') * (1 + B) * (2 * κ + 18 * κ' + 72 * S.L / c₄)
    let decay := Real.exp (-(θ * dB S (layerInitialCenter c.val) y)) * vectorBlockSpacing S y.val * ‖A‖
    let D₃ := fun X => D X - retainedConstraintQuadratic ΩD U X X
    c.val.ac * ‖fderiv ℂ D A' A c‖ ≤ C₅ * V[A'] * decay ∧
    c.val.ac * ‖fderiv ℂ D₃ A' A c‖ ≤ C₅ * V[A'] ^ 2 * decay

/-- The regular-pair hypotheses and the weighted bound of H give the physical
linearising transformation, with uniform positive remainder constants. -/
def RetainedLinearisingPairTheorem (G : GaugeGroup N) (L : ℕ) : Prop :=
  ∃ a c₄ C₂ C₃ : ℝ, 0 < a ∧ 0 < c₄ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    ∀ (S : SeqDom), S.L = L → 2 ≤ S.mM → 21 * S.L ≤ S.R → 4 * S.L^2 ≤ S.R * S.L^S.mM →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ εp : ℝ),
      0 ≤ α₀ → 0 ≤ εp → LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
    ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ δ : ℝ), 0 ≤ α₁ → 0 < δ →
      (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a → (S.L : ℝ)^2 * εp ≤ c₄ → (S.L : ℝ) * α₁ ≤ c₄ →
    ∀ (B θ : ℝ), 1 ≤ B → 0 < θ → θ ≤ δ / 8 →
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    ∀ (H : (retainedLayerBonds S ΩD → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
        Form1 N (SequenceAverages.N0 S)), RetainedLinearisingHBound ΩD V H B θ →
    ∃ D, RetainedLinearisingPairAt ΩD V H B θ c₄ (C₂ * (S.L : ℝ)^2)
      (C₃ * (S.L : ℝ) * retainedAverageWeightLoss S δ) D

end

end CoreLean.WalkLocal
