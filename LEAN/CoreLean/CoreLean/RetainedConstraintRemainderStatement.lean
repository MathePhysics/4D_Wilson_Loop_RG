module

public import CoreLean.RetainedPairOperatorsStatement
public import CoreLean.RetainedLandauGaugeAverageRemainder
public import CoreLean.LinearisingCauchy

@[expose] public section

/-! The physical relative-average remainder of the variational problem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete
  BlockFormDirichlet SmallFieldBlocks ConcretePairing BlockHolonomies SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "logUnit" => (fun U : Matˣ => LogM (U : Mat))

/-- The nonlinear remainder on the retained layer bonds, in physical units. -/
def retainedConstraintRemainder (ΩD : Set Torus) (U : Cfg) (A : Forms) :
    Layer[ΩD] → Mat :=
  fun c => (c.val.ac : ℂ)⁻¹ • RemainderLink.Cseq S (fun _ => True) logUnit U c.val A

/-- The bilinear quadratic term of the same remainder. -/
def retainedConstraintQuadratic (ΩD : Set Torus) (U : Cfg) (X A : Forms) :
    Layer[ΩD] → Mat :=
  fun c => C2 S (fun _ => True) logUnit U X A c.val

/-- The part above quadratic order. -/
def retainedConstraintCubic (ΩD : Set Torus) (U : Cfg) (A : Forms) :
    Layer[ΩD] → Mat :=
  retainedConstraintRemainder ΩD U A - retainedConstraintQuadratic ΩD U A A

/-- The space-time transpose with weights (a_0^4) and (a_c^4). -/
def retainedConstraintTranspose (ΩD : Set Torus) (F : Forms →ₗ[ℂ] (Layer[ΩD] → Mat)) :
    (Layer[ΩD] → Mat) →ₗ[ℂ] Forms :=
  transpose (pairForm1 (aC S)) (wpair fun c : Layer[ΩD] => c.val.ac ^ 4)
    (pairForm1_nondegenerate (a0_pos S)) F

/-- The nonlinear, quadratic, and cubic estimates at a fixed background. -/
structure RetainedConstraintRemainderAt (ΩD : Set Torus) (U : Cfg)
    (δ₀ c₄' c₄''' C₂ C₃ C_Q C_Q' : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ (retainedConstraintRemainder ΩD U)
    {A | (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) A < c₄'}
  local_value : ∀ (c : Layer[ΩD]) A B,
    (∀ b ∈ layerAverageSupport S c.val, A b.2 b.1 = B b.2 b.1) →
      retainedConstraintRemainder ΩD U A c = retainedConstraintRemainder ΩD U B c
  zero_layer : ∀ (c : Layer[ΩD]) A, c.val.scale = 0 →
    retainedConstraintRemainder ΩD U A c = 0
  quadratic_symmetric : ∀ X Y,
    retainedConstraintQuadratic ΩD U X Y = retainedConstraintQuadratic ΩD U Y X
  value_bound : ∀ A, (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) A < c₄' →
    RetainedPairLayerBound ΩD (fun _ => 1) (-1) (retainedConstraintRemainder ΩD U A)
      (C₂ * (S.L : ℝ) ^ 2 * landauValueNorm (fun _ => 1) (-1) A ^ 2)
  derivative_bound : ∀ w : Bp S → ℝ, RetainedAverageWeight S δ₀ w →
    ∀ A B, (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) A < c₄' →
      RetainedPairLayerBound ΩD w (-1) (fderiv ℂ (retainedConstraintRemainder ΩD U) A B)
        (C₃ * S.L * retainedAverageWeightLoss S δ₀ *
          landauValueNorm (fun _ => 1) (-1) A * landauValueNorm w (-1) B)
  second_bound : ∀ w : Bp S → ℝ, RetainedAverageWeight S δ₀ w → ∀ A B,
    RetainedPairLayerBound ΩD w (-1) ((2 : ℂ) • retainedConstraintQuadratic ΩD U A B)
      (C₃ * S.L * retainedAverageWeightLoss S δ₀ *
        landauValueNorm (fun _ => 1) (-1) A * landauValueNorm w (-1) B)
  third_bound : ∀ w : Bp S → ℝ, RetainedAverageWeight S δ₀ w →
    ∀ A B, (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) A ≤ c₄' / 2 →
      RetainedPairLayerBound ΩD w (-1) (fderiv ℂ (retainedConstraintCubic ΩD U) A B)
        ((2 * (S.L : ℝ) / c₄') * (C₃ * S.L * retainedAverageWeightLoss S δ₀) *
          landauValueNorm (fun _ => 1) (-1) A ^ 2 * landauValueNorm w (-1) B)
  derivative_transpose_bound : ∀ T (μ : Layer[ΩD] → Mat) K,
    (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) T ≤ c₄''' / 2 →
    0 ≤ K → RetainedPairLayerBound ΩD (fun _ => 1) (-3) μ K →
    landauValueNorm (fun _ => 1) (-3)
      (retainedConstraintTranspose ΩD (fderiv ℂ (retainedConstraintRemainder ΩD U) T).toLinearMap μ) ≤
        16 * N * C_Q' * S.L * landauValueNorm (fun _ => 1) (-1) T * K
  second_transpose_bound : ∀ X (μ : Layer[ΩD] → Mat) K,
    0 ≤ K → RetainedPairLayerBound ΩD (fun _ => 1) (-3) μ K →
    landauValueNorm (fun _ => 1) (-3)
      (retainedConstraintTranspose ΩD
        ((2 : ℂ) • LinearMap.pi fun c : Layer[ΩD] => (LinearMap.proj c.val).comp
          (C2 S (fun _ => True) logUnit U X)) μ) ≤
        32 * N * C_Q * S.L * landauValueNorm (fun _ => 1) (-1) X * K
  third_transpose_bound : ∀ T (μ : Layer[ΩD] → Mat) K,
    (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) T ≤ c₄''' / 2 →
    0 ≤ K → RetainedPairLayerBound ΩD (fun _ => 1) (-3) μ K →
    landauValueNorm (fun _ => 1) (-3)
      (retainedConstraintTranspose ΩD (fderiv ℂ (retainedConstraintCubic ΩD U) T).toLinearMap μ) ≤
        ((2 * (S.L : ℝ) / c₄''') * (16 * N * C_Q' * S.L)) *
          landauValueNorm (fun _ => 1) (-1) T ^ 2 * K

/-- The constraint-remainder lemma on the physical regular-pair chart.
The chart coordinate `X` is (a_0 A'). -/
def RetainedConstraintRemainderTheorem (G : GaugeGroup N) (L : ℕ) : Prop :=
  ∃ a c₄' c₄''' C₂ C₃ C_Q C_Q' : ℝ,
    0 < a ∧ 0 < c₄' ∧ 0 < c₄''' ∧ c₄''' ≤ c₄' ∧
      0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C_Q ∧ 0 ≤ C_Q' ∧
    ∀ (S : SeqDom), S.L = L → 2 ≤ S.mM → 21 * S.L ≤ S.R →
      4 * S.L ^ 2 ≤ S.R * S.L ^ S.mM →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ εp : ℝ),
      0 ≤ α₀ → 0 ≤ εp → LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j) ^ 2)) →
    ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ δ₀ : ℝ), 0 ≤ α₁ → 0 < δ₀ →
      (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
      (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      (S.L : ℝ) ^ 2 * εp ≤ c₄' → (S.L : ℝ) * α₁ ≤ c₄' →
      RetainedConstraintRemainderAt ΩD
        (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) δ₀ c₄' c₄''' C₂ C₃ C_Q C_Q'

end

end CoreLean.WalkLocal
