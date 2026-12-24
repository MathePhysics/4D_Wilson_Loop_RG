module

public import CoreLean.RetainedSupportRestrictionProof
public import CoreLean.RetainedVariationalStationarity

@[expose] public section

/-! The physical constraint chart on a support with a two-spacing collar. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages PairConcrete
  RetainedGauge LatticeKappa RelativeAverage BlockFormDirichlet SFBounds WalkLocal
  LatticePaths ConcretePairing RetainedAxialRepresentative AverageHolo LayerBump Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Q[" S "," U "]" => Qseq S (fun _ => True) (fun V : GLN => LogM (V : Mat)) U

/-- Zero extension of a real Lie form on the positive bonds of the support. -/
def IsSupportedRealForm (S : SeqDom) (G : GaugeGroup N) (W : Set Fine[S]) (A : Forms[S]) : Prop :=
  (∀ μ x, A μ x ∈ G.lie) ∧ ∀ μ x, x ∉ bondsOf W μ → A μ x = 0

/-- The scaled small-plaquette condition on plaquettes of the support. -/
def SupportedChartPlaquettes (S : SeqDom) (W : Set Fine[S])
    (U : SupportedConfig S W N) (α : ℝ) : Prop :=
  ∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (W ∩ S.ef ⁻¹' S.Ω j) μ ν x →
    hs ((plaq (supportedConfigValue S W U) μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2

/-- The action derivative applies in directions trivial on the scale-zero rows. -/
def VanishesOnScaleZero (S : SeqDom) (A : Forms[S]) : Prop :=
  ∀ c : LBond S, c.scale = 0 → A c.val.2.2 (initialFine S c) = 0

/-- The supported clauses of the constraint chart. Supported configurations are
extended by the identity and supported forms by zero when read by the retained
operators. Gauge transformations are read with identity exterior values. -/
structure SupportedConstraintChart {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (W : Set Fine[S]) (U : SupportedConfig S W N) (ε : ℝ) : Prop where
  move_zero : restrictSupport S W (constraintChartMove S (supportedConfigValue S W U) 0) = U
  representative : ∀ (A : Forms[S]), IsSupportedRealForm S G W A →
    (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε) →
    let U₀ := supportedConfigValue S W U
    let u := principalAdmissibleTransformation S .mean U₀ (moveC U₀ (aC S • A))
    let Ψ := constraintChartMove S U₀ A
    IsGField G Ψ ∧ InAxialGauge S .mean U₀ Ψ ∧
    (∀ x, u x ∈ G.carrier) ∧ (∀ x ∉ W, u x = 1) ∧
    (∀ x, (determiningBlockOfFine S x).val.1 = 0 → u x = 1) ∧
    (∀ b : supportBondSet S W, AnalyticAt ℂ
      (fun B => (constraintChartMove S U₀ B b.val.1 b.val.2 : Mat)) A) ∧
    supportAction S W (restrictSupport S W Ψ) =
      supportAction S W (restrictSupport S W (moveC U₀ (aC S • A)))
  action_derivative : ∀ A : Forms[S], IsSupportedRealForm S G W A → VanishesOnScaleZero S A →
    HasDerivAt (fun t : ℝ => supportAction S W
      (restrictSupport S W (constraintChartMove S (supportedConfigValue S W U) (t • A))))
      (pairForm1 (aC S) A (supportCurrent S hG W (supportedConfigValue S W U))).re 0
  data_iff : ∀ (A B : Forms[S]), IsSupportedRealForm S G W A → IsSupportedRealForm S G W B →
    (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε) →
    (∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ < ε) →
    let U₀ := supportedConfigValue S W U
    (∀ c ∈ retainedLayerBonds S (S.ef '' W),
      layerData S (supportedConfigValue S W (restrictSupport S W (constraintChartMove S U₀ A))) c =
      layerData S (supportedConfigValue S W (restrictSupport S W (constraintChartMove S U₀ B))) c) ↔
    (∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U₀ A c = relativeAverage S U₀ B c)
  fibre_iff : ∀ A : Forms[S], IsSupportedRealForm S G W A →
    (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε) →
    let U₀ := supportedConfigValue S W U
    restrictSupport S W (constraintChartMove S U₀ A) ∈ SupportedDataFibre S W (layerData S U₀) ↔
      ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U₀ A c = 0
  zero_scale : ∀ A : Forms[S], IsSupportedRealForm S G W A →
    (∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S (supportedConfigValue S W U) A c = 0) →
    VanishesOnScaleZero S A
  neighbourhood : ∀ (A₀ : Forms[S]), IsSupportedRealForm S G W A₀ →
    (∀ μ x, vectorBlockSpacing S x * ‖A₀ μ x‖ < ε) →
    let U₀ := supportedConfigValue S W U
    let u := principalAdmissibleTransformation S .mean U₀ (moveC U₀ (aC S • A₀))
    let expChart (B : Forms[S]) := (moveC U₀ (aC S • B)).gauge u
    let U₁ := restrictSupport S W (constraintChartMove S U₀ A₀)
    let v (V : SupportedConfig S W N) := axialRepresentative S .mean U₀ (supportedConfigValue S W V)
    let Y (V : SupportedConfig S W N) := axialChartCoordinate S U₀ (supportedConfigValue S W V) u
    v U₁ = (fun _ => 1) ∧ Y U₁ = A₀ ∧
    (∀ x : W, AnalyticAt ℂ (fun B =>
      (axialRepresentative S .mean U₀ (expChart B) x.val : Mat)) A₀) ∧
    (∀ b : supportBondSet S W,
      AnalyticAt ℂ (fun B => axialChartCoordinate S U₀ (expChart B) u b.val.1 b.val.2) A₀) ∧
    ∀ s ∈ 𝓝 A₀, ∀ᶠ V in 𝓝[{V : SupportedConfig S W N | ∀ b, V b ∈ G.carrier}] U₁,
      Y V ∈ s ∧ IsSupportedRealForm S G W (Y V) ∧
      (supportedConfigValue S W V).gauge (v V) = expChart (Y V) ∧
      IsAxialRepresentative G S .mean U₀ (supportedConfigValue S W V) (v V) ∧
      (∃! g : Fine[S] → GLN, IsAxialRepresentative G S .mean U₀ (supportedConfigValue S W V) g ∧
        ∀ x ∉ W, g x = 1) ∧
      (∀ x, (determiningBlockOfFine S x).val.1 = 0 → v V x = 1) ∧
      (∀ c ∈ retainedLayerBonds S (S.ef '' W),
        layerData S ((supportedConfigValue S W V).gauge (v V)) c =
          layerData S (supportedConfigValue S W V) c) ∧
      (A₀ = 0 → principalAdmissibleTransformation S .mean U₀ (moveC U₀ (aC S • Y V)) = (fun _ => 1) ∧
        (V ∈ SupportedDataFibre S W (layerData S U₀) →
          ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U₀ (Y V) c = 0))
  stationarity : ∀ (Γ : ℝ → SupportedConfig S W N), Γ 0 = U →
    (∀ b, DifferentiableAt ℝ (fun t => (Γ t b : Mat)) 0) →
    (∀ᶠ t : ℝ in 𝓝 0, (∀ b, Γ t b ∈ G.carrier) ∧
      Γ t ∈ SupportedDataFibre S W (layerData S (supportedConfigValue S W U))) →
    ∃ A : Forms[S], IsSupportedRealForm S G W A ∧
      (∀ c ∈ retainedLayerBonds S (S.ef '' W), Q[S,supportedConfigValue S W U] A c = 0) ∧
      HasDerivAt (fun t : ℝ => supportAction S W (Γ t))
        (pairForm1 (aC S) A (supportCurrent S hG W (supportedConfigValue S W U))).re 0

/-- The supported real range and the analytic curves realising its kernel. -/
structure SupportedConstraintTangents {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (W : Set Fine[S]) (U : SupportedConfig S W N) : Prop where
  real : ∀ A : Forms[S], IsSupportedRealForm S G W A →
    ∀ c ∈ retainedLayerBonds S (S.ef '' W), Q[S,supportedConfigValue S W U] A c ∈ G.lie
  surjective : ∀ ν : retainedLayerBonds S (S.ef '' W) → Mat, (∀ c, ν c ∈ G.lie) →
    ∃ A : Forms[S], IsSupportedRealForm S G W A ∧
      ∀ c, Q[S,supportedConfigValue S W U] A c.val = ν c
  kernel_curve : ∀ A : Forms[S], IsSupportedRealForm S G W A →
    (∀ c ∈ retainedLayerBonds S (S.ef '' W), Q[S,supportedConfigValue S W U] A c = 0) →
    ∃ γ : ℝ → Forms[S], γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧ HasDerivAt γ A 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, IsSupportedRealForm S G W (γ t) ∧
        ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S (supportedConfigValue S W U) (γ t) c = 0) ∧
      (∀ᶠ t : ℝ in 𝓝 0,
        let U₀ := supportedConfigValue S W U
        let Γt := restrictSupport S W (constraintChartMove S U₀ (γ t))
        (∀ b, Γt b ∈ G.carrier) ∧ Γt ∈ SupportedDataFibre S W (layerData S U₀)) ∧
      HasDerivAt (fun t : ℝ => supportAction S W
        (restrictSupport S W (constraintChartMove S (supportedConfigValue S W U) (γ t))))
        (pairForm1 (aC S) A (supportCurrent S hG W (supportedConfigValue S W U))).re 0

/-- Proposition `prop:constraint-chart` (v), with the action and data on `W`. -/
def RetainedSupportedConstraintChartTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) : Prop :=
  ∃ ε εb : ℝ, 0 < ε ∧ 0 < εb ∧ εb ≤ ε ∧ εb ≤ blockFormPlaquetteThresholdFor hG hGc L hL ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set Fine[S]), SupportCollar S W → ∀ (U : SupportedConfig S W N),
    (∀ b, U b ∈ G.carrier) → ∀ α : ℝ, 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε →
    SupportedChartPlaquettes S W U α → SupportedConstraintChart hG S W U ε ∧
      (4 * S.L ≤ S.R * S.L ^ S.mM → α ≤ εb → SupportedConstraintTangents hG S W U)

end

end CoreLean.RetainedVariational
