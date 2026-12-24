module

public import CoreLean.PairDirichletSecondOperators
public import CoreLean.PairDirichletG1Layer
public import CoreLean.RetainedAverageWeightedStatement
public import CoreLean.RetainedLandauDivergenceStatement
public import CoreLean.RetainedGlobalBounds
public import CoreLean.RetainedTorusBlockForm
public import CoreLean.WideDomain

@[expose] public section

/-! The operators at a regular pair on the physical retained spaces. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkBridge
  SmallFieldBlocks SFBounds ConcretePairing BlockFormDirichlet BlockHolonomies
  PairConcrete CompressedInverse
open scoped Classical Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- The order `σ` bound on a function of the retained layer bonds. -/
def RetainedPairLayerBound (ΩD : Set Torus) (w : Bp S → ℝ) (σ : ℝ)
    (ν : Layer[ΩD] → Mat) (M : ℝ) : Prop :=
  ∀ c, retainedAverageLayerWeight S w σ c.val * ‖ν c‖ ≤ M

/-- The unweighted order minus three norm of a layer current. -/
def retainedPairLayerCurrentNorm (ΩD : Set Torus) (ν : LBond S → Mat) : ℝ :=
  sSup (Set.range fun c : Layer[ΩD] => c.val.ac ^ 3 * ‖ν c.val‖)

/-- The inverse of the physical block form, with the unweighted entry
and the two physical weighted orders. -/
structure RetainedPairBlockInverse (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (F : Module.End ℂ Forms) (θ B : ℝ) : Prop where
  unit : IsUnit (kerLin (ι := Layer[ΩD]) (V := lieCE hG)
    (retainedLayerGreenKernel hG V F))
  entry : ∀ (c p : Layer[ΩD]) (Z : Mat), Z ∈ G.lieC →
    ‖retainedLayerGreenSolve hG V F (Pi.single p Z) c‖ ≤
      B * c.val.ac⁻¹ ^ 3 * p.val.ac *
        Real.exp (-(θ * dB S (layerInitialCenter c.val) (layerInitialCenter p.val))) * ‖Z‖
  weighted : ∀ (w : Bp S → ℝ) (r : ℝ), 0 ≤ r → r ≤ θ / 2 → landauWeightOfRate r w →
    ∀ (ν : Layer[ΩD] → Mat) (M : ℝ), 0 ≤ M → RetainedPairLayerBound ΩD w (-1) ν M →
      RetainedPairLayerBound ΩD w (-3) (retainedLayerGreenSolve hG V F ν) (B * M)

/-- The real reference block and its analytic perturbation at the actual pair. -/
structure RetainedPairReferenceBlock (hG : G.LieInput) (ΩD : Set Torus)
    (U V : Cfg) (F₀ F : Module.End ℂ Forms) (δ₀ κ γb CT α₁ : ℝ) : Prop where
  decay : ∀ c p : Layer[ΩD], ‖retainedLayerGreenKernel hG U F₀ c p‖ ≤
    κ * Real.exp (-(δ₀ / 8 * dB S (layerInitialCenter c.val) (layerInitialCenter p.val)))
  real : ∀ μ : L2 Layer[ΩD] (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) →
    ∀ c, (kerApply (retainedLayerGreenKernel hG U F₀) μ).ofLp c ∈ lieW hG
  symmetric : ∀ μ ν : L2 Layer[ΩD] (lieCE hG),
    (∀ c, μ.ofLp c ∈ lieW hG) → (∀ c, ν.ofLp c ∈ lieW hG) →
    (∑ c, ntr (retainedKernelValue (μ.ofLp c) *
      retainedKernelValue ((kerApply (retainedLayerGreenKernel hG U F₀) ν).ofLp c))) =
      ∑ c, ntr (retainedKernelValue (ν.ofLp c) *
        retainedKernelValue ((kerApply (retainedLayerGreenKernel hG U F₀) μ).ofLp c))
  coercive : ∀ μ : L2 Layer[ΩD] (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) →
    γb * (∑ c, hs2 (retainedKernelValue (μ.ofLp c))) ≤
      (∑ c, ntr (retainedKernelValue (μ.ofLp c) *
        retainedKernelValue ((kerApply (retainedLayerGreenKernel hG U F₀) μ).ofLp c))).re
  perturbation : ∀ (y : Bp S) (r : ℝ), 0 ≤ r → r ≤ δ₀ / 16 →
    OpBound (V := lieCE hG) (conjKer (V := lieCE hG) r
      (fun c : Layer[ΩD] => dB S (layerInitialCenter c.val) y)
      (retainedLayerGreenKernel hG V F - retainedLayerGreenKernel hG U F₀)) (CT * α₁)

/-- The two source-to-response estimates in part (i). -/
def RetainedPairGreenBound (V : Cfg) (F H : Module.End ℂ Forms) (δ₀ Bg Bb γ : ℝ) : Prop :=
  ∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ f : Forms,
    landauFieldNorm V w (H f) ≤ 2 * Bg * landauValueNorm w (-3) f ∧
    landauFieldNorm V w ((H - F) f) ≤ Bb * γ * landauValueNorm w (-3) f

/-- The weighted minimiser response on the retained layer. -/
def RetainedPairMinimiserBound (ΩD : Set Torus) (V : Cfg)
    (H : (LBond S → Mat) →ₗ[ℂ] Forms) (θ Bb : ℝ) : Prop :=
  ∀ (w : Bp S → ℝ) (r : ℝ), 0 ≤ r → r ≤ θ / 2 → landauWeightOfRate r w →
    ∀ (ν : Layer[ΩD] → Mat) (M : ℝ), 0 ≤ M → RetainedPairLayerBound ΩD w (-1) ν M →
      landauFieldNorm V w (H (extendLayerData S ν)) ≤ Bb * M

/-- The local quadratic estimate on the union of the retained row supports
through a fine bond, together with its weighted estimate. -/
def RetainedPairQuadraticBounds (ΩD : Set Torus) (Δ₂ : Module.End ℂ Forms)
    (δ₀ Bb γ : ℝ) : Prop :=
  (∀ (A : Forms) (i : Fin 4) (x : Fine) (M : ℝ), 0 ≤ M →
    (∀ (c : Layer[ΩD]), (x, i) ∈ layerAverageSupport S c.val →
      ∀ b ∈ layerAverageSupport S c.val, ‖A b.2 b.1‖ ≤ M) →
    ‖Δ₂ A i x‖ ≤ Bb * γ * (vectorBlockSpacing S x)⁻¹ ^ 2 * M) ∧
  ∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ A : Forms,
    landauValueNorm w (-3) (Δ₂ A) ≤
      Bb * retainedAverageWeightLoss S δ₀ ^ 2 * γ * landauValueNorm w (-1) A

/-- The four clauses of the pair-operator proposition at a fixed pair. -/
def RetainedPairOperatorsAt (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    (δ₀ Bg θ Bb κ γb CT α₁ γ : ℝ) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let V (A : Forms) := AverageHolo.moveC U (truncD S D A)
  let d (q : Forms × Forms) : Data S N := ⟨fun _ => True, logM, V q.1, q.2, 1, D⟩
  let q₀ := (X, J)
  let P := piF1 hG D
  let T := DeltaAD S hG (fun _ => True) logM (V X) 1 D (aC_ne S)
  let F₀ := GsD S hG (fun _ => True) logM U 1 D (aC_ne S)
  let F := GsD S hG (fun _ => True) logM (V X) 1 D (aC_ne S)
  let Δπ := dirichletDeltaPi S hG (d q₀)
  let Δ₂ := dirichletDelta2 hG ΩD (V X) J
  let Δ₂π := dirichletDelta2pi hG ΩD (V X) J
  let Fπ := dirichletGpi S hG (d q₀)
  let F₁ := dirichletG1 hG ΩD (V X) J
  let Fc := dirichletGc hG ΩD (V X) J
  let Hπ := dirichletHpi hG ΩD (V X) J
  let H₁ := dirichletH1 hG ΩD (V X) J
  let H₀ := dirichletH0 hG ΩD (V X)
  (RetainedPropagatorInvertible hG ΩD (V X) ∧ IsUnit (ckern P (T - Δπ)) ∧
    IsUnit (ckern P (T - (Δπ + Δ₂π))) ∧ IsUnit (ckern P (T - Δ₂)) ∧
    (∀ A : Forms,
      AnalyticAt ℂ (fun q => dirichletGpi S hG (d q) A) q₀ ∧
      AnalyticAt ℂ (fun q : Forms × Forms => dirichletDelta2 hG ΩD (V q.1) q.2 A) q₀ ∧
      AnalyticAt ℂ (fun q : Forms × Forms => dirichletG1 hG ΩD (V q.1) q.2 A) q₀ ∧
      AnalyticAt ℂ (fun q : Forms × Forms => dirichletGc hG ΩD (V q.1) q.2 A) q₀) ∧
    (∀ ν : Layer[ΩD] → Mat,
      AnalyticAt ℂ (fun q : Forms × Forms => dirichletHpi hG ΩD (V q.1) q.2 (extendLayerData S ν)) q₀ ∧
      AnalyticAt ℂ (fun q : Forms × Forms => dirichletH1 hG ΩD (V q.1) q.2 (extendLayerData S ν)) q₀ ∧
      AnalyticAt ℂ (fun q : Forms × Forms => dirichletH0 hG ΩD (V q.1) (extendLayerData S ν)) q₀) ∧
    (∀ A : Forms, HasSum (fun n : ℕ => (F * (Δπ * F)^n) A) (Fπ A) ∧
      HasSum (fun n : ℕ => (F * ((Δπ + Δ₂π) * F)^n) A) (F₁ A) ∧
      HasSum (fun n : ℕ => ((F * Δ₂)^n) (F A)) (Fc A)) ∧
    RetainedPairGreenBound (V X) F Fπ δ₀ Bg Bb γ ∧
    RetainedPairGreenBound (V X) F F₁ δ₀ Bg Bb γ ∧
    RetainedPairGreenBound (V X) F Fc δ₀ Bg Bb γ) ∧
  (RetainedPairBlockInverse hG ΩD (V X) F θ Bb ∧
    RetainedPairBlockInverse hG ΩD (V X) Fπ θ Bb ∧
    RetainedPairBlockInverse hG ΩD (V X) F₁ θ Bb ∧
    RetainedPairBlockInverse hG ΩD (V X) Fc θ Bb ∧
    RetainedPairReferenceBlock hG ΩD U (V X) F₀ F δ₀ κ γb CT α₁) ∧
  (RetainedPairMinimiserBound ΩD (V X) Hπ θ Bb ∧
    RetainedPairMinimiserBound ΩD (V X) H₁ θ Bb ∧
    RetainedPairMinimiserBound ΩD (V X) H₀ θ Bb ∧
    retainedPairLayerCurrentNorm ΩD (dirichletHpiTransposeCurrent hG ΩD (V X) J) +
      retainedPairLayerCurrentNorm ΩD (dirichletH1TransposeCurrent hG ΩD (V X) J) ≤ Bb * γ) ∧
  RetainedPairQuadraticBounds ΩD Δ₂ δ₀ Bb γ

/-- Uniform constants and both propagator regimes for the operators at a pair.
`X` is the dimensionless coordinate `a₀ A'` in the supported chart. -/
def RetainedPairOperatorsTheorem (hG : G.LieInput) (L : ℕ) (c₄ CQ : ℝ) : Prop :=
  ∃ P : RetainedPropagatorCorollaryParameters L,
    10 ≤ L ^ P.size.m₁ ∧ P.size.m_sf ≤ P.size.m₁ ∧ 0 < P.cutoff N c₄ ∧ 0 < P.rate ∧
    ∃ cPair θ ϱ Bb κ γb CT : ℝ,
      0 < cPair ∧ 0 < θ ∧ θ ≤ P.rate / 16 ∧ 0 < Bb ∧ 1 ≤ κ ∧
      0 < γb ∧ γb ≤ 1 ∧ γb = (4 * torusBlockEnergyCoefficient N CQ)⁻¹ ∧ 0 ≤ CT ∧
      max (4 * (L : ℝ)^2) (max (max 1 ((16 * Real.log L + 4) / ((1 / 2) * (θ / 2))))
        (12 * θ⁻¹ * Real.log L)) ≤ ϱ ∧
      ∀ S : SeqDom, S.L = L → P.size.R_sf ≤ S.R →
        ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
        ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U →
        ∀ α₀ : ℝ, 0 ≤ α₀ → S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
          (S.L : ℝ)^S.mM * α₀ ≤ P.cutoff N c₄ / 2 →
        ((P.size.m₁ ≤ S.mM ∧ 10 * S.L ^ S.mM < S.L ^ S.mT ∧
          ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) ∨
          (P.size.m_sf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → Matˣ,
            (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
        ∀ εp : ℝ, 0 ≤ εp → εp ≤ cPair →
          (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
        ∀ X : Form1 N (SequenceAverages.N0 S),
          (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        ∀ α₁ : ℝ, 0 ≤ α₁ → α₁ ≤ cPair → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        ∀ J : Form1 N (SequenceAverages.N0 S), (∀ i x, J i x ∈ G.lieC) →
        ∀ γ : ℝ, 0 ≤ γ → γ ≤ cPair → landauValueNorm (fun _ => 1) (-3) J ≤ γ →
          RetainedPairOperatorsAt hG ΩD U X J P.rate
            (retainedGlobalBoundConstant S P.rate (P.coefficient N)) θ Bb κ γb CT α₁ γ

end

end CoreLean.WalkLocal
