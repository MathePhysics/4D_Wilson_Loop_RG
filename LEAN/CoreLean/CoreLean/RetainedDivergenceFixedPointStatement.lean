module

public import CoreLean.RetainedDivergenceOperators
public import CoreLean.RetainedPotentialFormula
public import CoreLean.RetainedLinearisingStatement

@[expose] public section

/-! Fixed points for the two retained potentials at a divergence-form pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  BlockFormDirichlet SFBounds Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Source" => Tensors × Scalars × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Chart" => Forms × Source

/-- The first-order norm and the Hölder norm of the first differences. -/
def retainedDivergenceFixedResponse (V : Cfg) (β : ℝ) (A : Forms) : ℝ :=
  landauFieldNorm V (fun _ => 1) A + retainedDivergenceOperatorGradientNorm V (fun _ => 1) β A

/-- The fixed-point map for the second Green operator and the potential V. -/
def retainedDivergenceFixedMapZero (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (D : Forms → Rows[ΩD]) (B A : Lie[hG]) : Forms :=
  let F := retainedSecondProjectedGreen hG ΩD V J
  let f (X : Lie[hG]) := retainedPotential hG ΩD V J D X.val
  (-F J) + F (dirichletDelta2 hG ΩD V J B.val) - F (retainedPotentialGradient hG f (A + B))

/-- The fixed-point map for the fluctuation propagator and the potential Vπ. -/
def retainedDivergenceFixedMapOne (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (D : Forms → Rows[ΩD]) (B A : Lie[hG]) : Forms :=
  let F := retainedFluctuationCovariance hG ΩD V J
  let f (X : Lie[hG]) := retainedPotentialPi hG ΩD V J D X.val
  (-F J) - F (retainedPotentialGradient hG f (A + B))

/-- Contraction and uniqueness on the physical closed ball. -/
def RetainedDivergenceFixedOnBall (hG : G.LieInput) (V : Cfg) (a : ℝ)
    (Φ : Lie[hG] → Forms) (W : Forms) : Prop :=
  let n := landauFieldNorm V (fun _ => 1)
  (∀ A : Lie[hG], n A.val ≤ a → Φ A ∈ lieForms hG ∧ n (Φ A) ≤ a) ∧
  (∀ A B : Lie[hG], n A.val ≤ a → n B.val ≤ a → n (Φ A - Φ B) ≤ 1 / 2 * n (A.val - B.val)) ∧
  W ∈ lieForms hG ∧ n W ≤ a ∧
  (∀ A : Lie[hG], n A.val ≤ a → Φ A = A.val → A.val = W) ∧
  Φ (retainedLieProjection hG W) = W

/-- Recover the nonlinear field from a fixed point and a physical lift. -/
def retainedDivergenceFixedSolution (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (D : Forms → Rows[ΩD]) (F : Lie[hG] → Forms) (H : Rows[ΩD] →ₗ[ℂ] Forms) (ν : Rows[ΩD]) : Forms :=
  let B := H ν
  let A := F (retainedLieProjection hG B) + B
  A - retainedLinearisingHpi hG ΩD V J (D A)

/-- All four conclusions at the physical pair, including the dependence on
the four parameters and the actual fixed-point and reconstruction maps. -/
def RetainedDivergenceFixedPointsAt (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    (β γ B θ c₄ κ κ' a₃' a₄ C₄ C₆ : ℝ) : Prop :=
  let q₀ : Chart := (X,K,ψ,p)
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  let V (q : Chart) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) q.1)
  let J (q : Chart) := landauDivergenceCurrent (V q) q.2.1 q.2.2.1 q.2.2.2
  let H (q : Chart) := retainedLinearisingHpi hG ΩD (V q) (J q)
  let H₀ (q : Chart) := dirichletH0 hG ΩD (V q) ∘ₗ retainedLayerExtendL ΩD
  let H₁ (q : Chart) := dirichletH1 hG ΩD (V q) (J q) ∘ₗ retainedLayerExtendL ΩD
  let n := landauFieldNorm (V q₀) (fun _ => 1)
  let v := landauValueNorm (fun _ => 1) (-1)
  let nb := retainedLinearisingLayerNorm ΩD (fun _ => 1)
  let ns := retainedDivergenceOperatorSourceNorm (V q₀) (fun _ => 1) β
  let nr := retainedDivergenceFixedResponse (V q₀) β
  let a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  let C₅ := (1 + κ') * (1 + B) * (2 * κ + 18 * κ' + 72 * S.L / c₄)
  ∃ D : Chart × Forms → Rows[ΩD],
    RetainedLinearisingPairAt ΩD (V q₀) (H q₀) B θ c₄ κ κ' (fun A => D (q₀,A)) ∧
    RetainedLinearisingAt hG ΩD U X (J q₀) a₃ θ C₅ (fun A => D (q₀,A)) ∧
    (∀ A : Lie[hG], v A.val ≤ a₃ →
      AnalyticAt ℂ D (q₀,A.val) ∧
      (∀ᶠ z in 𝓝 (q₀,A.val), D z =
        retainedConstraintRemainder ΩD (V z.1) (z.2 - H z.1 (D z))) ∧
      (∀ c, D (q₀,A.val) c ∈ G.lieC) ∧
      retainedLinearisingConstraint ΩD (V q₀) (A.val - H q₀ (D (q₀,A.val))) =
        retainedLinearisingAverage ΩD (V q₀) A.val) ∧
    let N₀ (z : Chart × Lie[hG]) :=
      retainedPotentialGradient hG
        (fun A => retainedPotential hG ΩD (V z.1) (J z.1) (fun W => D (z.1,W)) A.val) z.2
    let N₁ (z : Chart × Lie[hG]) :=
      retainedPotentialGradient hG
        (fun A => retainedPotentialPi hG ΩD (V z.1) (J z.1) (fun W => D (z.1,W)) A.val) z.2
    ∃ s₀ s₁ : Chart × Lie[hG] → Source,
      (∀ A : Lie[hG], n A.val ≤ a₃' →
        let z := (q₀,A)
        AnalyticAt ℂ s₀ z ∧ AnalyticAt ℂ s₁ z ∧
        (∀ᶠ q in 𝓝 z, P (landauDivergenceCurrent (V q.1) (s₀ q).1 (s₀ q).2.1 (s₀ q).2.2) = P (N₀ q)) ∧
        (∀ᶠ q in 𝓝 z, P (landauDivergenceCurrent (V q.1) (s₁ q).1 (s₁ q).2.1 (s₁ q).2.2) = P (N₁ q)) ∧
        ns (s₀ z).1 (s₀ z).2.1 (s₀ z).2.2 ≤ C₄ * n A.val ^ 2 ∧
        ns (s₁ z).1 (s₁ z).2.1 (s₁ z).2.2 ≤ C₄ * n A.val ^ 2) ∧
      (γ ≤ a₄ / C₆ →
        ∃ F₀ F₁ : Chart × Lie[hG] → Forms,
          (∀ A : Lie[hG], n A.val ≤ a₄ →
            let z := (q₀,A)
            let Φ₀ := retainedDivergenceFixedMapZero hG ΩD (V q₀) (J q₀) (fun W => D (q₀,W)) A
            let Φ₁ := retainedDivergenceFixedMapOne hG ΩD (V q₀) (J q₀) (fun W => D (q₀,W)) A
            RetainedDivergenceFixedOnBall hG (V q₀) a₄ Φ₀ (F₀ z) ∧
            RetainedDivergenceFixedOnBall hG (V q₀) a₄ Φ₁ (F₁ z) ∧
            AnalyticAt ℂ F₀ z ∧ AnalyticAt ℂ F₁ z ∧
            (∀ᶠ q in 𝓝 z, retainedDivergenceFixedMapZero hG ΩD (V q.1) (J q.1) (fun W => D (q.1,W))
              q.2 (retainedLieProjection hG (F₀ q)) = F₀ q) ∧
            (∀ᶠ q in 𝓝 z, retainedDivergenceFixedMapOne hG ΩD (V q.1) (J q.1) (fun W => D (q.1,W))
              q.2 (retainedLieProjection hG (F₁ q)) = F₁ q) ∧
            retainedLinearisingAverage ΩD (V q₀) (F₀ z) = 0 ∧
            nr (F₀ z) ≤ C₆ * (γ + n A.val ^ 2) ∧ nr (F₁ z) ≤ C₆ * (γ + n A.val ^ 2)) ∧
          (∀ ν : Rows[ΩD], (∀ c, ν c ∈ G.lieC) → B * nb ν ≤ a₄ →
            let g₀ (q : Chart × Rows[ΩD]) :=
              retainedDivergenceFixedSolution hG ΩD (V q.1) (J q.1) (fun W => D (q.1,W))
                (fun A => F₀ (q.1,A)) (H₀ q.1) q.2
            let g₁ (q : Chart × Rows[ΩD]) :=
              retainedDivergenceFixedSolution hG ΩD (V q.1) (J q.1) (fun W => D (q.1,W))
                (fun A => F₁ (q.1,A)) (H₁ q.1) q.2
            let z := (q₀,ν)
            AnalyticAt ℂ g₀ z ∧ AnalyticAt ℂ g₁ z ∧
            retainedLinearisingConstraint ΩD (V q₀) (g₀ z) = ν ∧
            nr (g₀ z) ≤ C₆ * (γ + nb ν) ∧ nr (g₁ z) ≤ C₆ * (γ + nb ν)))

/-- Uniform radii and coefficients for the physical divergence-form entry. -/
def RetainedDivergenceFixedPointsTheorem (hG : G.LieInput) (L : ℕ) (cAvg c₆ cS : ℝ) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (cPair θ ϱ : ℝ),
    0 < cPair ∧ 0 < θ ∧ 0 < P.rate ∧ θ ≤ P.rate / 16 ∧
    ∀ β : ℝ, 0 < β → β < 1 →
    ∃ cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ : ℝ,
      0 < cDiv ∧ cDiv ≤ cPair ∧ 1 ≤ Bd ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧
      0 < a₃' ∧ a₃' ≤ retainedLinearisingRadius L c₄ κ κ' Bd ∧
      0 < a₄ ∧ a₄ ≤ a₃' / 4 ∧ 0 ≤ C₄ ∧ 1 ≤ C₆ ∧
      ∀ (S : SeqDom) (hL : S.L = L)
        (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
        (X : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
        (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
        (α₀ α₁ εp γ : ℝ),
        let P' : RetainedPropagatorCorollaryParameters S.L := hL.symm ▸ P
        let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
        0 ≤ γ → γ ≤ cDiv →
        RetainedPairBackgroundSetting (S := S) G ΩD U X P' cPair cAvg c₆ cS θ ϱ α₀ α₁ εp →
        (10 * S.L ^ S.mM < S.L ^ S.mT ∨
          (P'.size.m_sf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
        RetainedPairDivergenceWitness (S := S) G V (landauDivergenceCurrent (S := S) V K ψ p) β γ K ψ p →
        RetainedDivergenceFixedPointsAt (S := S) hG ΩD U X K ψ p β γ Bd (θ / 2) c₄ κ κ' a₃' a₄ C₄ C₆
end

end CoreLean.WalkLocal
