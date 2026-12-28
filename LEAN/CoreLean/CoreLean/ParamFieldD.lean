module

public import CoreLean.RetainedTripleSetStatement
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# `prop:parameter-field`: the conclusions of `prop:triple-set` at fixed constants

`TripleSetInst` is the statement of `prop:triple-set` (`RetainedTripleSetTheorem`) after its constants are chosen:
for the constants `cPair, cAvg, c₆` of the proposition and `B, B', c₄, κ, κ', a₅, C₇` of a constant `B` and a rate, every
triple on a set with the hypotheses of the proposition has its conclusions. `tripleSetInst_of` extracts it.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators Filter Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **`prop:triple-set` at chosen constants.** -/
def TripleSetInst (hG : G.LieInput) (L : ℕ) (β θ cPair cAvg c₆ B B' c₄ κ κ' a₅ C₇ : ℝ) : Prop :=
  ∀ (S : SeqDom), S.L = L →
  ∀ (ΩD Z Y : Set (Tor (ellT S.L S.mT))) (P : RetainedPropagatorCorollaryParameters S.L)
    (θb ϱ εp α₁ γ : ℝ),
    RetainedTripleSetGeometry ΩD P θb ϱ θ → Z ⊆ Y →
    (∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y) →
    0 ≤ εp → εp ≤ cPair → 0 ≤ α₁ → α₁ ≤ cPair →
    (S.L : ℝ)^2 * εp ≤ cAvg → (S.L : ℝ)*α₁ ≤ cAvg →
    Real.sqrt N * εp + 10 * (S.L : ℝ)^2 * α₁ ≤ c₆ / (S.L : ℝ)^2 →
    0 ≤ γ → γ ≤ min 1 (1/C₇) →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (q₀ : E)
      (V : E → Config N (SequenceAverages.N0 S))
      (s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S))
      (op : E → RetainedTripleSetOperators (S := S) hG Z),
      (∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i →
        AnalyticAt ℂ (fun q => ((V q i x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) q₀) →
      AnalyticAt ℂ s q₀ →
      (∀ ν, AnalyticAt ℂ (fun q => (op q).H ν) q₀ ∧ AnalyticAt ℂ (fun q => (op q).H₀ ν) q₀) →
      (∀ A, AnalyticAt ℂ (fun q => (op q).green A) q₀) →
      (∀ᶠ q in 𝓝 q₀,
        RetainedTripleSetBackground (G := G) Z (V q) εp α₁ (¬ P.size.m₁ ≤ S.mM) ∧
        RetainedTripleSetData (G := G) (retainedTripleSetEnlargement Z) (V q) (s q) β γ ∧
        RetainedTripleSetOperatorBounds hG Z (V q) (op q) β B θ) →
      RetainedTripleSetHessian hG Z (V q₀) (op q₀) β B' θ ∧
        RetainedTripleSetFixedPointsAt hG Z q₀ V s op β B' θ γ c₄ κ κ' a₅ C₇

/-- **The constants of `prop:triple-set`**, with the statement at chosen constants. -/
theorem tripleSetInst_of {hG : G.LieInput} {L : ℕ} {β θ : ℝ} (h : RetainedTripleSetTheorem hG L β θ) :
    ∃ cPair cAvg c₆ : ℝ, 0 < cPair ∧ 0 < cAvg ∧ 0 < c₆ ∧
      ∀ B δ₀ : ℝ, 1 ≤ B → θ ≤ δ₀ / 8 →
        ∃ c₄ κ κ' a₅ C₇ : ℝ, 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧ 0 < a₅ ∧ 1 ≤ C₇ ∧
          4 * a₅ ≤ retainedLinearisingRadius L c₄ κ κ'
            ((4 * Real.exp δ₀ + 252 * (N : ℝ) * Real.sqrt N * L * c₆ * ((L : ℝ)^3 * Real.exp (δ₀ * L))) * B) ∧
          TripleSetInst hG L β θ cPair cAvg c₆ B
            ((4 * Real.exp δ₀ + 252 * (N : ℝ) * Real.sqrt N * L * c₆ * ((L : ℝ)^3 * Real.exp (δ₀ * L))) * B)
            c₄ κ κ' a₅ C₇ := by
  obtain ⟨cPair, cAvg, c₆, cTr, CTr, h1, h2, h3, -, -, hth⟩ := h
  refine ⟨cPair, cAvg, c₆, h1, h2, h3, fun B δ₀ hB hθ => ?_⟩
  obtain ⟨c₄, κ, κ', a₅, C₇, k1, k2, k3, k4, k5, -, -, k8, hS⟩ := hth B δ₀ hB hθ
  exact ⟨c₄, κ, κ', a₅, C₇, k1, k2, k3, k4, k5, k8, fun S hSL ΩD Z Y P θb ϱ εp α₁ γ hGeo hZY hY he1 he2 ha1 ha2
    hc1 hc2 hc3 hγ0 hγ E _ _ _ q₀ V s op hV hs hH hg hev => hS S hSL ΩD Z Y P θb ϱ εp α₁ γ hGeo hZY hY he1 he2 ha1
    ha2 hc1 hc2 hc3 hγ0 hγ E q₀ V s op hV hs hH hg hev⟩

end CoreLean.WalkLocal
