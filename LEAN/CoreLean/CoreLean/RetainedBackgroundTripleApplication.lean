module

public import CoreLean.RetainedBackgroundTripleOperators
public import CoreLean.RetainedTripleFixedPoints
public import CoreLean.RetainedBackgroundLinearisingAgreement

@[expose] public section

/-! Point 25 on the constant physical background pair. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  RetainedGauge WalkLocal PairConcrete SFBounds Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Src" => (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms)

/-- The point-25 chart at the background field and its true current. -/
def RetainedBackgroundTripleFixedAt (hG : G.LieInput) (U : Cfg)
    (β B θ γ c₄ κ κ' a₅ C₇ : ℝ) : Prop :=
  RetainedTripleFixedPointsAt hG Ω U (0 : ℂ) (fun _ => 0)
    (fun _ => ((0, 0, current (aC S) hG U) : Src))
    (fun _ => retainedBackgroundTripleOperators hG Ω U (current (aC S) hG U))
    β B θ γ c₄ κ κ' a₅ C₇

/-- Apply the uniform triple theorem to the actual background pair. -/
theorem retained_background_triple_fixed_points (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    {β θ B : ℝ} (hθ : 0 < θ) (hB : 1 ≤ B) :
    ∃ cPair cAvg c₆ c₄ κ κ' a₅ C₇ : ℝ,
      0 < cPair ∧ 0 < cAvg ∧ 0 < c₆ ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧ 0 < a₅ ∧ 1 ≤ C₇ ∧
      4 * a₅ ≤ retainedLinearisingRadius L c₄ κ κ' B ∧
      ∀ (S : SeqDom), S.L = L → ∀ (U : Config N (SequenceAverages.N0 S))
        (P : RetainedPropagatorCorollaryParameters S.L) (θb ϱ α₀ εp γ : ℝ),
      θ ≤ P.rate / 8 → S.toContSeq.r1 (1 / 2) θ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      0 ≤ γ → γ ≤ 1 / C₇ →
      RetainedTriplePairBackground (G := G) Set.univ U 0 P cPair cAvg c₆ θb ϱ α₀ 0 εp →
      (∀ i x, current (aC S) hG U i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG U i x‖ ≤ γ) →
      RetainedTripleOperatorBounds hG Set.univ U
        (retainedBackgroundTripleOperators hG Set.univ U (current (aC S) hG U)) β B θ →
      RetainedBackgroundTripleFixedAt hG U β B θ γ c₄ κ κ' a₅ C₇ := by
  have h := retained_triple_fixed_points G hG hGc hconn L hL (β := β) hθ
  obtain ⟨cPair, cAvg, c₆, cTr, CTr, hcPair, hcAvg, hc₆, _, _, hForB⟩ := h
  obtain ⟨c₄, κ, κ', a₅, C₇, hc₄, hκ, hκ', ha₅, hC₇, _, _, hRad, hApply⟩ := hForB B hB
  refine ⟨cPair,cAvg,c₆,c₄,κ,κ',a₅,C₇,hcPair,hcAvg,hc₆,hc₄,hκ,hκ',ha₅,hC₇,hRad,?_⟩
  intro T hSL U P θb ϱ α₀ εp γ hRate hRM hγ hγ' hBackground hJlie hJnorm hOps
  let J := current (aC T) hG U
  let D := (Set.univ : Set (Tor (ellT T.L T.mT)))
  let op := retainedBackgroundTripleOperators hG D U J
  let s := ((0, 0, J) : Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T))
  have hPar : RetainedTripleParametersAnalytic hG D (0 : ℂ)
      (fun _ => 0) (fun _ => s) (fun _ => op) :=
    ⟨analyticAt_const, analyticAt_const, fun _ => ⟨analyticAt_const, analyticAt_const⟩, fun _ => analyticAt_const⟩
  have hZero := retained_critical_moved_zero U
  have hSource : retainedTripleSource U s = J := by
    funext i x
    simp [s, retainedTripleSource, landauDivergenceCurrent, Ds2, Dbw, Dfw, Ad, D0]
  refine hApply T hSL D U P θb ϱ α₀ 0 εp γ hRate hRM hγ hγ' ℂ 0
    (fun _ => 0) (fun _ => s) (fun _ => op) hPar (Filter.Eventually.of_forall fun _ => ?_)
  dsimp only [s, D] at hSource ⊢
  rw [hZero, hSource]
  exact ⟨hBackground, retained_critical_current_as_value hG U β γ hγ hJlie hJnorm, hOps⟩

end

end CoreLean.RetainedVariational
