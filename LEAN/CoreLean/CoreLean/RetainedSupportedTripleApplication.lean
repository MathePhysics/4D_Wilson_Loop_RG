module

public import CoreLean.RetainedSupportedTripleSolution
public import CoreLean.RetainedSupportedTripleBounds
public import CoreLean.RetainedTripleSet

@[expose] public section

/-! The regional triple theorem at the real supported background. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  RetainedGauge WalkLocal PairConcrete BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Source" => (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms)

private theorem supportedTriple_operator_bounds_mono (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (op : RetainedTripleSetOperators hG ΩD) {β θ B B' : ℝ}
    (hB : 0 < B) (hLe : B ≤ B') (h : RetainedTripleSetOperatorBounds hG ΩD U op β B θ) :
    RetainedTripleSetOperatorBounds hG ΩD U op β B' θ := by
  constructor
  · intro w hw ν hν
    have hνn := retainedTripleSetLayerNorm_nonneg ΩD w (fun y => (hw.1 y).le) ν
    exact ⟨(h.lift w hw ν hν).1.trans (mul_le_mul_of_nonneg_right hLe hνn),
      (h.lift w hw ν hν).2.trans (mul_le_mul_of_nonneg_right hLe hνn)⟩
  · intro w hw s hs
    let A := (op.green (retainedTripleCompress hG ΩD (retainedTripleSource U s))).val
    have hN := landauFieldNorm_nonneg U w (fun y => (hw.1 y).le) A
    have hR := hN.trans (retainedTripleResponseNorm_field_le U w hw.1 β A)
    have hS := nonneg_of_mul_nonneg_right (hR.trans (h.response w hw s hs)) hB
    exact (h.response w hw s hs).trans (mul_le_mul_of_nonneg_right hLe hS)

/-- Specialize point 26 to a constant physical reference field and its
actual current. The hypotheses concern the cubes of the inner support. -/
theorem retained_supported_triple_fixed_points (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    (β θ B δ₀ : ℝ) (hθ : 0 < θ) (hB : 1 ≤ B) (hθδ₀ : θ ≤ δ₀/8) :
    ∃ cPair cAvg c₆ B' c₄ κ κ' a C₇ : ℝ,
      0 < cPair ∧ 0 < cAvg ∧ 0 < c₆ ∧ B ≤ B' ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧
      0 < a ∧ 1 ≤ C₇ ∧ 4*a ≤ retainedLinearisingRadius L c₄ κ κ' B' ∧
      ∀ (T : SeqDom), T.L = L → ∀ (ΩD Y : Set (Tor (ellT T.L T.mT)))
        (P : RetainedPropagatorCorollaryParameters T.L) (U : Config N (SequenceAverages.N0 T))
        (θb ϱ εp γ : ℝ),
      RetainedTripleSetGeometry ΩD P θb ϱ θ → ΩD ⊆ Y →
      (∀ x ∈ retainedTripleSetEnlargement ΩD, retainedTripleSetCube x ⊆ Y) →
      0 ≤ εp → εp ≤ cPair → (T.L : ℝ)^2*εp ≤ cAvg →
      Real.sqrt N*εp ≤ c₆/(T.L : ℝ)^2 → 0 ≤ γ → γ ≤ min 1 (1/C₇) →
      RetainedTripleSetBackground (G := G) ΩD U εp 0 (¬ P.size.m₁ ≤ T.mM) →
      RetainedTripleSetData (G := G) (retainedTripleSetEnlargement ΩD) U (0,0,current (aC T) hG U) β γ →
      RetainedTripleSetOperatorBounds hG ΩD U (retainedSupportedTripleOperators hG ΩD U (current (aC T) hG U)) β B θ →
      RetainedTripleSetOperatorBounds hG ΩD U (retainedSupportedTripleOperators hG ΩD U (current (aC T) hG U)) β B' θ ∧
      RetainedSupportedTripleAt hG ΩD U β B' θ γ c₄ κ κ' a C₇ := by
  obtain ⟨cPair,cAvg,c₆,_,_,hcPair,hcAvg,hc₆,_,_,hForB⟩ :=
    retained_triple_set hG hGc hconn L hL β θ hθ
  let B' := (4*Real.exp δ₀+252*(N : ℝ)*Real.sqrt N*L*c₆*((L : ℝ)^3*Real.exp (δ₀*L)))*B
  have hδ₀ : 0 ≤ δ₀ := by linarith only [hθ,hθδ₀]
  have hLB : B ≤ B' := by
    have hExp : 1 ≤ Real.exp δ₀ := by simpa only [Real.exp_zero] using Real.exp_le_exp.2 hδ₀
    have hTerm : 0 ≤ 252*(N : ℝ)*Real.sqrt N*L*c₆*((L : ℝ)^3*Real.exp (δ₀*L)) := by positivity
    dsimp only [B']
    exact le_mul_of_one_le_left (zero_le_one.trans hB) (by linarith only [hExp,hTerm])
  obtain ⟨c₄,κ,κ',a,C₇,hc₄,hκ,hκ',ha,hC₇,_,_,hRadius,hApply⟩ := hForB B δ₀ hB hθδ₀
  refine ⟨cPair,cAvg,c₆,B',c₄,κ,κ',a,C₇,hcPair,hcAvg,hc₆,hLB,hc₄,hκ,hκ',ha,hC₇,hRadius,?_⟩
  intro T hTL ΩD Y P U θb ϱ εp γ hGeo hY hCube hε hεp hεc hSmall hγ hγC hBg hData hOps
  let J := current (aC T) hG U
  let s : Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
      Form1 N (SequenceAverages.N0 T) := (0,0,J)
  let op := retainedSupportedTripleOperators hG ΩD U J
  have hθsmall : (T.L : ℝ)*0 ≤ cAvg := by rw [mul_zero]; exact hcAvg.le
  have hεsmall : Real.sqrt N*εp+10*(T.L : ℝ)^2*0 ≤ c₆/(T.L : ℝ)^2 := by
    simpa only [mul_zero,add_zero] using hSmall
  have hTriple := hApply T hTL ΩD ΩD Y P θb ϱ εp 0 γ hGeo hY hCube
    hε hεp le_rfl hcPair.le hεc hθsmall hεsmall hγ hγC ℂ 0
    (fun _ => U) (fun _ => s) (fun _ => op) (fun _ _ _ => analyticAt_const)
    analyticAt_const (fun _ => ⟨analyticAt_const,analyticAt_const⟩) (fun _ => analyticAt_const)
    (.of_forall fun _ => ⟨hBg,hData,hOps⟩)
  exact ⟨supportedTriple_operator_bounds_mono hG ΩD U op (zero_lt_one.trans_le hB) hLB hOps,hTriple.2⟩

end

end CoreLean.RetainedVariational
