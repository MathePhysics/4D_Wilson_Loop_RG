module

public import CoreLean.RemGaugeQuad
public import CoreLean.RemUnionCube
public import CoreLean.RemJacQuad

@[expose] public section

/-! # The gauge-fixing terms of a union at a quadruple admissible on it

`lem:remainder-local`(ii) for `G_y`, `y ∈ Γ_{n+1}`, with the union of F599: `Γ_{n+1} ⊂ Ω_{n+1} = 𝒪`, so the bond
`(0, y)` of the layer `n` lies in `𝖻(𝒪)` and its first end is the point of `y` (`levelPoint_up`); if a set `Y_s` contains
the sites within `½Ma_n` of it and the quadruple is admissible on `Y_s`, the cube of `cube_of_ball` lies in `Y_s` and
its `□̃¹` contains the box of `y` (`box_sub_enl_succ`), so that `gaugeY_quad` applies (`gaugeY_Y`).
* `gaugeY_Y`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

/-- **`G_y` of a union at a quadruple admissible on it** is holomorphic in `(w, A)`. -/
theorem gaugeY_Y {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb c' : ℝ, 0 < c ∧ 0 ≤ Cb ∧ 0 < c' ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM →
      ∀ {RW' : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) →
      ∀ (y : Site (nn (hS S) S.mT S.k (n + 1))), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      ∀ {RW : ℕ} (Ys : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
      (∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S (n + 1) y) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys) →
      ∀ (w₀ : W), Admissible hD RW 𝔔 Ys (Quad.move U (v + φ w₀)) →
      ∀ (g : ℝ) (A₀ : Form1 N (nn (hS S) S.mT S.k n)),
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖ < a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖ +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖) ^ 2) ≤ c' →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
        gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n) g y p.2) (w₀, A₀) ∧
      ‖gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n) g y A₀‖ ≤
        3 * (2 * (hS S : ℝ) + 1) ^ 4 := by
  obtain ⟨c, Cb, c', hc, hCb, hc', HG⟩ := gaugeY_quad G hGc hN h h28 rM hrM
  refine ⟨c, Cb, c', hc, hCb, hc', ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW' 𝔔 h𝔔 U v W _ _ φ cset bset hcO y hyΓ RW Ys hYs
    w₀ hadm g A₀ hA hAc
  have hb0 : ((0 : Fin 4), up (hS S) S.mT S.k n y) ∈ bO S n := by
    left
    show levelPoint S n (up (hS S) S.mT S.k n y) ∈ S.Ω (n + 1)
    rw [levelPoint_up S hn y]
    exact hyΓ.1.1
  have hYs' : ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
      dist ((walkSeq S n mw hmw hC).ef z)
        ((walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn _ hb0))) <
        ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys := by
    intro z hz
    refine hYs z ?_
    have e : (walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn _ hb0)) =
        levelPoint S (n + 1) y := by
      rw [← levelPoint_up S hn y]
      exact LayerBump.ef_initialFine (oldSeq S n) (lbOf hn _ hb0)
    rwa [e] at hz
  obtain ⟨q, hq, hqn, hx0, h9⟩ := cube_of_ball mw hmw hC hn hD (by omega) h22 (lbOf hn _ hb0)
    (fromBO_lbOf hn hb0) Ys hYs'
  have hΦ : Quad.move U (v + φ w₀) ∈ 𝔔 q 0 := hadm q 0 hq (Nat.zero_le _) h9
  have hself : up (hS S) S.mT S.k n y ∈ DeltaP (up (hS S) S.mT S.k n y) (hS S) := by
    show Blocks.dinf (up (hS S) S.mT S.k n y) (up (hS S) S.mT S.k n y) ≤ 3 * hS S + 1
    rw [RetainedUnit.dinf_self_zero]
    omega
  have hbox := box_sub_enl_succ (walkSeq S n mw hmw hC) hn.le hqn (three_L_le S hML) _ hself
    (cm_lbOf_mem hn hb0) hx0
  have H := HG S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW') 𝔔 h𝔔 U v φ cset bset hcO q hq hqn w₀ hΦ
    (up (hS S) S.mT S.k n y) hbox g A₀ hA hAc
  refine ⟨H.1.congr (Filter.Eventually.of_forall fun p => ?_), ?_⟩
  · simp only [gaugeYW, if_pos hyΓ]
  · simp only [gaugeYW, if_pos hyΓ]
    exact H.2

end WalkFamilies
end CoreLean
