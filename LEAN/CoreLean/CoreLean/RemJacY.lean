module

public import CoreLean.RemJacCQuad
public import CoreLean.RemJacBQuad
public import CoreLean.RemUnionCube

@[expose] public section

/-! # The Jacobian terms of a union at a quadruple admissible on it

`lem:remainder-local`(ii) for `J_c` and `J_b` with the unions of F599: if a set `Y_s` contains the sites within
`½Ma_n` of the first end of `b₀(c)` (respectively of `b`) and the quadruple is admissible on `Y_s`, the cube of
`cube_of_ball` lies in `Y_s`, so the quadruple lies in `𝔔(□, 0)` there, and the box of `c` (of the first end of `b`)
lies in `□̃¹` (`box_of_lbc_enl`, `box_sub_enl_succ`): `jacC_quad`, `jacB_quad` apply (`jacC_Y`, `jacB_Y`).
The bounds `|J_c| ≤ (3/2)K_d‖(Lq_c)⁻¹K_c‖` and `|J_b| ≤ C_d‖B'(b)‖` come with them.
* `jacC_Y`, `jacB_Y`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

/-- **`J_c` of a union at a quadruple admissible on it** is holomorphic in `(w, A)`. -/
theorem jacC_Y {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM →
      ∀ (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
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
      ∀ (hcO : ∀ c ∈ cset, c ∈ cO S n) (c₀ : Fin 4 × CoarseL (hS S) S.mT S.k n) (hc₀ : c₀ ∈ cset),
      ∀ {RW : ℕ} (Ys : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
      (∀ y : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef y) ((walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c₀, hcO c₀ hc₀⟩))) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → y ∈ Ys) →
      ∀ (w₀ : W), Admissible hD RW 𝔔 Ys (Quad.move U (v + φ w₀)) →
      ∀ (g : ℝ) (A₀ : Form1 N (nn (hS S) S.mT S.k n)),
      2 * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖) < a7 (hS S) rM →
      2 * detK hG * (2 * Lr (hS S) ^ 3 * (4 * Cul (hS S) rM *
        ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖))) ≤ 1 →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
        JcW hG cset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n)
          (CmapW cset bset (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n) ((g : ℂ) • p.2)) c₀) (w₀, A₀) ∧
      ‖JcW hG cset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n)
          (CmapW cset bset (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n) ((g : ℂ) • A₀)) c₀‖ ≤
        3 / 2 * (detK hG * (2 * Lr (hS S) ^ 3 * (4 * Cul (hS S) rM *
          ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖)))) := by
  obtain ⟨c, Cb, hc, hCb, HJ⟩ := jacC_quad G hG hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hML hR8 h22 𝔔 h𝔔 U v W _ _ φ cset bset hcO c₀ hc₀ RW Ys hYs w₀ hadm g A₀
    hA hdet
  obtain ⟨q, hq, hqn, hx0, h9⟩ := cube_of_ball mw hmw hC hn hD (by omega) h22 (lbc hn ⟨c₀, hcO c₀ hc₀⟩)
    (fromBO_lbOf hn _) Ys hYs
  have hΦ : Quad.move U (v + φ w₀) ∈ 𝔔 q 0 := hadm q 0 hq (Nat.zero_le _) h9
  have hbox := box_of_lbc_enl mw hmw hC hn hlev hD (three_L_le S hML) (r := 0) (by omega) hq ⟨c₀, hcO c₀ hc₀⟩ hx0
  exact HJ S hSh hn mw hmw hC hD hlev hML hR8 𝔔 h𝔔 U v φ cset bset hcO c₀ hc₀ q hq hqn w₀ hΦ hbox g A₀ hA hdet

/-- **`J_b` of a union at a quadruple admissible on it** is holomorphic in `(w, A)`. -/
theorem jacB_Y {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb rd Cd : ℝ, 0 < c ∧ 0 ≤ Cb ∧ 0 < rd ∧ 0 ≤ Cd ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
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
      ∀ (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) (hbO : b ∈ bO S n),
      ∀ {RW : ℕ} (Ys : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
      (∀ y : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef y) ((walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn b hbO))) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → y ∈ Ys) →
      ∀ (w₀ : W), Admissible hD RW 𝔔 Ys (Quad.move U (v + φ w₀)) →
      ∀ (g : ℝ) (A₀ : Form1 N (nn (hS S) S.mT S.k n)),
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖ < a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖ +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖) ^ 2) < rd →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
        Complex.log (detC hG (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n)
          ((g : ℂ) • p.2) b.1 b.2))) (w₀, A₀) ∧
      ‖Complex.log (detC hG (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n)
          ((g : ℂ) • A₀) b.1 b.2))‖ ≤
        Cd * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖ +
          2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖) ^ 2)) := by
  obtain ⟨c, Cb, rd, Cd, hc, hCb, hrd, hCd, HB⟩ := jacB_quad G hG hGc hN h h28 rM hrM
  refine ⟨c, Cb, rd, Cd, hc, hCb, hrd, hCd, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW' 𝔔 h𝔔 U v W _ _ φ cset bset hcO b hbO RW Ys hYs w₀
    hadm g A₀ hA hAd
  obtain ⟨q, hq, hqn, hx0, h9⟩ := cube_of_ball mw hmw hC hn hD (by omega) h22 (lbOf hn b hbO)
    (fromBO_lbOf hn hbO) Ys hYs
  have hΦ : Quad.move U (v + φ w₀) ∈ 𝔔 q 0 := hadm q 0 hq (Nat.zero_le _) h9
  have hself : b.2 ∈ DeltaP b.2 (hS S) := by
    show Blocks.dinf b.2 b.2 ≤ 3 * hS S + 1
    rw [RetainedUnit.dinf_self_zero]
    omega
  have hbox := box_sub_enl_succ (walkSeq S n mw hmw hC) hn.le hqn (three_L_le S hML) b.2 hself
    (cm_lbOf_mem hn hbO) hx0
  exact HB S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW') 𝔔 h𝔔 U v φ cset bset hcO q hq w₀ hΦ b.2 hbox b
    hself g A₀ hA hAd

end WalkFamilies
end CoreLean
