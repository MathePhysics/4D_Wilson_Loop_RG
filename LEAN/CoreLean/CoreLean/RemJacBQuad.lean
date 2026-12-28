module

public import CoreLean.GD14
public import CoreLean.RemRowsQuad
public import CoreLean.RemJacSmall

@[expose] public section

/-! # The Jacobian terms `J_b` at the quadruples of a family

`lem:remainder-local`(ii) for `J_b(A) = log(σ(B'(b))/σ₀) = log detC(B'(b))`: at a cube `□ ∈ 𝒟_n` with the quadruple
`Quad.move U (v + φw₀)` in `𝔔(□, 0)` and a box containing the bond in `□̃¹` (F599), `B'(b)` is holomorphic in `(w, A)`
at `(w₀, A₀)` and of a norm at most `(1 + K)‖gA₀‖ + 2L³C_ul((1 + K)‖gA₀‖)²` (`box_Bprime_cube` at the quadruple
`v + φw₀`, shifted), so that `detC(B'(b))` lies off the negative axis for this bound below `r_d` (`detC_slit_ball`) and
the logarithm is holomorphic (`jacB_quad`).
* `jacB_quad`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

/-- **`J_b` at the quadruples of a family is holomorphic in `(w, A)`** at `(w₀, A₀)`, for a cube at which the
quadruple at `w₀` lies in `𝔔(□, 0)` and whose `□̃¹` contains a box containing the first end of `b`, and `gA₀` small. -/
theorem jacB_quad {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb rd Cd : ℝ, 0 < c ∧ 0 ≤ Cb ∧ 0 < rd ∧ 0 ≤ Cd ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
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
      ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR), (toDomainsDirichlet _ hM hR hD).InD q →       ∀ (w₀ : W), Quad.move U (v + φ w₀) ∈ 𝔔 q 0 →
      ∀ (yl : Site (nn (hS S) S.mT S.k n)),
      (⋃ z ∈ DeltaP yl (hS S), blockN S n z) ⊆ enl (S := walkSeq S n mw hmw hC) q 1 →
      ∀ (b : Fin 4 × Site (nn (hS S) S.mT S.k n)), b.2 ∈ DeltaP yl (hS S) →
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
  obtain ⟨c, Cb, hc, hCb, HB⟩ := box_Bprime_cube G hGc hN h h28 rM hrM
  obtain ⟨rs, hrs, Hd⟩ := detC_slit_ball hG
  obtain ⟨Cd, rl, hCd, hrl, Hl⟩ := norm_log_detC_le hG
  refine ⟨c, Cb, min rs rl, Cd, hc, hCb, lt_min hrs hrl, hCd, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 U v W _ _ φ cset bset hcO q hq w₀ hΦ yl hbox
    b hb g A₀ hA hAd
  have HB' := HB S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) 𝔔 h𝔔 U (v + φ w₀) cset bset hcO q hq hΦ yl
    hbox b.1 b.2 hb
  -- the component of `B'` at `b`, at `(w₀, A₀)`
  set φ' : W × Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] _ := φ.comp (ContinuousLinearMap.fst ℂ W _) with hφ'd
  have hBf0 : AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => (g : ℂ) • (p.2 + A₀)) 0 := by
    have h1 : AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => p.2 + A₀) 0 :=
      analyticAt_snd.add analyticAt_const
    have hL := ((g : ℂ) • ContinuousLinearMap.id ℂ (Form1 N (nn (hS S) S.mT S.k n))).analyticAt
      ((0 : W × Form1 N (nn (hS S) S.mT S.k n)).2 + A₀)
    exact hL.comp_of_eq h1 rfl
  have hA' : (1 + 2 * Lr (hS S) ^ 3 * Cb) *
      ‖(fun p : W × Form1 N (nn (hS S) S.mT S.k n) => (g : ℂ) • (p.2 + A₀)) 0‖ < a7 (hS S) rM := by
    simpa using hA
  have H := HB'.2 φ' (fun p => (g : ℂ) • (p.2 + A₀)) hBf0 hA'
  have hT : AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => p - (w₀, A₀)) (w₀, A₀) :=
    analyticAt_id.sub analyticAt_const
  have hc0 := AnalyticAt.comp_of_eq H hT (by simp)
  have hcomp : AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
      BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n) ((g : ℂ) • p.2) b.1 b.2) (w₀, A₀) := by
    refine hc0.congr (Filter.Eventually.of_forall fun p => ?_)
    have e1 : v + φ w₀ + φ' (p - (w₀, A₀)) = v + φ p.1 := by
      simp only [hφ'd, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', Function.comp_apply,
        Prod.fst_sub, map_sub]
      abel
    have e2 : (p - (w₀, A₀)).2 + A₀ = p.2 := by simp
    simp only [Function.comp_apply, e1, e2]
  -- the determinant lies off the negative axis
  have hBb := (HB'.1 ((g : ℂ) • A₀)) hA.le
  have hslit : detC hG (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n) ((g : ℂ) • A₀)
      b.1 b.2) ∈ Complex.slitPlane :=
    Hd _ (lt_of_le_of_lt hBb (hAd.trans_le (min_le_left _ _)))
  have hd := AnalyticAt.comp_of_eq (g := detC hG) (analyticAt_detC hG _) hcomp rfl
  refine ⟨AnalyticAt.comp_of_eq (g := Complex.log) (analyticAt_clog hslit) hd rfl, ?_⟩
  exact (Hl _ (hBb.trans (hAd.trans_le (min_le_right _ _)).le)).trans (mul_le_mul_of_nonneg_left hBb hCd)

end WalkFamilies
end CoreLean
