module

public import CoreLean.GD14
public import CoreLean.RemRowsQuad
public import CoreLean.RemTransFrame
public import CoreLean.RemGoodMoved
public import CoreLean.RemQuotMoved

@[expose] public section

/-! # The gauge-fixing terms at the quadruples of a family

`lem:remainder-local`(ii) for `G_y(A) = Σ_x a((e^{iB'}V^{(n)})(y, x)V^{(n)}(y, x)^{-1})`, `V^{(n)} = Mⁿ(𝐔)`: at a cube
`□ ∈ 𝒟_n` of the index `n` with the quadruple `Quad.move U (v + φw₀)` in `𝔔(□, 0)` and the box of `y` in `□̃¹`
(F599: the union of the term contains `□̃⁹`), the configuration is `e^{iB}U₀` small on `□̃⁹`, so that
* `Mⁿ(𝐔)` and `e^{iB'}Mⁿ(𝐔)` are good at `y` (`goodAt_small`, `goodAt_moved_small`, with `‖B'‖` at most
  `(1 + K)‖gA₀‖ + 2L³C_ul((1 + K)‖gA₀‖)² ≤ c'` on the bonds of the box, `box_Bprime_cube`);
* the components of `B'` on `B¹(y)` are holomorphic in `(w, A)` at `(w₀, A₀)` (`box_Bprime_cube` at the quadruple
  `v + φw₀`, shifted);
and `gaugeTerm_moved_block_analyticAt` gives the holomorphy of `G_y` in `(w, A)` at `(w₀, A₀)`; the quotients of the
transports are within `½` of `id` (`quot_moved_small`), so `|G_y| ≤ 3(2h + 1)⁴` (`norm_gaugeTerm_le`; `gaugeY_quad`).
* `gaugeY_quad`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

/-- **`G_y` at the quadruples of a family is holomorphic in `(w, A)`** at `(w₀, A₀)`, for a cube of the index `n` whose
`□̃¹` contains the box of `y` and at which the quadruple at `w₀` lies in `𝔔(□, 0)`, and `gA₀` small. -/
theorem gaugeY_quad {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb c' : ℝ, 0 < c ∧ 0 ≤ Cb ∧ 0 < c' ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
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
      ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR), (toDomainsDirichlet _ hM hR hD).InD q → (q.1 : ℕ) = n →
      ∀ (w₀ : W), Quad.move U (v + φ w₀) ∈ 𝔔 q 0 →
      ∀ (yl : Site (nn (hS S) S.mT S.k n)),
      (⋃ z ∈ DeltaP yl (hS S), blockN S n z) ⊆ enl (S := walkSeq S n mw hmw hC) q 1 →
      ∀ (g : ℝ) (A₀ : Form1 N (nn (hS S) S.mT S.k n)),
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖ < a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖ +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖) ^ 2) ≤ c' →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
        gaugeTerm (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n)
          (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n) ((g : ℂ) • p.2)) yl (hS S))
        (w₀, A₀) ∧
      ‖gaugeTerm (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n)
          (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n) ((g : ℂ) • A₀)) yl (hS S)‖ ≤
        3 * (2 * (hS S : ℝ) + 1) ^ 4 := by
  have hh : 1 ≤ h := by omega
  obtain ⟨c₁, hc₁, HG⟩ := RetainedUnit.gaugeTerm_moved_block_analyticAt G hGc hN h hh
  obtain ⟨c₂, hc₂, Hg⟩ := goodAt_small G hGc hN h hh
  obtain ⟨c₃, c', hc₃, hc', Hm⟩ := goodAt_moved_small G hGc hN h hh
  obtain ⟨c₄, Cb, hc₄, hCb, HB⟩ := box_Bprime_cube G hGc hN h h28 rM hrM
  obtain ⟨c₅, c'', hc₅, hc'', Hq⟩ := quot_moved_small G hGc hN h hh
  refine ⟨min (min (min c₁ c₂) (min c₃ c₄)) c₅, Cb, min c' c'',
    lt_min (lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)) hc₅, hCb, lt_min hc' hc'', ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 U v W _ _ φ cset bset hcO q hq hqn w₀ hΦ yl
    hbox g A₀ hA hAc
  -- the smallness at `□`
  obtain ⟨α, α₁, hα, hα₁, hαc', U0, B, hUB0, hSW⟩ := h𝔔 q hΦ
  have hαc : α + α₁ < min (min c₁ c₂) (min c₃ c₄) := hαc'.trans_le (min_le_left _ _)
  have hαc5 : α + α₁ < c₅ := hαc'.trans_le (min_le_right _ _)
  rw [hqn] at hSW
  have hbox9 : (⋃ z ∈ DeltaP yl (hS S), blockN S n z) ⊆ enl (S := walkSeq S n mw hmw hC) q 9 :=
    hbox.trans (CoreLean.WalkFamilies.enl_mono q (by norm_num))
  have h𝔔4 : ∀ q, 𝔔 q 0 ⊆ QSmall G c₄ 9 q := fun q _ hx =>
    qSmall_mono_c ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (h𝔔 q hx)
  have HB' := HB S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) 𝔔 h𝔔4 U (v + φ w₀) cset bset hcO q hq hΦ yl
    hbox
  -- the family of configurations
  have hP : ∀ μ z, AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
      (((Quad.move U (v + φ p.1)).U μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (w₀, A₀) :=
    fun μ z => by
      have h1 : AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => v + φ p.1) (w₀, A₀) :=
        analyticAt_const.add ((φ.analyticAt _).comp analyticAt_fst)
      exact (move_val_analyticAt U (v + φ w₀) μ z).comp_of_eq h1 rfl
  -- the components of `B'` on the bonds of the box
  have hBf : ∀ ν z, Bm yl (hS S) z → Bm yl (hS S) (z + unit _ ν) →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
        BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n) ((g : ℂ) • p.2) ν z) (w₀, A₀) := by
    intro ν z hz _
    have hzD : z ∈ DeltaP yl (hS S) := inBc_deltaP (μ := 0) (Or.inl hz)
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
    have H := (HB' ν z hzD).2 φ' (fun p => (g : ℂ) • (p.2 + A₀)) hBf0 hA'
    have hT : AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => p - (w₀, A₀)) (w₀, A₀) :=
      analyticAt_id.sub analyticAt_const
    have hc := AnalyticAt.comp_of_eq H hT (by simp)
    refine hc.congr (Filter.Eventually.of_forall fun p => ?_)
    have e1 : v + φ w₀ + φ' (p - (w₀, A₀)) = v + φ p.1 := by
      simp only [hφ'd, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', Function.comp_apply,
        Prod.fst_sub, map_sub]
      abel
    have e2 : (p - (w₀, A₀)).2 + A₀ = p.2 := by simp
    simp only [Function.comp_apply, e1, e2]
  -- the goodness of `Mⁿ(𝐔)` and of `e^{iB'}Mⁿ(𝐔)` at `y`
  have hg1 := Hg (walkSeq S n mw hmw hC) hSh hlev hn.le hα hα₁
    (hαc.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hSW (Quad.move U (v + φ w₀)).U hUB0 yl hbox9
  have hg2 := Hm (walkSeq S n mw hmw hC) hSh hlev hn.le hα hα₁
    (hαc.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hSW (Quad.move U (v + φ w₀)).U hUB0 yl hbox9
    (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n) ((g : ℂ) • A₀))
    (fun ρ z hz => ((HB' ρ z (inBc_deltaP hz.1)).1 ((g : ℂ) • A₀) hA.le).trans (hAc.trans (min_le_left _ _)))
  -- the quotients of the transports, and the bound of `G_y`
  have hq2 := Hq (walkSeq S n mw hmw hC) hSh hlev hn.le hα hα₁ hαc5 hSW (Quad.move U (v + φ w₀)).U hUB0 yl hbox9
    (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n) ((g : ℂ) • A₀))
    (fun ρ z hz => ((HB' ρ z (inBc_deltaP hz.1)).1 ((g : ℂ) • A₀) hA.le).trans (hAc.trans (min_le_right _ _)))
  refine ⟨?_, norm_gaugeTerm_le _ _ yl (hS S) fun x => hq2 x⟩
  exact HG (walkSeq S n mw hmw hC) hSh hlev hn.le hα hα₁
    (hαc.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hSW
    (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => (Quad.move U (v + φ p.1)).U) (w₀, A₀) hP hUB0 yl hbox9
    (fun p => BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n) ((g : ℂ) • p.2)) hBf hg1 hg2

end WalkFamilies
end CoreLean
