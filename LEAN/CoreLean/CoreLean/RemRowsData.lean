module

public import CoreLean.RemRowsQuad
public import CoreLean.RemRowsZ

@[expose] public section

/-! # The data on the rows of `Z(σ)` at an admissible quadruple

The proof of `lem:remainder-local`(ii): the field with parameters at a quadruple admissible on `Y(σ)` reads the data
`𝔟 = PΛB'(gA)` on the rows of `Z(σ)`. At a row of the layer `n` the datum is `P(a_c^{-1}B'(b))`; at the central bond
`b = b₀(c₀)` of a bond of `c'` the row is the layer bond of `b₀(c₀)` (`lbc_eq_of_row`), which starts in `Z(σ)`, so that
`row_Bprime_quad` gives the bound and the holomorphy of `B'(b)`; at the other bonds `B'(b) = B̃(b)` on `𝖻'^*` and `0`
elsewhere. Hence (`rows_quad_data`):
* the layer norm of `𝔟` on `Z(σ)` is at most `‖P‖((1 + K)‖gA‖ + 2L³C_ul((1 + K)‖gA‖)²)` for `(1 + K)‖gA‖ ≤ a₇`;
* `(w, A) ↦ 𝔟` at the quadruples `Quad.move U (v + φw)` is holomorphic at `(0, A₀)` for `(1 + K)‖gA₀‖ < a₇`.
* `rows_quad_data`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

/-- **The data on the rows of `Z(σ)` at an admissible quadruple**: their layer norm and their holomorphy. -/
theorem rows_quad_data {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ {m : ℕ} {Yc σ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
        (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      Admissible hD RW 𝔔 (YSigma (S := walkSeq S n mw hmw hC) m n Yc σ) (Quad.move U v) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → ∀ (hG : G.LieInput) (g : ℝ),
      (∀ A : Form1 N (nn (hS S) S.mT S.k n), (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM →
        retainedTripleSetLayerNorm (ZSigma (S := walkSeq S n mw hmw hC) hD m n Yc σ) (fun _ => 1)
          (rowsOf (ZSigma (S := walkSeq S n mw hmw hC) hD m n Yc σ) (rowsAll (S := oldSeq S n)
            (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n
              (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) ((g : ℂ) • A)))))) ≤
        ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
          ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖) ^ 2))) ∧
      (∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (A₀ : Form1 N (nn (hS S) S.mT S.k n)),
        (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖ < a7 (hS S) rM →
        AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
          rowsOf (ZSigma (S := walkSeq S n mw hmw hC) hD m n Yc σ) (rowsAll (S := oldSeq S n)
            (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n
              (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n) ((g : ℂ) • p.2))))))
          (0, A₀)) := by
  obtain ⟨c, Cb, hc, hCb, hRB⟩ := row_Bprime_quad G hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 m Yc σ U v hadm cset bset hcO hG g
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hK0 : 0 ≤ 2 * Lr (hS S) ^ 3 * Cb := by positivity
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  set Z := ZSigma (S := walkSeq S n mw hmw hC) hD m n Yc σ with hZd
  -- the central bonds of the rows of `Z`
  have hcen : ∀ (cv : LBond (oldSeq S n)), cv.val.2.1 ∈ Z → cv.scale = n →
      (cv.val.2.2, crd S n cv.val.2.1) ∈ cb (hS S) S.mT S.k n '' (cset : Set (Fin 4 × CoarseL (hS S) S.mT S.k n)) →
      ∃ c₀ ∈ cset, ∃ hc₀ : c₀ ∈ cset, cb (hS S) S.mT S.k n c₀ = (cv.val.2.2, crd S n cv.val.2.1) ∧
        (lbc hn ⟨c₀, hcO c₀ hc₀⟩).val.2.1 ∈ Z := by
    intro cv hcv hsc hz
    obtain ⟨c₀, hc₀, e⟩ := hz
    have hc₀' : c₀ ∈ cset := Finset.mem_coe.1 hc₀
    refine ⟨c₀, hc₀', hc₀', e, ?_⟩
    rw [lbc_eq_of_row hn ⟨c₀, hcO c₀ hc₀'⟩ cv hsc e]
    exact hcv
  refine ⟨fun A hA => ?_, @fun W _ _ φ A₀ hA₀ => ?_⟩
  · -- the layer norm
    have hM0 : 0 ≤ (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖) ^ 2) := by positivity
    refine rowsZ_layerNorm_le hG S n Z _ hM0 fun cv hcv hsc => ?_
    by_cases hz : (cv.val.2.2, crd S n cv.val.2.1) ∈
        cb (hS S) S.mT S.k n '' (cset : Set (Fin 4 × CoarseL (hS S) S.mT S.k n))
    · obtain ⟨c₀, -, hc₀, e, hZ⟩ := hcen cv hcv hsc hz
      have H := ((hRB S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 𝔔 h𝔔 U v hadm cset bset hcO c₀ hc₀ hZ).1
        ((g : ℂ) • A)).2 hA
      rw [e] at H
      exact H
    · have h1 := norm_BprimeW_not_central_le cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n)
        ((g : ℂ) • A) hz
      have h2 : ‖(g : ℂ) • A‖ ≤ (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ := by
        have := norm_nonneg ((g : ℂ) • A)
        nlinarith only [this, hK0]
      have h3 : 0 ≤ 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖) ^ 2) := by
        positivity
      linarith only [h1, h2, h3]
  · -- the holomorphy, first at `0` for the shifted family
    set φ' : W × Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] _ := φ.comp (ContinuousLinearMap.fst ℂ W _) with hφ'
    set Bf : W × Form1 N (nn (hS S) S.mT S.k n) → Form1 N (nn (hS S) S.mT S.k n) :=
      fun p => (g : ℂ) • (p.2 + A₀) with hBfd
    have hBf : AnalyticAt ℂ Bf 0 := by
      have h1 : AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => p.2 + A₀) 0 :=
        analyticAt_snd.add analyticAt_const
      have hL := ((g : ℂ) • ContinuousLinearMap.id ℂ (Form1 N (nn (hS S) S.mT S.k n))).analyticAt
        ((0 : W × Form1 N (nn (hS S) S.mT S.k n)).2 + A₀)
      exact hL.comp_of_eq h1 rfl
    have hBf0 : Bf 0 = (g : ℂ) • A₀ := by simp [hBfd]
    have hrow : ∀ cv : LBond (oldSeq S n), cv.val.2.1 ∈ Z → cv.scale = n →
        AnalyticAt ℂ (fun p => BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ' p)).U n) (Bf p)
          cv.val.2.2 (crd S n cv.val.2.1)) 0 := by
      intro cv hcv hsc
      by_cases hz : (cv.val.2.2, crd S n cv.val.2.1) ∈
          cb (hS S) S.mT S.k n '' (cset : Set (Fin 4 × CoarseL (hS S) S.mT S.k n))
      · obtain ⟨c₀, -, hc₀, e, hZ⟩ := hcen cv hcv hsc hz
        have H := (hRB S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 𝔔 h𝔔 U v hadm cset bset hcO c₀ hc₀ hZ).2 φ' Bf
          hBf (by rw [hBf0]; exact hA₀)
        rw [e] at H
        exact H
      · have e : (fun p => BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ' p)).U n) (Bf p)
            cv.val.2.2 (crd S n cv.val.2.1)) = fun p => restrictStarW cset bset (Bf p) cv.val.2.2 (crd S n cv.val.2.1) :=
          funext fun p => BprimeW_apply_not_central cset bset rM _ (Bf p) hz
        rw [e]
        have hc : AnalyticAt ℂ (fun p => Bf p cv.val.2.2 (crd S n cv.val.2.1)) 0 :=
          analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hBf cv.val.2.2) (crd S n cv.val.2.1)
        classical
        unfold restrictStarW
        split_ifs
        · exact hc
        · exact analyticAt_const
    have hsh : AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
        rowsOf Z (rowsAll (S := oldSeq S n) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
          (constraintRowL S n (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ' p)).U n) (Bf p))))))
        0 := by
      refine analyticAt_pi_iff.2 fun cr => ?_
      have hP := ((G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)).analyticAt
      refine AnalyticAt.comp_of_eq (g := (G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG))
        (f := fun p => constraintRowL S n (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ' p)).U n)
          (Bf p)) ⟨cr.val, Set.mem_univ _, Set.mem_univ _⟩) (hP _) ?_ rfl
      have e : (fun p => constraintRowL S n (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ' p)).U n)
          (Bf p)) ⟨cr.val, Set.mem_univ _, Set.mem_univ _⟩) = fun p => if cr.val.scale = n then
            (((cr.val.ac : ℝ) : ℂ))⁻¹ • BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ' p)).U n) (Bf p)
              cr.val.val.2.2 (crd S n cr.val.val.2.1) else 0 :=
        funext fun p => constraintRowL_apply S n _ _
      rw [e]
      split_ifs with hsc
      · have hL := ((((cr.val.ac : ℝ) : ℂ))⁻¹ • ContinuousLinearMap.id ℂ (Matrix (Fin N) (Fin N) ℂ)).analyticAt
          (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ' 0)).U n) (Bf 0)
            cr.val.val.2.2 (crd S n cr.val.val.2.1))
        exact hL.comp_of_eq (hrow cr.val cr.prop hsc) rfl
      · exact analyticAt_const
    -- the shift to `(0, A₀)`
    have hT : AnalyticAt ℂ (fun q : W × Form1 N (nn (hS S) S.mT S.k n) => q - (0, A₀)) (0, A₀) :=
      analyticAt_id.sub analyticAt_const
    have hc := AnalyticAt.comp_of_eq hsh hT (by simp)
    refine hc.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, hφ', hBfd, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst',
      Prod.fst_sub, Prod.snd_sub, sub_zero, sub_add_cancel]

end WalkFamilies
end CoreLean
