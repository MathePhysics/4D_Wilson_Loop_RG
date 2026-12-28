module

public import CoreLean.LAConsTermRows
public import CoreLean.LAField
public import CoreLean.RemCubeSigma

@[expose] public section

/-! # The terms of the constituents along a linear family of quadruples

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the terms `f_{𝔠,Y₀}` of the constituents
(`consTQ`) at the quadruples `Quad.move U (v + φw)` and at the function `A`, with a function `F(w, A; 𝓗)` of the
constituent which may depend on the parameter, are holomorphic in `(w, A)` (`cons_term_rows` at the lift of the cells to
`σ₀(𝔠)`, the parameter cubes of the centre, `centreSigma0_coe`, read through `restrLift`).
* `consTQ_family_analyticAt`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge SFBounds BlockFormDirichlet PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing Transports

/-- **The terms of the constituents along a linear family** (see the module documentation). -/
theorem consTQ_family_analyticAt {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (hG : G.LieInput) {ccube cE γ β : ℝ} {RX : ℕ},
      (∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c 9 q) →
      IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) →
      ∀ (hmn : S.mM + n ≤ (walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) (C : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        {κp B δ θ : ℝ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
        {KH : IH → Quad (walkSeq S n mw hmw hC) N →
          (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {ω0 : I0 → RWalk hD RW}
        {K0 : I0 → Quad (walkSeq S n mw hmw hC) N →
          (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {ωT : IT → RWalk hD RW}
        {KT : IT → Quad (walkSeq S n mw hmw hC) N →
          (Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
            Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {c₁₂ C₁₉ a₃ a₅ : ℝ},
      PFConclusions hG S.mM n (centreYc S n mw hmw hC C) κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ → 0 < κp →
      ∀ (σ : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
      (∀ w, LieCQuad G (v + φ w)) → (∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → ∀ (g : ℝ) {r₁ : ℝ},
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
          ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁) ^ 2))) ≤ c₁₂ →
      ∀ (O' : Set (W × Form1 N (nn (hS S) S.mT S.k n))), IsOpen O' →
      ∀ (F : W × Form1 N (nn (hS S) S.mT S.k n) → Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → ℂ),
      (∀ p : W × Form1 N (nn (hS S) S.mT S.k n), WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := walkSeq S n mw hmw hC) S.mM n (centreYc S n mw hmw hC C) (finT (liftF (centreSigma0 S n mw hmw hC hmn C) σ))) (Quad.move U (v + φ p.1)) → ‖(g : ℂ) • p.2‖ < r₁ → p ∈ O' →
        ∀ t : (finT (liftF (centreSigma0 S n mw hmw hC hmn C) σ)) → ℂ, (∀ c, ‖t c‖ < Real.exp κp) →
        AnalyticAt ℂ (fun q : (W × Form1 N (nn (hS S) S.mT S.k n)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) => F q.1 q.2)
          (p, (paramField hG S.mM n (centreYc S n mw hmw hC C) (finT (liftF (centreSigma0 S n mw hmw hC hmn C) σ)) ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (finT (liftF (centreSigma0 S n mw hmw hC hmn C) σ)) t) (Quad.move U (v + φ p.1))
            (rowsOf (ZSigma (S := walkSeq S n mw hmw hC) hD S.mM n (centreYc S n mw hmw hC C) (finT (liftF (centreSigma0 S n mw hmw hC hmn C) σ))) (rowsAll (S := oldSeq S n)
              (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n
                (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n) ((g : ℂ) • p.2))))))).val -
            (paramField hG S.mM n (centreYc S n mw hmw hC C) (finT (liftF (centreSigma0 S n mw hmw hC hmn C) σ)) ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (finT (liftF (centreSigma0 S n mw hmw hC hmn C) σ)) t) (Quad.move U (v + φ p.1)) 0).val)) →
      ∀ (w₀ : W) (A₀ : Form1 N (nn (hS S) S.mT S.k n)),
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := walkSeq S n mw hmw hC) S.mM n (centreYc S n mw hmw hC C) (finT (liftF (centreSigma0 S n mw hmw hC hmn C) σ))) (Quad.move U (v + φ w₀)) →
      ‖(g : ℂ) • A₀‖ < r₁ → (w₀, A₀) ∈ O' →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
        consTQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U (v + φ p.1))
          (F p) σ p.2) (w₀, A₀) := by
  obtain ⟨c, Cb, hc, hCb, hCTR⟩ := WalkFamilies.cons_term_rows G hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW hG ccube cE γ β RX h𝔔 hloc hmn C κp B δ θ IH I0 IT
    ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκ σ U v W _ _ _ φ hφ hφs cset bset hcO g r₁ hr₁a hr₁s O' hO' F hF w₀ A₀ hw₀ hA₀ hO'₀
  set σ' := liftF (centreSigma0 S n mw hmw hC hmn C) σ with hσ'
  have hσP : ((finT σ' : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
      paramCubes (S := walkSeq S n mw hmw hC) S.mM n (centreYc S n mw hmw hC C) := by
    rw [← centreSigma0_coe S n mw hmw hC hmn C]
    exact Finset.coe_subset.2 (finT_sub σ')
  have hρ : ∀ s : centreSigma0 S n mw hmw hC hmn C → ℂ, (∀ i, ‖s i‖ < Real.exp κp) →
      ∀ c, ‖restrLift σ' s c‖ < Real.exp κp := fun s hs c => hs _
  have H := hCTR S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 hG h𝔔 hloc hPF hκ (finT σ') hσP U v φ hφ hφs cset bset
    hcO g hr₁a hr₁s (restrLift σ') hρ O' hO' F hF (Finset.univ : Finset (centreSigma0 S n mw hmw hC hmn C)).toList σ' w₀ A₀
    hw₀ hA₀ hO'₀
  unfold consTQ cubeTQ liftT
  by_cases hcnd : σ ⊆ centreSigma0 S n mw hmw hC hmn C ∧ ∀ c ∈ liftF (centreSigma0 S n mw hmw hC hmn C) σ,
      c.val ∈ reachCells (S := walkSeq S n mw hmw hC) S.mM n (C : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (finT (liftF (centreSigma0 S n mw hmw hC hmn C) σ) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
  · refine H.congr (Filter.Eventually.of_forall fun p => ?_)
    show _ = ite _ _ _
    rw [if_pos hcnd]
    rfl
  · refine (analyticAt_const (v := (0 : ℂ))).congr (Filter.Eventually.of_forall fun p => ?_)
    show _ = ite _ _ _
    rw [if_neg hcnd]

end RetainedUnit
end CoreLean
