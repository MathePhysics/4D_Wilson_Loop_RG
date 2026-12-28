module

public import CoreLean.LAConsTermLocal
public import CoreLean.LAConsZero

@[expose] public section

/-! # `prop:localised-action`(v): the terms of a constituent vanish where the rows vanish

BALABAN_CORE.tex, proof of `prop:localised-action`, the argument after `eq:constituent-expansion`: the term `f_{𝔠,Y₀}`
"vanishes unless `Y₀` meets `Λ`: otherwise [...] `𝔟` vanishes at the bonds of `Y₀`, the field vanishes on the centre by
the locality, and `𝖪_𝔠 = 0`". Here: if the rows of the data vanish at the rows of the region `Y(σ')` of a lift `σ'` of
`σ`, then by `prop:parameter-field`(iv) (the locality, at the data and at `0`) the two fields of `fieldQ` agree on
`Y(σ')`, so `fieldQ` vanishes on the centre; the function `𝖪` reads the centre and vanishes at `0`, so `consFQ`
vanishes on the polydisc, and the term is that of the zero function (`term_congr_on`, `term_zero`).
* `consTQ_eq_zero_of_rows`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open Classical in
/-- **A term of a constituent vanishes when the rows of the data vanish on its region** (see the module
documentation). -/
theorem consTQ_eq_zero_of_rows {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ} (hG : G.LieInput)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT)))
    (hσ' : ((finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) : Finset (Tor (ellT (TT).L (TT).mT))) :
      Set (Tor (ellT (TT).L (TT).mT))) ⊆ paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C)
        (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U v))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C)
        (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (hfar : ∀ c, c.val.1.2.1 ∈ (centreYc S n mw hmw' hC C ∪ ⋃ c ∈ (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) :
        Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) →
      rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c = 0)
    (hκ : 0 < κp) (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hK : ∀ H H' : Form1 N (SequenceAverages.N0 (TT)), formP (centreYc S n mw hmw' hC C) H =
      formP (centreYc S n mw hmw' hC C) H' → K H = K H')
    (hKan : ∀ p : centreSigma0 S n mw hmw' hC hmn C → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ K (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C
        (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) cset bset rM g (Quad.move U v) A p))
    (hK0 : K 0 = 0) :
    consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ A = 0 := by
  unfold consTQ cubeTQ liftT
  by_cases hcnd : σ ⊆ centreSigma0 S n mw hmw' hC hmn C ∧ ∀ c ∈ (liftF (centreSigma0 S n mw hmw' hC hmn C) σ),
      c.val ∈ reachCells (S := TT) S.mM n (C : Set (Tor (ellT (TT).L (TT).mT)))
        (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) : Set (Tor (ellT (TT).L (TT).mT)))
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcnd)]
    set σ' := liftF (centreSigma0 S n mw hmw' hC hmn C) σ with hσd
    set C' : Set (Tor (ellT (TT).L (TT).mT)) := centreYc S n mw hmw' hC C ∪
      ⋃ c ∈ (finT σ' : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c with hCd
    -- the function of the parameters vanishes on the polydisc
    have hzero : ∀ p : centreSigma0 S n mw hmw' hC hmn C → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ' A p = 0 := by
      intro p hp
      have hYC : YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))) =
          (TT).ef ⁻¹' C' := rfl
      have ht : ∀ c, ‖restrLift σ' p c‖ < Real.exp κp := fun c => hp _
      obtain ⟨-, -, -, hiv, -⟩ := hPF (centreYc S n mw hmw' hC C) (finT σ') hσ' U (restrLift σ' p) v hv hs hadm ht
      have hsplit : SplitBy (hD := hD) (RW := RW)
          (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
          ((TT).ef ⁻¹' C') := fun q _ r _ hq => Or.inl (hYC ▸ hq)
      have h0L : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat) c ∈
          G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
      have hc₁₂ : 0 ≤ c₁₂ := by
        have h2 := retainedTripleSetLayerNorm_nonneg (S := TT) (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (fun _ => 1) (fun _ => zero_le_one)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))
        exact (mul_nonneg (Real.exp_pos _).le h2).trans h𝔟
      have h0s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat)) ≤
          c₁₂ := by
        have h : retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1)
            (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat)) ≤ 0 :=
          (retainedTripleSetLayerNorm_le (S := TT) _ _ _ le_rfl).2 fun c => by simp [rowsOf]
        have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (112 * κp)).le
        linarith only [h', hc₁₂]
      have hrow : rowP (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) C'
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) =
          rowP (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) C'
            (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat)) := by
        funext c
        unfold rowP
        split_ifs with h
        · rw [hfar c h]
          simp [rowsOf]
        · rfl
      have hEq : (Quad.move U v).EqOn (Quad.move U v)
          (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ' : Set (Tor (ellT (TT).L (TT).mT)))) :=
        ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
      have e𝔟 := hiv C' U (restrLift σ' p) v hv hs hadm ht hsplit hEq (fun _ _ _ => rfl)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat))
        (fun c => rowsProj_mem hG _ _) h0L h𝔟 h0s hrow
      unfold consFQ
      rw [← hK0]
      refine hK _ _ (funext fun μ => funext fun x => ?_)
      have h1 := congrFun (congrFun e𝔟 μ) x
      by_cases hx : (TT).ef x ∈ centreYc S n mw hmw' hC C
      · have hxC : (TT).ef x ∈ C' := Or.inl hx
        simp only [formP, hxC, ↓reduceIte] at h1
        simp only [formP, hx, ↓reduceIte, fieldQ, Pi.sub_apply, Pi.zero_apply]
        rw [h1, sub_self]
      · simp only [formP, hx, ↓reduceIte]
    refine (term_congr_on _ _ (Real.one_lt_exp_iff.2 hκ)
      (fun p hp => consFQ_analyticAt_s S n mw hmw' hC hD hG hPF hmn C σ' hσ' cset bset rM g U v hv hs hadm
        A h𝔟 K p hp (hKan p hp))
      (fun p _ => analyticAt_const) (fun p hp _ => hzero p hp)).trans (term_zero _ _ _)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcnd)]

end RetainedUnit
end CoreLean
