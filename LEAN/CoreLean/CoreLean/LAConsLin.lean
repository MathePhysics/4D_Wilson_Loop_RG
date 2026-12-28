module

public import CoreLean.GridU17
public import CoreLean.LAIII39
public import CoreLean.ParamTermLin

@[expose] public section

/-! # The terms of the constituents are linear in the functions of the constituents

BALABAN_CORE.tex, proof of `thm:collected-step`: the linearity of the potentials in the families of old terms. A linear
relation between finitely many functions `𝖪_i` of the field, each holomorphic at the fields of the parameters on the
polydisc of the radius `e^{κ₁}` (`ConsGoodAt`), which holds at these fields holds for the terms `f_{𝔠,Y₀}`:
`consTQ_linRel` (`term_linRel`). -/

open scoped Classical Matrix.Norms.L2Operator
open Set Filter Topology Metric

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

/-- **A linear relation between the functions of a constituent holds for its terms** (see the module documentation). -/
theorem consTQ_linRel {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) (hκ₁ : 0 < κ₁) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (σ : Finset (Tor (ellT (TT).L (TT).mT))) (hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) σ) (Quad.move U v))
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
      (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    {ι : Type} (s : Finset ι) (c : ι → ℂ) (K : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hgood : ∀ i ∈ s, ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) A
      κ₁ C (K i) σ)
    (hrel : ∀ t : σ → ℂ, (∀ c, ‖t c‖ < Real.exp κ₁) → ∑ i ∈ s, c i * K i
        ((paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
            (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
          (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
            (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val) = 0) :
    ∑ i ∈ s, c i * consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g
      (Quad.move U v) (K i) σ A = 0 := by
  set σ₀ := centreSigma0 S n mw hmw' hC hmn C with hσ₀d
  set σ' := liftF σ₀ σ with hσ'd
  set l := (Finset.univ : Finset σ₀).toList with hld
  have hσPC : ((σ : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := fun c hc => by
    have h := hσ hc
    rw [hσ₀d, centreSigma0, Finset.mem_filter, Set.Finite.mem_toFinset] at h
    exact ⟨h.1, h.2⟩
  have h0 : ∀ c : LBond (TT), (0 : LBond (TT) → Mat) c ∈ G.lieC := fun _ =>
    (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  have hR1 : 1 < Real.exp κ₁ := Real.one_lt_exp_iff.2 hκ₁
  have hterm : ∑ i ∈ s, c i * term l σ' (consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset
      rM g (Quad.move U v) (K i) σ' A) 0 = 0 := by
    have e : finT σ' = σ := GridMaps.finT_liftF (T := TT) hσ
    revert h𝔟s hgood hrel hadm hσPC
    rw [← e]
    intro hadm h𝔟s hgood hrel hσPC
    have h0s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
        (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat)) ≤ c₁₂ := by
      have hn : retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat)) ≤ 0 :=
        (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
          show _ * ‖(0 : LBond (TT) → Mat) c.val‖ ≤ 0
          rw [Pi.zero_apply, norm_zero, mul_zero]
      exact (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans (by rw [mul_zero]; exact hc₁₂)
    have hball : ∀ s ∈ ball (0 : σ₀ → ℂ) (Real.exp κ₁), ∀ c, ‖restrLift σ' s c‖ < Real.exp κ₁ := fun s hs c => by
      rw [restrLift_apply]
      exact (pi_norm_lt_iff (Real.exp_pos _)).1 (mem_ball_zero_iff.1 hs) _
    refine term_linRel s c l σ' hR1 _ (fun i hi p hp => ?_) fun p hp => ?_
    · have hs : p ∈ ball (0 : σ₀ → ℂ) (Real.exp κ₁) := mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 hp)
      obtain ⟨CS, hK, hKan⟩ := hgood i hi
      have hr1 := hball p hs
      have hfun : consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v)
          (K i) σ' A = fun s => K i
            (formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
                (extendParam (finT σ') (restrLift σ' s)) (Quad.move U v)
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
                  (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
              formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
                (extendParam (finT σ') (restrLift σ' s)) (Quad.move U v)
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) 0)).val) := by
        funext s
        unfold consFQ fieldQ
        rw [← formP_sub, hK]
      rw [hfun]
      have hhan := AnalyticAt.comp_of_eq (hKan _ hr1)
        ((field_analyticAt hG hPF (finT σ') hσPC U v hv hskew hadm _ (h𝔟) (h𝔟s) CS _ hr1).sub
          (field_analyticAt hG hPF (finT σ') hσPC U v hv hskew hadm 0 h0 h0s CS _ hr1)) rfl
      exact hhan.comp ((restrLift σ').analyticAt p)
    · exact hrel _ (hball p (mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 hp)))
  by_cases hσP : σ ⊆ σ₀ ∧ ∀ c ∈ σ', c.val ∈ reachCells (S := TT) S.mM n
      (C : Set (Tor (ellT (TT).L (TT).mT))) (finT σ' : Set (Tor (ellT (TT).L (TT).mT)))
  · refine (Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_).trans hterm
    unfold consTQ cubeTQ liftT
    rw [if_pos hσP]
  · refine Finset.sum_eq_zero fun i _ => ?_
    unfold consTQ cubeTQ liftT
    rw [if_neg hσP, mul_zero]

end RetainedUnit
end CoreLean

end
