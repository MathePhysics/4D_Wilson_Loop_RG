module

public import CoreLean.DetBound
public import CoreLean.LAConsFQLocal
public import CoreLean.LAConsTermQuad

@[expose] public section

/-! # The terms of a constituent are local

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair": the terms `f_{𝔠,Y₀}` are formed from
the pair and from `A` on `Y`. As for the cube terms of `𝐕_g` (`cube_term_local`): the function of the parameters of a lift
is holomorphic on the polydisc of the radius `e^κ` where `𝖪` is holomorphic at the fields (`consFQ_analyticAt_s`:
`paramField_rebase` at the constant family), and at two quadruples admissible on `Y(σ')` which agree there, with data
which agree at the rows in `Y(σ')`, the two functions agree on the polydisc (`consFQ_local`), so their terms agree
(`term_congr_on`; `consTQ_local`).
* `consFQ_analyticAt_s`, `consTQ_local`. -/

open scoped Classical Matrix.Norms.L2Operator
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

/-- **The function of a constituent is holomorphic in the parameters** (see the module documentation). -/
theorem consFQ_analyticAt_s {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C))
    (hσ' : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT))) (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U v))
    (A : Form1 N (nn (hS S) S.mT S.k n)) (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ) (p : centreSigma0 S n mw hmw' hC hmn C → ℂ)
    (hp : ∀ i, ‖p i‖ < Real.exp κp)
    (hK : AnalyticAt ℂ K (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A p)) :
    AnalyticAt ℂ (fun s => consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ' A s) p := by
  set Z := ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')
  have hc₁₂ : 0 ≤ c₁₂ := by
    have h2 := retainedTripleSetLayerNorm_nonneg (S := TT) Z (fun _ => 1) (fun _ => zero_le_one)
      (rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))
    exact (mul_nonneg (Real.exp_pos _).le h2).trans h𝔟
  have h0s : Real.exp (112 * κp) * retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z (0 : LBond (TT) → Mat)) ≤
      c₁₂ := by
    have h : retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z (0 : LBond (TT) → Mat)) ≤ 0 :=
      (retainedTripleSetLayerNorm_le (S := TT) _ _ _ le_rfl).2 fun c => by simp [rowsOf]
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (112 * κp)).le
    linarith only [h', hc₁₂]
  have hv0 : ∀ w : ℂ, LieCQuad G (v + (0 : ℂ →L[ℂ] _) w) := fun w => by simpa using hv
  have hs0 : ∀ (w : ℂ) μ ν x, (v + (0 : ℂ →L[ℂ] _) w).2.1 μ ν x = -(v + (0 : ℂ →L[ℂ] _) w).2.1 ν μ x :=
    fun w => by simpa using hs
  have hρp : ∀ c, ‖restrLift σ' p c‖ < Real.exp κp := fun c => hp _
  have hfam : ∀ 𝔞 : LBond (TT) → Mat, (∀ c, rowsOf Z 𝔞 c ∈ G.lieC) →
      Real.exp (112 * κp) * retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z 𝔞) ≤ c₁₂ →
      AnalyticAt ℂ (fun s : centreSigma0 S n mw hmw' hC hmn C → ℂ =>
        (paramField hG S.mM n (centreYc S n mw hmw' hC C) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') (restrLift σ' s)) (Quad.move U v) (rowsOf Z 𝔞)).val) p := by
    intro 𝔞 h𝔞 h𝔞s
    have H := WalkFamilies.paramField_rebase hG (hPF (centreYc S n mw hmw' hC C)) (finT σ') hσ' U v (0 : ℂ →L[ℂ] _) hv0 hs0
      (w₁ := 0) (by simpa using hadm) (restrLift σ' p) hρp (rowsOf Z 𝔞) h𝔞 h𝔞s
    have hin : AnalyticAt ℂ (fun s : centreSigma0 S n mw hmw' hC hmn C → ℂ =>
        (restrLift σ' s, (0 : ℂ), rowsOf Z 𝔞)) p :=
      ((restrLift σ').analyticAt p).prod (analyticAt_const.prod analyticAt_const)
    refine (AnalyticAt.comp_of_eq H hin rfl).congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, map_zero, add_zero]
  have h1 := hfam (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) (fun c => rowsProj_mem hG _ _) h𝔟
  have h0 := hfam 0 (fun _ => (G.lieCSubmodule hG).zero_mem) h0s
  exact AnalyticAt.comp_of_eq (g := K) hK (h1.sub h0) rfl

/-- **The terms of a constituent are local** (see the module documentation). -/
theorem consTQ_local {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (hσ' : ((finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U₁ U₂ : Config N (SequenceAverages.N0 (TT))) (v₁ v₂ : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hv₁ : LieCQuad G v₁) (hv₂ : LieCQuad G v₂) (hs₁ : ∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x)
    (hs₂ : ∀ μ ν x, v₂.2.1 μ ν x = -v₂.2.1 ν μ x)
    (hadm₁ : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U₁ v₁))
    (hadm₂ : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U₂ v₂))
    (hEq : (Quad.move U₁ v₁).EqOn (Quad.move U₂ v₂)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) : Set (Tor (ellT (TT).L (TT).mT))) ∩
        walkZone hD RW))
    (A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟₁ : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v₁) A₁)) ≤ c₁₂)
    (h𝔟₂ : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v₂) A₂)) ≤ c₁₂)
    (hrow : rowP (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)))
        ((centreYc S n mw hmw' hC C) ∪ ⋃ c ∈ (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v₁) A₁)) =
      rowP (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)))
        ((centreYc S n mw hmw' hC C) ∪ ⋃ c ∈ (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v₂) A₂)))
    (hκ : 0 < κp) (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hK : ∀ H H' : Form1 N (SequenceAverages.N0 (TT)), formP (centreYc S n mw hmw' hC C) H = formP (centreYc S n mw hmw' hC C) H' → K H = K H')
    (hKan₁ : ∀ p : centreSigma0 S n mw hmw' hC hmn C → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ K (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) cset bset rM g (Quad.move U₁ v₁) A₁ p))
    (hKan₂ : ∀ p : centreSigma0 S n mw hmw' hC hmn C → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      AnalyticAt ℂ K (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) cset bset rM g (Quad.move U₂ v₂) A₂ p)) :
    consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U₁ v₁) K σ A₁ =
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U₂ v₂) K σ A₂ := by
  unfold consTQ cubeTQ liftT
  by_cases hcnd : σ ⊆ centreSigma0 S n mw hmw' hC hmn C ∧ ∀ c ∈ (liftF (centreSigma0 S n mw hmw' hC hmn C) σ),
      c.val ∈ reachCells (S := TT) S.mM n (C : Set (Tor (ellT (TT).L (TT).mT))) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) : Set (Tor (ellT (TT).L (TT).mT)))
  · rw [if_pos hcnd, if_pos hcnd]
    exact term_congr_on _ _ (Real.one_lt_exp_iff.2 hκ)
      (fun p hp => consFQ_analyticAt_s S n mw hmw' hC hD hG hPF hmn C (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) hσ' cset bset rM g U₁ v₁ hv₁ hs₁ hadm₁
        A₁ h𝔟₁ K p hp (hKan₁ p hp))
      (fun p hp => consFQ_analyticAt_s S n mw hmw' hC hD hG hPF hmn C (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) hσ' cset bset rM g U₂ v₂ hv₂ hs₂ hadm₂
        A₂ h𝔟₂ K p hp (hKan₂ p hp))
      (fun p hp _ => consFQ_local S n mw hmw' hC hD hG hPF hmn C (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) hσ' cset bset rM g U₁ U₂ v₁ v₂ hv₁ hv₂ hs₁
        hs₂ hadm₁ hadm₂ hEq A₁ A₂ h𝔟₁ h𝔟₂ hrow p hp K hK)
  · rw [if_neg hcnd, if_neg hcnd]

end RetainedUnit
end CoreLean
