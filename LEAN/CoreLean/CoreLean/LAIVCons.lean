module

public import CoreLean.LAIVTerm
public import CoreLean.LAIII39

@[expose] public section

/-! # `prop:localised-action`(iv): the continuity of one term of a constituent

BALABAN_CORE.tex, proof of `prop:localised-action`(iv): "The other terms are the terms `f_{𝔠,Y₀}` of
`eq:constituent-expansion` […]; each is an integral over `[0, 1]^σ` of a derivative of `f_𝔠(s) = 𝖪_𝔠` at the field
`𝓗°(q; s; a)` […] it suffices to show that `f_𝔠(s)` is continuous in `h` at every `s` of this polydisc. The field
`𝓗°(q; s; a)` depends on `h` through `𝔟(q; a)` only, which is a holomorphic function of `ga` at the fixed quadruple
[…]; so it is continuous in `h`."

`consTQ_continuousAt`: a family of numbers `g(p)` and of functions `𝖪_p` on a topological space of parameters, at a
fixed quadruple `Quad.move U v`, `A`, and `σ ⊂ σ₀`, with the hypotheses of `consTQ_bound_loc` without the bound at every
parameter `p` of an open set `O ∋ p₀` (the data `𝔟(p) = 𝔟(q; g(p)A)` small on `Z(σ)`, and `𝖪_p` holomorphic at the
differences of the fields of `σ` on the polydisc of the radius `e^{κ₁}`, `ConsGoodAt`), with `p ↦ 𝔟(p)|_{Z(σ)}`
continuous on `O`, and with `(p, H) ↦ 𝖪_p(H)` continuous at the points `(p, 𝓗°(p; t))`: the term `consTQ(σ)` is
continuous at `p₀`. The function of the parameters of the lift, `s ↦ 𝖪_p(𝓗°(p; s|_σ))`, is holomorphic on the
polydisc for `p ∈ O` (as in `consTQ_bound_loc`), and it is jointly continuous in `(p, s)`: the field is a holomorphic
function of `(s, 𝔟)` (`paramField_joint_analyticAt`) composed with the continuous `p ↦ 𝔟(p)`. So
`term_continuousAt_of_joint` applies. The bound which the dominated convergence of the core needs is local, from the
joint continuity and the compactness of a closed polydisc (`term_continuousAt_of_joint`), in the place of the bounds
`eq:constituent-direct`, `eq:constituent-action`, `eq:constituent-cube` uniform in `h`.
* `consTQ_continuousAt`. -/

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

/-- **The continuity of one term of a constituent in a parameter** (see the module documentation). -/
theorem consTQ_continuousAt {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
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
    {P : Type*} [TopologicalSpace P] (gf : P → ℝ) (Kf : P → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    {O : Set P} (hO : IsOpen O) {p₀ : P} (hp₀ : p₀ ∈ O)
    (h𝔟 : ∀ p ∈ O, ∀ c, rowsQ S n mw hmw' hC hG cset bset rM (gf p) (Quad.move U v) A c ∈ G.lieC)
    (h𝔟s : ∀ p ∈ O, Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
      (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM (gf p) (Quad.move U v) A)) ≤ c₁₂)
    (hrow : ContinuousOn (fun p => rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
      (rowsQ S n mw hmw' hC hG cset bset rM (gf p) (Quad.move U v) A)) O)
    (hgood : ∀ p ∈ O, ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM (gf p) (Quad.move U v) A
      κ₁ C (Kf p) σ)
    (hKc : ∀ p ∈ O, ∀ t : σ → ℂ, (∀ c, ‖t c‖ < Real.exp κ₁) →
      ContinuousAt (fun x : P × Form1 N (SequenceAverages.N0 (TT)) => Kf x.1 x.2)
        (p, (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
            (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
              (rowsQ S n mw hmw' hC hG cset bset rM (gf p) (Quad.move U v) A))).val -
          (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
            (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val)) :
    ContinuousAt (fun p => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM (gf p)
      (Quad.move U v) (Kf p) σ A) p₀ := by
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
  -- the term of the lift, with the hypotheses read at `finT σ' = σ`
  have hterm : ContinuousAt (fun p => term l σ' (consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset
      rM (gf p) (Quad.move U v) (Kf p) σ' A) 0) p₀ := by
    have e : finT σ' = σ := GridMaps.finT_liftF (T := TT) hσ
    revert h𝔟s hrow hgood hKc hadm hσPC
    rw [← e]
    intro hadm h𝔟s hrow hgood hKc hσPC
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
    refine term_continuousAt_of_joint l σ' hR1 hO hp₀ (fun p hp s hs => ?_) (fun x hx => ?_)
      (s₀ := 0) fun i => by rw [Pi.zero_apply, norm_zero]; exact zero_le_one
    · -- the holomorphy in the parameters, as in `consTQ_bound_loc`
      obtain ⟨CS, hK, hKan⟩ := hgood p hp
      have hr1 := hball s hs
      have hfun : consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM (gf p) (Quad.move U v)
          (Kf p) σ' A = fun s => Kf p
            (formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
                (extendParam (finT σ') (restrLift σ' s)) (Quad.move U v)
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
                  (rowsQ S n mw hmw' hC hG cset bset rM (gf p) (Quad.move U v) A))).val -
              formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
                (extendParam (finT σ') (restrLift σ' s)) (Quad.move U v)
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) 0)).val) := by
        funext s
        unfold consFQ fieldQ
        rw [← formP_sub, hK]
      rw [hfun]
      have hhan := AnalyticAt.comp_of_eq (hKan _ hr1)
        ((field_analyticAt hG hPF (finT σ') hσPC U v hv hskew hadm _ (h𝔟 p hp) (h𝔟s p hp) CS _ hr1).sub
          (field_analyticAt hG hPF (finT σ') hσPC U v hv hskew hadm 0 h0 h0s CS _ hr1)) rfl
      exact hhan.comp ((restrLift σ').analyticAt s)
    · -- the joint continuity in `(p, s)`
      obtain ⟨hxO, hxs⟩ := hx
      have hr1 := hball x.2 hxs
      have hpf := fun (𝔟 : LBond (TT) → Mat) (h𝔟' : ∀ c, 𝔟 c ∈ G.lieC) h𝔟s' =>
        (paramField_joint_analyticAt hG hPF (finT σ') hσPC U v hv hskew hadm (restrLift σ' x.2) hr1
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) 𝔟) (fun c => h𝔟' c.val) h𝔟s').continuousAt
      have hrx : ContinuousAt (fun y : P × (σ₀ → ℂ) => rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C)
          (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM (gf y.1) (Quad.move U v) A)) x :=
        (hrow.continuousAt (hO.mem_nhds hxO)).comp continuous_fst.continuousAt
      have hrl : ContinuousAt (fun y : P × (σ₀ → ℂ) => restrLift σ' y.2) x :=
        ((restrLift σ').continuous.comp continuous_snd).continuousAt
      have h1 := ContinuousAt.comp_of_eq (hpf _ (h𝔟 x.1 hxO) (h𝔟s x.1 hxO)) (hrl.prodMk hrx) rfl
      have h2 := ContinuousAt.comp_of_eq (hpf 0 h0 h0s) (hrl.prodMk continuousAt_const) rfl
      have h3 := ContinuousAt.comp_of_eq (hKc x.1 hxO _ hr1) (continuous_fst.continuousAt.prodMk (h1.sub h2)) rfl
      exact h3.continuousWithinAt
  by_cases hσP : σ ⊆ σ₀ ∧ ∀ c ∈ σ', c.val ∈ reachCells (S := TT) S.mM n
      (C : Set (Tor (ellT (TT).L (TT).mT))) (finT σ' : Set (Tor (ellT (TT).L (TT).mT)))
  · have e : (fun p => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM (gf p)
        (Quad.move U v) (Kf p) σ A) = fun p => term l σ' (consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C
          cset bset rM (gf p) (Quad.move U v) (Kf p) σ' A) 0 := funext fun p => by
      unfold consTQ cubeTQ liftT
      rw [if_pos hσP]
    rw [e]
    exact hterm
  · have e : (fun p => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM (gf p)
        (Quad.move U v) (Kf p) σ A) = fun _ => 0 := funext fun p => by
      unfold consTQ cubeTQ liftT
      rw [if_neg hσP]
    rw [e]
    exact continuousAt_const

end RetainedUnit
end CoreLean
