module

public import CoreLean.WilsonLoop.Core.StepSystems
public import CoreLean.WilsonLoop.Core.ReadOuter
public import CoreLean.WilsonLoop.Core.TailData

@[expose] public section

/-!
# The hypotheses on the inner integral hold near a representative

Core, the proof of `thm:step-density` ("The domains and part (iii)") and `prop:inner-pairs`: at a representative whose quadruples are admissible and whose outer field and
mean satisfy their bounds strictly, the hypotheses of `prop:inner-pairs` hold on an open set of parameters.

* `IsInnerSystem.mono`: the hypotheses hold on every smaller open set.
* `RepArgs.analyticAt_lif_outerFd`: the outer field is holomorphic in the parameters.
* `RepArgs.exists_innerSystem`: the open set.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies WalkFamilies.ActStep

variable {N j : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {Sb : Set (Bd S n)} {r CA t T₂ η : ℝ}
  {X : Finset (scaleGrid S (n + 1)).Idx}

theorem IsInnerSystem.mono {Pr : Type} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {O O' : Set Pr} {U : Config N (SequenceAverages.N0 (TT))}
    {w : Pr → QuadCoord hG (S := TT)} {f : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ} (h : A.IsInnerSystem Sb r X O CA t T₂ η U w f) (hO : IsOpen O')
    (hs : O' ⊆ O) : A.IsInnerSystem Sb r X O' CA t T₂ η U w f :=
  ⟨hO, h.U_mem, h.w_holo.mono hs, h.f_holo.mono hs, fun l hl => h.f_lie l (hs hl), fun l hl => h.f_le l (hs hl), fun l hl => h.adm l (hs hl),
    fun l hl => h.adm_mean l (hs hl), fun l hl => h.mean_le l (hs hl), fun l hl => h.im_le l (hs hl)⟩

variable (A) in
/-- **The outer field is holomorphic** where the bounds of the outer fields hold. -/
theorem RepArgs.analyticAt_lif_outerFd {g ϑ : ℝ} (hg : 0 < g) {Sc Tc Bo : Set (Bd S n)} {i : Fin j} {f : ScaleForms N (SequenceAverages.N0 (TT))}
    {x : RepArgs N (SequenceAverages.N0 (TT)) j} {z : RepCoords hG (SequenceAverages.N0 (TT)) j} (hz : ∀ b ∈ Bo, (x.ofCoords z).SmallAt hG g i f (fineRec hmw hC b)) :
    AnalyticAt ℂ (fun z => A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f)) z := analyticAt_lif A fun b => by
  by_cases hbo : b ∈ Bo
  · exact (RepArgs.analyticAt_outerAt hg (hz b hbo)).congr (Filter.Eventually.of_forall fun _ => (ite_eq_left hbo).symm)
  · exact (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun _ => (ite_eq_right hbo).symm)

/-- **The hypotheses of `prop:inner-pairs` hold near a representative** (see the module documentation). -/
theorem RepArgs.exists_innerSystem (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {g ϑ : ℝ} (hg : 0 < g) {Sc Tc Bo : Set (Bd S n)} {i : Fin j}
    {f : ScaleForms N (SequenceAverages.N0 (TT))} {x : RepArgs N (SequenceAverages.N0 (TT)) j} (hb : x.IsBase G) (hl : x.LieForms G) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC)
    (hsm : ∀ b ∈ Bo, x.SmallAt hG g i f (fineRec hmw hC b)) (hadm : ∀ᶠ z in 𝓝 (x.coords hG), A.AdmT X CA x.U ((x.ofCoords z).quadCoord hG))
    (hadm' : ∀ᶠ z in 𝓝 (x.coords hG), ∀ b ∈ A.actIn Sb r X, ∀ c : LBond (TT), key S n b = c.1 →
      WalkFamilies.Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (WalkFamilies.cm c))
        (WalkFamilies.pt hG x.U ((x.ofCoords z).quadCoord hG)))
    (hT₂ : ∀ c, ‖A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ < T₂)
    (hmean : ∀ b ∈ A.actIn Sb r X, ∀ c : LBond (TT), key S n b = c.1 →
      ‖A.localMean Sb r (WalkFamilies.pt hG x.U (x.quadCoord hG)) (A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f)) c‖ < 1 / 3 * t)
    (him : ∀ b ∈ A.actIn Sb r X, ∀ c : LBond (TT), key S n b = c.1 →
      ‖A.localMean Sb r (WalkFamilies.pt hG x.U (x.quadCoord hG)) (A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f)) c -
        (A.localMean Sb r (WalkFamilies.pt hG x.U (x.quadCoord hG)) (A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f)) c)ᴴ‖ < 2 * η) :
    ∃ O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j), IsOpen O ∧ x.coords hG ∈ O ∧ (∀ z ∈ O, ∀ b ∈ Bo, (x.ofCoords z).SmallAt hG g i f (fineRec hmw hC b)) ∧
      A.IsInnerSystem Sb r X O CA t T₂ η x.U (fun z => (x.ofCoords z).quadCoord hG) fun z => A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f) := by
  have hx₀ : x.ofCoords (x.coords hG) = x := RepArgs.ofCoords_coords hl.1 hl.2 hh
  -- the outer field is holomorphic where the bounds of the outer fields hold
  have hout : ∀ z : RepCoords hG (SequenceAverages.N0 (TT)) j, (∀ b ∈ Bo, (x.ofCoords z).SmallAt hG g i f (fineRec hmw hC b)) →
      AnalyticAt ℂ (fun z => A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f)) z := fun z hz => RepArgs.analyticAt_lif_outerFd A hg hz
  have hsm₀ : ∀ b ∈ Bo, (x.ofCoords (x.coords hG)).SmallAt hG g i f (fineRec hmw hC b) := by rw [hx₀]; exact hsm
  have E1 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ b ∈ Bo, (x.ofCoords z).SmallAt hG g i f (fineRec hmw hC b) :=
    Filter.eventually_all.2 fun b => Filter.eventually_imp_distrib_left.2 fun hbo => (hsm b hbo).eventually hl.1 hl.2 hh
  have E2 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ c, ‖A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖ < T₂ := Filter.eventually_all.2 fun c => by
    have h1 : ContinuousAt (fun z => ‖A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f) c‖) (x.coords hG) :=
      (analyticAt_pi_iff.1 (hout _ hsm₀) c).continuousAt.norm
    exact h1.tendsto.eventually_lt_const (by rw [hx₀]; exact hT₂ c)
  have E3 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ b, b ∈ A.actIn Sb r X → ∀ c : LBond (TT), key S n b = c.1 →
      ‖A.localMean Sb r (WalkFamilies.pt hG x.U ((x.ofCoords z).quadCoord hG)) (A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f)) c‖ < 1 / 3 * t ∧
      ‖A.localMean Sb r (WalkFamilies.pt hG x.U ((x.ofCoords z).quadCoord hG)) (A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f)) c -
        (A.localMean Sb r (WalkFamilies.pt hG x.U ((x.ofCoords z).quadCoord hG)) (A.lif ((x.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f)) c)ᴴ‖ < 2 * η := by
    refine Filter.eventually_all.2 fun b => Filter.eventually_imp_distrib_left.2 fun hbX => Filter.eventually_all.2 fun c => Filter.eventually_imp_distrib_left.2 fun hc => ?_
    have h1 := (A.localMean_analytic (r := r) hγr hSb (RepArgs.analyticAt_quadCoord (x₀ := x) (x.coords hG)) (hout _ hsm₀) (hadm'.mono fun z hz => hz b hbX c hc)).continuousAt
    refine (h1.norm.tendsto.eventually_lt_const (by rw [hx₀]; exact hmean b hbX c hc)).and
      ((h1.sub (continuous_star.continuousAt.comp h1)).norm.tendsto.eventually_lt_const ?_)
    show ‖A.localMean Sb r (WalkFamilies.pt hG x.U ((x.ofCoords (x.coords hG)).quadCoord hG)) (A.lif ((x.ofCoords (x.coords hG)).outerFd hG hmw hC g ϑ Sc Tc Bo i f)) c -
      (A.localMean Sb r (WalkFamilies.pt hG x.U ((x.ofCoords (x.coords hG)).quadCoord hG)) (A.lif ((x.ofCoords (x.coords hG)).outerFd hG hmw hC g ϑ Sc Tc Bo i f)) c)ᴴ‖ < 2 * η
    rw [hx₀]
    exact him b hbX c hc
  obtain ⟨O, hO, hOo, hz⟩ := eventually_nhds_iff.1 (((E1.and E2).and E3).and (hadm.and hadm'))
  refine ⟨O, hOo, hz, fun z hz => (hO z hz).1.1.1, hOo, hb.U_mem, fun z _ => RepArgs.analyticAt_quadCoord z, fun z hz => hout z (hO z hz).1.1.1, fun z hz c => ?_,
    fun z hz c => ((hO z hz).1.1.2 c).le, fun z hz => (hO z hz).2.1, fun z hz => (hO z hz).2.2, fun z hz b hbX c hc => ((hO z hz).1.2 b hbX c hc).1.le,
    fun z hz b hbX c hc => ((hO z hz).1.2 b hbX c hc).2.le⟩
  rcases lif_cases (N := N) A c with ⟨b, -, h0⟩ | h0
  · rw [h0]
    show (if (b.1, b.2) ∈ Bo then _ else (0 : Mat)) ∈ G.lieC
    split_ifs with hbo
    · exact RepArgs.outerAt_mem hg ((hO z hz).1.1.1 b hbo) ((hb.ofCoords z).r_mem _) (z.2.2.2 i _ _).2
    · exact (G.lieCSubmodule hG).zero_mem
  · rw [h0]
    exact (G.lieCSubmodule hG).zero_mem

end CoreLean.WilsonLoop

end
