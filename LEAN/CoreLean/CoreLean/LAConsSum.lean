module

public import CoreLean.LAField
public import CoreLean.LAExpansion2
public import CoreLean.RemCubeLift

@[expose] public section

/-! # The terms of a constituent sum to its function

BALABAN_CORE.tex, proof of `prop:localised-action`, "The expansions and the potentials": `f_𝔠(1, …, 1) = Σ_{Y₀}f_{𝔠,Y₀}`,
the sum over the connected unions `Y₀ ⊃ Y_𝔠` of cubes of `π_n` (`eq:constituent-expansion`).

In the terms of `consTQ`, `Y₀ = Y_𝔠 ∪ σ`: the sum of `f_{𝔠,Y_𝔠∪σ}` over the sets `σ` of cells disjoint from the centre is
`f_𝔠(1, …, 1) = 𝖪(ℋ_n(1; 𝔟) − ℋ_n(1; 0))`, for a function `𝖪` which reads the field on a set `C ⊂ Y_𝔠`, holomorphic at
the differences of the fields on the polydisc of the radius `e^{κ₁}` and bounded on that of the radius `e^{κ'}`
(`sum_consTQ`): the sets `σ ⊆ σ₀` correspond to their lifts (`sum_liftF`), the term of a lift is that of `f_𝔠`
(`cons_term_sigma`, the field of the lift being that of `σ₀` at the parameters supported in the lift, `PFMono`), and
the terms of `f_𝔠` over the joined lifts sum to `f_𝔠(1, …, 1)` (`cons_expansion_K`). -/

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

/-- **The terms of a constituent sum to its function** (see the module documentation). -/
theorem sum_consTQ {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (hCL : (C : Set (Tor (ellT (TT).L (TT).mT))) ⊆ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ) (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅)
    (hLoc : PFLocalisation hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hMono : PFMono hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C)) (Quad.move U v))
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC)
    (h𝔟s : ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ centreSigma0 S n mw hmw' hC hmn C →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (CS : Set (Tor (ellT (TT).L (TT).mT))) (hCS : CS ⊆ centreYc S n mw hmw' hC C)
    (hK : ∀ X, K (formP CS X) = K X)
    (hKan : ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ centreSigma0 S n mw hmw' hC hmn C → ∀ t : σ → ℂ,
      (∀ c, ‖t c‖ < Real.exp κ₁) → AnalyticAt ℂ K
      (formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val))
    {F : ℝ} (hKF : ∀ p : centreSigma0 S n mw hmw' hC hmn C → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      ‖K ((paramField hG S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C) ωH KH ω0 K0 ωT KT
          a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn C) p) (Quad.move U v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C) ωH KH ω0 K0 ωT KT
          a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn C) p) (Quad.move U v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C)) 0)).val)‖ ≤ F) :
    ∑ σ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter (fun σ => Disjoint σ C),
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ A =
      K ((paramField hG S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C) ωH KH ω0 K0 ωT KT
          a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn C) fun _ => 1) (Quad.move U v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C) ωH KH ω0 K0 ωT KT
          a₃ a₅ (extendParam (centreSigma0 S n mw hmw' hC hmn C) fun _ => 1) (Quad.move U v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C)) 0)).val) := by
  set σ₀ := centreSigma0 S n mw hmw' hC hmn C with hσ₀d
  set Yc := centreYc S n mw hmw' hC C with hYcd
  set 𝔟 := rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A with h𝔟d
  have hσ₀U : σ₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset := Finset.filter_subset _ _
  have hdis : Disjoint σ₀ C := Finset.disjoint_left.2 fun c hc hc' =>
    (Finset.mem_filter.1 hc).2 (Set.subset_iUnion₂_of_subset c hc' subset_rfl)
  have hσ₀P : ((σ₀ : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n Yc := fun c hc => by
    simpa only [σ₀, centreSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
  have hYc : Yc = ⋃ c ∈ (C : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c := by
    simp only [Yc, centreYc, Finset.mem_coe]
  -- the sets `σ ⊆ σ₀` and their lifts
  unfold consTQ cubeTQ
  rw [sum_liftF _ C σ₀ hσ₀U hdis]
  -- the function of a lift is that of `σ₀` at the parameters supported in the lift
  have hlift : ∀ σ' : Finset σ₀,
      term (Finset.univ : Finset σ₀).toList σ'
        (consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ' A) 0 =
      term (Finset.univ : Finset σ₀).toList σ' (fun s => K
        (formP CS (paramField hG S.mM n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ s) (Quad.move U v)
            (rowsOf (ZSigma hD S.mM n Yc σ₀) 𝔟)).val -
          formP CS (paramField hG S.mM n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ s) (Quad.move U v)
            (rowsOf (ZSigma hD S.mM n Yc σ₀) 0)).val)) 0 := fun σ' => by
    have e : consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ' A =
        fun s => K (formP CS (paramField hG S.mM n Yc (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (finT σ') (restrLift σ' s)) (Quad.move U v) (rowsOf (ZSigma hD S.mM n Yc (finT σ')) 𝔟)).val -
          formP CS (paramField hG S.mM n Yc (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (finT σ') (restrLift σ' s)) (Quad.move U v) (rowsOf (ZSigma hD S.mM n Yc (finT σ')) 0)).val) := by
      funext s
      unfold consFQ fieldQ
      rw [← hK, formP_sub]
    rw [e]
    exact (cons_term_sigma hG hPF hMono (by linarith) σ₀ hσ₀P U v hv hskew hadm 𝔟 h𝔟 h𝔟s CS K hKan _ σ').symm
  rw [Finset.sum_congr rfl fun σ' _ => hlift σ']
  -- the expansion of `f_𝔠`
  have hexp := cons_expansion_K hG hPF hLoc hc₁₂ hκ1 hκ₁ hCL hYc σ₀ hσ₀P U v hv hskew hadm 𝔟 h𝔟 h𝔟s CS hCS K hK
    (fun p hp => hKan σ₀ subset_rfl p fun i => (hp i).trans (Real.exp_lt_exp.2 hκ₁)) hKF
  simp only at hexp
  rw [hexp.1, ← Finset.powerset_univ]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  congr 1
  funext s
  rw [← formP_sub, hK]
