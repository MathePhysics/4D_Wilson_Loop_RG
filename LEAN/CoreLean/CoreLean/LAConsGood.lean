module

public import CoreLean.LAVcons
public import CoreLean.LAFieldUniform
public import CoreLean.LieLeaves
public import CoreLean.SA2g
public import CoreLean.SmallPlaquettes

@[expose] public section

/-! # The hypotheses on a constituent from its locality and holomorphy

`ConsGood` asks of the function `𝖪` of a constituent that it read the field on a set `CS ⊂ Y_𝔠`, that it be holomorphic at
the differences of the fields with parameters on the polydisc of the radius `e^{κ₁}`, and that it be bounded at the
difference of the fields of `σ₀` on the polydisc of the radius `e^{κ'}`, `κ' < κ₁`. The bound follows from the first two:
the closed polydisc of the radius `e^{κ'}` is compact and lies in the open one of the radius `e^{κ₁}`, on which
`p ↦ 𝖪(ℋ_n(p; 𝔟) − ℋ_n(p; 0))` is continuous (`field_analyticAt` and the holomorphy of `𝖪`, through the locality).
* `consGood_of_analytic`. -/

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

/-- **`ConsGood` from the locality and the holomorphy of `𝖪`** (see the module documentation). -/
theorem consGood_of_analytic {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ) (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅)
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
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val)) :
    ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) A κ₁ κp C K := by
  refine ⟨CS, hCS, hK, hKan, ?_⟩
  set σ₀ := centreSigma0 S n mw hmw' hC hmn C with hσ₀d
  set Yc := centreYc S n mw hmw' hC C with hYcd
  set 𝔟 := rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A with h𝔟d
  have hσ₀P : ((σ₀ : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n Yc := fun c hc => by
    simpa only [σ₀, centreSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
  have h0 : ∀ c : LBond (TT), (0 : LBond (TT) → Mat) c ∈ G.lieC :=
    fun _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  have h0s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n Yc σ₀) (fun _ => 1)
      (rowsOf (ZSigma hD S.mM n Yc σ₀) (0 : LBond (TT) → Mat)) ≤ c₁₂ := by
    have hn : retainedTripleSetLayerNorm (ZSigma hD S.mM n Yc σ₀) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n Yc σ₀) (0 : LBond (TT) → Mat)) ≤ 0 :=
      (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
        show _ * ‖(0 : LBond (TT) → Mat) c.val‖ ≤ 0
        rw [Pi.zero_apply, norm_zero, mul_zero]
    exact (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans (by rw [mul_zero]; exact hc₁₂)
  set f : (σ₀ → ℂ) → ℂ := fun p => K
    (formP CS (paramField hG S.mM n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD S.mM n Yc σ₀) 𝔟)).val -
      formP CS (paramField hG S.mM n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD S.mM n Yc σ₀) 0)).val) with hfd
  have hP : Set.univ.pi (fun _ : σ₀ => Metric.closedBall (0 : ℂ) (Real.exp κp)) ⊆
      {p | ∀ i, ‖p i‖ < Real.exp κ₁} := fun p hp i => by
    have := hp i (Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans_lt (Real.exp_lt_exp.2 hκ₁)
  have hfc : ContinuousOn f (Set.univ.pi fun _ : σ₀ => Metric.closedBall (0 : ℂ) (Real.exp κp)) := fun p hp => by
    have hp1 := hP hp
    have ha := AnalyticAt.comp_of_eq (hKan σ₀ subset_rfl p hp1)
      ((field_analyticAt hG hPF σ₀ hσ₀P U v hv hskew hadm 𝔟 h𝔟 (h𝔟s σ₀ subset_rfl) CS p hp1).sub
        (field_analyticAt hG hPF σ₀ hσ₀P U v hv hskew hadm 0 h0 h0s CS p hp1)) rfl
    exact ha.continuousAt.continuousWithinAt
  obtain ⟨F, hF⟩ := (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) (Real.exp κp)).exists_bound_of_continuousOn
    hfc
  refine ⟨F, fun p hp => ?_⟩
  have hpP : p ∈ Set.univ.pi fun _ : σ₀ => Metric.closedBall (0 : ℂ) (Real.exp κp) := fun i _ => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hp i).le
  have e : K ((paramField hG S.mM n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD S.mM n Yc σ₀) 𝔟)).val -
      (paramField hG S.mM n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD S.mM n Yc σ₀) 0)).val) = f p := by
    show _ = K (formP CS _ - formP CS _)
    rw [← formP_sub, hK]
  rw [e]
  exact hF p hpP

/-- **`ConsGood` from the locality and the holomorphy at fields with bounds**: if `𝖪` reads the field on `CS ⊃ X` and is
holomorphic at every `𝔤^c`-valued field with the bounds of `FieldBounds` on `X` at the scale `i` and of the size `η`
(w.r.t. the real configuration `U_b = (e^{ia₀v}U)`), then `ConsGood` holds as soon as the field differences
`ℋ_n(t; 𝔟) − ℋ_n(t; 0)` have these bounds, and they have
them with `η₀ ⩽ η`, `η₀ = 20C₁₉c₁e^{112κ₁}B_𝔟` (`fieldBounds_uniform`; the sites of `X` in blocks of scales at least
`i`). The second conjunct records these bounds of the field differences themselves, with their values in `𝔤^c`, for the
continuity in a parameter of `prop:localised-action`(iv). -/
theorem consGood_of_fieldBounds {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ) (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅)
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
    (hK : ∀ X, K (formP CS X) = K X) {X : Set (Tor (ellT (TT).L (TT).mT))}
    (hXCS : ∀ x, (TT).ef x ∈ X → (TT).ef x ∈ CS) {i : ℕ}
    {Ub : Config N (SequenceAverages.N0 (TT))} (hUe : (Quad.move U v).U = Ub) (hUbG : ∀ μ x, Ub μ x ∈ G.carrier)
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hlayer : ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ centreSigma0 S n mw hmw' hC hmn C →
      ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ centreSigma0 S n mw hmw' hC hmn C →
      ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb)
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    (hN : 4 * (TT).L ^ i < SequenceAverages.N0 (TT)) (hN2 : 2 * ((TT).L ^ i + 2) < SequenceAverages.N0 (TT))
    (hj : ∀ x ∈ RetainedSmallField.fineSet (TT) X,
      i ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
    {η : ℝ} (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    (hKan : ∀ H₀ : Form1 N (SequenceAverages.N0 (TT)), (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) X i Ub β η H₀ → AnalyticAt ℂ K H₀) :
    ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) A κ₁ κp C K ∧
    ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ centreSigma0 S n mw hmw' hC hmn C → ∀ t : σ → ℂ,
      (∀ c, ‖t c‖ < Real.exp κ₁) →
      (∀ μ x, ((paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val) μ x ∈ G.lieC) ∧
      RetainedSmallField.FieldBounds (TT) X i Ub β η
        ((paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val) := by
  have hσ₀P : ((centreSigma0 S n mw hmw' hC hmn C : Finset (Tor (ellT (TT).L (TT).mT))) :
      Set (Tor (ellT (TT).L (TT).mT))) ⊆ paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := fun c hc => by
    simpa only [centreSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
  -- the values of the fields lie in `𝔤^c`
  have hval : ∀ (Ω : Set (Tor (ellT (TT).L (TT).mT))) (w : retainedTripleFineSpace hG Ω) μ x,
      (w : Form1 N (SequenceAverages.N0 (TT))) μ x ∈ G.lieC := fun Ω w μ x => by
    obtain ⟨y, hy⟩ := w.2
    rw [← hy]; exact piF1_val_mem hG _ y μ x
  -- the field differences of the lifts: values in `𝔤^c`, and the bounds of the size `η`
  have hDB : ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ centreSigma0 S n mw hmw' hC hmn C → ∀ t : σ → ℂ,
      (∀ c, ‖t c‖ < Real.exp κ₁) →
      (∀ μ x, ((paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val) μ x ∈ G.lieC) ∧
      RetainedSmallField.FieldBounds (TT) X i Ub β η
        ((paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val) := fun σ hσ t ht => by
    have hσP : ((σ : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
        paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) :=
      (Finset.coe_subset.2 hσ).trans hσ₀P
    have hAd : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
        (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) X ∧ b.plus ∈ RetainedSmallField.fineSet (TT) X) →
        γ'.length ≤ (TT).L ^ i → ∀ Z : Mat, ‖Ad ((Quad.move U v).U.hol γ') Z‖ ≤ 2 * ‖Z‖ := fun γ' _ _ Z => by
      rw [hUe, SmallPlaquettes.norm_Ad_unitary G (WalkFamilies.hol_mem_G G fun t _ => WalkFamilies.val_mem_G G hUbG t)]
      linarith [norm_nonneg Z]
    have hFB := fieldBounds_uniform hG hPF hC₁₉ hL hθ hr σ hσP U t v hv hskew
      (hadm.mono (YSigma_mono (Finset.coe_subset.2 hσ))) ht
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))
      (fun c => h𝔟 c.val) (h𝔟s σ hσ) (hlayer σ hσ) hBb0 (hBb σ hσ) hc1 hL9 hβ hN hj hAd
    rw [hUe] at hFB
    exact ⟨fun μ x => (GaugeGroup.mem_lieCSubmodule hG).1 (sub_mem
        ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x)) ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x))),
      ⟨hFB.sup.trans hη, hFB.grad.trans hη, hFB.holder.trans hη⟩⟩
  refine ⟨consGood_of_analytic S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g U v K A hPF hc₁₂ hκ1
    hκ₁ hv hskew hadm h𝔟 h𝔟s CS hCS hK fun σ hσ t ht => ?_, hDB⟩
  rw [← formP_sub]
  refine hKan _ (fun μ x => ?_) ((hDB σ hσ t ht).2.congr hN2 fun μ x hx => ?_)
  · unfold formP
    split_ifs
    · exact (GaugeGroup.mem_lieCSubmodule hG).1 (sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x))
        ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x)))
    · exact (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  · unfold formP
    rw [if_pos (hXCS x hx.1)]

end RetainedUnit
end CoreLean
