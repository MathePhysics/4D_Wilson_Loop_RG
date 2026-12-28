module

public import CoreLean.LAConsGood
public import CoreLean.LAIII26
public import CoreLean.LAIII5

@[expose] public section

/-! # `prop:localised-action`(iii): the terms of a constituent from a bound of its function at the fields with bounds

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind" and "The expansions and the
potentials": the field `𝓗°(q; s; a)` satisfies `eq:cube-field` on `□^{∼4}` for the cubes at scale `l − 1` with
`η_□ = η₀ω_M^{max{0, n−l−2}}` (`lem:step-field`(ii)); `𝖪_□` at such fields is bounded by `eq:constituent-cube`; and
`|f_{𝔠,Y₀}| ⩽ sup_s|f_𝔠(s)|e^{−(κ₁−1)#(Y₀∖Y_𝔠)}` (`eq:constituent-expansion`).

`consTQ_bound_field`: for a constituent with `ConsGood` (the locality and the holomorphy of its function `𝖪`), a set `X`
whose sites have scales between `i` and `i_X`, and a bound `F₀` of `𝖪` at every field with values in `𝔤^c` and the
bounds `eq:cube-field` on `X` at a size `η ⩾ η₀ω^{n−i_X−1}`, `η₀ = 20C₁₉c₁e^{112κ₁}B_𝔟`, every term `consTQ(σ)` is at
most `F₀e^{−(κ_p−1)#σ}`: at every point `p` of the polydisc of the radius `e^{κ_p} < e^{κ₁}` the difference of the
fields of `σ₀` has the bounds at `η₀ω^{n−i_X−1}` (`fieldBounds_decay`), hence at `η`, and `consTQ_bound` applies. -/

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

/-- **The terms of a constituent from a bound of its function at the fields with bounds** (see the module
documentation). -/
theorem consTQ_bound_field {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (hgood : ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) A κ₁ κp C K)
    -- the bounds of the field on `X`
    {Ub : Config N (SequenceAverages.N0 (TT))} (hUe : (Quad.move U v).U = Ub) (hUbG : ∀ μ x, Ub μ x ∈ G.carrier)
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hlayer : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb)
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    {X : Set (Tor (ellT (TT).L (TT).mT))} {i : ℕ} (hN : 4 * (TT).L ^ i < SequenceAverages.N0 (TT))
    (iX : ℕ) (hj : ∀ x ∈ RetainedSmallField.fineSet (TT) X,
      i ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x ∧ ((TT).toDomSeq).sc x ≤ iX)
    {η : ℝ} (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb *
      Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - iX - 1) ≤ η)
    -- the bound of the function at the fields with bounds
    {F₀ : ℝ} (hKB : ∀ H₀ : Form1 N (SequenceAverages.N0 (TT)), (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) X i Ub β η H₀ → ‖K H₀‖ ≤ F₀) :
    ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)),
      ‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ A‖ ≤
        F₀ * Real.exp (-(κp - 1) * σ.card) := by
  obtain ⟨CS, hCS, hK, hKan, -⟩ := hgood
  have hσ₀P : ((centreSigma0 S n mw hmw' hC hmn C : Finset (Tor (ellT (TT).L (TT).mT))) :
      Set (Tor (ellT (TT).L (TT).mT))) ⊆ paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := fun c hc => by
    simpa only [centreSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
  -- the values of the fields lie in `𝔤^c`
  have hval : ∀ (Ω : Set (Tor (ellT (TT).L (TT).mT))) (w : retainedTripleFineSpace hG Ω) μ x,
      (w : Form1 N (SequenceAverages.N0 (TT))) μ x ∈ G.lieC := fun Ω w μ x => by
    obtain ⟨y, hy⟩ := w.2
    rw [← hy]; exact piF1_val_mem hG _ y μ x
  have hAd : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) X ∧ b.plus ∈ RetainedSmallField.fineSet (TT) X) →
      γ'.length ≤ (TT).L ^ i → ∀ Z : Mat, ‖Ad ((Quad.move U v).U.hol γ') Z‖ ≤ 2 * ‖Z‖ := fun γ' _ _ Z => by
    rw [hUe, SmallPlaquettes.norm_Ad_unitary G (WalkFamilies.hol_mem_G G fun t _ => WalkFamilies.val_mem_G G hUbG t)]
    linarith [norm_nonneg Z]
  refine consTQ_bound S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C hCL cset bset rM g U v K A hPF hLoc hMono
    hc₁₂ hκ1 hκ₁ hv hskew hadm h𝔟 h𝔟s CS hCS hK hKan fun p hp => ?_
  have hp' : ∀ c, ‖p c‖ < Real.exp κ₁ := fun c => (hp c).trans (Real.exp_lt_exp.2 hκ₁)
  have hFB := fieldBounds_decay hG hPF hC₁₉ hL hθ hr (centreSigma0 S n mw hmw' hC hmn C) hσ₀P U p v hv hskew hadm hp'
    (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (centreSigma0 S n mw hmw' hC hmn C))
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))
    (fun c => h𝔟 c.val) (h𝔟s _ le_rfl) hlayer hBb0 hBb hc1 hL9 hβ hN iX hj hAd
  rw [hUe] at hFB
  refine hKB _ (fun μ x => ?_) ⟨hFB.sup.trans hη, hFB.grad.trans hη, hFB.holder.trans hη⟩
  exact (GaugeGroup.mem_lieCSubmodule hG).1 (sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x))
    ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x)))

end RetainedUnit
end CoreLean
