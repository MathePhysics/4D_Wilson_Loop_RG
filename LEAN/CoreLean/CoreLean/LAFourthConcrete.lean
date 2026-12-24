module

public import CoreLean.LAIIFC9
public import CoreLean.LAConsGoodBg
public import CoreLean.LAPairIndep
public import CoreLean.LAPairKf3
public import CoreLean.LAFourthGeom

@[expose] public section

/-! # The fourth term at the critical pairs of two charts, with the cubes of the step

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair". `VpairQ_fourth_concrete` is
`VpairQ_fourth_charts` with the constituents of the third kind those of the cubes of the step (`consK3top`), their centres
`□̂₀` (`consCc`), and their functions at the two critical pairs (`critKf`). Its hypotheses on the constituents are
derived here: a cube whose centre lies in a union `Y₀` with `Y₀^{∼2} = Y` has `□₀ ⊂ Y^{∼−2}` (`cube0_sub_tildeNeg`), so
its function reads the field on `□^{∼4} ⊂ □₀ ⊂ Y` (`critK_formP`); the bonds of `□₀` are bonds of `Y` and interior bonds
of `Y`, at which the second critical pair and its current are the transforms of the first by `v`
(`interior_of_tildeNeg_two_walk`), and `critK_charts` gives `𝖪'(Ad_v𝓗) = 𝖪(𝓗)` at the fields with values in `𝔤^c` and
the bounds `eq:cube-field`, which the fields at the critical quadruple have (the hypothesis `hFB`, from
`fieldQ_fieldBounds`). The radii of the cubes are those of `lem:layer-pair`(iv) at the instantiation.
* `VpairQ_fourth_concrete`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The fourth term at the critical pairs of two charts, with the cubes of the step** (see the module documentation). -/
theorem VpairQ_fourth_concrete (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (hcO : ∀ c ∈ cset, c ∈ cO S n)
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κ₁) (hc₁₂ : 0 ≤ c₁₂)
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT
      KT c₁₂ C₁₉ a₃ a₅)
    (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (UY UY' : Config N (SequenceAverages.N0 (TT))) (Tr Tr' v : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hcrit : ∀ b : supportBondSet (TT) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)), UY' b.val.1 b.val.2 = (UY.gauge v) b.val.1 b.val.2)
    (hcur : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) μ x →
      current (aC (TT)) hG UY' μ x = Ad (v x) (current (aC (TT)) hG UY μ x))
    (hJ : ∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC) (hJ' : ∀ μ x, current (aC (TT)) hG UY' μ x ∈ G.lieC)
    (htr : ∀ x, Tr' x = v x * Tr x) (hgv : ∀ x, RetainedSmallField.GoodConst G (v x))
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      ⟨UY, 0, 0, (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY)⟩)
    (hadmY' : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      ⟨UY', 0, 0, (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY')⟩)
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (hrowG : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
      rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move (UY.gauge v) ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (RelativeAverage.AdF v (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY)))) (transA S n Tr' A)) =
      rowAd (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) v (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) (transA S n Tr A))))
    (hsm : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
      16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) (transA S n Tr A))) ≤ c₁₂)
    (hsmg : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move (UY.gauge v) ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (RelativeAverage.AdF v (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY)))) (transA S n Tr' A))) ≤ c₁₂)
    (hsm' : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY'))) (transA S n Tr' A))) ≤ c₁₂)
    (q₁ : Quad (TT) N) (K₁₂ K₃ : Finset (RetainedSmallField.ConsIdx S n)) (hK₃ : K₃ ⊆ RetainedSmallField.consK3 S n)
    (Kf₁ : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (A₁ : Form1 N (nn (hS S) S.mT S.k n))
    -- the old terms and the cubes of the step
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hM6 : 6 ≤ S.L ^ S.mM) (hRS : 27 ≤ S.R) (hΩ2 : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L) (hmM : 1 ≤ S.mM)
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    {α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁') (hsmc : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀) (C₁₇ : ℝ)
    (hC₁₇ : 0 ≤ C₁₇) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1)
    (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), RetainedSmallField.CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1)
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 α₀' α₁' (RetainedSmallField.baseSite S m k.1))
    (hgw : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', (gg m k).w q U A' = (cc m k).w q U)
    (hdec : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) α₀' α₁' q U A' →
      ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
        ∀ x ∈ RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1), (gg m k).w q U A' x = wr x * wc x ∧
          ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')))
    (hb : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U' A', RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) α₀' α₁' q U' A' →
        sp S.L S.k (m + 1) * RetainedSmallField.sup1On S (RetainedSmallField.cube4 S m k.1) ((gg m k).h q U' A') ≤
          C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        sp S.L S.k (m + 1) ^ 2 * RetainedSmallField.supGradOn S (RetainedSmallField.cube4 S m k.1) (fun _ _ => 1)
          ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        sp S.L S.k (m + 1) ^ 2 * RetainedSmallField.holderGradOn S (RetainedSmallField.cube4 S m k.1) (m + 1)
          (fun _ _ => 1) Q.βd ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        landauFieldNorm (S := RetainedSmallField.derivedSeq S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le (RetainedSmallField.cube0 S m k.1))
          (fun _ _ => 1) (fun _ => 1) ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        ((∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ y : BPt (RetainedSmallField.derivedSeq S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le (RetainedSmallField.cube0 S m k.1)),
              g' (crd S 0 y.val.2) = 1) ∧
            ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
              RetainedSmallField.cubeDerived Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 q U' μ x = (RetainedSmallField.pairConfig S q).gauge g' μ x) →
          ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
            (RetainedSmallField.pairConfig S q).gauge (RetainedSmallField.cubeTheta (gg m k) q U' A') μ x =
              expU ((Complex.I * aC S) • (gg m k).h q U' A' μ x)))
    -- the two charts: real parts, forms, restrictions to the cubes
    (U₀ U₀' : Config N (SequenceAverages.N0 S)) (F F' : Form1 N (SequenceAverages.N0 S))
    (hUY : UY = AverageHolo.moveC U₀ (aC S • F)) (hUY' : UY' = AverageHolo.moveC U₀' (aC S • F'))
    (hq : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ K₃ → (RetainedSmallField.cube0 S m k.1) ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) α₀' α₁' (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S m k.1) UY (current (aC S) hG UY)) (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) U₀) (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S m k.1) F))
    (hq' : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ K₃ → (RetainedSmallField.cube0 S m k.1) ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) α₀' α₁' (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S m k.1) UY' (current (aC S) hG UY')) (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) U₀') (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S m k.1) F'))
    (hder : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ K₃ → (RetainedSmallField.cube0 S m k.1) ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
        (∀ y : BPt (RetainedSmallField.derivedSeq S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le (RetainedSmallField.cube0 S m k.1)),
          g' (crd S 0 y.val.2) = 1) ∧
        ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
          RetainedSmallField.derivedMinimiser S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le Q.m₁_le (RetainedSmallField.cube0 S m k.1) U₀ UY μ x =
            (UY.gauge g') μ x)
    -- the old terms are regular terms, and the field bounds at the critical quadruple
    {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
    (T : ∀ j : ℕ, RetainedSmallField.RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T j).E)
    (η : ℝ) (hη : 0 < η) (hC1 : Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1)
    (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁)
    (hFB : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ K₃ → (RetainedSmallField.cube0 S m k.1) ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∀ (σ' : Finset (centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1))))
        (s : centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)) → ℂ),
        YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1))) (finT σ') ⊆ ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
        (∀ c, ‖s c‖ < Real.exp κ₁) →
        let H := fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)) σ' cset bset
          rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) (transA S n Tr A) s
        (∀ μ x, H μ x ∈ G.lieC) ∧
          RetainedSmallField.FieldBounds S (RetainedSmallField.cube4 S m k.1) m
            (RetainedSmallField.pairConfig S (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S m k.1) UY (current (aC S) hG UY))) Q.βd η H),
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY'))) K₁₂ K₃ (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY' U₀' F') Y A₁ (transA S n Tr' A) =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) K₁₂ K₃ (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) Y A₁ (transA S n Tr A) := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hK⟩ := RetainedSmallField.critK_charts G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, ?_⟩
  intro S n mw hmw' hC hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hn hlev h3L hR8 hcO κ₁ β B δ θ
    ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY UY' Tr Tr' v hcrit hcur hJ hJ' htr hgv hadmY hadmY' A hrowG hsm hsmg
    hsm' q₁ K₁₂ K₃ hK₃ Kf₁ A₁ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ α₀' α₁' hα₀' hα₁' hsmc C₁₇
    hC₁₇ h16 cc gg hgw hdec hb U₀ U₀' F F' hUY hUY' hq hq' hder α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hFB
  have hvc : ∀ x, v x ∈ G.complexified := fun x =>
    (hgv x).mem (AverageHolo.carrier_le_complexified G hGc hconn)
  have hYsub := tildeNeg_two_sub_walk S n mw hmw' hC hmn (centreYc S n mw hmw' hC Y)
  have h0 : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) //
      RetainedSmallField.IsGood S m k}) (Y₀ : Finset (Tor (ellT (TT).L (TT).mT))),
      Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset → enl2Cells S n mw hmw' hC hmn Y₀ = Y →
      hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1) ⊆ Y₀ →
      RetainedSmallField.cube0 S m k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) :=
    fun m k Y₀ hp he hsub => by
      subst he
      exact cube0_sub_tildeNeg_le S n mw hmw' hC hmn (Nat.lt_succ_iff.1 m.2) k.1 Y₀ hp hsub
  refine VpairQ_fourth_charts S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g hn hlev h3L hR8 hcO hκ
    hc₁₂ hPF (centreYc S n mw hmw' hC Y)
    ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
    (fun x hx => hYsub hx) UY UY' Tr Tr' v hcrit hcur hJ hJ' htr hgv (AverageHolo.carrier_le_complexified G hGc hconn) hadmY hadmY' A hrowG hsm hsmg hsm' q₁ K₁₂
    K₃ (consCc S n mw hmw' hC hmn) Kf₁
    (RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) (RetainedSmallField.critKf hn Q OD E βo cZ gg UY' U₀' F')
    Y A₁ ?_
    (fun i => match i with
      | .inr ⟨m, k⟩ => RetainedSmallField.cube4 S m k.1
      | .inl _ => ∅) ?_ ?_
    (fun i H => match i with
      | .inr ⟨m, k⟩ => (∀ μ x, H μ x ∈ G.lieC) ∧ RetainedSmallField.FieldBounds S (RetainedSmallField.cube4 S m k.1) m
          (RetainedSmallField.pairConfig S (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S m k.1) UY
            (current (aC S) hG UY))) Q.βd η H
      | .inl _ => True) ?_ ?_
  · -- `Y₀ ⊂ Y^{∼−2}`
    intro Y₀ hp he i _ _ _
    subst he
    exact fun x hx => centre_sub_tildeNeg_enl2 S n mw hmw' hC hmn Y₀ hp hx
  · -- the functions read the field on `□^{∼4} ⊂ Y`
    intro i hi Y₀ hp he hsub
    obtain ⟨m, k, -, rfl⟩ := RetainedSmallField.mem_consK3_inr (hK₃ hi)
    exact (RetainedSmallField.cube4_sub_cube0 S ((Nat.lt_succ_iff.1 m.2).trans hn.le) k.1).trans
      ((h0 m k Y₀ hp he hsub).trans hYsub)
  · intro i hi X
    obtain ⟨m, k, -, rfl⟩ := RetainedSmallField.mem_consK3_inr (hK₃ hi)
    exact RetainedSmallField.critK_formP (Nat.succ_le_of_lt hn) hRS hΩ2 hLS Q OD E βo m k cZ (gg _ k) UY'
      U₀' F' (fun x hx => hx) X
  · -- `𝖪'(Ad_v𝓗) = 𝖪(𝓗)`
    intro i hi Y₀ hp he hsub H hPH
    obtain ⟨m, k, hm1, rfl⟩ := RetainedSmallField.mem_consK3_inr (hK₃ hi)
    have hk0 := h0 m k Y₀ hp he hsub
    obtain ⟨hHl, hHF⟩ := hPH
    have hk0' : RetainedSmallField.cube0 S m k.1 ⊆
        RetainedSmallField.tildeNeg S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) 2 (centreYc S n mw hmw' hC Y) := by
      rw [GridMaps.gridSide_eq_piSide]
      exact hk0
    have hcrit0 : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
        UY' μ x = (UY.gauge v) μ x := fun μ x hx =>
      hcrit ⟨(μ, x), hYsub (hk0 hx.1), hYsub (hk0 hx.2)⟩
    have hcur0 : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
        current (aC S) hG UY' μ x = Ad (v x) (current (aC S) hG UY μ x) := fun μ x hx =>
      hcur μ x (interior_of_tildeNeg_two_walk S n hn.le hmM hk0' μ x hx)
    exact hK S Q hSL hSame hϱ hMQ hβd h10 hM6 (Nat.succ_le_of_lt hn) hRS hΩ2 hLS OD E βo cZ m
      (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) hm1 k (cc _ k) hα₀' hα₁' hsmc C₁₇ (gg _ k) (hgw _ k)
      hC₁₇ h16 (hdec _ k) U₀ UY F hUY (hq m k hi hk0) (hb _ k) (hder m k hi hk0) hα₀ hα₁ hα₀a hα₁a T hET H η hη hHl
      hHF hC1 hC2 v U₀' UY' F' hvc hcrit0 hcur0 (hq' m k hi hk0) (hgv _)
  · -- the fields at the critical quadruple have the property
    intro i hi Y₀ hp he hsub σ' s hYs hs
    obtain ⟨m, k, -, rfl⟩ := RetainedSmallField.mem_consK3_inr (hK₃ hi)
    exact hFB m k hi (h0 m k Y₀ hp he hsub) σ' s hYs hs

end RetainedUnit
end CoreLean
