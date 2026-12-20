import CoreLean.LAFourthConcrete3
import CoreLean.LARowsGaugeC
import CoreLean.RemRowsData
import CoreLean.BlockExtensionFinal

/-! # The fourth term at the critical pairs of two charts, with the rows of the constraint field

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair": "`𝔟(q^v; Ad_va) = Ad_v𝔟(q; a)`"
and the smallness of `𝔟`. `VpairQ_fourth_concrete4` is `VpairQ_fourth_concrete3` with the hypotheses on the rows derived:
their covariance under `v` (`rows_quad_gauge_C`, `‖Ad_v‖ ⩽ 16`, at the transform of the critical quadruple, which is
admissible as it agrees with the second critical quadruple on `Y^{∼−2}`), and their smallness (`rows_quad_data`), for the
functions `A^T`, `A^{T'} = Ad_vA^T` small enough.
* `VpairQ_fourth_concrete4`. -/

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

/-- **The fourth term at the critical pairs of two charts, with the rows of the constraint field** (see the module documentation). -/
theorem VpairQ_fourth_concrete4 (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c₀ a Cct cr Cbr cd Cbd : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < cr ∧ 0 ≤ Cbr ∧ 0 < cd ∧ 0 ≤ Cbd ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (hSh : hS S = h)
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
    (g : ℝ) (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (h3L : 3 * S.L ≤ S.L ^ mw)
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
    (q₁ : Quad (TT) N) (K₁₂ : Finset (RetainedSmallField.ConsIdx S n))
    (Kf₁ : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (A₁ : Form1 N (nn (hS S) S.mT S.k n))
    -- the old terms and the cubes of the step
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hM6 : 6 ≤ S.L ^ S.mM) (hRS : 27 ≤ S.R) (hΩ2 : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L) (hmM : 1 ≤ S.mM) (hn1 : 1 ≤ n)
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
    (hq : ∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k}, (RetainedSmallField.cube0 S n k.1) ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      RetainedSmallField.CubePairRep Q (n + 1) (Nat.lt_of_lt_of_le (Fin.last n).2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S n k.1) α₀' α₁' (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S n k.1) UY (current (aC S) hG UY)) (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1)) U₀) (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S n k.1) F))
    (hq' : ∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k}, (RetainedSmallField.cube0 S n k.1) ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      RetainedSmallField.CubePairRep Q (n + 1) (Nat.lt_of_lt_of_le (Fin.last n).2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S n k.1) α₀' α₁' (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S n k.1) UY' (current (aC S) hG UY')) (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1)) U₀') (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S n k.1) F'))
    (hder : ∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k}, (RetainedSmallField.cube0 S n k.1) ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
        (∀ y : BPt (RetainedSmallField.derivedSeq S hG Q.P Q.mc (n + 1) (Nat.lt_of_lt_of_le (Fin.last n).2 (Nat.succ_le_of_lt hn)) Q.mc_le (RetainedSmallField.cube0 S n k.1)),
          g' (crd S 0 y.val.2) = 1) ∧
        ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1)) μ →
          RetainedSmallField.derivedMinimiser S hG Q.P Q.mc (n + 1) (Nat.lt_of_lt_of_le (Fin.last n).2 (Nat.succ_le_of_lt hn)) Q.mc_le Q.m₁_le (RetainedSmallField.cube0 S n k.1) U₀ UY μ x =
            (UY.gauge g') μ x)
    -- the old terms are regular terms, and the field bounds at the critical quadruple
    {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
    (T : ∀ j : ℕ, RetainedSmallField.RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T j).E)
    (η : ℝ) (hη : 0 < η) (hC1 : Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1)
    (hC2 : Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁)
    (hββ : β = Q.βd) (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ (TT).L) (h27T : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ0 : 0 ≤ β)
    (hN : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
    (hjY : ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ (centreYc S n mw hmw' hC Y) →
      n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
    (hAdY : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', (TT).ef b.site ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) ∧
        (TT).ef b.plus ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y)) →
      γ'.length ≤ (TT).L ^ n → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖)
    (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
    (hbO : ∀ b ∈ bset, b ∈ bO S n)
    (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * (retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))).U n) ((g : ℂ) • transA S n Tr A))))) ≤ η)
    (hR2 : 2 * S.L ≤ (TT).R) (hRMr : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (hcc : ccube ≤ min cr cd) (hATl : ∀ ν z, (transA S n Tr A) ν z ∈ G.lieC)
    (hs1 : 16 * ((1 + 2 * Lr (hS S) ^ 3 * Cbr) * ‖(g : ℂ) • transA S n Tr A‖) ≤ a7 (hS S) rM)
    (hs2 : 16 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cbr) * ‖(g : ℂ) • transA S n Tr A‖) ^ 2) ≤ a7 (hS S) rM)
    (hd1 : (1 + 2 * Lr (hS S) ^ 3 * Cbd) * ‖(g : ℂ) • transA S n Tr A‖ ≤ a7 (hS S) rM)
    (hd1' : (1 + 2 * Lr (hS S) ^ 3 * Cbd) * ‖(g : ℂ) • transA S n Tr' A‖ ≤ a7 (hS S) rM)
    (hd2 : 16 * Real.exp (112 * κ₁) * ((‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖) * ((1 + 2 * Lr (hS S) ^ 3 * Cbd) * ‖(g : ℂ) • transA S n Tr A‖ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cbd) * ‖(g : ℂ) • transA S n Tr A‖) ^ 2))) ≤ c₁₂)
    (hd2' : Real.exp (112 * κ₁) * ((‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖) * ((1 + 2 * Lr (hS S) ^ 3 * Cbd) * ‖(g : ℂ) • transA S n Tr' A‖ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cbd) * ‖(g : ℂ) • transA S n Tr' A‖) ^ 2))) ≤ c₁₂),
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY'))) K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY' U₀' F') Y A₁ (transA S n Tr' A) =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) Y A₁ (transA S n Tr A) := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hK⟩ := VpairQ_fourth_concrete3 G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨cr, Cbr, hcr, hCbr, HR⟩ := WalkFamilies.rows_quad_gauge_C G hGc hN h h28 rM hrM
  obtain ⟨cd, Cbd, hcd, hCbd, HD⟩ := WalkFamilies.rows_quad_data G hGc hN h h28 rM hrM
  refine ⟨c₀, a, Cct, cr, Cbr, cd, Cbd, hc₀, ha, hCct, hcr, hCbr, hcd, hCbd, ?_⟩
  intro S n mw hmw' hC hSh hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY UY' Tr Tr' v hcrit hcur hJ hJ' htr hgv hadmY hadmY' A q₁ K₁₂ Kf₁ A₁ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM hn1 OD E βo cZ α₀' α₁' hα₀' hα₁' hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ U₀' F F' hUY hUY' hq hq' hder α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hAdY hRMS hRMT hbO hηB hR2 hRMr hML hcc hATl hs1 hs2 hd1 hd1' hd2 hd2'
  have h𝔔r : ∀ q, (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) q 0 ⊆ QSmall G cr 9 q := fun q Φ hΦ => by
    simp only [QXT, QY, if_true, Set.mem_inter_iff] at hΦ
    exact qSmall_mono_c (hcc.trans (min_le_left _ _)) hΦ.1.1
  have h𝔔d : ∀ q, (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) q 0 ⊆ QSmall G cd 9 q := fun q Φ hΦ => by
    simp only [QXT, QY, if_true, Set.mem_inter_iff] at hΦ
    exact qSmall_mono_c (hcc.trans (min_le_right _ _)) hΦ.1.1
  have hvc : ∀ x, v x ∈ G.complexified := fun x =>
    (hgv x).mem (AverageHolo.carrier_le_complexified G hGc hconn)
  have hv16 : ∀ x (Z : Mat), ‖Ad (v x) Z‖ ≤ 16 * ‖Z‖ := fun x Z => by
    have h := (hgv x).norm_Ad_le Z
    have h0 := norm_nonneg Z
    linarith only [h, h0]
  have hEq : ((Quad.move (UY.gauge v) ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (RelativeAverage.AdF v (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))))).EqOn
      (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
        (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY')))
      ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) :=
    (critQuad_eqOn (fun μ x hx hx' => (hcrit ⟨(μ, x), tildeNeg_two_sub_walk S n mw hmw' hC hmn _ hx,
        tildeNeg_two_sub_walk S n mw hmw' hC hmn _ hx'⟩).symm)
      (fun μ x hx hx' => (critP_cov (TT) hG _ hcur μ x).symm))
  have hadm1' : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
        (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY'))) := by
    rw [critQuad_move]; exact hadmY'
  have hadmg := admissible_QXT_eqOn G ccube cE RX γ β hadm1' hEq
  exact hK (S := S) (n := n) (mw := mw) (hmw' := hmw') (hC := hC) (hD := hD) (ωH := ωH) (KH := KH) (ω0 := ω0) (K0 := K0) (ωT := ωT) (KT := KT) (a₃ := a₃) (a₅ := a₅) (hmn := hmn) (cset := cset) (bset := bset) (rM := rM) (g := g) (hn := hn) (hlev := hlev) (h3L := h3L) (hR8 := hR8) (hcO := hcO) (hκ := hκ) (hc₁₂ := hc₁₂) (hPF := hPF) (Y := Y) (UY := UY) (UY' := UY') (Tr := Tr) (Tr' := Tr') (v := v) (hcrit := hcrit) (hcur := hcur) (hJ := hJ) (hJ' := hJ') (htr := htr) (hgv := hgv) (hadmY := hadmY) (hadmY' := hadmY') (A := A) (hrowG := (fun C σ' hYs => by
      rw [← critQuad_gauge, transA_cov S n htr A]
      exact HR S hSh hn mw hmw' hC hD hlev hR2 hRMr hML hR8 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔r hG UY _ v hvc (K := 16) (by norm_num) hv16
        (by rw [critQuad_move]; exact hadmY.mono hYs) (by rw [critQuad_gauge]; exact hadmg.mono hYs) cset bset hcO g
        (transA S n Tr A) hATl hs1 hs2)) (hsm := (fun C σ' hYs => by
      have hb := (HD S hSh hn mw hmw' hC hD hlev hR2 hRMr hML hR8 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔d UY _
        (by rw [critQuad_move]; exact hadmY.mono hYs) cset bset hcO hG g).1 (transA S n Tr A) hd1
      have h16 : (0 : ℝ) ≤ 16 * Real.exp (112 * κ₁) := by positivity
      exact (mul_le_mul_of_nonneg_left hb h16).trans hd2)) (hsmg := (fun C σ' hYs => by
      have hb := (HD S hSh hn mw hmw' hC hD hlev hR2 hRMr hML hR8 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔d (UY.gauge v) _
        (hadmg.mono hYs) cset bset hcO hG g).1 (transA S n Tr' A) hd1'
      exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans hd2')) (hsm' := (fun C σ' hYs => by
      have hb := (HD S hSh hn mw hmw' hC hD hlev hR2 hRMr hML hR8 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔d UY' _
        (by rw [critQuad_move]; exact hadmY'.mono hYs) cset bset hcO hG g).1 (transA S n Tr' A) hd1'
      exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans hd2')) (q₁ := q₁) (K₁₂ := K₁₂) (Kf₁ := Kf₁) (A₁ := A₁) (Q := Q) (hSL := hSL) (hSame := hSame) (hϱ := hϱ) (hMQ := hMQ) (hβd := hβd) (h10 := h10) (hM6 := hM6) (hRS := hRS) (hΩ2 := hΩ2) (hLS := hLS) (hmM := hmM) (hn1 := hn1) (OD := OD) (E := E) (βo := βo) (cZ := cZ) (hα₀' := hα₀') (hα₁' := hα₁') (hsmc := hsmc) (C₁₇ := C₁₇) (hC₁₇ := hC₁₇) (h16 := h16) (cc := cc) (gg := gg) (hgw := hgw) (hdec := hdec) (hb := hb) (U₀ := U₀) (U₀' := U₀') (F := F) (F' := F') (hUY := hUY) (hUY' := hUY') (hq := hq) (hq' := hq') (hder := hder) (hα₀ := hα₀) (hα₁ := hα₁) (hα₀a := hα₀a) (hα₁a := hα₁a) (T := T) (hET := hET) (η := η) (hη := hη) (hC1 := hC1) (hC2 := hC2) (hββ := hββ) (hC₁₉ := hC₁₉) (hLT := hLT) (h27T := h27T) (hθ := hθ) (hr := hr) (hc1 := hc1) (hL9 := hL9) (hβ0 := hβ0) (hN := hN) (hN4 := hN4) (hjY := hjY) (hAdY := hAdY) (hRMS := hRMS) (hRMT := hRMT) (hbO := hbO) (hηB := hηB)

end RetainedUnit
end CoreLean
