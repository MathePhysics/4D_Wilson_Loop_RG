module

public import CoreLean.LIIu
public import CoreLean.LANormDefs
public import CoreLean.LAConsts

@[expose] public section

/-! # The fourth term at the charts of two representatives and of a representative and its gauge transform

BALABAN_CORE.tex, proof of `prop:localised-action`(ii). `VpairQ_fourth_both` states `VpairQ_fourth_layer` (two
representatives of one configuration on the bonds of `Y`, `lem:layer-pair`(v)) and `VpairQ_fourth_gauge` (a
representative and its transform by a gauge transformation with values in `G`, `lem:layer-pair`(ii)) with one choice of
the constants, so that the two can be composed: the invariance of the fourth term passes through a chart of the
transformed representative.
* `VpairQ_fourth_both`. -/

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

/-- **The fourth term at the charts of two representatives and of a gauge transform** (see the module
documentation). -/
theorem VpairQ_fourth_both (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∀ cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd : ℝ,
    cdl = LAc.cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl = LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    cdl₂ = LAc.cdl₂ G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl₂ = LAc.Cdl₂ G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    c5' = LAc.c5 G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    B2' = LAc.B2 G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    ϱs = LAc.ϱs G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cj = LAc.Cj G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    c₀ = LAc.c₀ G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    a = LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cct = LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    cr = LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cbr = LAc.Cbr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    cd = LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cbd = LAc.Cbd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    (∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (hSh : hS S = h) {αl₀ αl₁ : ℝ}
 {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
 {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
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
 (A : Form1 N (nn (hS S) S.mT S.k n)) (AT AT' : Form1 N (nn (hS S) S.mT S.k n))
    (hAT : AT = transA S n Tr A) (hAT' : AT' = transA S n Tr' A)
 (q₁ : Quad (TT) N) (K₁₂ : Finset (RetainedSmallField.ConsIdx S n))
 (Kf₁ : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
 (A₁ : Form1 N (nn (hS S) S.mT S.k n))
 -- the old terms and the cubes of the step
 (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
 (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
 (hM6 : 6 ≤ S.L ^ S.mM) (hRS : 27 ≤ S.R) (hΩ2 : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L) (hmM : 1 ≤ S.mM)
 (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
 (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
 RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
 (hsmc : (S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)) ≤ c₀) (C₁₇ : ℝ)
 (hC₁₇ : 0 ≤ C₁₇) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)))) ≤ 1)
 (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), RetainedSmallField.CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1)
 (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
 RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) (RetainedSmallField.baseSite S m k.1))
 (hgw : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', (gg m k).w q U A' = (cc m k).w q U)
 (hdec : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) q U A' →
 ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
 ∀ x ∈ RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1), (gg m k).w q U A' x = wr x * wc x ∧
 ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁))))
 (hb : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U' A', RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) q U' A' →
 sp S.L S.k (m + 1) * RetainedSmallField.sup1On S (RetainedSmallField.cube4 S m k.1) ((gg m k).h q U' A') ≤
 C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 sp S.L S.k (m + 1) ^ (2 : ℕ) * RetainedSmallField.supGradOn S (RetainedSmallField.cube4 S m k.1) (fun _ _ => 1)
 ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 sp S.L S.k (m + 1) ^ (2 : ℕ) * RetainedSmallField.holderGradOn S (RetainedSmallField.cube4 S m k.1) (m + 1)
 (fun _ _ => 1) Q.βd ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 landauFieldNorm (S := RetainedSmallField.derivedSeq S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le (RetainedSmallField.cube0 S m k.1))
 (fun _ _ => 1) (fun _ => 1) ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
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
 -- the old terms are regular terms, and the field bounds at the critical quadruple
 {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
 (T : ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T j).E)
 (η : ℝ) (hη : 0 < η) (hC1 : Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
 (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁)
 (hββ : β = Q.βd) (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ (TT).L) (h27T : 27 ≤ (TT).R) (hθ : 0 < θ)
 (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
 (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ0 : 0 ≤ β)
 (hN : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
 (hjY : 1 ≤ n → ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ (centreYc S n mw hmw' hC Y) →
 n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
 (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
 (hbO : ∀ b ∈ bset, b ∈ bO S n)
 (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g AT + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g AT) ^ (2 : ℕ)))) ≤ η)
 (hR2 : 2 * S.L ≤ (TT).R) (hRMr : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ (3 : ℕ) ≤ S.L ^ mw)
 (hcc : ccube ≤ min cr cd) 
 (hs1 : 16 * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g (AT)) ≤ a7 (hS S) rM)
 (hs2 : 16 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g (AT)) ^ (2 : ℕ)) ≤ a7 (hS S) rM)
 (hd1 : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT) ≤ a7 (hS S) rM)
 (hd1' : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT') ≤ a7 (hS S) rM)
 (hd2 : 16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT)) ^ (2 : ℕ)))) ≤ c₁₂)
 (hd2' : Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT') + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT')) ^ (2 : ℕ)))) ≤ c₁₂) (hmc : Q.mc ≤ S.mM),
    let SY := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' (centreYc S n mw hmw' hC Y)
    ∀ (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) (hYO : (centreYc S n mw hmw' hC Y) ⊆ S.Ω (n + 1))
    (hMw : Q.layer.Mw = (S.L : ℝ) ^ mw) (hRW : Q.layer.RW = RW) (hϱs : ϱs ≤ (S.L : ℝ) ^ mw)
    (cGam cGam' : ℝ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube)
    (hc48 : ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβp : 0 < β) (hβ1 : β < 1)
    (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsmall : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    (h6 : 6 * Cdl * αl₁ ≤ 1 / 8)
    (U V U' : SupportedConfig TY Yf N) (A' A'' : supportBondSet TY Yf → Mat)
    (hUG : ∀ b, U b ∈ G.carrier) (hA'l : ∀ b, A' b ∈ G.lieC) (hV : V = RetainedSmallField.supportMove U A')
    (hPl : ∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y) ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ αl₀ * (a0 S / sp S.L S.k i) ^ (2 : ℕ))
    (hA0 : ∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y) ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b‖ ≤ αl₁)
    (hUG' : ∀ b, U' b ∈ G.carrier) (hA''l : ∀ b, A'' b ∈ G.lieC) (hV' : V = RetainedSmallField.supportMove U' A'')
    (hPl' : ∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y) ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U') μ ν x : Mat) - 1) ≤ αl₀ * (a0 S / sp S.L S.k i) ^ (2 : ℕ))
    (hA0' : ∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y) ∩ S.Ω i)) →
      sp S.L S.k i * ‖A'' b‖ ≤ αl₁)
    (d : RetainedSmallField.SupportChart hG SY Q.P Q.m₁_le (centreYc S n mw hmw' hC Y) U V)
    (d' : RetainedSmallField.SupportChart hG SY Q.P Q.m₁_le (centreYc S n mw hmw' hC Y) U' V)
    (hz1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ *
      (αl₀ + αl₁) + (S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (αl₀ + αl₁) < γ)
    (hUYd : UY = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hUYd' : UY' = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hTrd : Tr = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hTrd' : Tr' = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hvd : v = chartRatio S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d d')
    (hU₀d : U₀ = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hU₀d' : U₀' = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hFd : F = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hFd' : F' = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hJ : ∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC) (hJ' : ∀ μ x, current (aC (TT)) hG UY' μ x ∈ G.lieC)
    (hATl : ∀ ν z, (AT) ν z ∈ G.lieC),
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY'))) K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY' U₀' F') Y A₁ (AT') =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) Y A₁ (AT)) ∧
    (∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (hSh : hS S = h) {αl₀ αl₁ : ℝ}
 {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
 {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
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
 (A : Form1 N (nn (hS S) S.mT S.k n)) (AT AT' : Form1 N (nn (hS S) S.mT S.k n))
    (hAT : AT = transA S n Tr A) (hAT' : AT' = transA S n Tr' A)
 (q₁ : Quad (TT) N) (K₁₂ : Finset (RetainedSmallField.ConsIdx S n))
 (Kf₁ : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
 (A₁ : Form1 N (nn (hS S) S.mT S.k n))
 -- the old terms and the cubes of the step
 (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
 (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
 (hM6 : 6 ≤ S.L ^ S.mM) (hRS : 27 ≤ S.R) (hΩ2 : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L) (hmM : 1 ≤ S.mM)
 (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
 (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
 RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
 (hsmc : (S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)) ≤ c₀) (C₁₇ : ℝ)
 (hC₁₇ : 0 ≤ C₁₇) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)))) ≤ 1)
 (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), RetainedSmallField.CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1)
 (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
 RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) (RetainedSmallField.baseSite S m k.1))
 (hgw : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', (gg m k).w q U A' = (cc m k).w q U)
 (hdec : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) q U A' →
 ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
 ∀ x ∈ RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1), (gg m k).w q U A' x = wr x * wc x ∧
 ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁))))
 (hb : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U' A', RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) q U' A' →
 sp S.L S.k (m + 1) * RetainedSmallField.sup1On S (RetainedSmallField.cube4 S m k.1) ((gg m k).h q U' A') ≤
 C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 sp S.L S.k (m + 1) ^ (2 : ℕ) * RetainedSmallField.supGradOn S (RetainedSmallField.cube4 S m k.1) (fun _ _ => 1)
 ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 sp S.L S.k (m + 1) ^ (2 : ℕ) * RetainedSmallField.holderGradOn S (RetainedSmallField.cube4 S m k.1) (m + 1)
 (fun _ _ => 1) Q.βd ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
 landauFieldNorm (S := RetainedSmallField.derivedSeq S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le (RetainedSmallField.cube0 S m k.1))
 (fun _ _ => 1) (fun _ => 1) ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁)) ∧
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
 -- the old terms are regular terms, and the field bounds at the critical quadruple
 {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
 (T : ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T j).E)
 (η : ℝ) (hη : 0 < η) (hC1 : Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
 (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁)
 (hββ : β = Q.βd) (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ (TT).L) (h27T : 27 ≤ (TT).R) (hθ : 0 < θ)
 (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
 (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ0 : 0 ≤ β)
 (hN : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
 (hjY : 1 ≤ n → ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ (centreYc S n mw hmw' hC Y) →
 n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
 (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
 (hbO : ∀ b ∈ bset, b ∈ bO S n)
 (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g AT + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g AT) ^ (2 : ℕ)))) ≤ η)
 (hR2 : 2 * S.L ≤ (TT).R) (hRMr : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ (3 : ℕ) ≤ S.L ^ mw)
 (hcc : ccube ≤ min cr cd) 
 (hs1 : 16 * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g (AT)) ≤ a7 (hS S) rM)
 (hs2 : 16 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g (AT)) ^ (2 : ℕ)) ≤ a7 (hS S) rM)
 (hd1 : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT) ≤ a7 (hS S) rM)
 (hd1' : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT') ≤ a7 (hS S) rM)
 (hd2 : 16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT)) ^ (2 : ℕ)))) ≤ c₁₂)
 (hd2' : Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT') + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT')) ^ (2 : ℕ)))) ≤ c₁₂) (hmc : Q.mc ≤ S.mM),
    let SY := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' (centreYc S n mw hmw' hC Y)
    ∀ (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) (hYO : (centreYc S n mw hmw' hC Y) ⊆ S.Ω (n + 1))
    (hMw : Q.layer.Mw = (S.L : ℝ) ^ mw) (hRW : Q.layer.RW = RW) (hϱs : ϱs ≤ (S.L : ℝ) ^ mw)
    (cGam cGam' : ℝ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube)
    (hc48 : ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβp : 0 < β) (hβ1 : β < 1)
    (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsmall : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    (h6 : 6 * Cdl * αl₁ ≤ 1 / 8)
    (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat)
    (hUG : ∀ b, U b ∈ G.carrier) (hA'l : ∀ b, A' b ∈ G.lieC) (hV : V = RetainedSmallField.supportMove U A')
    (hPl : ∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y) ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ αl₀ * (a0 S / sp S.L S.k i) ^ (2 : ℕ))
    (hA0 : ∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y) ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b‖ ≤ αl₁)
    (k : Site (SequenceAverages.N0 TY) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hk : ∀ x, k x ∈ G.carrier)
    (d : RetainedSmallField.SupportChart hG SY Q.P Q.m₁_le (centreYc S n mw hmw' hC Y) U V)
    (d' : RetainedSmallField.SupportChart hG SY Q.P Q.m₁_le (centreYc S n mw hmw' hC Y) (RetainedSmallField.supportGauge U k)
      (RetainedSmallField.supportGauge V k))
    (hz1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ *
      (αl₀ + αl₁) + (S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (αl₀ + αl₁) < γ)
    (hUYd : UY = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hUYd' : UY' = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hTrd : Tr = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hTrd' : Tr' = fun x => v x * chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d x)
    (hvd : v = fun x => (d'.wB x)⁻¹ * RetainedSmallField.blockConst TY k x * d.wB x)
    (hU₀d : U₀ = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hU₀d' : U₀' = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hFd : F = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hFd' : F' = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hJ : ∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC) (hJ' : ∀ μ x, current (aC (TT)) hG UY' μ x ∈ G.lieC)
    (hATl : ∀ ν z, (AT) ν z ∈ G.lieC),
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY'))) K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY' U₀' F') Y A₁ (AT') =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) Y A₁ (AT)) := by
  intro cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  obtain ⟨hcdl, hCdl, hLP⟩ :=
    LAc.choose2' (RetainedSmallField.layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀)
      hcdlE hCdlE
  obtain ⟨hcdl₂, hCdl₂, hc5', hB2', hCj, hDPA⟩ :=
    LAc.choose6' (RetainedSmallField.domain_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)
      hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE
  obtain ⟨hc₀, ha, hCct, hcr, hCbr, hcd, hCbd, hRL, hK⟩ :=
    LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM)
      hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  refine ⟨?_, ?_⟩
  · intro S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY UY' Tr Tr' v A AT AT' hAT hAT' q₁ K₁₂ Kf₁ A₁ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ U₀' F F' α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1 hs2 hd1 hd1' hd2 hd2' hmc SY TY Yf hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 U V U' A' A'' hUG hA'l hV hPl hA0 hUG' hA''l hV' hPl' hA0' d d' hz1 hz2 hz3 hJγ hUYd hUYd' hTrd hTrd' hvd hU₀d hU₀d' hFd hFd' hJ hJ' hATl
    subst hAT hAT' hUYd hUYd' hTrd hTrd' hvd hU₀d hU₀d' hFd hFd'
    have hYcube : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
      rw [GridMaps.gridSide_eq_piSide]
      exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))), fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
    obtain ⟨-, -, -, hIV, hV5⟩ := hLP S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁
      (hsmall.trans (min_le_left _ _)) U V A' hUG hA'l hV hPl hA0
    obtain ⟨-, -, -, hIV', -⟩ := hLP S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁
      (hsmall.trans (min_le_left _ _)) U' V A'' hUG' hA''l hV' hPl' hA0'
    obtain ⟨hcrit, hcur, htr, -, -, ⟨μv, hμv⟩, -⟩ := hV5 U' A'' hUG' hA''l hV' hPl' hA0' d d'
    obtain ⟨-, hadmY, hAdY₀⟩ := hDPA S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ h10 mw RW hmw' hMw hRW hϱs hC hM hR hD
      ccube cE cGam cGam' γ β RX hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 (centreYc S n mw hmw' hC Y) hYcube hYO αl₀ αl₁ hαl₀ hαl₁
      (hsmall.trans (min_le_right _ _)) U V A' hUG (fun b => by rw [hV]; rfl) hA'l hPl hA0 d hz1 hz2 hz3 hJγ
    have hAdY := fun γ' h1 h2 Z => RetainedSmallField.hol_bound_two (hAdY₀ γ' h1 h2 Z)
    obtain ⟨-, hadmY', -⟩ := hDPA S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ h10 mw RW hmw' hMw hRW hϱs hC hM hR hD
      ccube cE cGam cGam' γ β RX hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 (centreYc S n mw hmw' hC Y) hYcube hYO αl₀ αl₁ hαl₀ hαl₁
      (hsmall.trans (min_le_right _ _)) U' V A'' hUG' (fun b => by rw [hV']; rfl) hA''l hPl' hA0' d' hz1 hz2 hz3 hJγ
    have h5 : ∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
        RetainedSmallField.cube0 S n k.1 ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
        RetainedSmallField.tildeIter S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) 5 (RetainedSmallField.stepCube S n k.1) ⊆
          RetainedSmallField.tildeNeg S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) 2 (centreYc S n mw hmw' hC Y) := fun k h0 => by
      rw [GridMaps.gridSide_eq_piSide]
      exact h0
    exact hK (S := S) (n := n) (mw := mw) (hmw' := hmw') (hC := hC) (hSh := hSh) (hD := hD) (ωH := ωH) (KH := KH) (ω0 := ω0) (K0 := K0) (ωT := ωT) (KT := KT) (a₃ := a₃) (a₅ := a₅) (hmn := hmn) (cset := cset) (bset := bset) (g := g) (hn := hn) (hlev := hlev) (h3L := h3L) (hR8 := hR8) (hcO := hcO) (hκ := hκ) (hc₁₂ := hc₁₂) (hPF := hPF) (Y := Y) (hYp := critRegion_self S n mw hmw' hC hD RW hn.le hmM hmn _) (UY := d.critical) (UY' := d'.critical) (Tr := d.transport) (Tr' := d'.transport) (v := (fun x => (d'.wB x)⁻¹ * d.wB x)) (hcrit := hcrit) (hcur := hcur) (hJ := hJ) (hJ' := hJ') (htr := htr) (hgv := (fun x => ⟨1, μv x, G.carrier.one_mem, (hμv x).1, (hμv x).2.1.trans h6, by rw [one_mul]; exact (hμv x).2.2⟩)) (hadmY := (by have hh := hadmY; rw [GridMaps.gridSide_eq_piSide] at hh; exact hh)) (hadmY' := (by have hh := hadmY'; rw [GridMaps.gridSide_eq_piSide] at hh; exact hh)) (A := A) (q₁ := q₁) (K₁₂ := K₁₂) (K₃ := RetainedSmallField.consK3top S n) (hK₃ := RetainedSmallField.consK3top_sub S n) (Kf₁ := Kf₁) (A₁ := A₁) (Q := Q) (hSL := hSL) (hSame := hSame) (hϱ := hϱ) (hMQ := hMQ) (hβd := hβd) (h10 := h10) (hM6 := hM6) (hRS := hRS) (hΩ2 := hΩ2) (hLS := hLS) (hmM := hmM) (OD := OD) (E := E) (βo := βo) (cZ := cZ) (hα₀' := (by positivity)) (hα₁' := (by positivity)) (hsmc := hsmc) (C₁₇ := C₁₇) (hC₁₇ := hC₁₇) (h16 := h16) (cc := cc) (gg := gg) (hgw := hgw) (hdec := hdec) (hb := hb) (U₀ := (supportedConfigValue TY Yf d.U₀)) (U₀' := (supportedConfigValue TY Yf d'.U₀)) (F := d.field) (F' := d'.field) (hUY := rfl) (hUY' := rfl) (hq := (fun m k hmk h0 => by have hm := level_of_mem_consK3top hmk; subst hm; exact (hIV (n + 1) (by omega) le_rfl (Nat.succ_le_of_lt hn) _ (RetainedSmallField.isScaleCube_stepCube S n k.1) k.2 (h5 k h0) d).1)) (hq' := (fun m k hmk h0 => by have hm := level_of_mem_consK3top hmk; subst hm; exact (hIV' (n + 1) (by omega) le_rfl (Nat.succ_le_of_lt hn) _ (RetainedSmallField.isScaleCube_stepCube S n k.1) k.2 (h5 k h0) d').1)) (hder := (fun m k hmk h0 => by have hm := level_of_mem_consK3top hmk; subst hm; exact (hIV (n + 1) (by omega) le_rfl (Nat.succ_le_of_lt hn) _ (RetainedSmallField.isScaleCube_stepCube S n k.1) k.2 (h5 k h0) d).2.1)) (hα₀ := hα₀) (hα₁ := hα₁) (hα₀a := hα₀a) (hα₁a := hα₁a) (T := T) (hET := hET) (η := η) (hη := hη) (hC1 := hC1) (hC2 := hC2) (hββ := hββ) (hC₁₉ := hC₁₉) (hLT := hLT) (h27T := h27T) (hθ := hθ) (hr := hr) (hc1 := hc1) (hL9 := hL9) (hβ0 := hβ0) (hN := hN) (hN4 := hN4) (hjm := top_cube_scales S n mw hmw' hC hmn hn Y hjY) (hAdK := (top_cube_transports S n mw hmw' hC hn Y _ (fun γ' hγ hlen Z => hAdY γ' (fun b hb => by have hh := hγ b hb; rw [GridMaps.gridSide_eq_piSide]; exact hh) hlen Z))) (hRMS := hRMS) (hRMT := hRMT) (hbO := hbO) (hBb0 := rowsSize_nonneg hG (hS S) rM hCbd (norm_nonneg _)) (hηB := hηB) (hBbR := fun _ _ _ _ _ hYs => hRL.crit S n mw hmw' hC hSh hn hD hlev hR2 hRMr hML hR8
    (hcc.trans (min_le_right _ _)) (by have hh := hadmY; rw [GridMaps.gridSide_eq_piSide] at hh; exact hh) hYs hcO hd1) (hR2 := hR2) (hRMr := hRMr) (hML := hML) (hcc := hcc) (hATl := hATl) (hs1 := hs1) (hs2 := hs2) (hd1 := hd1) (hd1' := hd1') (hd2 := hd2) (hd2' := hd2')
  · intro S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY UY' Tr Tr' v A AT AT' hAT hAT' q₁ K₁₂ Kf₁ A₁ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ U₀' F F' α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1 hs2 hd1 hd1' hd2 hd2' hmc SY TY Yf hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 U V A' hUG hA'l hV hPl hA0 k hk d d' hz1 hz2 hz3 hJγ hUYd hUYd' hTrd hTrd' hvd hU₀d hU₀d' hFd hFd' hJ hJ' hATl
    subst hAT hAT' hUYd hUYd' hTrd hTrd' hvd hU₀d hU₀d' hFd hFd'
    have hYcube : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
      rw [GridMaps.gridSide_eq_piSide]
      exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))), fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
    obtain ⟨-, hII, -, hIV, -⟩ := hLP S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁
      (hsmall.trans (min_le_left _ _)) U V A' hUG hA'l hV hPl hA0
    -- the transformed pair satisfies the hypotheses of `lem:layer-pair` with the same `α₀`, `α₁`
    have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
    have hVk : RetainedSmallField.supportGauge V k =
        RetainedSmallField.supportMove (RetainedSmallField.supportGauge U k) (RetainedSmallField.adK TY k A') := by
      rw [hV, RetainedSmallField.supportGauge_supportMove]
    have hUkG : ∀ b, RetainedSmallField.supportGauge U k b ∈ G.carrier := fun b => by
      rw [RetainedSmallField.supportGauge_apply]
      exact G.carrier.mul_mem (G.carrier.mul_mem (hk _) (hUG b)) (G.carrier.inv_mem (hk _))
    have hAkl : ∀ b, RetainedSmallField.adK TY k A' b ∈ G.lieC := fun b =>
      GaugeGroup.Ad_mem_lieC hG (hComplex (hk _)) (hA'l b)
    have hPlk : ∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y) ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf (RetainedSmallField.supportGauge U k)) μ ν x : Mat) - 1) ≤
          αl₀ * (a0 S / sp S.L S.k i) ^ (2 : ℕ) := fun i hi μ ν x hμν hP => by
      have hsub : SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y) ∩ S.Ω i) ⊆ Yf := fun z hz => hz.1
      rw [RetainedSmallField.supportGauge_plaq_hs TY hsub U k hP (hk x)]
      exact hPl i hi μ ν x hμν hP
    have hAkb : ∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf,
        b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y) ∩ S.Ω i)) →
          sp S.L S.k i * ‖RetainedSmallField.adK TY k A' b‖ ≤ αl₁ := fun i hi b hb => by
      rw [RetainedSmallField.adK, GaugeGroup.opNorm_Ad (hk _)]
      exact hA0 i hi b hb
    obtain ⟨-, -, -, hIV', -⟩ := hLP S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁
      (hsmall.trans (min_le_left _ _)) (RetainedSmallField.supportGauge U k) (RetainedSmallField.supportGauge V k)
      (RetainedSmallField.adK TY k A') hUkG hAkl hVk hPlk hAkb
    obtain ⟨hcrit, hcur, -, -, ⟨μv, hμv⟩, -⟩ := hII k hk d d'
    obtain ⟨-, hadmY, hAdY₀⟩ := hDPA S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ h10 mw RW hmw' hMw hRW hϱs hC hM hR hD
      ccube cE cGam cGam' γ β RX hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 (centreYc S n mw hmw' hC Y) hYcube hYO αl₀ αl₁ hαl₀ hαl₁
      (hsmall.trans (min_le_right _ _)) U V A' hUG (fun b => by rw [hV]; rfl) hA'l hPl hA0 d hz1 hz2 hz3 hJγ
    have hAdY := fun γ' h1 h2 Z => RetainedSmallField.hol_bound_two (hAdY₀ γ' h1 h2 Z)
    obtain ⟨-, hadmY', -⟩ := hDPA S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ h10 mw RW hmw' hMw hRW hϱs hC hM hR hD
      ccube cE cGam cGam' γ β RX hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 (centreYc S n mw hmw' hC Y) hYcube hYO αl₀ αl₁ hαl₀ hαl₁
      (hsmall.trans (min_le_right _ _)) (RetainedSmallField.supportGauge U k) (RetainedSmallField.supportGauge V k)
      (RetainedSmallField.adK TY k A') hUkG (fun b => by rw [hVk]; rfl) hAkl hPlk hAkb d' hz1 hz2 hz3 hJγ
    have h5 : ∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
        RetainedSmallField.cube0 S n k.1 ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
        RetainedSmallField.tildeIter S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) 5 (RetainedSmallField.stepCube S n k.1) ⊆
          RetainedSmallField.tildeNeg S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) 2 (centreYc S n mw hmw' hC Y) := fun k h0 => by
      rw [GridMaps.gridSide_eq_piSide]
      exact h0
    exact hK (S := S) (n := n) (mw := mw) (hmw' := hmw') (hC := hC) (hSh := hSh) (hD := hD) (ωH := ωH) (KH := KH) (ω0 := ω0) (K0 := K0) (ωT := ωT) (KT := KT) (a₃ := a₃) (a₅ := a₅) (hmn := hmn) (cset := cset) (bset := bset) (g := g) (hn := hn) (hlev := hlev) (h3L := h3L) (hR8 := hR8) (hcO := hcO) (hκ := hκ) (hc₁₂ := hc₁₂) (hPF := hPF) (Y := Y) (hYp := critRegion_self S n mw hmw' hC hD RW hn.le hmM hmn _) (UY := d.critical) (UY' := d'.critical) (Tr := d.transport) (Tr' := (fun x => (fun x => (d'.wB x)⁻¹ * RetainedSmallField.blockConst TY k x * d.wB x) x * d.transport x)) (v := (fun x => (d'.wB x)⁻¹ * RetainedSmallField.blockConst TY k x * d.wB x)) (hcrit := hcrit) (hcur := hcur) (hJ := hJ) (hJ' := hJ') (htr := fun x => rfl) (hgv := (fun x => ⟨RetainedSmallField.blockConst TY k x, μv x, hk _, (hμv x).1, (hμv x).2.1.trans h6, (hμv x).2.2⟩)) (hadmY := (by have hh := hadmY; rw [GridMaps.gridSide_eq_piSide] at hh; exact hh)) (hadmY' := (by have hh := hadmY'; rw [GridMaps.gridSide_eq_piSide] at hh; exact hh)) (A := A) (q₁ := q₁) (K₁₂ := K₁₂) (K₃ := RetainedSmallField.consK3top S n) (hK₃ := RetainedSmallField.consK3top_sub S n) (Kf₁ := Kf₁) (A₁ := A₁) (Q := Q) (hSL := hSL) (hSame := hSame) (hϱ := hϱ) (hMQ := hMQ) (hβd := hβd) (h10 := h10) (hM6 := hM6) (hRS := hRS) (hΩ2 := hΩ2) (hLS := hLS) (hmM := hmM) (OD := OD) (E := E) (βo := βo) (cZ := cZ) (hα₀' := (by positivity)) (hα₁' := (by positivity)) (hsmc := hsmc) (C₁₇ := C₁₇) (hC₁₇ := hC₁₇) (h16 := h16) (cc := cc) (gg := gg) (hgw := hgw) (hdec := hdec) (hb := hb) (U₀ := (supportedConfigValue TY Yf d.U₀)) (U₀' := (supportedConfigValue TY Yf d'.U₀)) (F := d.field) (F' := d'.field) (hUY := rfl) (hUY' := rfl) (hq := (fun m k hmk h0 => by have hm := level_of_mem_consK3top hmk; subst hm; exact (hIV (n + 1) (by omega) le_rfl (Nat.succ_le_of_lt hn) _ (RetainedSmallField.isScaleCube_stepCube S n k.1) k.2 (h5 k h0) d).1)) (hq' := (fun m k hmk h0 => by have hm := level_of_mem_consK3top hmk; subst hm; exact (hIV' (n + 1) (by omega) le_rfl (Nat.succ_le_of_lt hn) _ (RetainedSmallField.isScaleCube_stepCube S n k.1) k.2 (h5 k h0) d').1)) (hder := (fun m k hmk h0 => by have hm := level_of_mem_consK3top hmk; subst hm; exact (hIV (n + 1) (by omega) le_rfl (Nat.succ_le_of_lt hn) _ (RetainedSmallField.isScaleCube_stepCube S n k.1) k.2 (h5 k h0) d).2.1)) (hα₀ := hα₀) (hα₁ := hα₁) (hα₀a := hα₀a) (hα₁a := hα₁a) (T := T) (hET := hET) (η := η) (hη := hη) (hC1 := hC1) (hC2 := hC2) (hββ := hββ) (hC₁₉ := hC₁₉) (hLT := hLT) (h27T := h27T) (hθ := hθ) (hr := hr) (hc1 := hc1) (hL9 := hL9) (hβ0 := hβ0) (hN := hN) (hN4 := hN4) (hjm := top_cube_scales S n mw hmw' hC hmn hn Y hjY) (hAdK := (top_cube_transports S n mw hmw' hC hn Y _ (fun γ' hγ hlen Z => hAdY γ' (fun b hb => by have hh := hγ b hb; rw [GridMaps.gridSide_eq_piSide]; exact hh) hlen Z))) (hRMS := hRMS) (hRMT := hRMT) (hbO := hbO) (hBb0 := rowsSize_nonneg hG (hS S) rM hCbd (norm_nonneg _)) (hηB := hηB) (hBbR := fun _ _ _ _ _ hYs => hRL.crit S n mw hmw' hC hSh hn hD hlev hR2 hRMr hML hR8
    (hcc.trans (min_le_right _ _)) (by have hh := hadmY; rw [GridMaps.gridSide_eq_piSide] at hh; exact hh) hYs hcO hd1) (hR2 := hR2) (hRMr := hRMr) (hML := hML) (hcc := hcc) (hATl := hATl) (hs1 := hs1) (hs2 := hs2) (hd1 := hd1) (hd1' := hd1') (hd2 := hd2) (hd2' := hd2')

end RetainedUnit
end CoreLean
