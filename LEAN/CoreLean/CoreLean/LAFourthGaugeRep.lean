module

public import CoreLean.LATransBound
public import CoreLean.LAFourthBoth
public import CoreLean.LATransGauge
public import CoreLean.LAGFormGauge

@[expose] public section

/-! # The fourth term at representatives of a pair and of its gauge transform

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "The fourth is invariant by Lemma `lem:domain-pair`(ii) and Lemma
`lem:cube-terms`(v)." At a representative `(U, A')` of a pair `q` on `Z` and a representative `(U', A'')` of a pair `q'`
on `Z'` whose configuration on the bonds of `Y` is the transform `V^k` of that of `q` by `k` with values in `G`
(`hVV`), the fourth term of `eq:potential-pair` formed with the chart `d'` of `q'` and the function `Ad_kA` equals that
formed with the chart `d` of `q` and `A`. The proof passes through a chart `dk` of the transformed restriction
`(U^k, V^k)` (`chart_gauge_facts`): `d'` and `dk` are charts of two representatives of `V^k` (`lem:layer-pair`(v)), and
`dk` is a chart of the transform of the restriction of `d` (`lem:layer-pair`(ii)), whose transports `T_k = uTk⁻¹` give
`A^{T_k}` at `Ad_kA` equal to `A^{uT}` (`transA_gauge`); both steps are `VpairQ_fourth_both`. The smallness of the three
transported functions follows from that of `3‖gA‖` (`norm_transA_le`, `gFormNorm_AdF_le`).
* `VpairQ_fourth_gauge_rep`. -/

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

/-- **The fourth term at representatives of a pair and of its gauge transform** (see the module
documentation). -/
theorem VpairQ_fourth_gauge_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∀ ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd : ℝ,
    ct = LAc.ctG G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    cG = LAc.cG G hG hGc hconn R₀ P₀ hP₀ →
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
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (hSh : hS S = h) {αl₀ αl₁ : ℝ}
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
 (UY UY' : Config N (SequenceAverages.N0 (TT))) (Tr Tr' : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
 (A : Form1 N (nn (hS S) S.mT S.k n)) (AT : Form1 N (nn (hS S) S.mT S.k n))
    (hAT : AT = transA S n Tr A)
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
 (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ η)
 (hR2 : 2 * S.L ≤ (TT).R) (hRMr : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ (3 : ℕ) ≤ S.L ^ mw)
 (hcc : ccube ≤ min cr cd) 
 (hs1A : 16 * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * (3 * gFormNorm S n g A)) ≤ a7 (hS S) rM)
 (hs2A : 16 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)) ≤ a7 (hS S) rM)
 (hd1A : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) ≤ a7 (hS S) rM)
 (hd2A : 16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂) (hmc : Q.mc ≤ S.mM),
    let SY := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' (centreYc S n mw hmw' hC Y)
    ∀ (k : Site (SequenceAverages.N0 TY) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hk : ∀ x, k x ∈ G.carrier)
    (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) (hYO : (centreYc S n mw hmw' hC Y) ⊆ S.Ω (n + 1))
    (hMw : Q.layer.Mw = (S.L : ℝ) ^ mw) (hRW : Q.layer.RW = RW) (hϱs : ϱs ≤ (S.L : ℝ) ^ mw)
    (cGam cGam' : ℝ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube)
    (hc48 : ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβp : 0 < β) (hβ1 : β < 1)
    (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsmall : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    (h6 : 6 * Cdl * αl₁ ≤ 1 / 8)
    (Z : Set (Tor (ellT S.L S.mT))) (hYZ : (centreYc S n mw hmw' hC Y) ⊆ Z) (q : RetainedSmallField.PairOn (N := N) S Z)
    (Z' : Set (Tor (ellT S.L S.mT))) (hYZ' : (centreYc S n mw hmw' hC Y) ⊆ Z')
    (q' : RetainedSmallField.PairOn (N := N) S Z')
    (Ux : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (Ux' : SupportedConfig S (RetainedSmallField.fineSet S Z') N)
    (A'X : RetainedSmallField.XBonds S Z → Mat) (A'X' : RetainedSmallField.XBonds S Z' → Mat) {γr γr' : ℝ}
    (hRp : RetainedSmallField.PairSpaceRep Q (n + 1) Z αl₀ αl₁ γr q Ux A'X)
    (hRp' : RetainedSmallField.PairSpaceRep Q (n + 1) Z' αl₀ αl₁ γr' q' Ux' A'X'),
    let U : SupportedConfig TY Yf N := restrictSupport TY Yf (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux)
    let U' : SupportedConfig TY Yf N := restrictSupport TY Yf (supportedConfigValue S (RetainedSmallField.fineSet S Z') Ux')
    let V : SupportedConfig TY Yf N := restrictSupport TY Yf (RetainedSmallField.pairConfig S q)
    restrictSupport TY Yf (RetainedSmallField.pairConfig S q') = RetainedSmallField.supportGauge V k →
    ∀ (d : RetainedSmallField.SupportChart hG SY Q.P Q.m₁_le (centreYc S n mw hmw' hC Y) U V)
    (d' : RetainedSmallField.SupportChart hG SY Q.P Q.m₁_le (centreYc S n mw hmw' hC Y) U' (RetainedSmallField.supportGauge V k))
    (hz1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ *
      (αl₀ + αl₁) + (S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (αl₀ + αl₁) < γ)
    (hUYd : UY = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hUYd' : UY' = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hTrd : Tr = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hTrd' : Tr' = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hU₀d : U₀ = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hU₀d' : U₀' = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hFd : F = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hFd' : F' = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hAl : ∀ ν z, A ν z ∈ G.lieC) (hsmG : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ cG)
    (hsmT : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ ct),
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY'))) K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY' U₀' F') Y A₁ (transA S n Tr' (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A)) =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) Y A₁ (AT) := by
  intro ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  obtain ⟨hc₀, ha, hCct, hcr, hCbr, hcd, hCbd, -⟩ :=
    LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM)
      hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  obtain ⟨hct, hCF⟩ :=
    LAc.choose1' (RetainedSmallField.chart_gauge_facts G hG hGc hconn R₀ hR₀ P₀ hP₀)
      hctE
  obtain ⟨hcG, hCL⟩ :=
    LAc.choose1' (RetainedSmallField.chart_lieC G hG hGc hconn R₀ P₀ hP₀)
      hcGE
  obtain ⟨hLay, hGau⟩ := VpairQ_fourth_both G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY UY' Tr Tr' A AT hAT q₁ K₁₂ Kf₁ A₁ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ U₀' F F' α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1A hs2A hd1A hd2A hmc SY TY Yf k hk hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ q Z' hYZ' q' Ux Ux' A'X A'X' γr γr' hRp hRp' U U' V hVV d d' hz1 hz2 hz3 hJγ hUYd hUYd' hTrd hTrd' hU₀d hU₀d' hFd hFd' hAl hsmG hsmT
  subst hAT hUYd hUYd' hTrd hTrd' hU₀d hU₀d' hFd hFd'
  have hYcube : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))), fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  -- the restrictions of the two representatives satisfy the hypotheses of `lem:layer-pair` (`rep_layer_hyps_S`)
  obtain ⟨hUG, hA'l, hPl, hA0, hrep⟩ := RetainedSmallField.rep_layer_hyps_S S Q n hn hmc hRS hYZ hαl₀.le hRp
  obtain ⟨hUG', hA''l, hPl', hA0', hrep'⟩ := RetainedSmallField.rep_layer_hyps_S S Q n hn hmc hRS hYZ' hαl₀.le hRp'
  have hV : V = RetainedSmallField.supportMove U (fun b => RetainedSmallField.formValue S Z A'X b.val.1 b.val.2) := funext fun b => (hrep b).symm
  have hV' : (RetainedSmallField.supportGauge V k) = RetainedSmallField.supportMove U' (fun b => RetainedSmallField.formValue S Z' A'X' b.val.1 b.val.2) :=
    funext fun b => ((hrep' b).trans (congrFun hVV b)).symm
  -- the transformed restriction satisfies them with the same `α₀`, `α₁`
  have hVk : (RetainedSmallField.supportGauge V k) = RetainedSmallField.supportMove (RetainedSmallField.supportGauge U k) (RetainedSmallField.adK TY k (fun b => RetainedSmallField.formValue S Z A'X b.val.1 b.val.2)) := by
    rw [hV, RetainedSmallField.supportGauge_supportMove]
  have hUkG : ∀ b, (RetainedSmallField.supportGauge U k) b ∈ G.carrier := fun b => by
    rw [RetainedSmallField.supportGauge_apply]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hk _) (hUG b)) (G.carrier.inv_mem (hk _))
  have hAkl : ∀ b, (RetainedSmallField.adK TY k (fun b => RetainedSmallField.formValue S Z A'X b.val.1 b.val.2)) b ∈ G.lieC := fun b => GaugeGroup.Ad_mem_lieC hG (hComplex (hk _)) (hA'l b)
  have hPlk : ∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y) ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf (RetainedSmallField.supportGauge U k)) μ ν x : Mat) - 1) ≤ αl₀ * (a0 S / sp S.L S.k i) ^ 2 :=
    fun i hi μ ν x hμν hP => by
      have hsub : SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y) ∩ S.Ω i) ⊆ Yf := fun z hz => hz.1
      rw [RetainedSmallField.supportGauge_plaq_hs TY hsub U k hP (hk x)]
      exact hPl i hi μ ν x hμν hP
  have hAkb : ∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf,
      b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y) ∩ S.Ω i)) → sp S.L S.k i * ‖(RetainedSmallField.adK TY k (fun b => RetainedSmallField.formValue S Z A'X b.val.1 b.val.2)) b‖ ≤ αl₁ :=
    fun i hi b hb => by
      rw [RetainedSmallField.adK, GaugeGroup.opNorm_Ad (hk _)]
      exact hA0 i hi b hb
  -- a chart of the transformed restriction, the transports, and the charts in `G^c`
  obtain ⟨-, hAdd, hkF⟩ := hCF S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁ hsmT U V (fun b => RetainedSmallField.formValue S Z A'X b.val.1 b.val.2) hUG hA'l hV hPl hA0
  obtain ⟨⟨dk⟩, htrk⟩ := hkF k hk
  obtain ⟨-, hAdd', -⟩ := hCF S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁ hsmT U' (RetainedSmallField.supportGauge V k) (fun b => RetainedSmallField.formValue S Z' A'X' b.val.1 b.val.2) hUG' hA''l hV' hPl' hA0'
  obtain ⟨-, hAdk, -⟩ := hCF S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁ hsmT (RetainedSmallField.supportGauge U k) (RetainedSmallField.supportGauge V k) (RetainedSmallField.adK TY k (fun b => RetainedSmallField.formValue S Z A'X b.val.1 b.val.2)) hUkG hAkl hVk hPlk hAkb
  obtain ⟨-, hcrit, htr⟩ := hCL S n Q hSL hSame hϱ hn hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁ hsmG U V (fun b => RetainedSmallField.formValue S Z A'X b.val.1 b.val.2) hUG hA'l hV hPl hA0 d
  obtain ⟨-, hcrit', htr'⟩ := hCL S n Q hSL hSame hϱ hn hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁ hsmG U' (RetainedSmallField.supportGauge V k) (fun b => RetainedSmallField.formValue S Z' A'X' b.val.1 b.val.2) hUG' hA''l hV' hPl' hA0' d'
  obtain ⟨-, hcritk, -⟩ := hCL S n Q hSL hSame hϱ hn hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁ hsmG (RetainedSmallField.supportGauge U k) (RetainedSmallField.supportGauge V k) (RetainedSmallField.adK TY k (fun b => RetainedSmallField.formValue S Z A'X b.val.1 b.val.2)) hUkG hAkl hVk hPlk hAkb dk
  have hAsl : ∀ ν z, (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) ν z ∈ G.lieC := fun ν z => GaugeGroup.Ad_mem_lieC hG (hComplex (hk _)) (hAl ν z)
  -- `A^T` at the three charts is at most `3‖gA‖` (`norm_transA_le`, `gFormNorm_AdF_le`)
  have hAk := gFormNorm_AdF_le G S n hk g A
  have hNd : gFormNorm S n g (transA S n d.transport A) ≤ 3 * gFormNorm S n g A :=
    norm_transA_le S n (fun x W => hAdd d x W) g A
  have hN' : gFormNorm S n g (transA S n d'.transport (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A)) ≤ 3 * gFormNorm S n g A :=
    (norm_transA_le S n (fun x W => hAdd' d' x W) g _).trans (mul_le_mul_of_nonneg_left hAk (by norm_num))
  have hNk : gFormNorm S n g (transA S n dk.transport (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A)) ≤ 3 * gFormNorm S n g A :=
    (norm_transA_le S n (fun x W => hAdk dk x W) g _).trans (mul_le_mul_of_nonneg_left hAk (by norm_num))
  have hmid : transA S n (fun x => (fun x => (dk.wB x)⁻¹ * RetainedSmallField.blockConst TY k x * d.wB x) x * d.transport x) A = transA S n dk.transport (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) :=
    (transA_gauge S n (u := (fun x => (dk.wB x)⁻¹ * RetainedSmallField.blockConst TY k x * d.wB x)) (fun x => htrk d dk x) A).symm
  have hNm : gFormNorm S n g (transA S n (fun x => (fun x => (dk.wB x)⁻¹ * RetainedSmallField.blockConst TY k x * d.wB x) x * d.transport x) A) ≤ 3 * gFormNorm S n g A := by rw [hmid]; exact hNk
  -- the smallness conditions at a function of size at most `3‖gA‖`
  have hL0 : (0 : ℝ) ≤ Lr (hS S) := Nat.cast_nonneg _
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hP : 0 ≤ lieCProjNorm hG := norm_nonneg _
  have hbr : 0 ≤ 1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr := by positivity
  have hbd : 0 ≤ 1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd := by positivity
  have hb2 : 0 ≤ 2 * Lr (hS S) ^ (3 : ℕ) := by positivity
  have he : 0 ≤ Real.exp (112 * κ₁) := (Real.exp_pos _).le
  have he16 : 0 ≤ 16 * Real.exp (112 * κ₁) := by positivity
  have h3y : 0 ≤ 3 * gFormNorm S n g A := by have := norm_nonneg ((g : ℂ) • A); unfold gFormNorm; positivity
  have hX0 : 0 ≤ Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) :=
    mul_nonneg he (mul_nonneg hP (add_nonneg (mul_nonneg hbd h3y) (mul_nonneg hb2 (mul_nonneg hCul (sq_nonneg _)))))
  have hd2A' : Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂ := by
    linarith only [hX0, hd2A]
  -- the bound of the rows at a function of size at most `3‖gA‖`
  have hsη : ∀ X : Form1 N (nn (hS S) S.mT S.k n), gFormNorm S n g X ≤ 3 * gFormNorm S n g A →
      20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g X + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g X) ^ (2 : ℕ)))) ≤ η := fun X hX =>
    (small_mono_three hP hbd hb2 hCul (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₁₉) hc1) (Real.exp_pos _).le)
      (norm_nonneg _) hX).trans hηB
  have hsm : ∀ X : Form1 N (nn (hS S) S.mT S.k n), gFormNorm S n g X ≤ 3 * gFormNorm S n g A →
      (16 * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g (X)) ≤ a7 (hS S) rM) ∧ (16 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g (X)) ^ (2 : ℕ)) ≤ a7 (hS S) rM) ∧ ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (X) ≤ a7 (hS S) rM) ∧ (16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (X) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (X)) ^ (2 : ℕ)))) ≤ c₁₂) ∧ (Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (X) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (X)) ^ (2 : ℕ)))) ≤ c₁₂) := fun X hX => by
    have h0 : 0 ≤ gFormNorm S n g X := norm_nonneg _
    exact ⟨(small_mono_one hbr (by norm_num : (0 : ℝ) ≤ 16) hX).trans hs1A,
      (small_mono_two hbr hCul (by norm_num : (0 : ℝ) ≤ 16) h0 hX).trans hs2A,
      (mul_le_mul_of_nonneg_left hX hbd).trans hd1A, (small_mono_three hP hbd hb2 hCul he16 h0 hX).trans hd2A,
      (small_mono_three hP hbd hb2 hCul he h0 hX).trans hd2A'⟩
  -- the chart `d'` of the transformed pair and the chart `dk` of the transformed restriction (`lem:layer-pair`(v))
  have e1 := @hLay S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y d'.critical dk.critical d'.transport dk.transport (fun x => (dk.wB x)⁻¹ * d'.wB x) (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) (transA S n d'.transport (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A)) (transA S n dk.transport (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A)) rfl rfl q₁ K₁₂ Kf₁ A₁ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb (supportedConfigValue TY Yf d'.U₀) (supportedConfigValue TY Yf dk.U₀) d'.field dk.field α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO (hsη _ hN') hR2 hRMr hML hcc (hsm _ hN').1 (hsm _ hN').2.1 (hsm _ hN').2.2.1 (hsm _ hNk).2.2.1 (hsm _ hN').2.2.2.1 (hsm _ hNk).2.2.2.2 hmc hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 U' (RetainedSmallField.supportGauge V k) (RetainedSmallField.supportGauge U k) (fun b => RetainedSmallField.formValue S Z' A'X' b.val.1 b.val.2) (RetainedSmallField.adK TY k (fun b => RetainedSmallField.formValue S Z A'X b.val.1 b.val.2)) hUG' hA''l hV' hPl' hA0' hUkG hAkl hVk hPlk hAkb d' dk hz1 hz2 hz3 hJγ rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun μ x => current_mem _ hG hcrit' μ x) (fun μ x => current_mem _ hG hcritk μ x) (transA_mem_lieC hG S n htr' hAsl)
  -- the chart `dk` and the chart `d` (`lem:layer-pair`(ii), `lem:cube-terms`(v))
  have e2 := @hGau S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y d.critical dk.critical d.transport (fun x => (fun x => (dk.wB x)⁻¹ * RetainedSmallField.blockConst TY k x * d.wB x) x * d.transport x) (fun x => (dk.wB x)⁻¹ * RetainedSmallField.blockConst TY k x * d.wB x) A (transA S n d.transport A) (transA S n (fun x => (fun x => (dk.wB x)⁻¹ * RetainedSmallField.blockConst TY k x * d.wB x) x * d.transport x) A) rfl rfl q₁ K₁₂ Kf₁ A₁ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb (supportedConfigValue TY Yf d.U₀) (supportedConfigValue TY Yf dk.U₀) d.field dk.field α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO (hsη _ hNd) hR2 hRMr hML hcc (hsm _ hNd).1 (hsm _ hNd).2.1 (hsm _ hNd).2.2.1 (hsm _ hNm).2.2.1 (hsm _ hNd).2.2.2.1 (hsm _ hNm).2.2.2.2 hmc hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 U V (fun b => RetainedSmallField.formValue S Z A'X b.val.1 b.val.2) hUG hA'l hV hPl hA0 k hk d dk hz1 hz2 hz3 hJγ rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun μ x => current_mem _ hG hcrit μ x) (fun μ x => current_mem _ hG hcritk μ x) (transA_mem_lieC hG S n htr hAl)
  rw [hmid] at e2
  exact e1.symm.trans e2

end RetainedUnit
end CoreLean
