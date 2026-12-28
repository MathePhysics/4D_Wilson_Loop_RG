module

public import CoreLean.LAPairFamily
public import CoreLean.RemLocalWrap
public import CoreLean.LAVIi
public import CoreLean.LAVIu

@[expose] public section

/-! # The potential of a domain at a pair in the layers is formed with any gauge field

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), "(vi): the function": "The first three terms are functions of the
restriction of the pair to `Y`, by the step on the quadruples. For the fourth, let `U'` be a second gauge field with
`𝐔 = e^{ia₀A''}U'` which satisfies (a)–(c) [...] So the function depends on the restriction of the pair to `Y` only."

`VlayerDef_eq`: for every datum `c₁` of `LayerChoice`, `VlayerDef` equals `eq:potential-pair` formed with `c₁`. With the
chosen datum `d₀`:
* the restrictions of both gauge fields satisfy the hypotheses of `lem:layer-pair` with the radii `α_{l,0} ⩾ c ⩾ t` and
  `α_{l,1} ⩾ c ⩾ n'` (`layer_hyps_vi`), the configuration of the pair on the bonds of `Y^♯` being `e^{ia₀A'}U` for both;
  the critical currents and the transported functions lie in `𝔤^c` (`chart_lieC`);
* the fourth term at the critical pair of `d₀` equals that at the critical pair of `c₁` (`VpairQ_fourth_layer_vi`);
* the first three terms at the quadruple of `d₀` equal those at the quadruple of `c₁` (`VpairQ_congr_rep`): the two
  quadruples have the configuration of the pair, and their currents are the second entry `𝐉` of the pair at the
  interior bonds of `Y^♯` (`q1_current_interior_eq` with (c), `Ds2_D0_interior`).
The quadruple of every datum is admissible and its transported function small by `layer_hall_named`, under the conditions
on the size `c` of the data (`hm1`, `hct`, `hc5c`, `hcGc`, `hγc`) and on `3‖gA‖` (`hs3`, `hs4`).
* `VlayerDef_eq`, `VlayerDef_family_analyticAt_Y`. -/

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

/-- **The potential at a pair in the layers is formed with any gauge field** (see the module documentation). -/
theorem VlayerDef_eq (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∀ cdl₂ Cdl₂ c5' B2' ϱs Cj : ℝ,
    cdl₂ = LAc.cpdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl₂ = LAc.cpCdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    c5' = LAc.cpc5 G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    B2' = LAc.cpB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    ϱs = LAc.cpϱs G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cj = LAc.cpCj G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    0 < cdl₂ ∧ 0 < Cdl₂ ∧ 0 < c5' ∧ 0 < B2' ∧ 0 < Cj ∧
    ∀ cG cdl Cdl c₀ a Cct cr Cbr cd Cbd : ℝ,
    cG = LAc.cG G hG hGc hconn R₀ P₀ hP₀ →
    cdl = LAc.cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl = LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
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
 (Y : Finset (Tor (ellT (TT).L (TT).mT))) {W : Set (Site (SequenceAverages.N0 S))}
 (UY : Config N (SequenceAverages.N0 (TT))) (Tr : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
 (A : Form1 N (nn (hS S) S.mT S.k n)) (AT : Form1 N (nn (hS S) S.mT S.k n))
    (hAT : AT = transA S n Tr A)
 (K₁₂ : Finset (RetainedSmallField.ConsIdx S n))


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
 (U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
 -- the old terms are regular terms, and the field bounds at the critical quadruple
 {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
 (T : ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T j).E)
 (η : ℝ) (hη : 0 < η) (hC1 : Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
 (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁)
 (hββ : β = Q.βd) (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ (TT).L) (h27T : 27 ≤ (TT).R) (hθ : 0 < θ)
 (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
 (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ0 : 0 ≤ β)
 (hN : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
 (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
 (hbO : ∀ b ∈ bset, b ∈ bO S n)
 (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g AT + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g AT) ^ (2 : ℕ)))) ≤ η)
 (hR2 : 2 * S.L ≤ (TT).R) (hRMr : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ (3 : ℕ) ≤ S.L ^ mw)
 (hcc : ccube ≤ min cr cd) 
 (hs1 : 16 * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g (AT)) ≤ a7 (hS S) rM)
 (hs2 : 16 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g (AT)) ^ (2 : ℕ)) ≤ a7 (hS S) rM)
 (hd1 : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT) ≤ a7 (hS S) rM)

 (hd2 : 16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g (AT)) ^ (2 : ℕ)))) ≤ c₁₂)
 (hmc : Q.mc ≤ S.mM),
    let SY := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)
    ∀ (hWs : IsWalkSupport S n mw RW ΩD W) (hWn : RetainedSmallField.SupportNear S W) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    (hMw : Q.layer.Mw = (S.L : ℝ) ^ mw) (hRW : Q.layer.RW = RW) (hϱs : ϱs ≤ (S.L : ℝ) ^ mw)
    (cGam cGam' : ℝ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube)
    (hc48 : ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβp : 0 < β) (hβ1 : β < 1)
    (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsmall : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    (h6 : 6 * Cdl * αl₁ ≤ 1 / 8)
    (c : ℝ) (hcα₀ : c ≤ αl₀) (hcα₁ : c ≤ αl₁)
    (q : RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y))
    (c₁ : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q)
    (hz1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ *
      (αl₀ + αl₁) + (S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (S.L : ℝ) ^ 3 * (αl₀ + αl₁) < γ)
    (hUYd : UY = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hTrd : Tr = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hU₀d : U₀ = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hFd : F = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hAl : ∀ ν z, A ν z ∈ G.lieC) (hsmG : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ cG)
    -- the first three terms (`VpairQ_congr_rep`)
    {𝔔 : DomFamily (S := TT) (hM := hM) (hR := hR) (N := N)}
    (hSEH : GridMaps.SEProper 𝔔 (VOk G) ωH KH) (hSE0 : GridMaps.SEProper 𝔔 (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper 𝔔 (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    (hqG : ∀ b, q.1 b ∈ G.complexified)
    (hdisj : ∀ i ∈ RetainedSmallField.consK3 S n, i ∉ K₁₂)
    (h𝔔 : 𝔔 = QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    -- the sizes of `layer_hall`: the quadruples of all the data are admissible and their transported fields small
    (hm1 : 6 * S.L * (21 * S.L) * S.L ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀ ≤ S.L ^ mw)
    (hct : (S.L : ℝ) ^ S.mM * (c + c) ≤ LAc.lct G hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hc5c : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) *
      ((S.L : ℝ) ^ (3 : ℕ) * c) ≤ LAc.vqc5 G hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hcGc : 2 * (S.L : ℝ) ^ (2 : ℕ) * LAc.vqB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw +
      2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) * ((S.L : ℝ) ^ (3 : ℕ) * c) + (S.L : ℝ) ^ (2 : ℕ) * c < cGam')
    (hγc : 16 * (S.L : ℝ) ^ (3 : ℕ) * c < γ)
    (hs3 : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) ≤ a7 (hS S) rM)
    (hs4 : Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) +
      2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) *
        (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂),
    VlayerDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS W OD E βo cZ gg K₁₂ c Y q A =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g
        (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p)
        (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) UY)))
        K₁₂ (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn)
        (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X q)
          (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1))
        (RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) Y A AT := by
  intro cdl₂ Cdl₂ c5' B2' ϱs Cj e₁ e₂ e₃ e₄ e₅ e₆
  obtain ⟨hcdl₂, hCdl₂, hc5', hB2', hCj, hK⟩ :=
    VpairQ_fourth_layer_vi G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM cdl₂ Cdl₂ c5' B2' ϱs Cj e₁ e₂ e₃ e₄ e₅ e₆
  refine ⟨hcdl₂, hCdl₂, hc5', hB2', hCj, ?_⟩
  intro cG cdl Cdl c₀ a Cct cr Cbr cd Cbd hcGE hcdlE hCdlE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  obtain ⟨-, hCL⟩ := LAc.choose1' (RetainedSmallField.chart_lieC G hG hGc hconn R₀ P₀ hP₀) hcGE
  have hK' := hK cdl Cdl c₀ a Cct cr Cbr cd Cbd hcdlE hCdlE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  obtain ⟨-, -, -, -, -, -, hCbd0, -⟩ := LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM) hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO
    κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y W UY Tr A AT hAT K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM
    OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ F α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉
    hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1 hs2 hd1 hd2 hmc SY TY Yf hWs hWn hYL hsz hMw
    hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 c hcα₀ hcα₁ q c₁ hz1 hz2 hz3 hJγ hUYd
    hTrd hU₀d hFd hAl hsmG 𝔔 hSEH hSE0 hSET hM3 hqG hdisj h𝔔 hm1 hct hc5c hcGc hγc hs3 hs4
  subst h𝔔
  -- the quadruples of all the data are admissible, their transported fields small (`layer_hall_named`)
  have hall := fun c' : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q => hββ ▸
    (layer_hall_named G hG hGc hconn R₀ hR₀ P₀ hP₀).2.2.2 S n mw hmw' hC Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ h10
      (le_trans (by omega : 2 ≤ 2 * S.L) hRMS) RW hsz hm1 hD ccube cE cGam cGam' γ RX hcG0 hcG1 hcG2 hcE hc48 hγ0
      (hββ ▸ hβp) (hββ ▸ hβ1) hmn Y hWs hWn hYL c hct hc5c hcGc hγc q rM g κ₁ c₁₂ Cbd hCbd0 A hs3 hs4 c'
  have hYcube : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) n)
      (centreYc S n mw hmw' hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))),
      fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  -- the restrictions of a datum satisfy the hypotheses of `lem:layer-pair` with the radii `α_{l,0}`, `α_{l,1}`
  have hlay : ∀ d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q,
      (∀ b, restrictSupport TY Yf d.U b ∈ G.carrier) ∧
      (∀ b : supportBondSet TY Yf, d.A' b.val.1 b.val.2 ∈ G.lieC) ∧
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y ∩ latSupport S W) ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf (restrictSupport TY Yf d.U)) μ ν x : Mat) - 1) ≤
          αl₀ * (a0 S / sp S.L S.k i) ^ (2 : ℕ)) ∧
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf,
        b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y ∩ latSupport S W) ∩ S.Ω i)) →
        sp S.L S.k i * ‖d.A' b.val.1 b.val.2‖ ≤ αl₁) ∧
      restrictSupport TY Yf (RetainedSmallField.pairConfig S q) =
        RetainedSmallField.supportMove (restrictSupport TY Yf d.U) (fun b => d.A' b.val.1 b.val.2) := by
    intro d
    obtain ⟨h1, h2, h3, h4⟩ := layer_hyps_vi (Yt := RetainedSmallField.tilde S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W)
      S n Q hn hmc hRS (fun x (hx : x ∈ centreYc S n mw hmw' hC Y ∩ latSupport S W) => ⟨Or.inl hx.1, hx.2⟩) d.hU d.ha d.hA'l d.hb
    have ht : d.t ≤ αl₀ := by linarith only [d.hsum, d.hn', d.hγ₀, hcα₀]
    have hn' : d.n' ≤ αl₁ := by linarith only [d.hsum, d.ht, d.hγ₀, hcα₁]
    refine ⟨h1, h2, fun i hi μ ν x hμν hP => (h3 i hi μ ν x hμν hP).trans
      (mul_le_mul_of_nonneg_right ht (sq_nonneg _)), fun i hi b hb' => (h4 i hi b hb').trans hn', ?_⟩
    funext b
    show RetainedSmallField.pairConfig S q b.val.1 b.val.2 =
      expU ((Complex.I * aC TY) • d.A' b.val.1 b.val.2) * d.U b.val.1 b.val.2
    have e1 : RetainedSmallField.pairConfig S q b.val.1 b.val.2 = q.1 ⟨(b.val.1, b.val.2), ⟨b.2.1.1, b.2.2.1⟩⟩ :=
      dite_eq_left (⟨b.2.1.1, b.2.2.1⟩ : _ ∧ _)
    rw [e1, d.hq1]
    rfl
  -- the critical currents and the transported functions lie in `𝔤^c`
  have hlie : ∀ d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q,
      (∀ μ x, current (aC (TT)) hG
        (chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart) μ x ∈ G.lieC) ∧
      ∀ ν z, transA S n (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart) A ν z ∈
        G.lieC := by
    intro d
    obtain ⟨hUG, hA'l, hPl, hA0, hV⟩ := hlay d
    obtain ⟨-, hcrit, htr⟩ := hCL S n Q hSL hSame hϱ hn hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (layerSupport_inter S hWn _) αl₀ αl₁
      hαl₀ hαl₁ hsmG _ _ _ hUG hA'l hV hPl hA0 d.chart
    exact ⟨fun μ x => current_mem _ hG hcrit μ x, transA_mem_lieC hG S n htr hAl⟩
  -- the currents of the quadruples of a datum are the second entry of the pair at the interior bonds of `Y^♯`
  have hcur : ∀ d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q, ∀ μ x,
      RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W)) μ x →
      (repQuad S n mw hmw' hC q
        (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) d.U) d.K d.ψ d.p).J μ x =
        RetainedSmallField.formValue S (centreYc S n mw hmw' hC Y) q.2 μ x := by
    intro d μ x hxW
    have hx := RetainedSmallField.interior_mono S (Set.preimage_mono Set.inter_subset_left : RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W) ⊆
      RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) hxW
    have hU : ∀ ν y, y ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) ν →
        supportedConfigValue S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y))
          (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) d.U) ν y = d.U ν y :=
      fun ν y hy => dite_eq_left hy
    obtain ⟨e1, e2⟩ := RetainedSmallField.Ds2_D0_interior S hU hx d.K d.ψ
    have e0 : RetainedSmallField.formValue S (centreYc S n mw hmw' hC Y) q.2 μ x = q.2 ⟨(μ, x), hx.1⟩ :=
      dite_eq_left hx.1
    refine WalkFamilies.q1_current_interior_eq S q _ d.K d.ψ d.p μ x ?_ hx
    rw [e0, d.hq2, e1, e2]
    exact d.hJ μ x hxW
  -- the potential is formed with the chosen datum `d₀`
  have hne : Nonempty (LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q) := ⟨c₁⟩
  rw [VlayerDef, dite_eq_left hne]
  subst hAT hUYd hTrd hU₀d hFd
  generalize hne.some = d₀
  obtain ⟨hUG, hA'l, hPl, hA0, hV⟩ := hlay c₁
  obtain ⟨hUG', hA''l, hPl', hA0', hV'⟩ := hlay d₀
  obtain ⟨hJ, hATl⟩ := hlie c₁
  obtain ⟨hJ', -⟩ := hlie d₀
  obtain ⟨hadm₀, hd1', hd2'⟩ := hall d₀
  obtain ⟨hadm₁, -, -⟩ := hall c₁
  -- the fourth term at the critical pair of `d₀` is that at the critical pair of `c₁` (`VpairQ_fourth_layer_vi`)
  refine Eq.trans (@hK' S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev
    h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y W
    (chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d₀.chart)
    (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d₀.chart)
    (chartRatio S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart d₀.chart)
    A _ _ rfl rfl
    (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) d₀.U)
      d₀.K d₀.ψ d₀.p)
    K₁₂ _ A Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb
    _ _ _ _ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT
    hbO hηB hR2 hRMr hML hcc hs1 hs2 hd1 hd1' hd2 hd2' hmc hWs hWn hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48
    hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 _ _ _ _ _ hUG hA'l hV hPl hA0 hUG' hA''l hV' hPl' hA0' c₁.chart d₀.chart
    hz1 hz2 hz3 hJγ rfl rfl rfl rfl rfl rfl rfl rfl rfl hJ hJ' hATl) ?_
  -- the first three terms at the quadruple of `d₀` are those at the quadruple of `c₁` (`VpairQ_congr_rep`)
  exact VpairQ_congr_rep S n mw hmw' hC hD hSEH hSE0 hSET hM3 a₃ a₅ hG hmn cset bset rM g
    (q₁ := repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U)
      c₁.K c₁.ψ c₁.p)
    (q₁' := repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) d₀.U)
      d₀.K d₀.ψ d₀.p) _
    ⟨fun μ x => RetainedSmallField.pairConfig_mem S hqG μ x, c₁.skew⟩
    ⟨fun μ x => RetainedSmallField.pairConfig_mem S hqG μ x, d₀.skew⟩ rfl hadm₁ hadm₀
    (fun μ x hx => (hcur d₀ μ x hx).trans (hcur c₁ μ x hx).symm) K₁₂ (RetainedSmallField.consK3 S n) hdisj _ _ _ _
    Y (fun _ _ hq hr h _ hx => ⟨h hx, ef_mem_latSupport.2 (hWs.enl_subset hq hr hx)⟩) (fun _ hx => hx)
    (fun _ _ _ => rfl) A _

/-- **The potential at the pairs in the layers is holomorphic along a family with one gauge field** (see the module
documentation). -/
theorem VlayerDef_family_analyticAt_Y (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∀ cdl₂ Cdl₂ c5' B2' ϱs Cj : ℝ,
    cdl₂ = LAc.cpdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl₂ = LAc.cpCdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    c5' = LAc.cpc5 G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    B2' = LAc.cpB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    ϱs = LAc.cpϱs G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cj = LAc.cpCj G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    0 < cdl₂ ∧ 0 < Cdl₂ ∧ 0 < c5' ∧ 0 < B2' ∧ 0 < Cj ∧
    ∀ cG cdl Cdl c₀ a Cct cr Cbr cd Cbd : ℝ,
    cG = LAc.cG G hG hGc hconn R₀ P₀ hP₀ →
    cdl = LAc.cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl = LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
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
 (Y : Finset (Tor (ellT (TT).L (TT).mT))) {W : Set (Site (SequenceAverages.N0 S))}


   
 (K₁₂ : Finset (RetainedSmallField.ConsIdx S n))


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
 (U₀ : Config N (SequenceAverages.N0 S))
 -- the old terms are regular terms, and the field bounds at the critical quadruple
 {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
 (T : ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T j).E)
 (η : ℝ) (hη : 0 < η) (hC1 : Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
 (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁)
 (hββ : β = Q.βd) (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ (TT).L) (h27T : 27 ≤ (TT).R) (hθ : 0 < θ)
 (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
 (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ0 : 0 ≤ β)
 (hN : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
 (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
 (hbO : ∀ b ∈ bset, b ∈ bO S n)

 (hR2 : 2 * S.L ≤ (TT).R) (hRMr : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ (3 : ℕ) ≤ S.L ^ mw)
 (hcc : ccube ≤ min cr cd) 





 (hmc : Q.mc ≤ S.mM),
    let SY := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)
    ∀ (hWs : IsWalkSupport S n mw RW ΩD W) (hWn : RetainedSmallField.SupportNear S W) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    (hMw : Q.layer.Mw = (S.L : ℝ) ^ mw) (hRW : Q.layer.RW = RW) (hϱs : ϱs ≤ (S.L : ℝ) ^ mw)
    (cGam cGam' : ℝ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube)
    (hc48 : ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβp : 0 < β) (hβ1 : β < 1)
    (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsmall : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    (h6 : 6 * Cdl * αl₁ ≤ 1 / 8)
    (c : ℝ) (hcα₀ : c ≤ αl₀) (hcα₁ : c ≤ αl₁)
    -- the family of pairs with one gauge field `U`, its data, and the charts of the restrictions to `Y`
    {Ep : Type} [NormedAddCommGroup Ep] [NormedSpace ℂ Ep] [FiniteDimensional ℂ Ep]
    (qf : Ep → RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y)) {Vp : Set Ep} (hVp : IsOpen Vp)
    (cf : ∀ t ∈ Vp, LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y (qf t))
    (U : Config N (SequenceAverages.N0 S)) (A'f : Ep → RetainedSmallField.XBonds S (centreYc S n mw hmw' hC Y) → Mat)
    (Kf : Ep → Form2 N (SequenceAverages.N0 S)) (ψf : Ep → Form0 N (SequenceAverages.N0 S))
    (pf : Ep → Form1 N (SequenceAverages.N0 S)) (Ff : Ep → Form1 N (SequenceAverages.N0 S))
    (Trf : Ep → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hcU : ∀ t (ht : t ∈ Vp), (cf t ht).U = U)
    (hcA : ∀ t (ht : t ∈ Vp), ∀ b : RetainedSmallField.XBonds S (centreYc S n mw hmw' hC Y), (cf t ht).A' b.val.1 b.val.2 = A'f t b)
    (hcK : ∀ t (ht : t ∈ Vp), (cf t ht).K = Kf t)
    (hcψ : ∀ t (ht : t ∈ Vp), (cf t ht).ψ = ψf t) (hcp : ∀ t (ht : t ∈ Vp), (cf t ht).p = pf t)
    (hcR : ∀ t (ht : t ∈ Vp), chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) (cf t ht).chart = U₀)
    (hcF : ∀ t (ht : t ∈ Vp), chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) (cf t ht).chart = Ff t)
    (hcT : ∀ t (ht : t ∈ Vp), chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) (cf t ht).chart = Trf t)
    (hmem : ∀ t ∈ Vp, ((RetainedSmallField.formValue S (centreYc S n mw hmw' hC Y) (A'f t), Kf t, ψf t,
      (repQuad S n mw hmw' hC (qf t) (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) U) (Kf t) (ψf t) (pf t)).p) : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) ∈ lieCQuadSub (S := TT) G hG)
    {t₀ : Ep} (ht₀ : t₀ ∈ Vp) (hAf : AnalyticAt ℂ A'f t₀) (hKf : AnalyticAt ℂ Kf t₀) (hψf : AnalyticAt ℂ ψf t₀)
    (hpf : AnalyticAt ℂ pf t₀) (hFl : ∀ t ∈ Vp, ∀ μ x, Ff t μ x ∈ G.lieC)
    (hUYc : ∀ t ∈ Vp, ∀ μ x, (AverageHolo.moveC U₀ (aC (TT) • Ff t)) μ x ∈ G.complexified) (hFf : AnalyticAt ℂ Ff t₀)
    (hTr : ∀ x, AnalyticAt ℂ (fun t => ((Trf t x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) t₀)
    (hz1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ *
      (αl₀ + αl₁) + (S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (S.L : ℝ) ^ 3 * (αl₀ + αl₁) < γ)
   
   
   
   
    (hsmG : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ cG)
    -- the first three terms (`VpairQ_congr_rep`)
    {𝔔 : DomFamily (S := TT) (hM := hM) (hR := hR) (N := N)}
    (hSEH : GridMaps.SEProper 𝔔 (VOk G) ωH KH) (hSE0 : GridMaps.SEProper 𝔔 (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper 𝔔 (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
   
    (hdisj : ∀ i ∈ RetainedSmallField.consK3 S n, i ∉ K₁₂)
    (h𝔔 : 𝔔 = QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    -- the sizes of `layer_hall`: the quadruples of all the data are admissible and their transported fields small
    (hm1 : 6 * S.L * (21 * S.L) * S.L ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀ ≤ S.L ^ mw)
    (hct : (S.L : ℝ) ^ S.mM * (c + c) ≤ LAc.lct G hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hc5c : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) *
      ((S.L : ℝ) ^ (3 : ℕ) * c) ≤ LAc.vqc5 G hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hcGc : 2 * (S.L : ℝ) ^ (2 : ℕ) * LAc.vqB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw +
      2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) * ((S.L : ℝ) ^ (3 : ℕ) * c) + (S.L : ℝ) ^ (2 : ℕ) * c < cGam')
    (hγc : 16 * (S.L : ℝ) ^ (3 : ℕ) * c < γ)
    (hqG : ∀ t ∈ Vp, ∀ b, (qf t).1 b ∈ G.complexified)
    -- the functions `A`: an open set of them around `A₀`, with the smallness conditions at every parameter
    (A₀ : lieForms (n := nn (hS S) S.mT S.k n) hG) {OA : Set (Form1 N (nn (hS S) S.mT S.k n))} (hOA : IsOpen OA)
    (hA₀ : (A₀ : Form1 N (nn (hS S) S.mT S.k n)) ∈ OA)
    (hcond : ∀ t ∈ Vp, ∀ A ∈ OA, (∀ ν z, A ν z ∈ G.lieC) →
      (20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g ((transA S n (Trf t) A)) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g ((transA S n (Trf t) A))) ^ (2 : ℕ)))) ≤ η) ∧ (16 * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g ((transA S n (Trf t) A))) ≤ a7 (hS S) rM) ∧ (16 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * gFormNorm S n g ((transA S n (Trf t) A))) ^ (2 : ℕ)) ≤ a7 (hS S) rM) ∧
      ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g ((transA S n (Trf t) A)) ≤ a7 (hS S) rM) ∧ (16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g ((transA S n (Trf t) A)) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * gFormNorm S n g ((transA S n (Trf t) A))) ^ (2 : ℕ)))) ≤ c₁₂) ∧
      ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) ≤ a7 (hS S) rM ∧
      Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) +
        2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) *
          (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂))
   
    -- the holomorphy of `V_g`, `V_J` along linear families (`remainder_local`(ii))
    (Adm : Quad (TT) N → Prop) (r : ℝ)
    (hHol : ∀ (U : Config N (SequenceAverages.N0 (TT))) (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))),
      (∀ w, LieCQuad G (v + φ w)) → (∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) →
      ∀ w₀ : W, Adm (Quad.move U (v + φ w₀)) →
      ∀ A₁ : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • A₁‖ < r →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
        cset bset rM g (yUnion S n) (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₁) ∧
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n)
        (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₁))
    (hadm : Adm (repQuad S n mw hmw' hC (qf t₀) (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) U) (Kf t₀) (ψf t₀) (pf t₀))) (hAr : ‖(g : ℂ) • (A₀ : Form1 N (nn (hS S) S.mT S.k n))‖ < r)
    -- the holomorphy of the terms `f_{𝔠,σ}` along linear families (`consTQ_family_analyticAt`)
    (Pσ : Finset (Tor (ellT (TT).L (TT).mT)) → Finset (Tor (ellT (TT).L (TT).mT)) → Type) (Good : Finset (Tor (ellT (TT).L (TT).mT)) → Finset (Tor (ellT (TT).L (TT).mT)) → Quad (TT) N → Form1 N (nn (hS S) S.mT S.k n) → Prop)
    (fld : ∀ C σ : Finset (Tor (ellT (TT).L (TT).mT)), Quad (TT) N → Form1 N (nn (hS S) S.mT S.k n) → Pσ C σ → Form1 N (SequenceAverages.N0 (TT))) (Disc : ∀ C σ : Finset (Tor (ellT (TT).L (TT).mT)), Set (Pσ C σ))
    (hT : ∀ (C σ : Finset (Tor (ellT (TT).L (TT).mT))) (U₁ : Config N (SequenceAverages.N0 (TT))) {W : Type} [NormedAddCommGroup W]
      [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))),
      (∀ w, LieCQuad G (0 + φ w)) → (∀ w μ ν x, (0 + φ w).2.1 μ ν x = -(0 + φ w).2.1 ν μ x) →
      ∀ (O' : Set (W × Form1 N (nn (hS S) S.mT S.k n))), IsOpen O' → ∀ (F' : W × Form1 N (nn (hS S) S.mT S.k n) → Form1 N (SequenceAverages.N0 (TT)) → ℂ),
      (∀ p : W × Form1 N (nn (hS S) S.mT S.k n), Good C σ (Quad.move U₁ (0 + φ p.1)) p.2 → p ∈ O' → ∀ s ∈ Disc C σ,
        AnalyticAt ℂ (fun q' : (W × Form1 N (nn (hS S) S.mT S.k n)) × Form1 N (SequenceAverages.N0 (TT)) => F' q'.1 q'.2) (p, fld C σ (Quad.move U₁ (0 + φ p.1)) p.2 s)) →
      ∀ (w₀ : W) (A₁ : Form1 N (nn (hS S) S.mT S.k n)), Good C σ (Quad.move U₁ (0 + φ w₀)) A₁ → (w₀, A₁) ∈ O' →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g
        (Quad.move U₁ (0 + φ p.1)) (F' p) σ p.2) (w₀, A₁))
    -- the functions of the constituents on products of open sets of parameters and of fields
    (h₁ : ∀ i (σ : Finset (Tor (ellT (TT).L (TT).mT))), i ∈ K₁₂ →
      ∀ Y₀ : Finset (Tor (ellT (TT).L (TT).mT)), Y₀ ⊆ Y → (consCc S n mw hmw' hC hmn) i ⊆ Y₀ → σ = Y₀ \ (consCc S n mw hmw' hC hmn) i →
      ∃ O : Set (lieCQuadSub (S := TT) G hG × Form1 N (nn (hS S) S.mT S.k n)), IsOpen O ∧ (⟨_, hmem t₀ ht₀⟩, (A₀ : Form1 N (nn (hS S) S.mT S.k n))) ∈ O ∧
        Good ((consCc S n mw hmw' hC hmn) i) σ (repQuad S n mw hmw' hC (qf t₀) (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) U) (Kf t₀) (ψf t₀) (pf t₀)) A₀ ∧
        ∀ t ∈ Vp, ∀ (w : lieCQuadSub (S := TT) G hG) (A : Form1 N (nn (hS S) S.mT S.k n)), (w, A) ∈ O →
          Good ((consCc S n mw hmw' hC hmn) i) σ (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) U)) (w : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) A →
          ∀ s ∈ Disc ((consCc S n mw hmw' hC hmn) i) σ, AnalyticAt ℂ (fun q' : (Ep × Form1 N (nn (hS S) S.mT S.k n)) × Form1 N (SequenceAverages.N0 (TT)) => (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X (qf q'.1.1)) (RetainedSmallField.pairConfig S (qf q'.1.1)) (fun _ _ => 0) (fun _ _ _ => 1)) i q'.2)
            ((t, A), fld ((consCc S n mw hmw' hC hmn) i) σ (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) U)) (w : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) A s))
    (h₃ : ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset, enl2Cells S n mw hmw' hC hmn Y₀ = Y →
      ∀ i ∈ RetainedSmallField.consK3 S n, consCc S n mw hmw' hC hmn i ⊆ Y₀ → i ∉ K₁₂ →
      ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ = Y₀ \ consCc S n mw hmw' hC hmn i →
      ∃ O : Set (lieCQuadSub (S := TT) G hG × Form1 N (nn (hS S) S.mT S.k n)), IsOpen O ∧
        (⟨_, critVec_mem hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) (hFl t₀ ht₀) (hUYc t₀ ht₀)⟩, transA S n (Trf t₀) A₀) ∈ O ∧
        Good ((consCc S n mw hmw' hC hmn) i) σ (Quad.move U₀ ((Ff t₀, (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) (AverageHolo.moveC U₀ (aC (TT) • Ff t₀))) : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))))
          (transA S n (Trf t₀) A₀) ∧
        ∀ t ∈ Vp, ∀ (w : lieCQuadSub (S := TT) G hG) (A : Form1 N (nn (hS S) S.mT S.k n)), (w, A) ∈ O → Good ((consCc S n mw hmw' hC hmn) i) σ (Quad.move U₀ (w : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) A →
          ∀ s ∈ Disc ((consCc S n mw hmw' hC hmn) i) σ, AnalyticAt ℂ (fun q' : Ep × Form1 N (SequenceAverages.N0 (TT)) => (RetainedSmallField.critKf hn Q OD E βo cZ gg (AverageHolo.moveC U₀ (aC (TT) • Ff q'.1)) U₀ (Ff q'.1)) i q'.2)
            (t, fld ((consCc S n mw hmw' hC hmn) i) σ (Quad.move U₀ (w : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) A s)),
    AnalyticAt ℂ (fun p : Ep × lieForms (n := nn (hS S) S.mT S.k n) hG => VlayerDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT
      a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS W OD E βo cZ gg K₁₂ c Y (qf p.1) (p.2 : Form1 N (nn (hS S) S.mT S.k n)))
      (t₀, A₀) := by
  intro cdl₂ Cdl₂ c5' B2' ϱs Cj e₁ e₂ e₃ e₄ e₅ e₆
  obtain ⟨hcdl₂, hCdl₂, hc5', hB2', hCj, hK⟩ :=
    VlayerDef_eq G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM cdl₂ Cdl₂ c5' B2' ϱs Cj e₁ e₂ e₃ e₄ e₅ e₆
  refine ⟨hcdl₂, hCdl₂, hc5', hB2', hCj, ?_⟩
  intro cG cdl Cdl c₀ a Cct cr Cbr cd Cbd hcGE hcdlE hCdlE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  have hK' := hK cG cdl Cdl c₀ a Cct cr Cbr cd Cbd hcGE hcdlE hCdlE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y W K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO hR2 hRMr hML hcc hmc SY TY Yf hWs hWn hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 c hcα₀ hcα₁ Ep _ _ _ qf Vp hVp cf U A'f Kf ψf pf Ff Trf hcU hcA hcK hcψ hcp hcR hcF hcT hmem t₀ ht₀ hAf hKf hψf hpf hFl hUYc hFf hTr hz1 hz2 hz3 hJγ hsmG 𝔔 hSEH hSE0 hSET hM3 hdisj h𝔔 hm1 hct hc5c hcGc hγc hqG A₀ OA hOA hA₀ hcond Adm r hHol hadm hAr Pσ Good fld Disc hT h₁ h₃
  have key : ∀ t (ht : t ∈ Vp) (A : Form1 N (nn (hS S) S.mT S.k n)), A ∈ OA → (∀ ν z, A ν z ∈ G.lieC) →
      VlayerDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS W OD E βo cZ gg K₁₂ c Y (qf t) A = VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (repQuad S n mw hmw' hC (qf t) (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) U) (Kf t) (ψf t) (pf t)) (Quad.move U₀ ((Ff t, (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) (AverageHolo.moveC U₀ (aC (TT) • Ff t))) : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) K₁₂ (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn) (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X (qf t)) (RetainedSmallField.pairConfig S (qf t)) (fun _ _ => 0) (fun _ _ _ => 1)) (RetainedSmallField.critKf hn Q OD E βo cZ gg (AverageHolo.moveC U₀ (aC (TT) • Ff t)) U₀ (Ff t)) Y A (transA S n (Trf t) A) := by
    intro t ht A hA hAl
    obtain ⟨hηB, hs1, hs2, hd1, hd2, hs3, hs4⟩ := hcond t ht A hA hAl
    have hUYe : chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) (cf t ht).chart = (AverageHolo.moveC U₀ (aC (TT) • Ff t)) := by
      rw [← hcR t ht, ← hcF t ht]; rfl
    rw [@hK' S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y W (AverageHolo.moveC U₀ (aC (TT) • Ff t)) (Trf t) A (transA S n (Trf t) A) rfl K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ (Ff t) α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1 hs2 hd1 hd2 hmc hWs hWn hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 c hcα₀ hcα₁ (qf t) (cf t ht) hz1 hz2 hz3 hJγ hUYe.symm (hcT t ht).symm (hcR t ht).symm (hcF t ht).symm hAl hsmG 𝔔 hSEH hSE0 hSET hM3 (hqG t ht) hdisj h𝔔 hm1 hct hc5c hcGc hγc hs3 hs4]
    rw [hcU t ht, hcK t ht, hcψ t ht, hcp t ht]
    exact congrArg (fun q₀ => VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g
      (repQuad S n mw hmw' hC (qf t) (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) U) (Kf t) (ψf t) (pf t)) q₀ K₁₂ (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn) (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X (qf t)) (RetainedSmallField.pairConfig S (qf t)) (fun _ _ => 0) (fun _ _ _ => 1))
      (RetainedSmallField.critKf hn Q OD E βo cZ gg (AverageHolo.moveC U₀ (aC (TT) • Ff t)) U₀ (Ff t)) Y A (transA S n (Trf t) A)) (critQuad_eq_move (S := TT) U₀ (Ff t) _)
  have hrep : ∀ t ∈ Vp, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) U) b := fun t ht b => by
    rw [(cf t ht).hq1 b, hcA t ht b, hcU t ht]; rfl
  have H := VpairQ_family_analyticAt_Y S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g K₁₂ (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn) Y
    Adm r hHol Pσ Good fld Disc hT qf (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) U) A'f Kf ψf pf hVp hrep hmem ht₀ (by convert hAf) hKf hψf hpf ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) U₀ Ff hFl hUYc hFf Trf hTr
    (fun t => (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X (qf t)) (RetainedSmallField.pairConfig S (qf t)) (fun _ _ => 0) (fun _ _ _ => 1))) (fun t => (RetainedSmallField.critKf hn Q OD E βo cZ gg (AverageHolo.moveC U₀ (aC (TT) • Ff t)) U₀ (Ff t))) (A₀ : Form1 N (nn (hS S) S.mT S.k n)) hadm hAr h₁ h₃
  have hin : AnalyticAt ℂ (fun p : Ep × lieForms (n := nn (hS S) S.mT S.k n) hG => (p.1, (p.2 : Form1 N (nn (hS S) S.mT S.k n)))) (t₀, A₀) :=
    analyticAt_fst.prod (((lieForms (n := nn (hS S) S.mT S.k n) hG).subtypeL.analyticAt _).comp analyticAt_snd)
  refine (AnalyticAt.comp_of_eq H hin rfl).congr ?_
  have hnb : ∀ᶠ p in nhds (t₀, A₀), p ∈ Prod.fst ⁻¹' Vp ∩ (fun p : Ep × lieForms (n := nn (hS S) S.mT S.k n) hG =>
      (p.2 : Form1 N (nn (hS S) S.mT S.k n))) ⁻¹' OA :=
    ((hVp.preimage continuous_fst).inter (hOA.preimage
      ((lieForms (n := nn (hS S) S.mT S.k n) hG).subtypeL.continuous.comp continuous_snd))).mem_nhds ⟨ht₀, hA₀⟩
  filter_upwards [hnb] with p hp
  exact (key p.1 hp.1 p.2 hp.2 p.2.2).symm

end RetainedUnit
end CoreLean
