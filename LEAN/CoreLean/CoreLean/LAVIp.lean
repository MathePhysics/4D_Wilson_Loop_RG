module

public import CoreLean.LAChartCast
public import CoreLean.LAVIk
public import CoreLean.LAVIo

@[expose] public section
/-! # The potential in the layers is invariant under the gauge transformations with values in `G`

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), "(vi): the function": "Let `w` be a gauge transformation of the
sites of `Y^∼` with values in `G`. The transformed pair is a pair of the layers with the real part `U^w` [...] The first
two terms are invariant by Lemma `lem:remainder-local`(ii), the third by the covariance of `𝔟` and `𝓗°` and the
invariance of the functions `𝖪_𝔠`, and the fourth by Lemma `lem:layer-pair`(ii), with `k ≔ w` on `Y`, and the last
statement of Lemma `lem:cube-terms`(v)."

`VlayerDef_gauge`: for two pairs `q`, `q'` of the layers with data (`LayerChoice`) whose restrictions to `Y^♯` are related
by a gauge transformation `k` with values in `G` (`hVV`), the potential `𝒱^{(vi)}(Y)` at `q'` and `Ad_k A` equals that at
`q` and `A`. The proof writes both potentials at the quadruples of the given data (`VlayerDef_eq`) and compares those
(`VpairQ_gauge_indep_layer`). The smallness conditions at the transported functions of all the data follow from those
at `3‖gA‖` (`chart_gauge_facts`, `norm_transA_le`, `gFormNorm_AdF_le`). The quadruples of all the data are
admissible by `layer_hall_named`. The locality and invariance equalities of the first three terms (`hVg`, `hVJ`,
`hcons`) are inputs, as in `VspaceDef_gauge`.
* `VlayerDef_gauge`. -/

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

/-- **The potential in the layers at a gauge transform of the pair** (see the module documentation). -/
theorem VlayerDef_gauge (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∀ ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd : ℝ,
    ct = LAc.ctG G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    cG = LAc.cG G hG hGc hconn R₀ P₀ hP₀ →
    cdl = LAc.cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl = LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    cdl₂ = LAc.cpdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl₂ = LAc.cpCdl G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    c5' = LAc.cpc5 G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    B2' = LAc.cpB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    ϱs = LAc.cpϱs G hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cj = LAc.cpCj G hG hGc hconn R₀ hR₀ P₀ hP₀ →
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
 (Y : Finset (Tor (ellT (TT).L (TT).mT))) {Ws : Set (Site (SequenceAverages.N0 S))}
 (UY UY' : Config N (SequenceAverages.N0 (TT))) (Tr Tr' : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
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
    let Yf := SeqDom.ef TY ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S Ws)
    ∀ (k : Site (SequenceAverages.N0 TY) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hk : ∀ x, k x ∈ G.carrier)
    (hWs : IsWalkSupport S n mw RW ΩD Ws) (hWn : RetainedSmallField.SupportNear S Ws) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    (hMw : Q.layer.Mw = (S.L : ℝ) ^ mw) (hRW : Q.layer.RW = RW) (hϱs : ϱs ≤ (S.L : ℝ) ^ mw)
    (cGam cGam' : ℝ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube)
    (hc48 : ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβp : 0 < β) (hβ1 : β < 1)
    (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsmall : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    (h6 : 6 * Cdl * αl₁ ≤ 1 / 8)
    (c : ℝ) (hcα₀ : c ≤ αl₀) (hcα₁ : c ≤ αl₁)
    (q : RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y))
    (c₁ : LayerChoice S n mw hmw' hC hG Q hn hmc hRS Ws c Y q)
    (q' : RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y))
    (c₁' : LayerChoice S n mw hmw' hC hG Q hn hmc hRS Ws c Y q')
    (hVV : restrictSupport TY Yf (RetainedSmallField.pairConfig S q') =
      RetainedSmallField.supportGauge (restrictSupport TY Yf (RetainedSmallField.pairConfig S q)) k)
    (hz1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ *
      (αl₀ + αl₁) + (S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (S.L : ℝ) ^ 3 * (αl₀ + αl₁) < γ)
    (hUYd : UY = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart) (hUYd' : UY' = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁'.chart)
    (hTrd : Tr = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart) (hTrd' : Tr' = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁'.chart)
    (hU₀d : U₀ = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart) (hU₀d' : U₀' = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁'.chart)
    (hFd : F = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart) (hFd' : F' = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁'.chart)
    (hAl : ∀ ν z, A ν z ∈ G.lieC) (hsmG : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ cG)
    (hsmT : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ ct)
    -- the first three terms (`VpairQ_two_step`, `VpairQ_congr_terms_A`)
    {𝔔 : DomFamily (S := TT) (hM := hM) (hR := hR) (N := N)}
    (hSEH : GridMaps.SEProper 𝔔 (VOk G) ωH KH) (hSE0 : GridMaps.SEProper 𝔔 (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper 𝔔 (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    (h𝔔 : 𝔔 = QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    -- the sizes of `layer_hall`: the quadruples of all the data are admissible and their transported fields small
    (hm1 : 6 * S.L * (21 * S.L) * S.L ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀ ≤ S.L ^ mw)
    (hct : (S.L : ℝ) ^ S.mM * (c + c) ≤ LAc.lct G hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hc5c : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) *
      ((S.L : ℝ) ^ (3 : ℕ) * c) ≤ LAc.vqc5 G hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hcGc : 2 * (S.L : ℝ) ^ (2 : ℕ) * LAc.vqB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw +
      2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) * ((S.L : ℝ) ^ (3 : ℕ) * c) + (S.L : ℝ) ^ (2 : ℕ) * c < cGam')
    (hγc : 16 * (S.L : ℝ) ^ (3 : ℕ) * c < γ)
    (hOk' : VOk G (repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p))
    {W Wa : Set (Site (SequenceAverages.N0 (TT)))}
    (hadmS : WalkFamilies.Admissible hD RW 𝔔 Wa (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N)) (hadm' : WalkFamilies.Admissible hD RW 𝔔 Wa (repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p))
    (hJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) W μ x → (repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).J μ x = (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N).J μ x)
    (hYW : ∀ q r, (toDomainsDirichlet (TT) hM hR hD).InD q → r ≤ RW →
      enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' centreYc S n mw hmw' hC Y → enl (S := TT) q (r + 9) ⊆ W)
    (hYWa : (TT).ef ⁻¹' (centreYc S n mw hmw' hC Y) ⊆ Wa)
    (hVg : VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N) Y (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p) Y A)
    (hVJ : VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N) Y (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) =
      VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p) Y A)
    (hcons : ∀ i ∈ K₁₂, (consCc S n mw hmw' hC hmn) i ⊆ Y →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N) (RetainedSmallField.consKfP (S := S) (n := n) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X q') (RetainedSmallField.pairConfig S q') (fun _ _ => 0) (fun _ _ _ => 1) i) (Y \ (consCc S n mw hmw' hC hmn) i) (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p) (RetainedSmallField.consKfP (S := S) (n := n) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1) i) (Y \ (consCc S n mw hmw' hC hmn) i) A)
    (hdisj : ∀ i ∈ RetainedSmallField.consK3 S n, i ∉ K₁₂),
    VlayerDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS Ws OD E βo cZ gg K₁₂ c Y q'
        (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) =
      VlayerDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS Ws OD E βo cZ gg K₁₂ c Y q A := by
  intro ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  obtain ⟨-, -, -, -, hCbr, -, hCbd, -⟩ :=
    LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM)
      hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  obtain ⟨-, hCF⟩ := LAc.choose1' (RetainedSmallField.chart_gauge_facts G hG hGc hconn R₀ hR₀ P₀ hP₀) hctE
  have hEq := (VlayerDef_eq G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM cdl₂ Cdl₂ c5' B2' ϱs Cj hcdl₂E hCdl₂E hc5E hB2E
    hϱsE hCjE).2.2.2.2.2 cG cdl Cdl c₀ a Cct cr Cbr cd Cbd hcGE hcdlE hCdlE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  have hgi := VpairQ_gauge_indep_layer G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y Ws UY UY' Tr Tr' A AT hAT K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ U₀' F F' α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1A hs2A hd1A hd2A hmc SY TY Yf k hk hWs hWn hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 c hcα₀ hcα₁ q c₁ q' c₁' hVV hz1 hz2 hz3 hJγ hUYd hUYd' hTrd hTrd' hU₀d hU₀d' hFd hFd' hAl hsmG hsmT 𝔔 hSEH hSE0 hSET hM3 h𝔔 hm1 hct hc5c hcGc hγc hOk' W Wa hadmS hadm' hJ hYW hYWa hVg hVJ hcons hdisj
  have hYcube : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))), fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  -- the restrictions of a datum satisfy the hypotheses of `lem:layer-pair` with the radii `α_{l,0}`, `α_{l,1}`
  have hlay : ∀ (q : RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y))
      (d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS Ws c Y q),
      (∀ b, restrictSupport TY Yf d.U b ∈ G.carrier) ∧
      (∀ b : supportBondSet TY Yf, d.A' b.val.1 b.val.2 ∈ G.lieC) ∧
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y ∩ latSupport S Ws) ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf (restrictSupport TY Yf d.U)) μ ν x : Mat) - 1) ≤
          αl₀ * (a0 S / sp S.L S.k i) ^ (2 : ℕ)) ∧
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf,
        b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y ∩ latSupport S Ws) ∩ S.Ω i)) →
        sp S.L S.k i * ‖d.A' b.val.1 b.val.2‖ ≤ αl₁) ∧
      restrictSupport TY Yf (RetainedSmallField.pairConfig S q) =
        RetainedSmallField.supportMove (restrictSupport TY Yf d.U) (fun b => d.A' b.val.1 b.val.2) := by
    intro q d
    obtain ⟨h1, h2, h3, h4⟩ := layer_hyps_vi (Yt := RetainedSmallField.tilde S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S Ws)
        S n Q hn hmc hRS (fun x (hx : x ∈ centreYc S n mw hmw' hC Y ∩ latSupport S Ws) => ⟨Or.inl hx.1, hx.2⟩) d.hU d.ha d.hA'l d.hb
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
  -- the configuration of a pair with a datum lies in `G^c` (`𝐔 = e^{ia₀A'}U`)
  have hqG : ∀ (q : RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y))
      (d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS Ws c Y q) b, q.1 b ∈ G.complexified := fun q d b => by
    rw [d.hq1 b]
    refine G.complexified.mul_mem (Subgroup.subset_closure ⟨aC S • d.A' b.val.1 b.val.2,
      (G.lieCSubmodule hG).smul_mem _ (d.hA'l _ _), ?_⟩) (hComplex (d.hU _ _))
    rw [mul_smul]
  -- the transport of a datum enlarges the norm by at most `3` (`chart_gauge_facts`, `norm_transA_le`)
  have hTN : ∀ (q : RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y))
      (d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS Ws c Y q) (X : Form1 N (nn (hS S) S.mT S.k n)),
      gFormNorm S n g (transA S n (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart) X) ≤
        3 * gFormNorm S n g X := by
    intro q d X
    obtain ⟨hUG, hA'l, hPl, hA0, hV⟩ := hlay q d
    obtain ⟨-, hAdd, -⟩ := hCF S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (layerSupport_inter S hWn _) αl₀ αl₁ hαl₀ hαl₁ hsmT _ _ _
      hUG hA'l hV hPl hA0
    exact norm_transA_le S n (fun x W => hAdd d.chart x W) g X
  have hAk := gFormNorm_AdF_le G S n hk g A
  have hTN' : ∀ (d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS Ws c Y q'),
      gFormNorm S n g (transA S n (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d.chart) (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A)) ≤
        3 * gFormNorm S n g A := fun d =>
    (hTN q' d _).trans (mul_le_mul_of_nonneg_left hAk (by norm_num))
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
  have hN1 : gFormNorm S n g AT ≤ 3 * gFormNorm S n g A := by rw [hAT, hTrd]; exact hTN q c₁ A
  have hN2 : gFormNorm S n g (transA S n Tr' (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A)) ≤ 3 * gFormNorm S n g A := by rw [hTrd']; exact hTN' c₁'
  obtain ⟨hs1, hs2, hd1, hd2, -⟩ := hsm _ hN1
  obtain ⟨hs1', hs2', hd1', hd2', -⟩ := hsm _ hN2
  -- the conditions of `layer_hall` at `Ad_k A`, whose norm is at most that of `A` (`gFormNorm_AdF_le`)
  have h3k : 3 * gFormNorm S n g (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) ≤ 3 * gFormNorm S n g A :=
    mul_le_mul_of_nonneg_left hAk (by norm_num)
  have hs3' := (mul_le_mul_of_nonneg_left h3k hbd).trans hd1A
  have hs4' := (small_mono_three hP hbd hb2 hCul he (by have := norm_nonneg ((g : ℂ) •
    (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A)); unfold gFormNorm; positivity) h3k).trans hd2A'
  have hAsl : ∀ ν z, (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) ν z ∈ G.lieC := fun ν z => GaugeGroup.Ad_mem_lieC hG (hComplex (hk _)) (hAl ν z)
  -- the potentials at the two pairs are those at the quadruples of the given data (`VlayerDef_eq`)
  rw [@hEq S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y Ws UY' Tr' (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) (transA S n Tr' (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A)) rfl K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀' F' α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO (hsη _ hN2) hR2 hRMr hML hcc hs1' hs2' hd1' hd2' hmc hWs hWn hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 c hcα₀ hcα₁ q' c₁' hz1 hz2 hz3 hJγ hUYd' hTrd' hU₀d' hFd' hAsl hsmG 𝔔 hSEH hSE0 hSET hM3 (hqG q' c₁') hdisj h𝔔 hm1 hct hc5c hcGc hγc hs3' hs4',
    @hEq S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y Ws UY Tr A AT hAT K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ F α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO (hsη _ hN1) hR2 hRMr hML hcc hs1 hs2 hd1 hd2 hmc hWs hWn hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 c hcα₀ hcα₁ q c₁ hz1 hz2 hz3 hJγ hUYd hTrd hU₀d hFd hAl hsmG 𝔔 hSEH hSE0 hSET hM3 (hqG q c₁) hdisj h𝔔 hm1 hct hc5c hcGc hγc hd1A hd2A']
  -- the potentials at the two quadruples agree (`VpairQ_gauge_indep_layer`)
  obtain ⟨hUG, hA'l, hPl, hA0, hV⟩ := hlay q c₁
  obtain ⟨hUG', hA''l, hPl', hA0', hV'⟩ := hlay q' c₁'
  exact @hgi S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y Ws UY UY' Tr Tr' A AT hAT K₁₂ (RetainedSmallField.consKfP (S := S) (n := n) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1)) (RetainedSmallField.consKfP (S := S) (n := n) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X q') (RetainedSmallField.pairConfig S q') (fun _ _ => 0) (fun _ _ _ => 1)) Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ U₀' F F' α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1A hs2A hd1A hd2A hmc k hk hWs hWn hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 _ _ _ _ _ hUG hA'l hV hPl hA0 hUG' hA''l (hVV.symm.trans hV') hPl' hA0' c₁.chart (hVV ▸ c₁'.chart) hz1 hz2 hz3 hJγ hUYd (hUYd'.trans (chartCritical_cast S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) hVV c₁'.chart).symm) hTrd (hTrd'.trans (chartTransport_cast S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) hVV c₁'.chart).symm) hU₀d (hU₀d'.trans (chartReal_cast S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) hVV c₁'.chart).symm) hFd (hFd'.trans (chartField_cast S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) hVV c₁'.chart).symm) hAl hsmG hsmT 𝔔 hSEH hSE0 hSET hM3 (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p) (repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p) hOk' c₁.skew W Wa hadmS hadm' hJ hYW hYWa hVg hVJ hcons hdisj

end RetainedUnit
end CoreLean
