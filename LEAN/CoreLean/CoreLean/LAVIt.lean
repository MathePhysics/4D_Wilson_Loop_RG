module

public import CoreLean.CubeRealIdentity
public import CoreLean.NearTheta
public import CoreLean.LAVIr
public import CoreLean.LAVIp
public import CoreLean.PairOnSupport

@[expose] public section
/-! # `prop:localised-action`(vi): the potential in the layers is invariant under the gauge transformations

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), "(vi): the function": "Let `w` be a gauge transformation of the
sites of `Y^∼` with values in `G`. The transformed pair is a pair of the layers with the real part `U^w` and the
transformed forms [...] The first two terms are invariant by Lemma `lem:remainder-local`(ii), the third by the covariance
of `𝔟` and `𝓗°` and the invariance of the functions `𝖪_𝔠`, and the fourth by Lemma `lem:layer-pair`(ii)".

`VlayerDef_invariant`: for a pair `q` of the layers (a datum `c₁` of `LayerChoice`) and a gauge transformation `k` with
values in `G`, the potential at `q^k` (`gaugePair`) and `Ad_kA` equals that at `q` and `A`. The inputs of
`VlayerDef_gauge` are discharged:
* the transformed pair has a datum `c₁'` (`layerChoice_gauge`: (a)–(c) are gauge covariant);
* `Φ* = (q₁'.U, Ad_kK, Ad_kψ, Ad_kp″)` agrees with `q₁^k` on the sites of `Y^♯` (`pairConfig_gaugePair`), so it is
  admissible (`admissible_QXT_gauge`, `admissible_QXT_eqOn`), and its second entry is that of `q₁'` at the interior
  bonds (`quadJ_congr_interior`, `quad_J_gauge`, the currents of the data being the second entries of the pairs);
* the first two terms by `first_two_gauge`, the third by `cons_layer_gauge` at `q₁ = (U)_{(A', K, ψ, p″)}`
  (`repQuad_eq_move`);
* the restrictions of `q` and `q^k` to the sites of `Y^♯` are related by `k` (`supportGauge_restrict`), and the
  constituents of the third kind are not of the first two kinds.
The quadruples of all the data of `q` and `q^k` are admissible by `layer_hall_named`. The representatives of the spaces of the terms treated directly, and the inputs of `remainder_local` are
hypotheses, as in `localised_action_vi`.
* `VlayerDef_invariant`. -/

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

/-- **`prop:localised-action`(vi): the invariance of the potential in the layers** (see the module documentation). -/
theorem VlayerDef_invariant (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN1 : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c₀f Kf cmf a₆ c₁₅ crc Cbc : ℝ, 0 < c₀f ∧ 0 < cmf ∧ 1 ≤ Kf ∧ 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < crc ∧
    0 ≤ Cbc ∧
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
    c₀ = LAc.c₀ G hG hGc hconn hN1 R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    a = LAc.a G hG hGc hconn hN1 R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cct = LAc.Cct G hG hGc hconn hN1 R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    cr = LAc.cr G hG hGc hconn hN1 R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cbr = LAc.Cbr G hG hGc hconn hN1 R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    cd = LAc.cd G hG hGc hconn hN1 R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cbd = LAc.Cbd G hG hGc hconn hN1 R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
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
 (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ η)
 (hR2 : 2 * S.L ≤ (TT).R) (hRMr : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ (3 : ℕ) ≤ S.L ^ mw)
 (hcc : ccube ≤ min cr cd) 
 (hs1A : 16 * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * (3 * gFormNorm S n g A)) ≤ a7 (hS S) rM)
 (hs2A : 16 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)) ≤ a7 (hS S) rM)
 (hd1A : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) ≤ a7 (hS S) rM)
 (hd2A : 16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂) (hmc : Q.mc ≤ S.mM),
    let SY := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)
    ∀ (k : Site (SequenceAverages.N0 TY) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hk : ∀ x, k x ∈ G.carrier)
    (hWs : IsWalkSupport S n mw RW ΩD W) (hWn : RetainedSmallField.SupportNear S W)
    (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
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
    (hJγ : Cj * (S.L : ℝ) ^ (3 : ℕ) * (αl₀ + αl₁) < γ)
    (hUYd : UY = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hTrd : Tr = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hU₀d : U₀ = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hFd : F = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁.chart)
    (hAl : ∀ ν z, A ν z ∈ G.lieC) (hsmG : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ cG)
    (hsmT : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ ct)
    -- the first three terms (`VpairQ_two_step`, `VpairQ_congr_terms_A`)
    {𝔔 : DomFamily (S := TT) (hM := hM) (hR := hR) (N := N)}
    (h𝔔e : 𝔔 = QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    (hSEH : GridMaps.SEProper 𝔔 (VOk G) ωH KH) (hSE0 : GridMaps.SEProper 𝔔 (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper 𝔔 (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    -- the sizes of `layer_hall`: the quadruples of all the data are admissible
    (hm1 : 6 * S.L * (21 * S.L) * S.L ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀ ≤ S.L ^ mw)
    (hct : (S.L : ℝ) ^ S.mM * (c + c) ≤ LAc.lct G hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hc5c : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) *
      ((S.L : ℝ) ^ (3 : ℕ) * c) ≤ LAc.vqc5 G hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hcGc : 2 * (S.L : ℝ) ^ (2 : ℕ) * LAc.vqB2 G hG hGc hconn R₀ hR₀ P₀ hP₀ * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw +
      2 * (S.L : ℝ) ^ LAc.vqm1 G hG hGc hconn R₀ hR₀ P₀ hP₀) * ((S.L : ℝ) ^ (3 : ℕ) * c) + (S.L : ℝ) ^ (2 : ℕ) * c < cGam')
    (hγc : 16 * (S.L : ℝ) ^ (3 : ℕ) * c < γ)
    -- the second pair, with a datum, agrees with the transform of `q` by `k` on `Y` in the support
    (q' : RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y))
    (c₁' : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q')
    (hag : AgreeOnSupport S W (centreYc S n mw hmw' hC Y) (RetainedSmallField.gaugePair S k q) q')
    -- the first two terms (`first_two_gauge`)
    (h22 : 22 * S.L ^ mw < S.L ^ S.mM) (h𝔔0 : ∀ q₀, 𝔔 q₀ 0 ⊆ QSmall G c₀f 9 q₀) (hloc : IsLocalDomains G 𝔔)
    {κp : ℝ} (hPFr : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hκp : 0 < κp) (hL2 : 2 ≤ S.L) (hr14 : (TT).toContSeq.r1 (1 / 4) θ ≤ ((((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)))
    (h6o : 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM) (h66 : 66 * S.L ^ mw ≤ S.L ^ S.mM) (hmMo : 1 ≤ (oldSeq S n).mM)
    (hLRo : ((oldSeq S n).L : ℝ) < (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ))
    (hRLo : 1 ≤ (oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM)
    (hexpθ : Real.exp (-(θ / 4 * ((((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)))) * ((S.L : ℝ) ^ (8 : ℕ)) ≤ 1)
    {κr : ℝ} (hκr : 2 ≤ κr) (hκpr : κp = κr + 1 / 2) (hc₁₂p : 0 < c₁₂) {a₄ B_H : ℝ} (ha₄ : 0 < a₄) (hBH : 0 ≤ B_H)
    (hγr : γ ≤ rStarRL Kf cmf hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κr) (hg : 0 < g)
    (hgA : ‖(g : ℂ) • A‖ < rStarRL Kf cmf hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κr)
    -- the third term (`cons_layer_gauge`)
    (Tf : Finset (RetainedSmallField.OldTerm S)) (hTf : ∀ τ, τ ∈ Tf ↔ τ.Mem OD)
    (hK₁₂ : K₁₂ ⊆ RetainedSmallField.consK12 OD Tf)
    (hvl : LieCQuad G (RetainedSmallField.formValue S (centreYc S n mw hmw' hC Y) (fun b => c₁.A' b.val.1 b.val.2), c₁.K, c₁.ψ, (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).p))
    {Bb : ℝ} (hBb0 : 0 ≤ Bb) (hηb : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    (hN2n : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S) (hML2 : S.L ^ (2 : ℕ) ≤ S.L ^ S.mM)
    (hα₀6 : α₀ ≤ a₆) (hα₁6 : α₁ ≤ a₆) (hα₁88 : α₁ / 2 ≤ 1 / 88)
    {ηh : ℝ} (hηh0 : 0 < ηh) (hηhα : ηh ≤ c₁₅ * min α₀ α₁ / 3) (hηη : 2 * η < ηh)
    (hinv : ((∀ j, (T j).IsInvariant) ∨ (∀ x, k x = 1) ∨ ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
        RetainedSmallField.RealTransform Q j X α₀ α₁ (RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X q) (RetainedSmallField.restrictRealTo S (centreYc S n mw hmw' hC Y) X (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U)) k))
    (hrepX : ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
      X ⊆ (centreYc S n mw hmw' hC Y) ∧ (T j).dom.ArgRep X
        (RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X q)
        (RetainedSmallField.restrictRealTo S (centreYc S n mw hmw' hC Y) X (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U))
        (RetainedSmallField.restrictFormTo S (centreYc S n mw hmw' hC Y) X (fun b => c₁.A' b.val.1 b.val.2)))
    (h𝔔c : ∀ q₀, 𝔔 q₀ 0 ⊆ QSmall G crc 9 q₀)
    (hsC1 : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbc) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM)
    (hsC2 : Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbc) * ‖(g : ℂ) • A‖) ^ (2 : ℕ) ≤ a7 (hS S) rM)
    (hrows : ∀ i ∈ RetainedSmallField.consK12 OD Tf, consCc S n mw hmw' hC hmn i ⊆ Y →
      16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (S := (TT)) (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ consCc S n mw hmw' hC hmn i)))) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ consCc S n mw hmw' hC hmn i)))) (rowsQ S n mw hmw' hC hG cset bset rM g (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p) A)) ≤ c₁₂)
    (hrowsB : ∀ i ∈ RetainedSmallField.consK12 OD Tf, consCc S n mw hmw' hC hmn i ⊆ Y →
      ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ consCc S n mw hmw' hC hmn i)))) (rowsQ S n mw hmw' hC hG cset bset rM g (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p) A) c‖ ≤ Bb),
    VlayerDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS W OD E βo cZ gg K₁₂ c Y q'
        (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) =
      VlayerDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS W OD E βo cZ gg K₁₂ c Y q A 
:= by
  obtain ⟨c₀f, Kf, cmf, hc₀f, hcmf, hKf, HF2⟩ := first_two_gauge G hG hGc hconn hN1 h h28 rM hrM
  obtain ⟨a₆, c₁₅, crc, Cbc, ha₆, hc₁₅, hcrc, hCbc, HCL⟩ := cons_layer_gauge hG hGc hconn R₀ P₀ hP₀ hN1 h h28 rM hrM
  refine ⟨c₀f, Kf, cmf, a₆, c₁₅, crc, Cbc, hc₀f, hcmf, hKf, ha₆, hc₁₅, hcrc, hCbc, ?_⟩
  intro ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E
    hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT
    a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y W UY Tr A AT hAT K₁₂ Q hSL
    hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ F α₀ α₁ E₀ κ hα₀
    hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO hηB hR2 hRMr hML hcc
    hs1A hs2A hd1A hd2A hmc SY TY Yf k hk hWs hWn hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀
    hαl₁ hsmall h6 c hcα₀ hcα₁ q c₁ hz1 hz2 hz3 hJγ hUYd hTrd hU₀d hFd hAl hsmG hsmT 𝔔 h𝔔e hSEH hSE0 hSET hM3 hm1 hct hc5c hcGc hγc
    q' c₁' hag h22 h𝔔0 hloc κp hPFr hκp hL2 hr14 h6o h66 hmMo hLRo hRLo hexpθ κr hκr hκpr hc₁₂p a₄ B_H ha₄ hBH hγr hg
    hgA Tf hTf hK₁₂ hvl Bb hBb0 hηb hN2n hML2 hα₀6 hα₁6 hα₁88 ηh hηh0 hηhα hηη hinv hrepX h𝔔c hsC1 hsC2 hrows hrowsB
  subst h𝔔e
  -- the quadruples of all the data are admissible (`layer_hall_named` at `A`)
  obtain ⟨-, -, -, -, -, -, hCbd0, -⟩ := LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN1 R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM) hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  have hL0 : (0 : ℝ) ≤ Lr (hS S) := Nat.cast_nonneg _
  have hbd0 : 0 ≤ 1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hL0 3)) hCbd0)
  have hX0 : 0 ≤ Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) *
      (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) *
        (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) := by
    have h3y : 0 ≤ 3 * gFormNorm S n g A := mul_nonneg zero_le_three (norm_nonneg _)
    have hCul : 0 ≤ Cul (hS S) rM := div_nonneg (by norm_num) (sq_nonneg _)
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (add_nonneg (mul_nonneg hbd0 h3y)
      (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hL0 3)) (mul_nonneg hCul (sq_nonneg _)))))
  have hd2A' : Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) *
      (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) *
        (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂ := by
    linarith only [hX0, hd2A]
  have hadmQ : ∀ (q₀ : RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y))
      (c' : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q₀),
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y))
        (repQuad S n mw hmw' hC q₀ (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c'.U)
          c'.K c'.ψ c'.p) :=
    fun q₀ c' => (congrArg (fun b : ℝ => WalkFamilies.Admissible hD RW
      (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ b) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y))
      (repQuad S n mw hmw' hC q₀ (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c'.U)
        c'.K c'.ψ c'.p)) hββ).mpr ((layer_hall_named G hG hGc hconn R₀ hR₀ P₀ hP₀).2.2.2 S n mw hmw' hC Q hSL hSame
      hϱ hn hΩ2 hRS hmc hMQ h10 (le_trans (by omega : 2 ≤ 2 * S.L) hRMS) RW hsz hm1 hD ccube cE cGam cGam' γ RX hcG0
      hcG1 hcG2 hcE hc48 hγ0 (lt_of_lt_of_eq hβp hββ) (lt_of_eq_of_lt hββ.symm hβ1) hmn Y hWs hWn hYL c hct hc5c hcGc hγc q₀
      rM g κ₁ c₁₂ Cbd hCbd0 A hd1A hd2A' c').1
  have hle := AverageHolo.carrier_le_complexified G hGc hconn
  -- the first entries of the two pairs at the bonds of `Y` in the support
  have hfst : ∀ μ x, S.ef x ∈ centreYc S n mw hmw' hC Y → S.ef (x + unit _ μ) ∈ centreYc S n mw hmw' hC Y → x ∈ W →
      x + unit _ μ ∈ W → RetainedSmallField.pairConfig S q' μ x = ((RetainedSmallField.pairConfig S q).gauge k) μ x :=
    fun μ x h1 h2 h3 h4 => (hag.fst μ x h1 h2 h3 h4).symm.trans
      (RetainedSmallField.pairConfig_gaugePair (S := S) q k (c := (μ, x)) ⟨h1, h2⟩)
  have hzW : walkZone hD RW ⊆ W := walkZone_subset hWs
  -- the quadruple `Φ* = (q₁'.U, Ad_kK, Ad_kψ, Ad_kp″)` agrees with `q₁^k` on the sites of `Y^♯` in the zone of the walks
  have hEqΦ : (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N).EqOn ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y) ∩ walkZone hD RW) :=
    ⟨fun x _ => rfl, fun μ x hx hx' => ⟨hfst μ x hx.1 hx'.1 (hzW hx.2) (hzW hx'.2), rfl⟩, fun μ ν x _ _ _ _ => rfl⟩
  have hadmS : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N) :=
    admissible_QXT_eqOn_cubes G ccube cE RX γ β (admissible_QXT_gauge hG hle hk (hadmQ q c₁)) hEqΦ
      fun _ _ hq hr h => Set.subset_inter h (enl_subset_walkZone hq hr)
  -- the quadruple of the second datum has its configuration in `G^c` and a skew `K`
  have hOk' : VOk G (repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p) := by
    refine ⟨fun μ x => ?_, fun μ ν x => c₁'.skew μ ν x⟩
    show supportedConfigValue S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) (q').1 μ x ∈ G.complexified
    unfold supportedConfigValue
    split_ifs with hb
    · rw [c₁'.hq1 ⟨(μ, x), hb⟩]
      exact G.complexified.mul_mem (RetainedSmallField.expU_aC_mem_complexified hG S (c₁'.hA'l _ _)) (hle (c₁'.hU _ _))
    · exact G.complexified.one_mem
  -- the currents of the quadruples of a datum are the second entry of the pair at the interior bonds of `Y^♯`
  have hcur : ∀ (q₀ : RetainedSmallField.PairOn (N := N) S (centreYc S n mw hmw' hC Y)) (d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c Y q₀),
      ∀ μ x, RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W)) μ x →
      (repQuad S n mw hmw' hC q₀ (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) d.U) d.K d.ψ d.p).J μ x =
        RetainedSmallField.formValue S (centreYc S n mw hmw' hC Y) q₀.2 μ x := by
    intro q₀ d μ x hxW
    have hx := RetainedSmallField.interior_mono S (Set.preimage_mono Set.inter_subset_left :
      RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W) ⊆ RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) hxW
    have hU : ∀ ν y, y ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) ν →
        supportedConfigValue S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) d.U) ν y = d.U ν y :=
      fun ν y hy => dite_eq_left hy
    obtain ⟨e1, e2⟩ := RetainedSmallField.Ds2_D0_interior S hU hx d.K d.ψ
    have e0 : RetainedSmallField.formValue S (centreYc S n mw hmw' hC Y) q₀.2 μ x = q₀.2 ⟨(μ, x), hx.1⟩ := dite_eq_left hx.1
    refine WalkFamilies.q1_current_interior_eq S q₀ _ d.K d.ψ d.p μ x ?_ hx
    rw [e0, d.hq2, e1, e2]
    exact d.hJ μ x hxW
  -- the second entry of `Φ*` is that of the quadruple of the second datum at the interior bonds of `Y^♯`
  have hJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) μ x → (repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).J μ x = (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N).J μ x := by
    intro μ x hxW
    have hx := RetainedSmallField.interior_mono S (Set.preimage_mono Set.inter_subset_left :
      RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W) ⊆ RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) hxW
    have h1 := hcur _ c₁' μ x hxW
    have h2 := hcur _ c₁ μ x hxW
    have h3 := WalkFamilies.quadJ_congr_interior (Φ := (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k) (Φ' := (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N)) hxW
      (fun ν y hy hy' => hfst ν y hy.1 hy'.1 (ef_mem_latSupport.1 hy.2) (ef_mem_latSupport.1 hy'.2)) rfl rfl rfl
    have hJJ : RetainedSmallField.formValue S (centreYc S n mw hmw' hC Y) q'.2 μ x =
        Ad (k x) (RetainedSmallField.formValue S (centreYc S n mw hmw' hC Y) q.2 μ x) :=
      (hag.interior hxW).symm.trans (RetainedSmallField.formValue_on S _ hx.1)
    exact h1.trans (hJJ.trans ((congrArg (Ad (k x)) h2.symm).trans
      ((congrFun (congrFun (CoreLean.WalkFamilies.J_gauge (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p) k) μ) x).symm.trans h3.symm)))
  -- the first two terms (`first_two_gauge`)
  have hvΦ : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).K, (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).ψ, (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).p) :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, hvl.2.1, hvl.2.2.1, hvl.2.2.2⟩
  have hvΨ : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N).K, (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N).ψ, (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N).p) :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun μ ν x => GaugeGroup.Ad_mem_lieC hG (hle (hk x)) (hvl.2.1 μ ν x),
      fun x => GaugeGroup.Ad_mem_lieC hG (hle (hk x)) (hvl.2.2.1 x),
      fun μ x => GaugeGroup.Ad_mem_lieC hG (hle (hk x)) (hvl.2.2.2 μ x)⟩
  have hskΦ : ∀ μ ν x, (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).K μ ν x = -(repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).K ν μ x := fun μ ν x => c₁.skew ν μ x
  have hskΨ : ∀ μ ν x, (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N).K μ ν x = -(⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N).K ν μ x := fun μ ν x => by
    show Ad (k x) (c₁.K μ ν x) = -Ad (k x) (c₁.K ν μ x)
    rw [c₁.skew ν μ x, Ad_neg]
  have hFT := HF2 S hSh hn mw hmw' hC hD hlev hR2 hRMr hML hR8 h22 h𝔔0 hloc hPFr hκp hL2 hRMS hRMT hθ hr14 hC₁₉ h6o h66
    hmMo hLRo hRLo hexpθ hκr hκpr hc₁₂p ha₄ hBH hγr hmn g hg cset bset hcO hbO Y (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p) (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N) k hk hvΦ hskΦ hvΨ hskΨ
    (hadmQ q c₁) hadmS hEqΦ A hAl hgA
  -- the third term (`cons_layer_gauge`), at `q₁ = (U)_{(A', K, ψ, p″)}` (`repQuad_eq_move`)
  have hQ1 : (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p) = Quad.move (S := TT) (supportedConfigValue S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U)) (RetainedSmallField.formValue S (centreYc S n mw hmw' hC Y) (fun b : RetainedSmallField.XBonds S (centreYc S n mw hmw' hC Y) => c₁.A' b.val.1 b.val.2), c₁.K, c₁.ψ, (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).p) :=
    repQuad_eq_move S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) (fun b : RetainedSmallField.XBonds S (centreYc S n mw hmw' hC Y) => c₁.A' b.val.1 b.val.2) (fun b => c₁.hq1 b) c₁.K c₁.ψ c₁.p
  have hcons : ∀ i ∈ K₁₂, (consCc S n mw hmw' hC hmn) i ⊆ Y → _ := fun i hi hCY => by
    have hc := HCL S hSh n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g (supportedConfigValue S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U)) (RetainedSmallField.formValue S (centreYc S n mw hmw' hC Y) (fun b : RetainedSmallField.XBonds S (centreYc S n mw hmw' hC Y) => c₁.A' b.val.1 b.val.2), c₁.K, c₁.ψ, (repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).p) A Y hPF hvl
      (fun μ ν x => c₁.skew ν μ x)
      ((congrArg (fun Φ0 : Quad (TT) N => WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) Φ0) hQ1).mp (hadmQ q c₁)) hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hβ1.le hRMS hRMT hcO
      hbO hBb0 hηb hN4 hN2n Q hSL hSame hϱ hMQ (Nat.succ_le_of_lt hn) hRS hΩ2 hML2 (hββ ▸ hβ0) hββ OD Tf hTf E βo cZ
      hα₀ hα₁ hα₀6 hα₁6 hα₁88 T hET hηh0 hηhα hηη q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) (fun b : RetainedSmallField.XBonds S (centreYc S n mw hmw' hC Y) => c₁.A' b.val.1 b.val.2) hrepX
      (fun μ x => by
        unfold supportedConfigValue
        split_ifs
        exacts [c₁.hU _ _, G.carrier.one_mem])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) hn hlev hR2 hRMr hML hR8 h3L h𝔔c hκ hc₁₂ subset_rfl (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N) k hk hinv hvΨ hskΨ
      ((congrArg (fun Φ0 : Quad (TT) N => (⟨(repQuad S n mw hmw' hC q' (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁'.U) c₁'.K c₁'.ψ c₁'.p).U, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).K, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).ψ, ((repQuad S n mw hmw' hC q (restrictSupport S (RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y)) c₁.U) c₁.K c₁.ψ c₁.p).gauge k).p⟩ : Quad (TT) N).EqOn (Φ0.gauge k) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y) ∩ walkZone hD RW)) hQ1).mp hEqΦ) hadmS hAl hsC1 hsC2
      ((congrArg (fun Φ0 : Quad (TT) N => ∀ i ∈ RetainedSmallField.consK12 OD Tf, consCc S n mw hmw' hC hmn i ⊆ Y →
      16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (S := (TT)) (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ consCc S n mw hmw' hC hmn i)))) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ consCc S n mw hmw' hC hmn i)))) (rowsQ S n mw hmw' hC hG cset bset rM g Φ0 A)) ≤ c₁₂) hQ1).mp hrows)
      ((congrArg (fun Φ0 : Quad (TT) N => ∀ i ∈ RetainedSmallField.consK12 OD Tf, consCc S n mw hmw' hC hmn i ⊆ Y →
      ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ consCc S n mw hmw' hC hmn i)))) (rowsQ S n mw hmw' hC hG cset bset rM g Φ0 A) c‖ ≤ Bb) hQ1).mp hrowsB) K₁₂ hK₁₂ i hi hCY
    have hK := consKfP_congr_support S n mw hmw' hC hG Q OD E βo cZ hmn hag (Nat.succ_le_of_lt hn) hRS hML2 hWn
      (fun τ h => (hTf τ).1 h) i (hK₁₂ hi) hCY
    rw [← hK] at hc
    exact hc.trans (congrArg (fun Φ0 : Quad (TT) N => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g Φ0 (RetainedSmallField.consKfP (S := S) (n := n) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S (centreYc S n mw hmw' hC Y) X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1) i) (Y \ (consCc S n mw hmw' hC hmn) i) A) hQ1.symm)
  -- the restrictions of the two pairs to the sites of `Y^♯` are related by `k`
  have hVV : restrictSupport TY Yf (RetainedSmallField.pairConfig S q') =
      RetainedSmallField.supportGauge (restrictSupport TY Yf (RetainedSmallField.pairConfig S q)) k := by
    refine Eq.trans ?_ (RetainedSmallField.supportGauge_restrict TY Yf (RetainedSmallField.pairConfig S q) k).symm
    funext b
    exact hfst _ _ b.2.1.1 b.2.2.1 (ef_mem_latSupport.1 b.2.1.2) (ef_mem_latSupport.1 b.2.2.2)
  -- the constituents of the third kind are not among those of the first two kinds
  have hdisj : ∀ i ∈ RetainedSmallField.consK3 S n, i ∉ K₁₂ := fun i hi hiK => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨y, -, hy⟩ := Finset.mem_map.1 (hK₁₂ hiK)
    simp at hy
  exact @VlayerDef_gauge N _ G hG hGc hconn hN1 R₀ hR₀ P₀ hP₀ h h28 rM hrM ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a
    Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE S
    n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B
    δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y W UY
    (chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁'.chart) Tr
    (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁'.chart) A AT hAT K₁₂ Q hSL hSame hϱ
    hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀
    (chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁'.chart) F
    (chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c₁'.chart) α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1
    hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1A hs2A hd1A hd2A hmc k hk
    hWs hWn hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 c hcα₀ hcα₁
    q c₁ q' c₁' hVV hz1 hz2 hz3 hJγ hUYd rfl hTrd rfl hU₀d rfl hFd rfl hAl hsmG
    hsmT _ hSEH hSE0 hSET hM3 rfl hm1 hct hc5c hcGc hγc hOk' ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W))
    ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) hadmS (hadmQ _ c₁') hJ
    (fun _ _ hq hr h _ hx => ⟨h hx, ef_mem_latSupport.2 (hWs.enl_subset hq hr hx)⟩) subset_rfl hFT.1 hFT.2 hcons hdisj

end RetainedUnit
end CoreLean

end
