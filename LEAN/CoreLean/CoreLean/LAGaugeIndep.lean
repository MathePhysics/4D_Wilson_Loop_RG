import CoreLean.LAFourthGaugeRep
import CoreLean.LAPairTwoStep
import CoreLean.LAChartGaugeFacts
import CoreLean.LAChartLie
import CoreLean.LATransGauge
import CoreLean.LAGFormGauge

/-! # The potential at representatives of a pair and of its gauge transform

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), `eq:localised-action-invariance`: "Let `w` be a gauge
transformation of the sites of `Z` with values in `G`. [...] The first two terms are invariant by Lemma
`lem:remainder-local`(ii), the third by the covariance of `𝔟` and `𝓗°` and the invariance of `𝖪_𝔠`, and the fourth by
Lemma `lem:domain-pair`(ii) and Lemma `lem:cube-terms`(v)." At representatives `(U, A', K, ψ, p)` of a pair `q` on `Z`
and `(U', A'', K', ψ', p')` of a pair `q'` on `Z'` whose configuration on the bonds of `Y` is the transform by `k` of
that of `q` (`hVV`), the potential `eq:potential-pair` formed with the second and `Ad_kA` equals that formed with the
first and `A`. The first three terms are compared through `Φ* = (q₁'.U, Ad_kK, Ad_kψ, Ad_kp)`: it has the configuration
of `q₁'` and the second entry of `q₁'` at the interior bonds of `W` (`hJ`, `VpairQ_two_step`), and its terms at `Ad_kA`
are those of `q₁` at `A` (`hVg`, `hVJ`, `hcons`: the locality and the invariance of `lem:remainder-local`(ii) and of the
terms of the constituents, given here); the fourth term is `VpairQ_fourth_gauge_rep`.
* `VpairQ_gauge_indep`. -/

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

/-- **The potential at representatives of a pair and of its gauge transform** (see the module documentation). -/
theorem VpairQ_gauge_indep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
 (UY UY' : Config N (SequenceAverages.N0 (TT))) (Tr Tr' : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
 (A : Form1 N (nn (hS S) S.mT S.k n)) (AT : Form1 N (nn (hS S) S.mT S.k n))
    (hAT : AT = transA S n Tr A)
 (K₁₂ : Finset (RetainedSmallField.ConsIdx S n))
 (Kf₁ Kf₁' : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
 -- the old terms and the cubes of the step
 (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
 (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
 (hM6 : 6 ≤ S.L ^ S.mM) (hRS : 27 ≤ S.R) (hΩ2 : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L) (hmM : 1 ≤ S.mM) (hn1 : 1 ≤ n)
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
 (T : ∀ j : ℕ, RetainedSmallField.RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T j).E)
 (η : ℝ) (hη : 0 < η) (hC1 : Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
 (hC2 : Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ min α₀ α₁)
 (hββ : β = Q.βd) (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ (TT).L) (h27T : 27 ≤ (TT).R) (hθ : 0 < θ)
 (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
 (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ0 : 0 ≤ β)
 (hN : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
 (hjY : ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ (centreYc S n mw hmw' hC Y) →
 n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
 (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
 (hbO : ∀ b ∈ bset, b ∈ bO S n)
 (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * (retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))).U n) ((g : ℂ) • AT))))) ≤ η)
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
    (hηB' : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * (retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY'))).U n) ((g : ℂ) • transA S n Tr' (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A)))))) ≤ η)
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
    (hsmT : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ ct)
    -- the first three terms (`VpairQ_two_step`, `VpairQ_congr_terms_A`)
    {𝔔 : DomFamily (S := TT) (hM := hM) (hR := hR) (N := N)}
    (hSEH : GridMaps.SEProper 𝔔 (VOk G) ωH KH) (hSE0 : GridMaps.SEProper 𝔔 (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper 𝔔 (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    (K K' : Form2 N (SequenceAverages.N0 S)) (ψ ψ' : Form0 N (SequenceAverages.N0 S))
    (p p' : Form1 N (SequenceAverages.N0 S))
    (hOk' : VOk G (repQuad S n mw hmw' hC q' Ux' K' ψ' p')) (hKs : ∀ μ ν x, K ν μ x = -K μ ν x)
    {W Wa : Set (Site (SequenceAverages.N0 (TT)))}
    (hadmS : WalkFamilies.Admissible hD RW 𝔔 Wa (⟨(repQuad S n mw hmw' hC q' Ux' K' ψ' p').U, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).K, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).ψ, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).p⟩ : Quad (TT) N)) (hadm' : WalkFamilies.Admissible hD RW 𝔔 Wa (repQuad S n mw hmw' hC q' Ux' K' ψ' p'))
    (hJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) W μ x → (repQuad S n mw hmw' hC q' Ux' K' ψ' p').J μ x = (⟨(repQuad S n mw hmw' hC q' Ux' K' ψ' p').U, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).K, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).ψ, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).p⟩ : Quad (TT) N).J μ x)
    (hYW : (TT).ef ⁻¹' (centreYc S n mw hmw' hC Y) ⊆ W) (hYWa : (TT).ef ⁻¹' (centreYc S n mw hmw' hC Y) ⊆ Wa)
    (hVg : VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (⟨(repQuad S n mw hmw' hC q' Ux' K' ψ' p').U, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).K, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).ψ, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).p⟩ : Quad (TT) N) Y (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (repQuad S n mw hmw' hC q Ux K ψ p) Y A)
    (hVJ : VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) (⟨(repQuad S n mw hmw' hC q' Ux' K' ψ' p').U, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).K, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).ψ, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).p⟩ : Quad (TT) N) Y (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) =
      VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) (repQuad S n mw hmw' hC q Ux K ψ p) Y A)
    (hcons : ∀ i ∈ K₁₂, (consCc S n mw hmw' hC hmn) i ⊆ Y →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g (⟨(repQuad S n mw hmw' hC q' Ux' K' ψ' p').U, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).K, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).ψ, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).p⟩ : Quad (TT) N) (Kf₁' i) (Y \ (consCc S n mw hmw' hC hmn) i) (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g (repQuad S n mw hmw' hC q Ux K ψ p) (Kf₁ i) (Y \ (consCc S n mw hmw' hC hmn) i) A)
    (hdisj : ∀ i ∈ RetainedSmallField.consK3top S n, i ∉ K₁₂),
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (repQuad S n mw hmw' hC q' Ux' K' ψ' p') (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY'))) K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) Kf₁' (RetainedSmallField.critKf hn Q OD E βo cZ gg UY' U₀' F') Y (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) (transA S n Tr' (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A)) =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (repQuad S n mw hmw' hC q Ux K ψ p) (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) Y A (AT) := by
  intro ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  have hK := VpairQ_fourth_gauge_rep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY UY' Tr Tr' A AT hAT K₁₂ Kf₁ Kf₁' Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM hn1 OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ U₀' F F' α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1A hs2A hd1A hd2A hmc SY TY Yf k hk hηB' hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ q Z' hYZ' q' Ux Ux' A'X A'X' γr γr' hRp hRp' U U' V hVV d d' hz1 hz2 hz3 hJγ hUYd hUYd' hTrd hTrd' hU₀d hU₀d' hFd hFd' hAl hsmG hsmT 𝔔 hSEH hSE0 hSET hM3 K K' ψ ψ' p p' hOk' hKs W Wa hadmS hadm' hJ hYW hYWa hVg hVJ hcons hdisj
  -- the transformed second entry of the first representative is skew
  have hKs' : ∀ μ ν x, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).K ν μ x = -((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).K μ ν x := fun μ ν x => by
    simp only [Quad.gauge, repQuad, hKs μ ν x, Ad, Matrix.mul_neg, Matrix.neg_mul]
  -- the first three terms at the second representative are those at `Φ*` (`VpairQ_two_step`, second entries)
  refine Eq.trans (VpairQ_two_step S n mw hmw' hC hD hSEH hSE0 hSET hM3 a₃ a₅ hG hmn cset bset rM g (⟨(repQuad S n mw hmw' hC q' Ux' K' ψ' p').U, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).K, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).ψ, ((repQuad S n mw hmw' hC q Ux K ψ p).gauge k).p⟩ : Quad (TT) N) (repQuad S n mw hmw' hC q' Ux' K' ψ' p') _ K₁₂ _
    hdisj _ Kf₁' Kf₁' _ Y (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) _ hOk' hKs' hadmS hadm' hJ hYW hYWa (fun _ _ _ => rfl) rfl rfl (fun _ _ _ => rfl)) ?_
  -- those at `Φ*` and `Ad_kA` are those at the first representative and `A` (`hVg`, `hVJ`, `hcons`)
  refine Eq.trans (VpairQ_congr_terms_A S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g _ K₁₂ _ hdisj _ Kf₁ Kf₁' _ Y A (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) _
    hVg hVJ hcons) ?_
  -- the fourth term (`VpairQ_fourth_gauge_rep`)
  exact @hK S n mw hmw' hC hSh αl₀ αl₁ hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY UY' Tr Tr' A AT hAT (repQuad S n mw hmw' hC q Ux K ψ p) K₁₂ Kf₁ A Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM hn1 OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ U₀' F F' α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1A hs2A hd1A hd2A hmc k hk hηB' hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ q Z' hYZ' q' Ux Ux' A'X A'X' γr γr' hRp hRp' hVV d d' hz1 hz2 hz3 hJγ hUYd hUYd' hTrd hTrd' hU₀d hU₀d' hFd hFd' hAl hsmG hsmT

end RetainedUnit
end CoreLean
