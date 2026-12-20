import CoreLean.LATransBound
import CoreLean.LAConstsT

/-! # The potential of a domain at a pair, with the smallness of the function

BALABAN_CORE.tex, `prop:localised-action`(ii) and its proof: `VspaceDef_eq2` is `VspaceDef_eq` with the conditions of
smallness on the transported functions `gA^T` of all charts replaced by the same conditions on `3‖gA‖`: the transports
satisfy `‖Ad_{T(x)}Z‖ ⩽ 3‖Z‖` (`chart_Ad_bound`), so `‖gA^T‖ ⩽ 3‖gA‖` (`norm_transA_le`), and the conditions are monotone
in the size (`small_mono_one`, `small_mono_two`, `small_mono_three`).
* `VspaceDef_eq2`. -/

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

/-- **The potential of a domain at a pair, with the smallness of the function** (see the module documentation). -/
theorem VspaceDef_eq2 (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∀ ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd : ℝ,
    ct = LAc.ctA G hG hGc hconn R₀ P₀ hP₀ →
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
 (UY : Config N (SequenceAverages.N0 (TT))) (Tr : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
 (A : Form1 N (nn (hS S) S.mT S.k n)) (AT : Form1 N (nn (hS S) S.mT S.k n))
    (hAT : AT = transA S n Tr A)
 (K₁₂ : Finset (RetainedSmallField.ConsIdx S n))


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
 (U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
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
 (hd2A : 16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂)
 (hmc : Q.mc ≤ S.mM),
    let SY := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' (centreYc S n mw hmw' hC Y)
    ∀ (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) (hYO : (centreYc S n mw hmw' hC Y) ⊆ S.Ω (n + 1))
    (hMw : Q.layer.Mw = (S.L : ℝ) ^ mw) (hRW : Q.layer.RW = RW) (hϱs : ϱs ≤ (S.L : ℝ) ^ mw)
    (cGam cGam' : ℝ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube)
    (hc48 : ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβp : 0 < β) (hβ1 : β < 1)
    (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsmall : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    (h6 : 6 * Cdl * αl₁ ≤ 1 / 8)
    (Z : Set (Tor (ellT S.L S.mT))) (hYZ : (centreYc S n mw hmw' hC Y) ⊆ Z) (q : RetainedSmallField.PairOn (N := N) S Z)
    (c : SpaceChoice hG S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) q αl₀ αl₁)
    (hz1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ *
      (αl₀ + αl₁) + (S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (αl₀ + αl₁) < γ)
    (hUYd : UY = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c.chart)
    (hTrd : Tr = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c.chart)
    (hU₀d : U₀ = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c.chart)
    (hFd : F = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) c.chart)
    (hAl : ∀ ν z, A ν z ∈ G.lieC) (hsmG : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ cG)
    -- the first three terms (`VpairQ_rep_indep`)
    {𝔔 : DomFamily (S := TT) (hM := hM) (hR := hR) (N := N)}
    (hSEH : GridMaps.SEProper 𝔔 (VOk G) ωH KH) (hSE0 : GridMaps.SEProper 𝔔 (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper 𝔔 (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    (hqG : ∀ b, q.1 b ∈ G.complexified)
    (hadm : WalkFamilies.Admissible hD RW 𝔔
      {x | S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y} (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p))
    (hdisj : ∀ i ∈ RetainedSmallField.consK3top S n, i ∉ K₁₂)
    {sz : ℝ} {Mz : ℕ} (hsz : 0 < sz) (hMz : 0 < Mz) (hpz : ellT S.L S.mT = Mz * sz) (haz : SequenceAverages.a0 S ≤ sz)
    (hYc : RetainedSmallField.IsCubeUnion S sz (centreYc S n mw hmw' hC Y))
    (hYZt : RetainedSmallField.tilde S sz (centreYc S n mw hmw' hC Y) ⊆ Z)
    (hallA : ∀ c' : SpaceChoice hG S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) q αl₀ αl₁,
      WalkFamilies.Admissible hD RW 𝔔 {x | S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y} (repQuad S n mw hmw' hC q c'.Ux c'.K c'.ψ c'.p))
    (hsmT : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ ct),
    VspaceDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS OD E βo cZ gg K₁₂ Y q αl₀ αl₁ A =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p) (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1)) (RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) Y A (AT) := by
  intro ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  obtain ⟨hc₀, ha, hCct, hcr, hCbr, hcd, hCbd, -⟩ :=
    LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM)
      hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  obtain ⟨hct, hTB⟩ :=
    LAc.choose1' (chart_Ad_bound G hG hGc hconn R₀ P₀ hP₀)
      hctE
  have hK := VspaceDef_eq G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY Tr A AT hAT K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM hn1 OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ F α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1A hs2A hd1A hd2A hmc SY TY Yf hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ q c hz1 hz2 hz3 hJγ hUYd hTrd hU₀d hFd hAl hsmG 𝔔 hSEH hSE0 hSET hM3 hqG hadm hdisj sz Mz hsz hMz hpz haz hYc hYZt hallA hsmT
  have hYcube : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))),
      fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  -- `‖gA^T‖ ⩽ 3‖gA‖` for the chart of every datum (`chart_Ad_bound`, `norm_transA_le`)
  have hN3 : ∀ c' : SpaceChoice hG S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) q αl₀ αl₁,
      gFormNorm S n g (transA S n (chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) c'.chart) A) ≤ 3 * gFormNorm S n g A := fun c' =>
    norm_transA_le S n (fun x W => (hTB S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ _ hYcube αl₀ αl₁ hαl₀ hαl₁ hsmT q hYZ c'
      x W).1) g A
  have hNc : gFormNorm S n g AT ≤ 3 * gFormNorm S n g A := by rw [hAT, hTrd]; exact hN3 c
  -- the numbers are nonnegative
  have hL0 : (0 : ℝ) ≤ Lr (hS S) := Nat.cast_nonneg _
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hP : 0 ≤ lieCProjNorm hG := norm_nonneg _
  have hbr : 0 ≤ 1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr := by positivity
  have hbd : 0 ≤ 1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd := by positivity
  have hb2 : 0 ≤ 2 * Lr (hS S) ^ (3 : ℕ) := by positivity
  have he : 0 ≤ Real.exp (112 * κ₁) := (Real.exp_pos _).le
  have he16 : 0 ≤ 16 * Real.exp (112 * κ₁) := by positivity
  have h0 : 0 ≤ gFormNorm S n g AT := norm_nonneg _
  have h3y : 0 ≤ 3 * gFormNorm S n g A := by have := norm_nonneg ((g : ℂ) • A); unfold gFormNorm; positivity
  -- the smallness of `gA^T` from that of `3gA`
  have hs1 := (small_mono_one hbr (by norm_num : (0 : ℝ) ≤ 16) hNc).trans hs1A
  have hs2 := (small_mono_two hbr hCul (by norm_num : (0 : ℝ) ≤ 16) h0 hNc).trans hs2A
  have hd1 := (mul_le_mul_of_nonneg_left hNc hbd).trans hd1A
  have hd2 := (small_mono_three hP hbd hb2 hCul he16 h0 hNc).trans hd2A
  have hX : 0 ≤ Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) :=
    mul_nonneg he (mul_nonneg hP (add_nonneg (mul_nonneg hbd h3y) (mul_nonneg hb2 (mul_nonneg hCul (sq_nonneg _)))))
  have hd2' : Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂ := by
    linarith only [hX, hd2A]
  exact @hK S n mw hmw' hC hSh αl₀ αl₁ hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY Tr A AT hAT K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM hn1 OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ F α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1 hs2 hd1 hd2 hmc hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ q c hz1 hz2 hz3 hJγ hUYd hTrd hU₀d hFd hAl hsmG 𝔔 hSEH hSE0 hSET hM3 hqG hadm hdisj sz Mz hsz hMz hpz haz hYc hYZt (fun c' => ⟨hallA c', (mul_le_mul_of_nonneg_left (hN3 c') hbd).trans hd1A, (small_mono_three hP hbd hb2 hCul he (norm_nonneg _) (hN3 c')).trans hd2'⟩)

end RetainedUnit
end CoreLean
