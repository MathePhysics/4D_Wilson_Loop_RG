module

public import CoreLean.LAVIf
public import CoreLean.LANormDefs
public import CoreLean.PairTerms4
public import CoreLean.LAIII23
public import CoreLean.RemEfReal
public import CoreLean.LAVIh

@[expose] public section

/-! # The fourth term at the critical pairs in the layers of two gauge fields

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), "(vi): the function": "For the fourth, let `U'` be a second gauge
field with `𝐔 = e^{ia₀A''}U'` which satisfies (a)–(c), and `v = e^{iμ}` the transformation of Lemma `lem:layer-pair`(v),
with `‖μ‖_∞ ⩽ 6C_dl n' ⩽ 1/8`. The critical pair, its quadruple, and the transported function formed with `U'` are the
transforms by `v` of those formed with `U`; both quadruples are admissible on `Y^{∼−2}`; [...] for a cube `□` as in the
last step the two restrictions to `□₀` are representatives of the same set, by Lemma `lem:layer-pair`(iv) for the two
gauge fields; and Lemma `lem:cube-terms`(v) for the cubes at scale `l − 1`, with `u = v`, shows that `𝖪_□` takes the
same value at both."

`VpairQ_fourth_layer_vi` is `VpairQ_fourth_concrete4` with the cubes of all the levels (`K₃ = consK3`) at the charts `d`,
`d'` of `lem:layer-pair` of two gauge fields `(U, A')`, `(U', A'')` of one configuration `V` on the bonds of `Y`, for a
domain `Y` in the layers (no condition `Y ⊂ Ω_{n+1}`): the relations of the two critical pairs are those of
`lem:layer-pair`(v); the representatives of the cubes of the level `m` are those of `lem:layer-pair`(iv) at `l = m + 1`;
the scales of the sites of `□^{∼4}` are at least `m` (`cube4_scale_walk`); the admissibility of the critical quadruples
on `Y^{∼−2}` and the transports along the paths of at most `L^m` bonds of `□^{∼4}` are `crit_pair_admissible` with the
unit factor `c_u = L` (`sp_le_L_bondUnit`) and `layer_cube_transport`.
* `VpairQ_fourth_layer_vi`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

namespace LAc

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : Lattices.SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good)

/-- The 1-th constant of `crit_pair_admissible`, chosen once. -/
def cpdl : ℝ := ch6_1 (RetainedSmallField.crit_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The 2-th constant of `crit_pair_admissible`, chosen once. -/
def cpCdl : ℝ := ch6_2 (RetainedSmallField.crit_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The 3-th constant of `crit_pair_admissible`, chosen once. -/
def cpc5 : ℝ := ch6_3 (RetainedSmallField.crit_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The 4-th constant of `crit_pair_admissible`, chosen once. -/
def cpB2 : ℝ := ch6_4 (RetainedSmallField.crit_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The 5-th constant of `crit_pair_admissible`, chosen once. -/
def cpϱs : ℝ := ch6_5 (RetainedSmallField.crit_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The 6-th constant of `crit_pair_admissible`, chosen once. -/
def cpCj : ℝ := ch6_6 (RetainedSmallField.crit_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)

end LAc

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The fourth term at the critical pairs in the layers of two gauge fields** (see the module documentation). -/
theorem VpairQ_fourth_layer_vi (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
    ∀ cdl Cdl c₀ a Cct cr Cbr cd Cbd : ℝ,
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
    let Yf := SeqDom.ef TY ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)
    ∀ (hWs : IsWalkSupport S n mw RW ΩD W) (hWn : RetainedSmallField.SupportNear S W) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    (hMw : Q.layer.Mw = (S.L : ℝ) ^ mw) (hRW : Q.layer.RW = RW) (hϱs : ϱs ≤ (S.L : ℝ) ^ mw)
    (cGam cGam' : ℝ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube)
    (hc48 : ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβp : 0 < β) (hβ1 : β < 1)
    (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsmall : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    (h6 : 6 * Cdl * αl₁ ≤ 1 / 8)
    (U V U' : SupportedConfig TY Yf N) (A' A'' : supportBondSet TY Yf → Mat)
    (hUG : ∀ b, U b ∈ G.carrier) (hA'l : ∀ b, A' b ∈ G.lieC) (hV : V = RetainedSmallField.supportMove U A')
    (hPl : ∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y ∩ latSupport S W) ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ αl₀ * (a0 S / sp S.L S.k i) ^ (2 : ℕ))
    (hA0 : ∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y ∩ latSupport S W) ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b‖ ≤ αl₁)
    (hUG' : ∀ b, U' b ∈ G.carrier) (hA''l : ∀ b, A'' b ∈ G.lieC) (hV' : V = RetainedSmallField.supportMove U' A'')
    (hPl' : ∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y ∩ latSupport S W) ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U') μ ν x : Mat) - 1) ≤ αl₀ * (a0 S / sp S.L S.k i) ^ (2 : ℕ))
    (hA0' : ∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' ((centreYc S n mw hmw' hC Y ∩ latSupport S W) ∩ S.Ω i)) →
      sp S.L S.k i * ‖A'' b‖ ≤ αl₁)
    (d : RetainedSmallField.SupportChart hG SY Q.P Q.m₁_le (centreYc S n mw hmw' hC Y ∩ latSupport S W) U V)
    (d' : RetainedSmallField.SupportChart hG SY Q.P Q.m₁_le (centreYc S n mw hmw' hC Y ∩ latSupport S W) U' V)
    (hz1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ *
      (αl₀ + αl₁) + (S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (S.L : ℝ) ^ 3 * (αl₀ + αl₁) < γ)
    (hUYd : UY = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hUYd' : UY' = chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hTrd : Tr = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hTrd' : Tr' = chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hvd : v = chartRatio S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) d d')
    (hU₀d : U₀ = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hU₀d' : U₀' = chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hFd : F = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d) (hFd' : F' = chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) d')
    (hJ : ∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC) (hJ' : ∀ μ x, current (aC (TT)) hG UY' μ x ∈ G.lieC)
    (hATl : ∀ ν z, (AT) ν z ∈ G.lieC),
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) UY'))) K₁₂ (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY' U₀' F') Y A₁ (AT') =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y ∩ latSupport S W)) UY))) K₁₂ (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) Y A₁ (AT) := by
  intro cdl₂ Cdl₂ c5' B2' ϱs Cj e₁ e₂ e₃ e₄ e₅ e₆
  obtain ⟨hcdl₂, hCdl₂, hc5', hB2', hCj, hDPA⟩ :=
    LAc.choose6' (RetainedSmallField.crit_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀) e₁ e₂ e₃ e₄ e₅ e₆
  refine ⟨hcdl₂, hCdl₂, hc5', hB2', hCj, ?_⟩
  intro cdl Cdl c₀ a Cct cr Cbr cd Cbd hcdlE hCdlE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  obtain ⟨hcdl, hCdl, hLP⟩ :=
    LAc.choose2' (RetainedSmallField.layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀)
      hcdlE hCdlE
  obtain ⟨hc₀, ha, hCct, hcr, hCbr, hcd, hCbd, hRL, hK⟩ :=
    LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM)
      hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y W UY UY' Tr Tr' v A AT AT' hAT hAT' q₁ K₁₂ Kf₁ A₁ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ U₀' F F' α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1 hs2 hd1 hd1' hd2 hd2' hmc SY TY Yf hWs hWn hYL hsz hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 U V U' A' A'' hUG hA'l hV hPl hA0 hUG' hA''l hV' hPl' hA0' d d' hz1 hz2 hz3 hJγ hUYd hUYd' hTrd hTrd' hvd hU₀d hU₀d' hFd hFd' hJ hJ' hATl
  subst hAT hAT' hUYd hUYd' hTrd hTrd' hvd hU₀d hU₀d' hFd hFd'
  have hYcube : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))), fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  obtain ⟨-, -, -, hIV, hV5⟩ := hLP S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (layerSupport_inter S hWn _) αl₀ αl₁ hαl₀ hαl₁
    (hsmall.trans (min_le_left _ _)) U V A' hUG hA'l hV hPl hA0
  obtain ⟨-, -, -, hIV', -⟩ := hLP S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (centreYc S n mw hmw' hC Y) hYcube _ (layerSupport_inter S hWn _) αl₀ αl₁ hαl₀ hαl₁
    (hsmall.trans (min_le_left _ _)) U' V A'' hUG' hA''l hV' hPl' hA0'
  obtain ⟨hcrit, hcur, htr, -, -, ⟨μv, hμv⟩, -⟩ := hV5 U' A'' hUG' hA''l hV' hPl' hA0' d d'
  obtain ⟨-, hadmY, hAdY₀⟩ := hDPA S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ h10 mw RW hmw' hMw hRW hϱs hC hM hR hD
    ccube cE cGam cGam' γ β RX hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 (centreYc S n mw hmw' hC Y) hYcube _ (layerSupport_inter S hWn _) W hWs Set.Subset.rfl αl₀ αl₁ hαl₀ hαl₁
    (hsmall.trans (min_le_right _ _)) U V A' hUG (fun b => by rw [hV]; rfl) hA'l hPl hA0 d (S.L : ℝ) (by positivity) (fun _ hq _ _ _ hx0 hx1 => sp_le_L_bondUnit (RW := RW) hD hsz hq hx0 hx1) hz1 hz2 hz3 hJγ
  have hAdK := layer_cube_transport S n mw hmw' hC hn (centreYc S n mw hmw' hC Y) _ hAdY₀
  obtain ⟨-, hadmY', -⟩ := hDPA S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ h10 mw RW hmw' hMw hRW hϱs hC hM hR hD
    ccube cE cGam cGam' γ β RX hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 (centreYc S n mw hmw' hC Y) hYcube _ (layerSupport_inter S hWn _) W hWs Set.Subset.rfl αl₀ αl₁ hαl₀ hαl₁
    (hsmall.trans (min_le_right _ _)) U' V A'' hUG' (fun b => by rw [hV']; rfl) hA''l hPl' hA0' d' (S.L : ℝ) (by positivity) (fun _ hq _ _ _ hx0 hx1 => sp_le_L_bondUnit (RW := RW) hD hsz hq hx0 hx1) hz1 hz2 hz3 hJγ
  have h5 : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.cube0 S m k.1 ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      RetainedSmallField.tildeIter S (RetainedSmallField.gridSide S (S.L ^ S.mM) m) 5 (RetainedSmallField.stepCube S m k.1) ⊆
        RetainedSmallField.tildeNeg S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) 2 (centreYc S n mw hmw' hC Y) := fun m k h0 => by
    rw [GridMaps.gridSide_eq_piSide]
    exact h0
  have hjm : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ RetainedSmallField.consK3 S n →
      RetainedSmallField.cube0 S m k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∀ x ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1),
        (m : ℕ) ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x := by
    intro m k hmk _ x hx
    unfold RetainedSmallField.consK3 at hmk
    obtain ⟨y, hy, hxe⟩ := Finset.mem_map.1 hmk
    simp only [Function.Embedding.inr_apply, Sum.inr.injEq] at hxe
    subst hxe
    obtain ⟨hm1, hζ⟩ := (Finset.mem_filter.1 hy).2
    have hsc := cube4_scale_walk S n mw hmw' hC hn hRS hΩ2 m k hm1
      (by obtain ⟨z, hz⟩ := hζ; exact ⟨S.ef z, hz⟩) x hx
    exact ⟨hsc.1, hsc.2.1⟩
  exact hK (S := S) (n := n) (mw := mw) (hmw' := hmw') (hC := hC) (hSh := hSh) (hD := hD) (ωH := ωH) (KH := KH) (ω0 := ω0) (K0 := K0) (ωT := ωT) (KT := KT) (a₃ := a₃) (a₅ := a₅) (hmn := hmn) (cset := cset) (bset := bset) (g := g) (hn := hn) (hlev := hlev) (h3L := h3L) (hR8 := hR8) (hcO := hcO) (hκ := hκ) (hc₁₂ := hc₁₂) (hPF := hPF) (Y := Y) (hYp := critRegion_support S n mw hmw' hC hD hn.le hmM hmn hWs hWn _) (UY := d.critical) (UY' := d'.critical) (Tr := d.transport) (Tr' := d'.transport) (v := (fun x => (d'.wB x)⁻¹ * d.wB x)) (hcrit := hcrit) (hcur := hcur) (hJ := hJ) (hJ' := hJ') (htr := htr) (hgv := (fun x => ⟨1, μv x, G.carrier.one_mem, (hμv x).1, (hμv x).2.1.trans h6, by rw [one_mul]; exact (hμv x).2.2⟩)) (hadmY := (by have hh := hadmY; rw [GridMaps.gridSide_eq_piSide] at hh; exact hh)) (hadmY' := (by have hh := hadmY'; rw [GridMaps.gridSide_eq_piSide] at hh; exact hh)) (A := A) (q₁ := q₁) (K₁₂ := K₁₂) (K₃ := RetainedSmallField.consK3 S n) (hK₃ := Finset.Subset.refl _) (Kf₁ := Kf₁) (A₁ := A₁) (Q := Q) (hSL := hSL) (hSame := hSame) (hϱ := hϱ) (hMQ := hMQ) (hβd := hβd) (h10 := h10) (hM6 := hM6) (hRS := hRS) (hΩ2 := hΩ2) (hLS := hLS) (hmM := hmM) (OD := OD) (E := E) (βo := βo) (cZ := cZ) (hα₀' := (by positivity)) (hα₁' := (by positivity)) (hsmc := hsmc) (C₁₇ := C₁₇) (hC₁₇ := hC₁₇) (h16 := h16) (cc := cc) (gg := gg) (hgw := hgw) (hdec := hdec) (hb := hb) (U₀ := (supportedConfigValue TY Yf d.U₀)) (U₀' := (supportedConfigValue TY Yf d'.U₀)) (F := d.field) (F' := d'.field) (hUY := rfl) (hUY' := rfl) (hq := (fun m k _ h0 => (hIV ((m : ℕ) + 1) (Nat.le_add_left 1 _) m.2 (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) _ (RetainedSmallField.isScaleCube_stepCube S m k.1) k.2 (h5 m k h0) d).1)) (hq' := (fun m k _ h0 => (hIV' ((m : ℕ) + 1) (Nat.le_add_left 1 _) m.2 (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) _ (RetainedSmallField.isScaleCube_stepCube S m k.1) k.2 (h5 m k h0) d').1)) (hder := (fun m k _ h0 => (hIV ((m : ℕ) + 1) (Nat.le_add_left 1 _) m.2 (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) _ (RetainedSmallField.isScaleCube_stepCube S m k.1) k.2 (h5 m k h0) d).2.1)) (hα₀ := hα₀) (hα₁ := hα₁) (hα₀a := hα₀a) (hα₁a := hα₁a) (T := T) (hET := hET) (η := η) (hη := hη) (hC1 := hC1) (hC2 := hC2) (hββ := hββ) (hC₁₉ := hC₁₉) (hLT := hLT) (h27T := h27T) (hθ := hθ) (hr := hr) (hc1 := hc1) (hL9 := hL9) (hβ0 := hβ0) (hN := hN) (hN4 := hN4) (hjm := hjm) (hAdK := fun m k _ => hAdK m k) (hRMS := hRMS) (hRMT := hRMT) (hbO := hbO) (hBb0 := rowsSize_nonneg hG (hS S) rM hCbd (norm_nonneg _)) (hηB := hηB) (hBbR := fun _ _ _ _ _ hYs => hRL.crit S n mw hmw' hC hSh hn hD hlev hR2 hRMr hML hR8
    (hcc.trans (min_le_right _ _)) (by have hh := hadmY; rw [GridMaps.gridSide_eq_piSide] at hh; exact hh) hYs hcO hd1) (hR2 := hR2) (hRMr := hRMr) (hML := hML) (hcc := hcc) (hATl := hATl) (hs1 := hs1) (hs2 := hs2) (hd1 := hd1) (hd1' := hd1') (hd2 := hd2) (hd2' := hd2')

end RetainedUnit
end CoreLean
