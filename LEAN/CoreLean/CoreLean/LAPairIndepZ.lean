module

public import CoreLean.LAPairCurrent
public import CoreLean.LAJLocal
public import CoreLean.LAVIe
public import CoreLean.LAGaugeJ
public import CoreLean.LAPairDefGauge
public import CoreLean.LAPairLocalA
public import CoreLean.LAFirstGauge
public import CoreLean.LAConsKfGauge

@[expose] public section
/-! # The potential of a pair depends on the restriction of the pair to `Y` only

BALABAN_CORE.tex, `prop:localised-action`(ii): the value of `𝐕(Y; ·)` at the restriction of a pair of the space "depends
on this restriction only, not on `Z`, on the real part, or on the forms of the second entry". `VspaceDef_eq3` compares
two representatives over one set `Z`; here the pairs `q` on `Z` and `q'` on `Z'` have the same restriction to `Y`, and
`Z`, `Z'` contain `Y^∼`. This is `VspaceDef_gauge` at the gauge transformation `1`:
* the quadruple with the configuration of `q'` and the forms of the representative of `q` agrees on the sites of `Y` with
  the quadruple of `q`, so it is admissible there, and its current at the interior bonds of `Y` is the second entry;
* the first two terms agree by `first_two_gauge`, the third by `cons_gauge` and `consKfP_congr_restrict` (the functions of
  the constituents in `Y` read the restriction of the pair to `Y`).
* `pair_agree_of_restrict`, `consKfP_congr_restrict`, `VspaceDef_indepZ`. -/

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

/-- **Two pairs with the same restriction to `Y`** agree on the bonds of `Y`. -/
theorem pair_agree_of_restrict {S : SeqDom} {Y Z Z' : Set (Tor (ellT S.L S.mT))} {q : RetainedSmallField.PairOn (N := N) S Z}
    {q' : RetainedSmallField.PairOn (N := N) S Z'}
    (hq : RetainedSmallField.restrictPairTo S Z Y q = RetainedSmallField.restrictPairTo S Z' Y q') :
    (∀ μ x, S.ef x ∈ Y → S.ef (x + unit _ μ) ∈ Y →
      RetainedSmallField.pairConfig S q μ x = RetainedSmallField.pairConfig S q' μ x) ∧
    ∀ μ x, S.ef x ∈ Y → S.ef (x + unit _ μ) ∈ Y →
      RetainedSmallField.formValue S Z q.2 μ x = RetainedSmallField.formValue S Z' q'.2 μ x :=
  ⟨fun μ x hx hx' => congrFun (congrArg Prod.fst hq) ⟨(μ, x), hx, hx'⟩,
    fun μ x hx hx' => congrFun (congrArg Prod.snd hq) ⟨(μ, x), hx, hx'⟩⟩

/-- **The functions of the constituents in `Y` read the restriction of the pair to `Y`.** -/
theorem consKfP_congr_restrict (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {G : GaugeGroup N} (hG : G.LieInput) (Q : RetainedSmallField.PairSetting hG S)
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) {Y : Finset (Tor (ellT (TT).L (TT).mT))} {Z Z' : Set (Tor (ellT S.L S.mT))}
    {q : RetainedSmallField.PairOn (N := N) S Z} {q' : RetainedSmallField.PairOn (N := N) S Z'}
    (hq : RetainedSmallField.restrictPairTo S Z (centreYc S n mw hmw' hC Y) q =
      RetainedSmallField.restrictPairTo S Z' (centreYc S n mw hmw' hC Y) q')
    (i : RetainedSmallField.ConsIdx S n) (hi : consCc S n mw hmw' hC hmn i ⊆ Y) :
    RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z' X q')
        (RetainedSmallField.pairConfig S q') (fun _ _ => 0) (fun _ _ _ => 1) i =
      RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z X q)
        (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1) i := by
  obtain ⟨hcf, hfo⟩ := pair_agree_of_restrict hq
  have hY : ∀ Xs : Set (Tor (ellT (TT).L (TT).mT)), hatCells S n mw hmw' hC hmn Xs ⊆ Y →
      ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ Xs → (TT).ef x ∈ centreYc S n mw hmw' hC Y := fun Xs h x hx =>
    Set.biUnion_subset_biUnion_left (fun y hy => h hy) (ef_mem_centreYc_hat S n mw hmw' hC hmn Xs x hx)
  rcases i with ⟨⟨j, Xs, z⟩ | ⟨j, z⟩, i'⟩ | ⟨m, k⟩
  · have e : RetainedSmallField.restrictPairTo S Z' Xs q' = RetainedSmallField.restrictPairTo S Z Xs q :=
      Prod.ext (funext fun b => (hcf _ _ (hY Xs hi _ b.2.1) (hY Xs hi _ b.2.2)).symm)
        (funext fun b => (hfo _ _ (hY Xs hi _ b.2.1) (hY Xs hi _ b.2.2)).symm)
    funext H
    exact congrArg (fun r => RetainedSmallField.KDirect (n := n) hG (E j) z i' r (RetainedSmallField.formProj hG H)) e
  · funext H
    exact RetainedSmallField.KAction_congr_U_in (βo j) (OD.φ j) j z i' (fun μ y hy hy' =>
      (hcf μ y (hY _ hi y ⟨y, hy, rfl⟩) (hY _ hi _ ⟨_, hy', rfl⟩)).symm) H
  · rfl

/-- **The potential of a pair of the space depends on the restriction of the pair to `Y` only** (see the module
documentation). -/
theorem VspaceDef_indepZ (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c₀f Kf cmf crc Cbc : ℝ, 0 < c₀f ∧ 0 < cmf ∧ 1 ≤ Kf ∧ 0 < crc ∧ 0 ≤ Cbc ∧
    ∀ ct ctg cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd : ℝ,
    ct = LAc.ctA G hG hGc hconn R₀ P₀ hP₀ →
    ctg = LAc.ctG G hG hGc hconn R₀ hR₀ P₀ hP₀ →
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
    (Z' : Set (Tor (ellT S.L S.mT))) (hYZ' : (centreYc S n mw hmw' hC Y) ⊆ Z') (q' : RetainedSmallField.PairOn (N := N) S Z')
    (c' : SpaceChoice hG S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) q' αl₀ αl₁)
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
    (hSEH : GridMaps.SEProper (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) (VOk G) ωH KH) (hSE0 : GridMaps.SEProper (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    
    (hdisj : ∀ i ∈ RetainedSmallField.consK3top S n, i ∉ K₁₂)
    {sz : ℝ} {Mz : ℕ} (hsz : 0 < sz) (hMz : 0 < Mz) (hpz : ellT S.L S.mT = Mz * sz) (haz : SequenceAverages.a0 S ≤ sz)
    (hYc : RetainedSmallField.IsCubeUnion S sz (centreYc S n mw hmw' hC Y))
    (hYZt : RetainedSmallField.tilde S sz (centreYc S n mw hmw' hC Y) ⊆ Z) (hYZt' : RetainedSmallField.tilde S sz (centreYc S n mw hmw' hC Y) ⊆ Z')
    (hsmT : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ ct)
    -- the hypotheses of `lem:space-admissible` for the representatives
    (hRWM : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM) (hZΩ : Z ⊆ S.Ω (n + 1))
    (hZc : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) (n + 1)) Z)
    (hZΩ' : Z' ⊆ S.Ω (n + 1))
    (hZc' : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) (n + 1)) Z')
    (hsa1 : 4 * (S.L : ℝ) ^ S.mM * Q.Br * αl₀ + 2 * αl₁ < S.L * cGam') (hsa2 : 7 * αl₀ < γ)
    (hsmTg : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ ctg)
    -- the two pairs have the same restriction to `Y`
    (hq : RetainedSmallField.restrictPairTo S Z (centreYc S n mw hmw' hC Y) q = RetainedSmallField.restrictPairTo S Z' (centreYc S n mw hmw' hC Y) q')
    (hvl : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).K, (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).ψ, (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).p))
    -- the first two terms (`first_two_gauge`)
    (h22 : 22 * S.L ^ mw < S.L ^ S.mM) (h𝔔0 : ∀ q₀, (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) q₀ 0 ⊆ QSmall G c₀f 9 q₀) (hloc : IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β))
    (hlocΓ : IsLocalDomains G (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β))
    {κp : ℝ} (hPFr : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hκp : 0 < κp) (hL2 : 2 ≤ S.L) (hr14 : (TT).toContSeq.r1 (1 / 4) θ ≤ ((((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)))
    (h6o : 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM) (h66 : 66 * S.L ^ mw ≤ S.L ^ S.mM) (hmMo : 1 ≤ (oldSeq S n).mM)
    (hLRo : ((oldSeq S n).L : ℝ) < (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ))
    (hRLo : 1 ≤ (oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM)
    (hexpθ : Real.exp (-(θ / 4 * ((((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)))) * ((S.L : ℝ) ^ (8 : ℕ)) ≤ 1)
    {κr : ℝ} (hκr : 2 ≤ κr) (hκpr : κp = κr + 1 / 2) (hc₁₂p : 0 < c₁₂) {a₄ B_H : ℝ} (ha₄ : 0 < a₄) (hBH : 0 ≤ B_H)
    (hγr : γ ≤ rStarRL Kf cmf hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κr) (hg : 0 < g)
    (hgA : ‖(g : ℂ) • A‖ < rStarRL Kf cmf hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κr)
    -- the third term (`cons_gauge`)
    (h𝔔c : ∀ q₀, (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) q₀ 0 ⊆ QSmall G crc 9 q₀)
    (hsC1 : (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbc) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM)
    (hsC2 : Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbc) * ‖(g : ℂ) • A‖) ^ (2 : ℕ) ≤ a7 (hS S) rM)
    (hrows : ∀ i ∈ K₁₂, (consCc S n mw hmw' hC hmn i) ⊆ Y → 16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (S := (TT)) (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ (consCc S n mw hmw' hC hmn i))))) (fun _ => 1)
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ (consCc S n mw hmw' hC hmn i))))) (rowsQ S n mw hmw' hC hG cset bset rM g (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p) A)) ≤ c₁₂),
    VspaceDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS OD E βo cZ gg K₁₂ Y q' αl₀ αl₁ A =
      VspaceDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS OD E βo cZ gg K₁₂ Y q αl₀ αl₁ A := by
  obtain ⟨c₀f, Kf, cmf, hc₀f, hcmf, hKf, HF2⟩ := first_two_gauge G hG hGc hconn hN h h28 rM hrM
  obtain ⟨crc, Cbc, hcrc, hCbc, HCG⟩ := cons_gauge G hGc hconn hN h h28 rM hrM
  refine ⟨c₀f, Kf, cmf, crc, Cbc, hc₀f, hcmf, hKf, hcrc, hCbc, ?_⟩
  intro ct ctg cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hctgE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  have hgau := VspaceDef_gauge G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM ct ctg cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hctgE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY Tr A AT hAT K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ F α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1A hs2A hd1A hd2A hmc SY TY Yf hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ q c Z' hYZ' q' c' hz1 hz2 hz3 hJγ hUYd hTrd hU₀d hFd hAl hsmG hSEH hSE0 hSET hM3 hdisj sz Mz hsz hMz hpz haz hYc hYZt hYZt' hsmT hRWM hZΩ hZc hZΩ' hZc' hsa1 hsa2
    hsmTg hq hvl h22 h𝔔0 hloc hlocΓ κp hPFr hκp hL2 hr14 h6o h66 hmMo hLRo hRLo hexpθ κr hκr hκpr hc₁₂p a₄ B_H ha₄ hBH hγr hg hgA h𝔔c hsC1 hsC2 hrows
  have hle := AverageHolo.carrier_le_complexified G hGc hconn
  have hL28 : 28 ≤ S.L := hSL ▸ hR₀
  have hu : ∀ x : Site (SequenceAverages.N0 (TT)), ((fun _ => 1) : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) x ∈ G.carrier := fun _ => G.carrier.one_mem
  -- the configurations and the second entries of the two pairs agree on the bonds of `Y`
  obtain ⟨hcf, hfo⟩ := pair_agree_of_restrict hq
  -- the quadruples of the two representatives are admissible on the sites of `Y` (`space_admissible_T`)
  have hZm := RetainedSmallField.sites_sub_Zminus S hsz hMz hpz haz hYc hYZt
  have hZm' := RetainedSmallField.sites_sub_Zminus S hsz hMz hpz haz hYc hYZt'
  have hadmΦ : WalkFamilies.Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p) := fun q₀ r h1 h2 h3 =>
    (WalkFamilies.space_admissible_T G hG S n hL28 hn hΩ2 mw RW hmw' hRWM hC hM hR hD ccube cE cGam cGam' γ β Q.βd RX
      hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp (le_of_eq hββ) Q.βd_lt_one Z hZΩ hZc αl₀ αl₁ αl₀ Q.Br hαl₀ hαl₁ hαl₀ Q.one_le_Br
      hsa1 hsa2 q c.Ux c.A'X c.K c.ψ c.p c.rep.rep c.rep.real_mem c.boxesG c.rep.form_mem c.rep.form_sup
      c.rep.form_grad c.div c.skew).1 q₀ r h1 h2 (h3.trans hZm)
  have hadm' : WalkFamilies.Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) (repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p) := fun q₀ r h1 h2 h3 =>
    (WalkFamilies.space_admissible_T G hG S n hL28 hn hΩ2 mw RW hmw' hRWM hC hM hR hD ccube cE cGam cGam' γ β Q.βd RX
      hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp (le_of_eq hββ) Q.βd_lt_one Z' hZΩ' hZc' αl₀ αl₁ αl₀ Q.Br hαl₀ hαl₁ hαl₀ Q.one_le_Br
      hsa1 hsa2 q' c'.Ux c'.A'X c'.K c'.ψ c'.p c'.rep.rep c'.rep.real_mem c'.boxesG c'.rep.form_mem c'.rep.form_sup
      c'.rep.form_grad c'.div c'.skew).1 q₀ r h1 h2 (h3.trans hZm')
  -- the quadruple with the configuration of `q'` and the forms of the representative of `q`
  have hEq : (⟨(repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).U, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).K, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).ψ, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).p⟩ : Quad (TT) N).EqOn ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) :=
    ⟨fun x _ => rfl, fun μ x hx hx' => ⟨by
      show RetainedSmallField.pairConfig S q' μ x = (RetainedSmallField.pairConfig S q).gauge (fun _ => 1) μ x
      rw [gauge_one_cfg]
      exact (hcf μ x hx hx').symm, rfl⟩, fun μ ν x _ _ _ _ => rfl⟩
  have hEq1 : (⟨(repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).U, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).K, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).ψ, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).p⟩ : Quad (TT) N).EqOn (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) :=
    ⟨fun x _ => Ad_one _, fun μ x hx hx' => ⟨(hcf μ x hx hx').symm, Ad_one _⟩, fun μ ν x _ _ _ _ => Ad_one _⟩
  have hadmS : WalkFamilies.Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) (⟨(repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).U, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).K, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).ψ, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).p⟩ : Quad (TT) N) := fun q₀ r h1 h2 h3 =>
    (hlocΓ.1 q₀ r _ _ (hEq1.mono h3)).2 (hadmΦ q₀ r h1 h2 h3)
  have hXΦ := admissible_QXT_of_QGamXT G (hcG1.trans hcG2) hcE hadmΦ
  have hXΨ := admissible_QXT_of_QGamXT G (hcG1.trans hcG2) hcE hadmS
  have hOk' : VOk G (repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p) := ⟨fun μ x => RetainedSmallField.pairConfig_mem S (fun b => by
    rw [c'.rep.rep b]
    refine G.complexified.mul_mem (Subgroup.subset_closure ⟨aC S • c'.A'X b,
      (G.lieCSubmodule hG).smul_mem _ (c'.rep.form_mem b), ?_⟩) (hle (c'.rep.real_mem b))
    rw [mul_smul]) μ x, c'.skew⟩
  -- the currents agree at the interior bonds of `Y`: both are the second entry there (`q1_current_interior`)
  have hJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) μ x → (repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).J μ x = (⟨(repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).U, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).K, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).ψ, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).p⟩ : Quad (TT) N).J μ x := by
    intro μ x hx
    have h1 := WalkFamilies.q1_current_interior hG S q' c'.Ux c'.K c'.ψ c'.p c'.div μ x
      (CoreLean.RetainedSmallField.interior_mono S (fun y hy => hYZ' hy) hx)
    have h2 := WalkFamilies.q1_current_interior hG S q c.Ux c.K c.ψ c.p c.div μ x
      (CoreLean.RetainedSmallField.interior_mono S (fun y hy => hYZ hy) hx)
    have h3 : (⟨(repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).U, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).K, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).ψ, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).p⟩ : Quad (TT) N).J μ x = ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).J μ x := WalkFamilies.quadJ_congr_interior hx
      (fun ν y hy hy' => (hEq.2.1 ν y hy hy').1) rfl rfl rfl
    have h4 : ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).J μ x = (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).J μ x :=
      (congrFun (congrFun (CoreLean.WalkFamilies.J_gauge (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p) (fun _ => 1)) μ) x).trans (Ad_one _)
    exact h1.trans ((hfo μ x hx.1.1 hx.1.2).symm.trans (h2.symm.trans (h3.trans h4).symm))
  have hskΦ : ∀ μ ν x, (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).K μ ν x = -(repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).K ν μ x := fun μ ν x => c.skew ν μ x
  have hvΨ : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (⟨(repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).U, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).K, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).ψ, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).p⟩ : Quad (TT) N).K, (⟨(repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).U, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).K, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).ψ, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).p⟩ : Quad (TT) N).ψ, (⟨(repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).U, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).K, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).ψ, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).p⟩ : Quad (TT) N).p) :=
    ⟨hvl.1, fun μ ν x => GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (hvl.2.1 μ ν x), fun x => GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (hvl.2.2.1 x),
      fun μ x => GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (hvl.2.2.2 μ x)⟩
  have hskΨ : ∀ μ ν x, (⟨(repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).U, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).K, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).ψ, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).p⟩ : Quad (TT) N).K μ ν x = -(⟨(repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).U, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).K, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).ψ, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).p⟩ : Quad (TT) N).K ν μ x := fun μ ν x => by
    show Ad 1 (c.K μ ν x) = -Ad 1 (c.K ν μ x)
    rw [Ad_one, Ad_one]
    exact c.skew ν μ x
  -- the first two terms (`first_two_gauge`)
  have hFT := HF2 S hSh hn mw hmw' hC hD hlev hR2 hRMr hML hR8 h22 h𝔔0 hloc hPFr hκp hL2 hRMS hRMT hθ hr14 hC₁₉ h6o h66
    hmMo hLRo hRLo hexpθ hκr hκpr hc₁₂p ha₄ hBH hγr hmn g hg cset bset hcO hbO Y (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p) (⟨(repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).U, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).K, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).ψ, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).p⟩ : Quad (TT) N) (fun _ => 1) hu hvl hskΦ hvΨ hskΨ
    hXΦ hXΨ (hEq.mono Set.inter_subset_left) A hAl hgA
  -- the third term (`cons_gauge`): the functions of the constituents in `Y` are the same (`consKfP_congr_restrict`)
  have hcons : ∀ i ∈ K₁₂, (consCc S n mw hmw' hC hmn i) ⊆ Y → _ := fun i hi hCY =>
    HCG S hSh hn mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn hlev hR2 hRMr hML hR8 h3L h𝔔c cset bset hcO g hκ hc₁₂
      (consCc S n mw hmw' hC hmn i) Y (Y \ (consCc S n mw hmw' hC hmn i)) hCY Finset.sdiff_subset (hPF _) (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p) (⟨(repQuad S n mw hmw' hC q' c'.Ux c'.K c'.ψ c'.p).U, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).K, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).ψ, ((repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).gauge (fun _ => 1)).p⟩ : Quad (TT) N) (fun _ => 1) hu hvl hskΦ hvΨ hskΨ (centreYc S n mw hmw' hC Y) subset_rfl (hEq.mono Set.inter_subset_left) hXΦ hXΨ
      A hAl hsC1 hsC2 (fun _ => hrows i hi hCY) (CS := centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
      (Set.biUnion_subset_biUnion_left fun x hx => hCY hx) ((RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1)) i) ((RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z' X q') (RetainedSmallField.pairConfig S q') (fun _ _ => 0) (fun _ _ _ => 1)) i)
      (fun X => consKfP_formP S n mw hmw' hC hG Q OD E βo cZ _ _ _ _ (Nat.succ_le_of_lt hn) hRS hΩ2 hLS hmn i X)
      (fun _ => True) (fun H _ => by
        rw [show AdF1 (fun _ => 1) H = H from funext fun μ => funext fun x => Ad_one _]
        exact congrFun (consKfP_congr_restrict S n mw hmw' hC hG Q OD E βo cZ hmn hq i hCY) H)
      (fun _ _ _ => trivial)
  have hVV : restrictSupport (retainedBaseReblock (RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le)) ⁻¹' (centreYc S n mw hmw' hC Y)) (RetainedSmallField.pairConfig S q') = RetainedSmallField.supportGauge (restrictSupport (retainedBaseReblock (RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := RetainedSmallField.localisedSeq S Q.P.m₁ Q.mc (n + 1) (centreYc S n mw hmw' hC Y) hn hmc hRS) Q.m₁_le)) ⁻¹' (centreYc S n mw hmw' hC Y)) (RetainedSmallField.pairConfig S q)) (fun _ => 1) := by
    refine Eq.trans ?_ (RetainedSmallField.supportGauge_restrict _ _ (RetainedSmallField.pairConfig S q) _).symm
    funext b
    show RetainedSmallField.pairConfig S q' b.val.1 b.val.2 = ((RetainedSmallField.pairConfig S q).gauge (fun _ => 1)) b.val.1 b.val.2
    rw [gauge_one_cfg]
    exact (hcf b.val.1 b.val.2 b.2.1 b.2.2).symm
  have hA1 : RelativeAverage.AdF ((fun _ => 1) ∘ SFCov.ups (hS S) S.mT S.k n) A = A :=
    funext fun μ => funext fun z => Ad_one _
  have key := @hgau S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY Tr A AT hAT K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ F α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1A hs2A hd1A hd2A hmc hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ q c Z' hYZ' q' c' (fun _ => 1) hu hVV _ _ _ _ rfl rfl rfl rfl hz1 hz2 hz3 hJγ hUYd hTrd hU₀d hFd hAl hsmG hSEH hSE0 hSET hM3 hdisj sz Mz hsz hMz hpz haz hYc hYZt hYZt' hsmT hRWM hZΩ hZc hZΩ' hZc' hsa1 hsa2
    hsmTg hOk' ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) hadmS hadm' hJ subset_rfl subset_rfl hFT.1 hFT.2 hcons
  exact (congrArg _ hA1.symm).trans key

end RetainedUnit
end CoreLean
