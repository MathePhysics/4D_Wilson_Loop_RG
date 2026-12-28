module

public import CoreLean.PairArgsHat
public import CoreLean.SA2l
public import CoreLean.LAPairGeom
public import CoreLean.LAIIFC28

@[expose] public section

/-! # The potential at the pairs of the space is holomorphic, with the constituents of all kinds discharged

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": `VspaceDef_family_analyticAt_h3` with the
hypothesis `h₁` on the functions of the constituents of the first two kinds discharged by `h1_family`
(`VspaceDef_family_analyticAt_h13`). The inputs of `h1_family` which the statement adds: `cor:direct-terms` at its
constants `a₆`, `c₁₅` with `h = 6η` and the room `α₁ < 1/44`; the radii `6α'₀ ⩽ Lα₀`, `2α'₁ ⩽ Lα₁` of
`direct_terms_iii_rep`; the form of the space choice at `t₀` being that of the family (`hcA`); the cubes of `Y` of side
`> a₀`; the rows at `r₁` with the constants `cq₁`, `Cb₁` of `rows_quad_data`. The admissibility of `q₁(t₀)` on
`Y ⊂ Z^-` is `space_admissible_T` with `sites_sub_Zminus`; the neighbourhood of `t₀` is shrunk to where the forms of
the representatives are holomorphic.
* `VspaceDef_family_analyticAt_h13`. -/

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

/-- **The potential at the pairs of the space is holomorphic, all constituents discharged** (see the module documentation). -/
theorem VspaceDef_family_analyticAt_h13 (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c₀' a' Cct' cq Cb' a₆ c₁₅ cq₁ Cb₁ : ℝ, 0 < c₀' ∧ 0 < a' ∧ 0 < Cct' ∧ 0 < cq ∧ 0 ≤ Cb' ∧ 0 < a₆ ∧ 0 < c₁₅ ∧
    0 < cq₁ ∧ 0 ≤ Cb₁ ∧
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
 (hjY : 1 ≤ n → ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ (centreYc S n mw hmw' hC Y) →
 n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
 (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
 (hbO : ∀ b ∈ bset, b ∈ bO S n)
 (hR2 : 2 * S.L ≤ (TT).R) (hRMr : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ (3 : ℕ) ≤ S.L ^ mw)
 (hcc : ccube ≤ min cr cd) 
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
    (Z : Set (Tor (ellT S.L S.mT))) (hYZ : (centreYc S n mw hmw' hC Y) ⊆ Z)
    -- the family of pairs, their representatives with the real part `Ux`, and the charts of the restrictions to `Y`
    {Ep : Type} [NormedAddCommGroup Ep] [NormedSpace ℂ Ep] [FiniteDimensional ℂ Ep]
    (qf : Ep → RetainedSmallField.PairOn (N := N) S Z) {Vp : Set Ep} (hVp : IsOpen Vp)
    (cf : ∀ t ∈ Vp, SpaceChoice hG S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) (qf t) αl₀ αl₁)
    (Ux : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (A'f : Ep → RetainedSmallField.XBonds S Z → Mat)
    (Kf : Ep → Form2 N (SequenceAverages.N0 S)) (ψf : Ep → Form0 N (SequenceAverages.N0 S))
    (pf : Ep → Form1 N (SequenceAverages.N0 S)) (Ff : Ep → Form1 N (SequenceAverages.N0 S))
    (Trf : Ep → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hcU : ∀ t (ht : t ∈ Vp), (cf t ht).Ux = Ux) (hcK : ∀ t (ht : t ∈ Vp), (cf t ht).K = Kf t)
    (hcψ : ∀ t (ht : t ∈ Vp), (cf t ht).ψ = ψf t) (hcp : ∀ t (ht : t ∈ Vp), (cf t ht).p = pf t)
    (hcR : ∀ t (ht : t ∈ Vp), chartReal S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) (cf t ht).chart = U₀)
    (hcF : ∀ t (ht : t ∈ Vp), chartField S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) (cf t ht).chart = Ff t)
    (hcT : ∀ t (ht : t ∈ Vp), chartTransport S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) (cf t ht).chart = Trf t)
    (hrep : ∀ t ∈ Vp, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * Ux b)
    (hargs : ∀ t ∈ Vp, RetainedSmallField.PairArgs OD T (centreYc S n mw hmw' hC Y) (qf t) Ux)
    (hmem : ∀ t ∈ Vp, ((RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
      (repQuad S n mw hmw' hC (qf t) Ux (Kf t) (ψf t) (pf t)).p) : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) ∈ lieCQuadSub (S := TT) G hG)
    {t₀ : Ep} (ht₀ : t₀ ∈ Vp) (hAf : AnalyticAt ℂ A'f t₀) (hKf : AnalyticAt ℂ Kf t₀) (hψf : AnalyticAt ℂ ψf t₀)
    (hpf : AnalyticAt ℂ pf t₀) (hFl : ∀ t ∈ Vp, ∀ μ x, Ff t μ x ∈ G.lieC)
    (hUYc : ∀ t ∈ Vp, ∀ μ x, (AverageHolo.moveC U₀ (aC (TT) • Ff t)) μ x ∈ G.complexified) (hFf : AnalyticAt ℂ Ff t₀)
    (hTr : ∀ x, AnalyticAt ℂ (fun t => ((Trf t x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) t₀)
    -- the functions `A`: an open set of them around `A₀` with the smallness conditions
    (A₀ : lieForms (n := nn (hS S) S.mT S.k n) hG) {OA : Set (Form1 N (nn (hS S) S.mT S.k n))} (hOA : IsOpen OA) (hA₀ : (A₀ : Form1 N (nn (hS S) S.mT S.k n)) ∈ OA)
    (hcond : ∀ t ∈ Vp, ∀ A ∈ OA, (∀ ν z, A ν z ∈ G.lieC) →
        20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ η ∧
        16 * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * (3 * gFormNorm S n g A)) ≤ a7 (hS S) rM ∧
        16 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbr) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)) ≤ a7 (hS S) rM ∧
        (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) ≤ a7 (hS S) rM ∧
        16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A) + 2 * Lr (hS S) ^ (3 : ℕ) * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm S n g A)) ^ (2 : ℕ)))) ≤ c₁₂)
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
    (hadm : Adm (repQuad S n mw hmw' hC (qf t₀) Ux (Kf t₀) (ψf t₀) (pf t₀))) (hAr : ‖(g : ℂ) • (A₀ : Form1 N (nn (hS S) S.mT S.k n))‖ < r)
    -- the holomorphy of the terms `f_{𝔠,σ}` along linear families (`consTQ_family_analyticAt`)
    {r₁ : ℝ}  
     
    (hT : ∀ (C σ : Finset (Tor (ellT (TT).L (TT).mT))) (U₁ : Config N (SequenceAverages.N0 (TT))) {W : Type} [NormedAddCommGroup W]
      [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))),
      (∀ w, LieCQuad G (0 + φ w)) → (∀ w μ ν x, (0 + φ w).2.1 μ ν x = -(0 + φ w).2.1 ν μ x) →
      ∀ (O' : Set (W × Form1 N (nn (hS S) S.mT S.k n))), IsOpen O' → ∀ (F' : W × Form1 N (nn (hS S) S.mT S.k n) → Form1 N (SequenceAverages.N0 (TT)) → ℂ),
      (∀ p : W × Form1 N (nn (hS S) S.mT S.k n), (GoodQ S n mw hmw' hC hD (RW := RW) hmn G ccube cE RX γ β g r₁) C σ (Quad.move U₁ (0 + φ p.1)) p.2 → p ∈ O' → ∀ s ∈ (DiscQ S n mw hmw' hC hmn κ₁) C σ,
        AnalyticAt ℂ (fun q' : (W × Form1 N (nn (hS S) S.mT S.k n)) × Form1 N (SequenceAverages.N0 (TT)) => F' q'.1 q'.2) (p, (fldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g) C σ (Quad.move U₁ (0 + φ p.1)) p.2 s)) →
      ∀ (w₀ : W) (A₁ : Form1 N (nn (hS S) S.mT S.k n)), (GoodQ S n mw hmw' hC hD (RW := RW) hmn G ccube cE RX γ β g r₁) C σ (Quad.move U₁ (0 + φ w₀)) A₁ → (w₀, A₁) ∈ O' →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g
        (Quad.move U₁ (0 + φ p.1)) (F' p) σ p.2) (w₀, A₁))
    -- the functions of the constituents on products of open sets of parameters and of fields
    
    
    (hz1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ *
      (αl₀ + αl₁) + (S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (αl₀ + αl₁) < γ)
    (hsmG : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ cG)
    -- the first three terms (`VpairQ_rep_indep`)
    (hSEH : GridMaps.SEProper (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) (VOk G) ωH KH) (hSE0 : GridMaps.SEProper (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    
    (hdisj : ∀ i ∈ RetainedSmallField.consK3top S n, i ∉ K₁₂)
    {sz : ℝ} {Mz : ℕ} (hsz : 0 < sz) (hMz : 0 < Mz) (hpz : ellT S.L S.mT = Mz * sz) (haz : SequenceAverages.a0 S ≤ sz)
    (hYc : RetainedSmallField.IsCubeUnion S sz (centreYc S n mw hmw' hC Y))
    (hYZt : RetainedSmallField.tilde S sz (centreYc S n mw hmw' hC Y) ⊆ Z)
    (hsmT : (S.L : ℝ) ^ S.mM * (αl₀ + αl₁) ≤ ct)
    -- the hypotheses of `lem:space-admissible` for the representatives
    (hRWM : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM) (hZΩ : Z ⊆ S.Ω (n + 1))
    (hZc : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) (n + 1)) Z)
    -- the gauges of the cubes of the step are gauges of `prop:cube-gauge`
    (hgg : ∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
      RetainedSmallField.IsCubeGaugeOf Q n (Nat.succ_le_of_lt hn) k.1 C₁₇ (gg (Fin.last n) k))
    -- the constants of `h3_family`: the cube terms with room `3η`, the rows at `r₁`
    (hsm' : (S.L : ℝ) ^ S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)) ≤ c₀') (hα₀a' : α₀ ≤ a') (hα₁a' : α₁ ≤ a')
    (hC1' : Cct' * (3 * η + C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
    (hC2' : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁)
    (h𝔔' : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G cq 9 q)
    (hr₁0 : 0 ≤ r₁) (hr₁a : (1 + 2 * Lr (hS S) ^ 3 * Cb') * r₁ ≤ a7 (hS S) rM)
    (hr₁s : Real.exp (112 * κ₁) * WalkFamilies.rowF hG (hS S) rM Cb' r₁ ≤ c₁₂)
    (hηB' : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) *
      WalkFamilies.rowF hG (hS S) rM Cb' r₁ ≤ η)
    (hAT₀ : ‖(g : ℂ) • transA S n (Trf t₀) (A₀ : Form1 N (nn (hS S) S.mT S.k n))‖ < r₁)
    (hNm : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    -- the constituents of the first two kinds (`h₁`): the terms of `F₁₂(Y)`, `cor:direct-terms` at the constants
    -- `a₆`, `c₁₅` with the field bound `h = 6η`, the strict room `α₁ < 1/44`, and the cubes of `Y^∼` of side `> a₀`
    (T₀ : Finset (RetainedSmallField.OldTerm S)) (hT₀ : ∀ τ, τ ∈ T₀ ↔ τ.Mem OD)
    (hK12 : ∀ i ∈ K₁₂, i ∈ GridMaps.WGrid.F12 S n mw hmw' hC hmn OD T₀ Y)
    (hα₀a₆ : α₀ ≤ a₆) (hα₁a₆ : α₁ ≤ a₆) (hα₁44 : α₁ < 1 / 44) (hηc : 6 * η ≤ c₁₅ * min α₀ α₁ / 3)
    (hML2 : S.L ^ 2 ≤ S.L ^ S.mM) (haz' : SequenceAverages.a0 S < sz)
    (hA₀r : ‖(g : ℂ) • (A₀ : Form1 N (nn (hS S) S.mT S.k n))‖ < r₁)
    -- the radii of the space and of the terms, the representative at `t₀`, and the rows at `r₁` for the first kind
    (h6l : 6 * αl₀ ≤ S.L * α₀) (h2l : 2 * αl₁ ≤ S.L * α₁) (hcA : (cf t₀ ht₀).A'X = A'f t₀)
    (h𝔔₁ : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G cq₁ 9 q)
    (hr₁a₁ : (1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ ≤ a7 (hS S) rM)
    (hr₁s₁ : Real.exp (112 * κ₁) * WalkFamilies.rowF hG (hS S) rM Cb₁ r₁ ≤ c₁₂)
    (hηB₁ : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) *
      WalkFamilies.rowF hG (hS S) rM Cb₁ r₁ ≤ η)
    (hsa1 : 4 * (S.L : ℝ) ^ S.mM * Q.Br * αl₀ + 2 * αl₁ < S.L * cGam') (hsa2 : 7 * αl₀ < γ),
    AnalyticAt ℂ (fun p : Ep × lieForms (n := nn (hS S) S.mT S.k n) hG => VspaceDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS OD E βo cZ gg K₁₂ Y (qf p.1) αl₀ αl₁ (p.2 : Form1 N (nn (hS S) S.mT S.k n))) (t₀, A₀) := by
  obtain ⟨c₀', a', Cct', cq, Cb', hc₀', ha', hCct', hcq, hCb', H⟩ :=
    VspaceDef_family_analyticAt_h3 G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM
  obtain ⟨a₆, c₁₅, cq₁, Cb₁, ha₆, hc₁₅, hcq₁, hCb₁, HF1⟩ := h1_family G hG hGc hconn hN R₀ P₀ hP₀ h h28 rM hrM
  refine ⟨c₀', a', Cct', cq, Cb', a₆, c₁₅, cq₁, Cb₁, hc₀', ha', hCct', hcq, hCb', ha₆, hc₁₅, hcq₁, hCb₁, ?_⟩
  intro ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hR2 hRMr hML hcc hmc SY TY Yf hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ Ep inst1 inst2 inst3 qf Vp hVp cf Ux A'f Kf ψf pf Ff Trf hcU hcK hcψ hcp hcR hcF hcT hrep hargs hmem t₀ ht₀ hAf hKf hψf hpf hFl hUYc hFf hTr A₀ OA hOA hA₀ hcond Adm r hHol hadm hAr r₁ hT hz1 hz2 hz3 hJγ hsmG hSEH hSE0 hSET hM3 hdisj sz Mz hsz hMz hpz haz hYc hYZt hsmT hRWM hZΩ hZc hgg hsm' hα₀a' hα₁a' hC1' hC2' h𝔔' hr₁0 hr₁a hr₁s hηB' hAT₀ hNm T₀ hT₀ hK12 hα₀a₆ hα₁a₆ hα₁44 hηc hML2 haz' hA₀r h6l h2l hcA h𝔔₁ hr₁a₁ hr₁s₁ hηB₁ hsa1 hsa2
  -- a neighbourhood of `t₀` on which the forms of the representatives are holomorphic
  obtain ⟨O₁, hO₁s, hO₁o, ht₀O₁⟩ := _root_.mem_nhds_iff.1
    (((hAf.eventually_analyticAt.and hKf.eventually_analyticAt).and hψf.eventually_analyticAt).and
      hpf.eventually_analyticAt)
  set Vp' := Vp ∩ O₁ with hVp'
  -- the admissibility of `q₁(t₀)` on `Y ⊂ Z^-` (`lem:space-admissible`, `space_admissible_T`, `sites_sub_Zminus`)
  have hL28 : 28 ≤ S.L := hSL ▸ hR₀
  have hadmZ := (WalkFamilies.space_admissible_T G hG S n hL28 hn hΩ2 mw RW hmw' hRWM hC hM hR hD ccube cE cGam cGam' γ
    β Q.βd RX hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp (le_of_eq hββ) Q.βd_lt_one Z hZΩ hZc αl₀ αl₁ αl₀ Q.Br hαl₀ hαl₁ hαl₀
    Q.one_le_Br hsa1 hsa2 (qf t₀) (cf t₀ ht₀).Ux (cf t₀ ht₀).A'X (cf t₀ ht₀).K (cf t₀ ht₀).ψ (cf t₀ ht₀).p
    (cf t₀ ht₀).rep.rep (cf t₀ ht₀).rep.real_mem (cf t₀ ht₀).boxesG (cf t₀ ht₀).rep.form_mem (cf t₀ ht₀).rep.form_sup
    (cf t₀ ht₀).rep.form_grad (cf t₀ ht₀).div (cf t₀ ht₀).skew).2.1
  rw [hcU t₀ ht₀, hcK t₀ ht₀, hcψ t₀ ht₀, hcp t₀ ht₀] at hadmZ
  have hadm₀ := GridMaps.admissible_mono hadmZ (RetainedSmallField.sites_sub_Zminus S hsz hMz hpz haz hYc hYZt)
  have H1 := HF1 S hSh n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev hR2 hRMr hML hR8 hcO hbO hPF h𝔔₁
    Y Q hSL hSame hϱ hMQ hRS hΩ2 hML2 (hββ ▸ hβp.le) hmc OD T₀ hT₀ E βo cZ hα₀ hα₁ hα₀a₆ hα₁a₆ hα₁44 T hET hη hηc hββ
    hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hβ1.le hN4 hNm hRMS hRMT hsz hMz hpz haz' hYc Z hYZt hZc hαl₀.le hαl₁.le h6l h2l
    qf (hVp.inter hO₁o) (fun t ht => cf t ht.1) Ux A'f Kf ψf pf (fun t ht => hcU t ht.1) (fun t ht => hcK t ht.1)
    (fun t ht => hcψ t ht.1) (fun t ht => hcp t ht.1) (fun t ht => hrep t ht.1) (fun t ht => (hargs t ht.1).hat hmn)
    (fun t ht => hmem t ht.1) ⟨ht₀, ht₀O₁⟩ hcA (fun t ht => ⟨(hO₁s ht.2).1.1.1, (hO₁s ht.2).1.1.2, (hO₁s ht.2).1.2, (hO₁s ht.2).2⟩) hadm₀
    (A₀ : Form1 N (nn (hS S) S.mT S.k n)) hr₁0 hr₁a₁ hr₁s₁ hηB₁ hA₀r K₁₂ hK12
  exact @H ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hR2 hRMr hML hcc hmc hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ Ep inst1 inst2 inst3 qf Vp' (hVp.inter hO₁o) (fun t ht => cf t ht.1) Ux A'f Kf ψf pf Ff Trf (fun t ht => hcU t ht.1) (fun t ht => hcK t ht.1) (fun t ht => hcψ t ht.1) (fun t ht => hcp t ht.1) (fun t ht => hcR t ht.1) (fun t ht => hcF t ht.1) (fun t ht => hcT t ht.1) (fun t ht => hrep t ht.1) (fun t ht => hmem t ht.1) t₀ ⟨ht₀, ht₀O₁⟩ hAf hKf hψf hpf (fun t ht => hFl t ht.1) (fun t ht => hUYc t ht.1) hFf hTr A₀ OA hOA hA₀ (fun t ht => hcond t ht.1) Adm r hHol hadm hAr r₁ hT H1 hz1 hz2 hz3 hJγ hsmG hSEH hSE0 hSET hM3 hdisj sz Mz hsz hMz hpz haz hYc hYZt hsmT hRWM hZΩ hZc hgg hsm' hα₀a' hα₁a' hC1' hC2' h𝔔' hr₁0 hr₁a hr₁s hηB' hAT₀ hNm hsa1 hsa2

end RetainedUnit
end CoreLean
