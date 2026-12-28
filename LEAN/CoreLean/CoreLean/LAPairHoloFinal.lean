module

public import CoreLean.LAPairFamily
public import CoreLean.LAPairDefEq3

@[expose] public section

/-! # `prop:localised-action`(ii): the holomorphy of the potential at the pairs of the space

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": "Let the forms of representatives with the real
part `U` depend holomorphically on a parameter. The quadruples `q₁` depend holomorphically on it, and so do the form
`𝓗(𝔟_B)` of the critical pair, its current, and the transports `T` […]. All the functions from which the four terms
are formed are holomorphic in these and in `a`." `VspaceDef_family_analyticAt`: for a family `qf` of pairs of the space
on an open set `Vp` of a finite-dimensional parameter space, with representatives `cf t` of the real part `Ux` whose
forms `(A'(t), K(t), ψ(t), p(t))` are holomorphic at `t₀` and whose charts of the restriction to `Y` have one real part
`U₀`, the fields `𝓗(t)` and the transports `T(t)` holomorphic at `t₀`, the potential `VspaceDef(qf t; A)` is holomorphic
in `(t, A)` at `(t₀, A₀)`, `A` ranging over the `𝔤^c`-valued functions (`lieForms`). At every `(t, A)` near `(t₀, A₀)` it
is `eq:potential-pair` formed with `cf t` (`VspaceDef_eq3`), which is the potential of `VpairQ_family_analyticAt` once the
critical quadruple is written as `Quad.move U₀ (𝓗(t), 0, 0, p″(t))` (`critQuad_eq_move`; the critical configuration of
a chart is `e^{ia₀𝓗}U₀` by definition). The inputs of `VpairQ_family_analyticAt` are hypotheses here; the
smallness conditions of `VspaceDef_eq3` which involve `A` and the critical pair are asked on an open set of `A`.
`VspaceDef_family_analyticAt_Y` asks `h₃` only for the unions `Y₀` with `Y₀^{∼2} = Y`, the constituents `□` with
`Ĉ_□ ⊂ Y₀`, and the lift `Y₀ ∖ Ĉ_□` (`VpairQ_family_analyticAt_Y`).
* `VspaceDef_family_analyticAt_Y`, `VspaceDef_family_analyticAt`. -/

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

/-- **The potential at the pairs of the space is holomorphic, the third kind at `Y`** (see the module documentation). -/
theorem VspaceDef_family_analyticAt_Y (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
        Good ((consCc S n mw hmw' hC hmn) i) σ (repQuad S n mw hmw' hC (qf t₀) Ux (Kf t₀) (ψf t₀) (pf t₀)) A₀ ∧
        ∀ t ∈ Vp, ∀ (w : lieCQuadSub (S := TT) G hG) (A : Form1 N (nn (hS S) S.mT S.k n)), (w, A) ∈ O →
          Good ((consCc S n mw hmw' hC hmn) i) σ (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) A →
          ∀ s ∈ Disc ((consCc S n mw hmw' hC hmn) i) σ, AnalyticAt ℂ (fun q' : (Ep × Form1 N (nn (hS S) S.mT S.k n)) × Form1 N (SequenceAverages.N0 (TT)) => (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z X (qf q'.1.1)) (RetainedSmallField.pairConfig S (qf q'.1.1)) (fun _ _ => 0) (fun _ _ _ => 1)) i q'.2)
            ((t, A), fld ((consCc S n mw hmw' hC hmn) i) σ (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) A s))
    (h₃ : ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset, enl2Cells S n mw hmw' hC hmn Y₀ = Y →
      ∀ i ∈ RetainedSmallField.consK3top S n, consCc S n mw hmw' hC hmn i ⊆ Y₀ → i ∉ K₁₂ →
      ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ = Y₀ \ consCc S n mw hmw' hC hmn i →
      ∃ O : Set (lieCQuadSub (S := TT) G hG × Form1 N (nn (hS S) S.mT S.k n)), IsOpen O ∧
        (⟨_, critVec_mem hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) (hFl t₀ ht₀) (hUYc t₀ ht₀)⟩, transA S n (Trf t₀) A₀) ∈ O ∧
        Good ((consCc S n mw hmw' hC hmn) i) σ (Quad.move U₀ ((Ff t₀, (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) (AverageHolo.moveC U₀ (aC (TT) • Ff t₀))) : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))))
          (transA S n (Trf t₀) A₀) ∧
        ∀ t ∈ Vp, ∀ (w : lieCQuadSub (S := TT) G hG) (A : Form1 N (nn (hS S) S.mT S.k n)), (w, A) ∈ O → Good ((consCc S n mw hmw' hC hmn) i) σ (Quad.move U₀ (w : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) A →
          ∀ s ∈ Disc ((consCc S n mw hmw' hC hmn) i) σ, AnalyticAt ℂ (fun q' : Ep × Form1 N (SequenceAverages.N0 (TT)) => (RetainedSmallField.critKf hn Q OD E βo cZ gg (AverageHolo.moveC U₀ (aC (TT) • Ff q'.1)) U₀ (Ff q'.1)) i q'.2)
            (t, fld ((consCc S n mw hmw' hC hmn) i) σ (Quad.move U₀ (w : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) A s))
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
    (hsa1 : 4 * (S.L : ℝ) ^ S.mM * Q.Br * αl₀ + 2 * αl₁ < S.L * cGam') (hsa2 : 7 * αl₀ < γ),
    AnalyticAt ℂ (fun p : Ep × lieForms (n := nn (hS S) S.mT S.k n) hG => VspaceDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS OD E βo cZ gg K₁₂ Y (qf p.1) αl₀ αl₁ (p.2 : Form1 N (nn (hS S) S.mT S.k n))) (t₀, A₀) := by
  intro ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  have hK := VspaceDef_eq3 G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hR2 hRMr hML hcc hmc SY TY Yf hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ Ep _ _ _ qf Vp hVp cf Ux A'f Kf ψf pf Ff Trf hcU hcK hcψ hcp hcR hcF hcT hrep hmem t₀ ht₀ hAf hKf hψf hpf hFl hUYc hFf hTr A₀ OA hOA hA₀ hcond Adm r hHol hadm hAr Pσ Good fld Disc hT h₁ h₃ hz1 hz2 hz3 hJγ hsmG hSEH hSE0 hSET hM3 hdisj sz Mz hsz hMz hpz haz hYc hYZt hsmT hRWM hZΩ hZc hsa1 hsa2
  -- the identity of `VspaceDef_eq3` at the representative and chart of `t`
  have key : ∀ t (ht : t ∈ Vp) (A : Form1 N (nn (hS S) S.mT S.k n)), A ∈ OA → (∀ ν z, A ν z ∈ G.lieC) →
      VspaceDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS OD E βo cZ gg K₁₂ Y (qf t)
        αl₀ αl₁ A = VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (repQuad S n mw hmw' hC (qf t) Ux (Kf t) (ψf t) (pf t)) (Quad.move U₀ ((Ff t, (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) (AverageHolo.moveC U₀ (aC (TT) • Ff t))) : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z X (qf t)) (RetainedSmallField.pairConfig S (qf t)) (fun _ _ => 0) (fun _ _ _ => 1)) (RetainedSmallField.critKf hn Q OD E βo cZ gg (AverageHolo.moveC U₀ (aC (TT) • Ff t)) U₀ (Ff t)) Y A (transA S n (Trf t) A) := by
    intro t ht A hA hAl
    obtain ⟨hηB, hs1A, hs2A, hd1A, hd2A⟩ := hcond t ht A hA hAl
    have hUYe : chartCritical S n mw hmw' hC Q hn hmc hRS (centreYc S n mw hmw' hC Y) (cf t ht).chart = (AverageHolo.moveC U₀ (aC (TT) • Ff t)) := by
      rw [← hcR t ht, ← hcF t ht]; rfl
    rw [@hK S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y (AverageHolo.moveC U₀ (aC (TT) • Ff t)) (Trf t) A (transA S n (Trf t) A) rfl K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ (Ff t) α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1A hs2A hd1A hd2A hmc hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ (qf t) (cf t ht) hz1 hz2 hz3 hJγ hUYe.symm (hcT t ht).symm (hcR t ht).symm (hcF t ht).symm hAl hsmG hSEH hSE0 hSET hM3 hdisj sz Mz hsz hMz hpz haz hYc hYZt hsmT hRWM hZΩ hZc hsa1 hsa2]
    rw [hcU t ht, hcK t ht, hcψ t ht, hcp t ht]
    exact congrArg (fun q₀ => VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g
      (repQuad S n mw hmw' hC (qf t) Ux (Kf t) (ψf t) (pf t)) q₀ K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z X (qf t)) (RetainedSmallField.pairConfig S (qf t)) (fun _ _ => 0) (fun _ _ _ => 1))
      (RetainedSmallField.critKf hn Q OD E βo cZ gg (AverageHolo.moveC U₀ (aC (TT) • Ff t)) U₀ (Ff t)) Y A (transA S n (Trf t) A)) (critQuad_eq_move (S := TT) U₀ (Ff t) _)
  have H := VpairQ_family_analyticAt_Y S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn) Y
    Adm r hHol Pσ Good fld Disc hT qf Ux A'f Kf ψf pf hVp hrep hmem ht₀ hAf hKf hψf hpf ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) U₀ Ff hFl hUYc hFf Trf hTr
    (fun t => (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z X (qf t)) (RetainedSmallField.pairConfig S (qf t)) (fun _ _ => 0) (fun _ _ _ => 1))) (fun t => (RetainedSmallField.critKf hn Q OD E βo cZ gg (AverageHolo.moveC U₀ (aC (TT) • Ff t)) U₀ (Ff t))) (A₀ : Form1 N (nn (hS S) S.mT S.k n)) hadm hAr h₁ h₃
  have hin : AnalyticAt ℂ (fun p : Ep × lieForms (n := nn (hS S) S.mT S.k n) hG => (p.1, (p.2 : Form1 N (nn (hS S) S.mT S.k n)))) (t₀, A₀) :=
    analyticAt_fst.prod (((lieForms (n := nn (hS S) S.mT S.k n) hG).subtypeL.analyticAt _).comp analyticAt_snd)
  refine (AnalyticAt.comp_of_eq H hin rfl).congr ?_
  have hnb : ∀ᶠ p in nhds (t₀, A₀), p ∈ Prod.fst ⁻¹' Vp ∩ (fun p : Ep × lieForms (n := nn (hS S) S.mT S.k n) hG =>
      (p.2 : Form1 N (nn (hS S) S.mT S.k n))) ⁻¹' OA :=
    ((hVp.preimage continuous_fst).inter (hOA.preimage
      ((lieForms (n := nn (hS S) S.mT S.k n) hG).subtypeL.continuous.comp continuous_snd))).mem_nhds ⟨ht₀, hA₀⟩
  filter_upwards [hnb] with p hp
  exact (key p.1 hp.1 p.2 hp.2 p.2.2).symm

/-- **`prop:localised-action`(ii): the potential at the pairs of the space is holomorphic**, with `h₃` for every
constituent and lift (a corollary of `VspaceDef_family_analyticAt_Y`). -/
theorem VspaceDef_family_analyticAt (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
      ∃ O : Set (lieCQuadSub (S := TT) G hG × Form1 N (nn (hS S) S.mT S.k n)), IsOpen O ∧ (⟨_, hmem t₀ ht₀⟩, (A₀ : Form1 N (nn (hS S) S.mT S.k n))) ∈ O ∧
        Good ((consCc S n mw hmw' hC hmn) i) σ (repQuad S n mw hmw' hC (qf t₀) Ux (Kf t₀) (ψf t₀) (pf t₀)) A₀ ∧
        ∀ t ∈ Vp, ∀ (w : lieCQuadSub (S := TT) G hG) (A : Form1 N (nn (hS S) S.mT S.k n)), (w, A) ∈ O →
          Good ((consCc S n mw hmw' hC hmn) i) σ (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) A →
          ∀ s ∈ Disc ((consCc S n mw hmw' hC hmn) i) σ, AnalyticAt ℂ (fun q' : (Ep × Form1 N (nn (hS S) S.mT S.k n)) × Form1 N (SequenceAverages.N0 (TT)) => (RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Z X (qf q'.1.1)) (RetainedSmallField.pairConfig S (qf q'.1.1)) (fun _ _ => 0) (fun _ _ _ => 1)) i q'.2)
            ((t, A), fld ((consCc S n mw hmw' hC hmn) i) σ (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) A s))
    (h₃ : ∀ i (σ : Finset (Tor (ellT (TT).L (TT).mT))), i ∈ (RetainedSmallField.consK3top S n) → i ∉ K₁₂ →
      ∃ O : Set (lieCQuadSub (S := TT) G hG × Form1 N (nn (hS S) S.mT S.k n)), IsOpen O ∧
        (⟨_, critVec_mem hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) (hFl t₀ ht₀) (hUYc t₀ ht₀)⟩, transA S n (Trf t₀) A₀) ∈ O ∧
        Good ((consCc S n mw hmw' hC hmn) i) σ (Quad.move U₀ ((Ff t₀, (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) (AverageHolo.moveC U₀ (aC (TT) • Ff t₀))) : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))))
          (transA S n (Trf t₀) A₀) ∧
        ∀ t ∈ Vp, ∀ (w : lieCQuadSub (S := TT) G hG) (A : Form1 N (nn (hS S) S.mT S.k n)), (w, A) ∈ O → Good ((consCc S n mw hmw' hC hmn) i) σ (Quad.move U₀ (w : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) A →
          ∀ s ∈ Disc ((consCc S n mw hmw' hC hmn) i) σ, AnalyticAt ℂ (fun q' : Ep × Form1 N (SequenceAverages.N0 (TT)) => (RetainedSmallField.critKf hn Q OD E βo cZ gg (AverageHolo.moveC U₀ (aC (TT) • Ff q'.1)) U₀ (Ff q'.1)) i q'.2)
            (t, fld ((consCc S n mw hmw' hC hmn) i) σ (Quad.move U₀ (w : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))) A s))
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
    (hsa1 : 4 * (S.L : ℝ) ^ S.mM * Q.Br * αl₀ + 2 * αl₁ < S.L * cGam') (hsa2 : 7 * αl₀ < γ),
    AnalyticAt ℂ (fun p : Ep × lieForms (n := nn (hS S) S.mT S.k n) hG => VspaceDef S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Q hn hmc hRS OD E βo cZ gg K₁₂ Y (qf p.1) αl₀ αl₁ (p.2 : Form1 N (nn (hS S) S.mT S.k n))) (t₀, A₀) := by
  have H := VspaceDef_family_analyticAt_Y G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM
  intro ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hR2 hRMr hML hcc hmc SY TY Yf hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ Ep inst1 inst2 inst3 qf Vp hVp cf Ux A'f Kf ψf pf Ff Trf hcU hcK hcψ hcp hcR hcF hcT hrep hmem t₀ ht₀ hAf hKf hψf hpf hFl hUYc hFf hTr A₀ OA hOA hA₀ hcond Adm r hHol hadm hAr Pσ Good fld Disc hT h₁ h₃ hz1 hz2 hz3 hJγ hsmG hSEH hSE0 hSET hM3 hdisj sz Mz hsz hMz hpz haz hYc hYZt hsmT hRWM hZΩ hZc hsa1 hsa2
  exact @H ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE S n mw hmw' hC hSh αl₀ αl₁ hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y K₁₂ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjY hRMS hRMT hbO hR2 hRMr hML hcc hmc hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ Ep inst1 inst2 inst3 qf Vp hVp cf Ux A'f Kf ψf pf Ff Trf hcU hcK hcψ hcp hcR hcF hcT hrep hmem t₀ ht₀ hAf hKf hψf hpf hFl hUYc hFf hTr A₀ OA hOA hA₀ hcond Adm r hHol hadm hAr Pσ Good fld Disc hT (fun i σ hi _ _ _ _ => h₁ i σ hi) (fun _ _ _ i hi _ h12 σ _ => h₃ i σ hi h12) hz1 hz2 hz3 hJγ hsmG hSEH hSE0 hSET hM3 hdisj sz Mz hsz hMz hpz haz hYc hYZt hsmT hRWM hZΩ hZc hsa1 hsa2

end RetainedUnit
end CoreLean
