module

public import CoreLean.LAIIFC16
public import CoreLean.AverageHoloLogRel
public import CoreLean.LAFieldQBounds
public import CoreLean.RemRowsSupport
public import CoreLean.RemRowsDecay
public import CoreLean.RemRowsData
public import CoreLean.NearDataGeom
public import CoreLean.LAPairKf3
public import CoreLean.LAFourthGeom
public import CoreLean.LACritQuadFamily
public import CoreLean.LAA2ConsTerm
public import CoreLean.LAIIFC1
public import CoreLean.LAIIFC19
public import CoreLean.LAIIFC18

@[expose] public section

/-! # The functions of the constituents of the third kind along a family, at the fields of nearby quadruples

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the hypothesis `h₃` of
`VspaceDef_family_analyticAt_Y`, with the sets of parameters, the good points, the fields, and the polydiscs those of the
terms of the constituents (`consTQ_family_analyticAt`): a lift `t` of the cells, the admissibility of the quadruple on
`Y(σ)` with `‖gA‖ < r₁`, and the field `ℋ(s; 𝔟(Φ; A)) − ℋ(s; 0)` (`h3_family`). For a cube `□` with `Ĉ_□ ⊂ Y₀`,
`Y₀^{∼2} = Y`:
* `□₀ ⊂ Y^{∼−2}` (`cube0_sub_tildeNeg`), so the data of the cube are those of `lem:layer-pair`(iv) at every `t`
  (`hCD`), and `critK_family_near` gives a neighbourhood `V'` of `t₀` and `ρ`;
* at a quadruple `(e^{ia₀w₁}U₀, …)` with `w₁` near `F(t₀)`, the transports along
  the short paths of `□^{∼4}` are at most `2` (at `t₀` at most `e^{1/4} < 2`, `domain_pair_admissible`, and close to
  those at `t₀` by `config_ad_eventually`), the rows are small
  (`rows_quad_data`), and the field of the lift has the bounds `eq:cube-field` at `η` read at the configuration of the
  restriction of `e^{ia₀w₁}U₀` (`fieldQ_fieldBounds`);
* the parameters `t` of the lift are those of a function on `σ₀` (`liftExt`).
* `liftExt`, `restrLift_liftExt`, `h3_family`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The function on `σ₀` with the values `t` on the cells of a lift, `0` elsewhere. -/
def liftExt {T : SeqDom} {σ₀ : Finset (Tor (ellT T.L T.mT))} (σ : Finset σ₀) (t : finT σ → ℂ) : σ₀ → ℂ :=
  fun c => if h : c.val ∈ finT σ then t ⟨c.val, h⟩ else 0

lemma restrLift_liftExt {T : SeqDom} {σ₀ : Finset (Tor (ellT T.L T.mT))} (σ : Finset σ₀) (t : finT σ → ℂ) :
    restrLift σ (liftExt σ t) = t := by
  funext c
  rw [restrLift_apply]
  simp only [liftExt, c.prop, dite_true]

lemma norm_liftExt_lt {T : SeqDom} {σ₀ : Finset (Tor (ellT T.L T.mT))} (σ : Finset σ₀) {t : finT σ → ℂ} {R : ℝ}
    (hR : 0 < R) (ht : ∀ c, ‖t c‖ < R) (c : σ₀) : ‖liftExt σ t c‖ < R := by
  unfold liftExt
  split_ifs with h
  · exact ht _
  · rw [norm_zero]; exact hR

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

set_option hygiene false in
local notation "Q4" => Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
  Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))

/-- **The functions of the constituents of the third kind along a family, at the fields of nearby quadruples** (see the
module documentation). -/
theorem h3_family (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c₀ a Cct cq Cb : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < cq ∧ 0 ≤ Cb ∧
    ∀ (S : SeqDom) (hSh : hS S = h) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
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
    (g : ℝ) (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (TT).R)
    (hRMr : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ (3 : ℕ) ≤ S.L ^ mw) (hR8 : 8 ≤ S.R)
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n)
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ
      ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (h𝔔 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G cq 9 q)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (K₁₂ : Finset (RetainedSmallField.ConsIdx S n))
    -- the setting of the cubes
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb)
    (hβd0 : 0 ≤ Q.βd) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hM6 : 6 ≤ S.L ^ S.mM) (hRS : 27 ≤ S.R)
    (hΩ2 : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L)
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    {α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁') (hsm : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀) (C₁₇ : ℝ)
    (hC₁₇ : 0 ≤ C₁₇) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1)
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 α₀' α₁'
        (RetainedSmallField.baseSite S m k.1))
    (cc : ∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
      RetainedSmallField.CubeChart Q (Fin.last n) (Nat.succ_le_of_lt hn) k.1)
    (hgw : ∀ k q U A', (gg (Fin.last n) k).w q U A' = (cc k).w q U)
    (hdec : ∀ (k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k})
      q U A', RetainedSmallField.CubePairRep Q (n + 1) (Nat.succ_le_of_lt hn) (RetainedSmallField.cube0 S n k.1)
        α₀' α₁' q U A' →
      ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
        ∀ x ∈ RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1),
          (gg (Fin.last n) k).w q U A' x = wr x * wc x ∧
          ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')))
    (hgh : ∀ k q U A', (gg (Fin.last n) k).h q U A' = (cc k).h q)
    -- the family of critical pairs
    (U₀ : Config N (SequenceAverages.N0 S))
    {Ep : Type} [NormedAddCommGroup Ep] [NormedSpace ℂ Ep] [FiniteDimensional ℂ Ep]
    (Ff : Ep → Form1 N (SequenceAverages.N0 S)) {Vp : Set Ep} (hVp : IsOpen Vp) {t₀ : Ep} (ht₀ : t₀ ∈ Vp)
    (hFf : AnalyticAt ℂ Ff t₀) (Trf : Ep → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hFl₀ : ∀ μ x, Ff t₀ μ x ∈ G.lieC)
    (hUYc₀ : ∀ μ x, (AverageHolo.moveC U₀ (aC (TT) • Ff t₀)) μ x ∈ G.complexified)
    (hCD : ∀ t ∈ Vp, ∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
      RetainedSmallField.cube0 S n k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      RetainedSmallField.CritCubeData Q (Fin.last n) (Nat.succ_le_of_lt hn) k C₁₇ (gg (Fin.last n) k) U₀
        (AverageHolo.moveC U₀ (aC S • Ff t)) (Ff t))
    -- the regular terms and the smallness of `lem:cube-terms`, with room `3η`
    {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
    (T' : ∀ j : ℕ, RetainedSmallField.RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T' j).E)
    (η : ℝ) (hη : 0 < η) (hC1 : Cct * (3 * η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1)
    (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁) (hββ : β = Q.βd)
    -- the inputs of `fieldQ_fieldBounds`
    (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ (TT).L) (h27T : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ0 : 0 ≤ β)
    (hNT : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
    (hNm : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    (hjY : 1 ≤ n → ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ centreYc S n mw hmw' hC Y →
      n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
    (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
    -- the transports of the critical configuration at `t₀` along the short paths of `Y^{∼−1}`, with room
    (hAd₀ : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', (TT).ef b.site ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) ∧
        (TT).ef b.plus ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y)) →
      γ'.length ≤ (TT).L ^ n → ∀ Z : Mat,
        ‖Ad ((AverageHolo.moveC U₀ (aC (TT) • Ff t₀)).hol γ') Z‖ ≤ Real.exp (1 / 4) * ‖Z‖)
    -- the function and the admissibility at `t₀`
    (A₀ : Form1 N (nn (hS S) S.mT S.k n)) {r₁ : ℝ} (hr₁0 : 0 ≤ r₁)
    (hr₁a : (1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ ≤ a7 (hS S) rM)
    (hr₁s : Real.exp (112 * κ₁) * WalkFamilies.rowF hG (hS S) rM Cb r₁ ≤ c₁₂)
    (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) *
      WalkFamilies.rowF hG (hS S) rM Cb r₁ ≤ η)
    (hAT₀ : ‖(g : ℂ) • transA S n (Trf t₀) A₀‖ < r₁)
    {UY₀ : Config N (SequenceAverages.N0 (TT))} (hUY₀ : UY₀ = AverageHolo.moveC U₀ (aC (TT) • Ff t₀))
    (hadmY₀ : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      ⟨UY₀, 0, 0, critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY₀⟩),
    ∃ V' ∈ 𝓝 t₀, ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
      enl2Cells S n mw hmw' hC hmn Y₀ = Y →
      ∀ i ∈ RetainedSmallField.consK3top S n, consCc S n mw hmw' hC hmn i ⊆ Y₀ → i ∉ K₁₂ →
      ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ = Y₀ \ consCc S n mw hmw' hC hmn i →
      ∃ O : Set (lieCQuadSub (S := TT) G hG × Form1 N (nn (hS S) S.mT S.k n)), IsOpen O ∧
        (⟨_, critVec_mem hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) hFl₀ hUYc₀⟩, transA S n (Trf t₀) A₀) ∈ O ∧
        (WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
          (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
            (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) σ)))
          (Quad.move U₀ ((Ff t₀, (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
            critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) (AverageHolo.moveC U₀ (aC (TT) • Ff t₀))) : Q4)) ∧
          ‖(g : ℂ) • transA S n (Trf t₀) A₀‖ < r₁) ∧
        ∀ t ∈ V', ∀ (w : lieCQuadSub (S := TT) G hG) (A : Form1 N (nn (hS S) S.mT S.k n)), (w, A) ∈ O →
          (WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
            (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
              (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) σ)))
            (Quad.move U₀ (w : Q4)) ∧ ‖(g : ℂ) • A‖ < r₁) →
          ∀ s : finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) σ) → ℂ,
          (∀ c, ‖s c‖ < Real.exp κ₁) →
          AnalyticAt ℂ (fun q' : Ep × Form1 N (SequenceAverages.N0 (TT)) =>
            (RetainedSmallField.critKf hn Q OD E βo cZ gg (AverageHolo.moveC U₀ (aC (TT) • Ff q'.1)) U₀ (Ff q'.1)) i q'.2)
            (t, (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
              (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) σ)) ωH KH ω0 K0 ωT KT a₃ a₅
              (extendParam (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) σ)) s)
              (Quad.move U₀ (w : Q4))
              (rowsOf (ZSigma (S := TT) hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
                (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) σ)))
                (rowsAll (S := oldSeq S n) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
                  (constraintRowL S n (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U₀ (w : Q4)).U n)
                    ((g : ℂ) • A))))))).val -
              (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
                (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) σ)) ωH KH ω0 K0 ωT KT
                a₃ a₅ (extendParam (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) σ)) s)
                (Quad.move U₀ (w : Q4)) 0).val) := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hNear⟩ := RetainedSmallField.critK_family_near G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨cq, Cb, hcq, hCb, HR⟩ := WalkFamilies.rows_quad_data G hGc hN h h28 rM hrM
  refine ⟨c₀, a, Cct, cq, Cb, hc₀, ha, hCct, hcq, hCb, ?_⟩
  intro S hSh n mw hmw' hC hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev hR2 hRMr hML hR8 hcO
    hbO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hPF h𝔔 Y K₁₂ Q hSL hSame hϱ hMQ hβd hβd0 h10 hM6 hRS hΩ2 hLS OD E βo cZ
    α₀' α₁' hα₀' hα₁' hsm C₁₇ hC₁₇ h16 gg cc hgw hdec hgh U₀ Ep _ _ _ Ff Vp hVp t₀ ht₀ hFf Trf hFl₀ hUYc₀ hCD
    α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T' hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hNT hN4 hNm hjY hRMS hRMT
    hAd₀ A₀ r₁ hr₁0 hr₁a hr₁s hηB hAT₀ UY₀ hUY₀ hadmY₀
  subst hUY₀
  by_cases hn1 : 1 ≤ n
  swap
  · exact ⟨univ, univ_mem, fun _ _ _ i hi => absurd (RetainedSmallField.one_le_of_mem_consK3top hi) hn1⟩
  have hjY := hjY hn1
  have hadm₀ : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      (Quad.move U₀ ((Ff t₀, (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
        critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) (AverageHolo.moveC U₀ (aC (TT) • Ff t₀))) : Q4)) := by
    rw [← critQuad_eq_move (S := TT) U₀ (Ff t₀) _, critQuad_move]
    exact hadmY₀
  subst hββ
  -- the neighbourhoods of `critK_family_near`, cube by cube
  have key : ∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
      ∃ V' ∈ 𝓝 t₀, ∃ ρ > 0, RetainedSmallField.cube0 S n k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∀ t ∈ V', ∀ F' H₁ : Form1 N (SequenceAverages.N0 S), ‖F' - Ff t₀‖ < ρ → (∀ μ x, H₁ μ x ∈ G.lieC) →
        RetainedSmallField.FieldBounds S (RetainedSmallField.cube4 S n k.1) n
          (RetainedSmallField.pairConfig S (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S n k.1)
            (AverageHolo.moveC U₀ (aC S • F')) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F'))))) Q.βd η H₁ →
        AnalyticAt ℂ (fun p : Ep × Form1 N (SequenceAverages.N0 S) =>
          RetainedSmallField.critK Q OD E βo (Fin.last n) k cZ (gg (Fin.last n) k)
            (AverageHolo.moveC U₀ (aC S • Ff p.1)) U₀ (Ff p.1) p.2) (t, H₁) := by
    intro k
    by_cases hk0 : RetainedSmallField.cube0 S n k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)
    · obtain ⟨V', hV', ρ, hρ, H⟩ := hNear S Q hSL hSame hϱ hMQ hβd hβd0 h10 hM6 (Nat.succ_le_of_lt hn) hRS hΩ2 hLS OD E
        βo cZ (Fin.last n) (Nat.succ_le_of_lt hn) hn1 k (cc k) hα₀' hα₁' hsm C₁₇ (gg (Fin.last n) k) (hgw k) hC₁₇ h16
        (hdec k) (hgh k) hNm U₀ Ff hVp ht₀ hFf (fun t ht => hCD t ht k hk0) hα₀ hα₁ hα₀a hα₁a T' hET η hη hC1 hC2
      exact ⟨V', hV', ρ, hρ, fun _ => H⟩
    · exact ⟨univ, univ_mem, 1, one_pos, fun h => absurd h hk0⟩
  choose V'f hV'f ρf hρf Hf using key
  refine ⟨⋂ k, V'f k, Filter.iInter_mem.2 hV'f, ?_⟩
  intro Y₀ hY₀ hYe i hi hCi h12 σ hσ
  obtain ⟨k, rfl⟩ := RetainedSmallField.mem_consK3top hi
  subst hσ
  have hY₀L := Finset.mem_powerset.1 hY₀
  have hsubk : hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1) ⊆ Y₀ := hCi
  have hk0 : RetainedSmallField.cube0 S n k.1 ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) := by
    have h0 := cube0_sub_tildeNeg S n mw hmw' hC hmn hn.le k.1 Y₀ hY₀L hsubk
    rw [hYe] at h0
    exact h0
  have hY₀Y : centreYc S n mw hmw' hC Y₀ ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) := by
    have h0 := centre_sub_tildeNeg_enl2 S n mw hmw' hC hmn Y₀ hY₀L
    rw [hYe] at h0
    exact h0
  have hYs := (GridMaps.ySigma_sub_cells (T := TT) S.mM n hsubk ((GridMaps.finT_liftF_sub (T := TT)
    (σ₀ := centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)))
    (σ := Y₀ \ hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1))).trans Finset.sdiff_subset)).trans
    (Set.preimage_mono hY₀Y)
  -- the open set of quadruples and functions
  -- the transports of the moved configuration near `F(t₀)`: within `2 − e^{1/4}` of those at `F(t₀)`
  have hcont : ∀ μ x, ContinuousAt (fun B : Form1 N (SequenceAverages.N0 (TT)) => AverageHolo.moveC U₀ B μ x)
      (aC (TT) • (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀)) := fun μ x =>
    ((RetainedUnit.continuous_expU.comp ((continuous_const (y := Complex.I)).smul
      ((continuous_apply x).comp (continuous_apply μ)))).mul continuous_const).continuousAt
  obtain ⟨ρ₁, hρ₁0, hball⟩ := Metric.eventually_nhds_iff.1
    (RetainedSmallField.config_ad_eventually hcont ((TT).L ^ n) (sub_pos.2 RetainedSmallField.exp_quarter_lt_two))
  have hc1' : Continuous fun p : lieCQuadSub (S := TT) G hG × Form1 N (nn (hS S) S.mT S.k n) =>
      ((p.1 : Q4)).1 - (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀) :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).sub continuous_const
  have hc2' : Continuous fun p : lieCQuadSub (S := TT) G hG × Form1 N (nn (hS S) S.mT S.k n) =>
      aC (TT) • (((p.1 : Q4)).1 - (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀)) :=
    (continuous_const (y := aC (TT))).smul hc1'
  have hO1 : IsOpen {p : lieCQuadSub (S := TT) G hG × Form1 N (nn (hS S) S.mT S.k n) |
      ‖((p.1 : Q4)).1 - (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀)‖ < ρf k} := isOpen_lt (continuous_norm.comp hc1') continuous_const
  have hO2 : IsOpen {p : lieCQuadSub (S := TT) G hG × Form1 N (nn (hS S) S.mT S.k n) |
      ‖aC (TT) • (((p.1 : Q4)).1 - (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀))‖ < ρ₁} := isOpen_lt (continuous_norm.comp hc2') continuous_const
  have hO := hO1.inter hO2
  have hadmt₀ := GridMaps.admissible_mono hadm₀ hYs
  refine ⟨_, hO, ?_, ⟨hadmt₀, hAT₀⟩, ?_⟩
  · have h0 : ∀ x : Form1 N (SequenceAverages.N0 (TT)), ‖x - x‖ = 0 := fun x => by rw [sub_self, norm_zero]
    have h0' : ∀ x : Form1 N (SequenceAverages.N0 (TT)), ‖aC (TT) • (x - x)‖ = 0 := fun x => by
      rw [sub_self, smul_zero, norm_zero]
    exact ⟨lt_of_eq_of_lt (h0 _) (hρf k), lt_of_eq_of_lt (h0' _) hρ₁0⟩
  intro t ht w A hwA hGood s hs
  obtain ⟨hwρ, hwρ₁⟩ := hwA
  set Cc := hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1) with hCc
  set σL := liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y₀ \ Cc) with hσL
  have hrs := restrLift_liftExt σL s
  have hs' := norm_liftExt_lt σL (Real.exp_pos κ₁) hs
  -- the rows of the quadruple: small, in the layer `n`
  have hgA : ‖(g : ℂ) • A‖ ≤ r₁ := hGood.2.le
  have hK0 : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb := by have := (Lr_pos (hS S)).le; positivity
  have hA1 : (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM :=
    (mul_le_mul_of_nonneg_left hgA hK0).trans hr₁a
  have hZ := (HR S hSh hn mw hmw' hC hD hlev hR2 hRMr hML hR8 _ h𝔔 U₀ (w : Q4) hGood.1 cset bset hcO hG g).1 A hA1
  have hrowF := WalkFamilies.rowF_mono hG (hS S) hrM hCb (norm_nonneg _) hgA
  have hZr := hZ.trans hrowF
  have h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) (finT σL))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) (finT σL))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₀ (w : Q4)) A)) ≤ c₁₂ :=
    (mul_le_mul_of_nonneg_left hZr (Real.exp_pos _).le).trans hr₁s
  have hBb0 : 0 ≤ WalkFamilies.rowF hG (hS S) rM Cb r₁ := by
    have := WalkFamilies.rowF_mono hG (hS S) hrM hCb le_rfl hr₁0
    refine le_trans (le_of_eq ?_) this
    simp [WalkFamilies.rowF]
  -- the region of the cube
  have hYsub := tildeNeg_two_sub_walk S n mw hmw' hC hmn (centreYc S n mw hmw' hC Y)
  have h40 := RetainedSmallField.cube4_sub_cube0 S hn.le k.1
  have h21 : RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) :=
    RetainedSmallField.cubeCompl_anti (TT)
      (RetainedSmallField.tildeIter_mono (TT) (piSide (S := TT) S.mM n) _ (show 1 ≤ 2 by norm_num))
  -- the transports of the moved configuration along the short paths of `□^{∼4}`
  have hAd : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S n k.1) ∧
        b.plus ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S n k.1)) →
      γ'.length ≤ (TT).L ^ n → ∀ Z : Mat, ‖Ad ((Quad.move U₀ (w : Q4)).U.hol γ') Z‖ ≤ 2 * ‖Z‖ := by
    intro γ' hγ' hlen Z
    have hw : dist (aC (TT) • (w : Q4).1) (aC (TT) • (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀)) < ρ₁ := by
      rw [dist_eq_norm, ← smul_sub]; exact hwρ₁
    have h1 := (hball hw).2 γ' hlen Z
    have h2 := hAd₀ γ' (fun b hb => ⟨h21 (hk0 (h40 (hγ' b hb).1)), h21 (hk0 (h40 (hγ' b hb).2))⟩) hlen Z
    have h2' : ‖Ad ((AverageHolo.moveC U₀ (aC (TT) • (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀))).hol γ') Z‖ ≤
        Real.exp (1 / 4) * ‖Z‖ := h2
    have h3 := norm_le_insert' (Ad ((AverageHolo.moveC U₀ (aC (TT) • (w : Q4).1)).hol γ') Z)
      (Ad ((AverageHolo.moveC U₀ (aC (TT) • (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀))).hol γ') Z)
    have e : 2 * ‖Z‖ = Real.exp (1 / 4) * ‖Z‖ + (2 - Real.exp (1 / 4)) * ‖Z‖ := by ring
    show ‖Ad ((AverageHolo.moveC U₀ (aC (TT) • (w : Q4).1)).hol γ') Z‖ ≤ 2 * ‖Z‖
    rw [e]
    linarith only [h1, h2', h3]
  -- the bounds of the field of the lift
  obtain ⟨hl, hFB⟩ := fieldQ_fieldBounds S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc cset bset rM g U₀
    (w : Q4) A (X := RetainedSmallField.cube4 S n k.1) (i := n)
    (Ub := RetainedSmallField.pairConfig S (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S n k.1)
      (AverageHolo.moveC U₀ (aC S • (w : Q4).1)) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • (w : Q4).1)))))
    (hPF Cc) w.2.1 w.2.2 σL hGood.1 h𝔟s hC₁₉ hLT h27T hθ hr
    (fun c h => rowsQ_support S n mw hmw' hC hn hRMS hRMT hG cset bset hcO hbO rM g _ _ c h) hBb0
    (fun c => (layerNorm_ge _ _ c).trans hZr) hc1 hL9 hβ0 hNT hN4
    (fun x hx => hjY x (hYsub (hk0 (h40 hx)))) hAd hηB
    (fun μ x hx => by
      have hb : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1)) :=
        ⟨h40 hx.1, h40 hx.2⟩
      exact (RetainedSmallField.configValue_on S
        (restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1))
          (AverageHolo.moveC U₀ (aC S • (w : Q4).1))) hb).symm)
    (liftExt σL s) hs'
  have hH := Hf k hk0 t (mem_iInter.1 ht k) (w : Q4).1 _ (by exact hwρ) hl ⟨hFB.sup, hFB.grad, hFB.holder⟩
  have hfld : (paramField hG S.mM n (centreYc S n mw hmw' hC Cc) (finT σL) ωH KH ω0 K0 ωT KT a₃ a₅
        (extendParam (finT σL) s) (Quad.move U₀ (w : Q4))
        (rowsOf (ZSigma (S := TT) hD S.mM n (centreYc S n mw hmw' hC Cc) (finT σL))
          (rowsAll (S := oldSeq S n) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
            (constraintRowL S n (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U₀ (w : Q4)).U n)
              ((g : ℂ) • A))))))).val -
      (paramField hG S.mM n (centreYc S n mw hmw' hC Cc) (finT σL) ωH KH ω0 K0 ωT KT a₃ a₅
        (extendParam (finT σL) s) (Quad.move U₀ (w : Q4)) 0).val =
      fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc σL cset bset rM g (Quad.move U₀ (w : Q4)) A
        (liftExt σL s) := by
    unfold fieldQ
    rw [hrs]
    rfl
  rw [← hfld] at hH
  exact hH

end RetainedUnit
end CoreLean
