module

public import CoreLean.RemRowsSupport
public import CoreLean.RemRowsDecay
public import CoreLean.RemRowsAll
public import CoreLean.LAIIFC4
public import CoreLean.LAKCube20
public import CoreLean.LACritCubeData

@[expose] public section

/-! # `𝖪_□` is holomorphic at the fields of the lifts at the critical quadruple

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the function `𝖪_□` of a cube `□ ∈ 𝒢_{n+1}` with
`□₀ ⊂ Y^{∼−2}`, formed at the critical pair `(𝐔^Y, J)` with `𝐔^Y = e^{ia₀F}U₀`, is holomorphic at the field `𝓗°(s)` of every
lift (`critK_analyticAt_lift`): the field has its values in `𝔤^c` and the bounds `eq:cube-field` (`crit_fieldBounds`,
with the rows of the constraint field in the layer `n`, `rowsQ_support`, and of sizes at most their layer norm,
`layerNorm_ge`, `tripleLayerNorm_rowsOf_le`), and `critK_analyticAt` applies. The data of the cube at the restricted
critical pair follow from a gauge of `prop:cube-gauge` (`IsCubeGaugeOf`), the representative property of the restriction,
and the derived configuration (`critCubeData_of_gauge`, `critCubeData_of`).
* `critCubeData_of_gauge`, `critK_analyticAt_lift`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The data of a cube at a restricted critical pair from a gauge of `prop:cube-gauge`.** -/
theorem critCubeData_of_gauge {hG : G.LieInput} {S : SeqDom} (Q : RetainedSmallField.PairSetting hG S) {n : ℕ}
    (m : Fin (n + 1)) (hm : (m : ℕ) + 1 ≤ S.k)
    (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) {α₀' α₁' : ℝ} (C₁₇ : ℝ)
    (gk : RetainedSmallField.CubeGauge Q m hm k.1 α₀' α₁' (RetainedSmallField.baseSite S m k.1))
    (hgk : RetainedSmallField.IsCubeGaugeOf Q m hm k.1 C₁₇ gk) (U₀ UY : Config N (SequenceAverages.N0 S))
    (F : Form1 N (SequenceAverages.N0 S))
    (hq : RetainedSmallField.CubePairRep Q (m + 1) hm (RetainedSmallField.cube0 S m k.1) α₀' α₁'
      (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S m k.1) UY (current (aC S) hG UY))
      (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) U₀)
      (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S m k.1) F))
    (hder : ∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
        (∀ y : BPt (RetainedSmallField.derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (RetainedSmallField.cube0 S m k.1)),
          g' (crd S 0 y.val.2) = 1) ∧
        ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
          RetainedSmallField.derivedMinimiser S hG Q.P Q.mc (m + 1) hm Q.mc_le Q.m₁_le
            (RetainedSmallField.cube0 S m k.1) U₀ UY μ x = (UY.gauge g') μ x) :
    RetainedSmallField.CritCubeData Q m hm k C₁₇ gk U₀ UY F := by
  obtain ⟨-, -, -, hb⟩ := hgk
  exact RetainedSmallField.critCubeData_of Q m hm k C₁₇ gk U₀ UY F hq hb hder

/-- **`𝖪_□` is holomorphic at the fields of the lifts at the critical quadruple** (see the module documentation). -/
theorem critK_analyticAt_lift (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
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
    (rM g : ℝ) (hn : n < S.k) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ
      ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (UY : Config N (SequenceAverages.N0 (TT))) (hJ : ∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC)
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      ⟨UY, 0, 0, critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY⟩)
    (AT : Form1 N (nn (hS S) S.mT S.k n))
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    (hN : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
    (hjY : ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ centreYc S n mw hmw' hC Y →
      n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
    (hAdY : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', (TT).ef b.site ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) ∧
        (TT).ef b.plus ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y)) →
      γ'.length ≤ (TT).L ^ n → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖)
    {η : ℝ}
    (k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k})
    (hk0 : RetainedSmallField.cube0 S n k.1 ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
    (σ' : Finset (centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1))))
    (hYs : YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)))
      (finT σ') ⊆ (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
    (h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC
        (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1))) (finT σ')) (fun _ => 1)
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)))
        (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
          (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
          critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT)) ≤ c₁₂)
    (s : centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)) → ℂ)
    (hs : ∀ c, ‖s c‖ < Real.exp κ₁)
    -- the rows of the constraint field
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n) (hη0 : 0 < η)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb) (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    (hBb : ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC
        (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1))) (finT σ'))
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
          (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
          critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT) c‖ ≤ Bb)
    -- the cube and its function
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM' : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb)
    (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hM6 : 6 ≤ S.L ^ S.mM) (hR27 : 27 ≤ S.R) (hΩ2 : S.Ω (n + 2) = ∅)
    (hL15 : 15 ≤ S.L) (hn1 : 1 ≤ n) (hββ : β = Q.βd)
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    (c : RetainedSmallField.CubeChart Q (Fin.last n) (Nat.succ_le_of_lt hn) k.1) {α₀' α₁' : ℝ}
    (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁') (hsm : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀) (C₁₇ : ℝ)
    (gk : RetainedSmallField.CubeGauge Q (Fin.last n) (Nat.succ_le_of_lt hn) k.1 α₀' α₁'
      (RetainedSmallField.baseSite S (Fin.last n) k.1))
    (hgw : ∀ q U A', gk.w q U A' = c.w q U) (hC₁₇ : 0 ≤ C₁₇)
    (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1)
    (hdec : ∀ q U A', RetainedSmallField.CubePairRep Q (n + 1) (Nat.succ_le_of_lt hn)
        (RetainedSmallField.cube0 S n k.1) α₀' α₁' q U A' →
      ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
        ∀ x ∈ RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1), gk.w q U A' x = wr x * wc x ∧
          ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')))
    (hgh : ∀ q U A', gk.h q U A' = c.h q) (U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
    (hUY : UY = AverageHolo.moveC U₀ (aC S • F))
    (hCD : RetainedSmallField.CritCubeData Q (Fin.last n) (Nat.succ_le_of_lt hn) k C₁₇ gk U₀ UY F)
    {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
    (T' : ∀ j : ℕ, RetainedSmallField.RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T' j).E)
    (hC1 : Cct * (2 * η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1)
    (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁),
    AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) =>
        RetainedSmallField.critK Q OD E βo (Fin.last n) k cZ gk UY U₀ F H)
      (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
        (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)) σ' cset bset rM g
        (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT s) ∧
    RetainedSmallField.ParamCont Q α₀ α₁ E₀ κ
      (fun E' β' H => RetainedSmallField.critK Q OD E' β' (Fin.last n) k cZ gk UY U₀ F H)
      (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
        (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)) σ' cset bset rM g
        (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT s) := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hA⟩ := RetainedSmallField.critK_analyticAt G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, ?_⟩
  intro S n mw hmw' hC hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hn Y κ₁ β B δ θ ccube cE γ RX
    c₁₂ C₁₉ hPF UY hJ hadmY AT hC₁₉ hL h27 hθ hr hc1 hL9 hβ hN hN4 hjY hAdY η k hk0 σ' hYs h𝔟s s hs hRM hRMT hcO hbO hη0
    Bb hBb0 hηB hBb Q hSL hSame hϱ hM' hβd h10 hM6 hR27 hΩ2 hL15 hn1 hββ OD E βo cZ c α₀' α₁' hα₀' hα₁' hsm C₁₇ gk hgw hC₁₇ h16 hdec
    hgh U₀ F hUY hCD α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T' hET hC1 hC2
  obtain ⟨hlie, hFB⟩ := crit_fieldBounds S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g hn Y hPF UY hJ
    hadmY AT hC₁₉ hL h27 hθ hr hc1 hL9 hβ hN hN4 hjY hAdY hBb0
    hηB k hk0 σ' hYs h𝔟s (fun c h => rowsQ_support S n mw hmw' hC hn hRM hRMT hG cset bset hcO hbO rM g _ _ c h)
    hBb s hs
  subst hUY hββ
  exact hA S Q hSL hSame hϱ hM' hβd hβ h10 hM6 (Nat.succ_le_of_lt hn) hR27 hΩ2 hL15 OD E βo cZ (Fin.last n)
    (Nat.succ_le_of_lt hn) hn1 k c hα₀' hα₁' hsm C₁₇ gk hgw hC₁₇ h16 hdec hgh U₀ F hCD hα₀ hα₁ hα₀a hα₁a T' hET _ η hη0
    hlie hFB hC1 hC2

end RetainedUnit
end CoreLean
