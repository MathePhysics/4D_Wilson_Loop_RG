import CoreLean.LAIIFC5
import CoreLean.LAConsMapK3
import CoreLean.LAEnl2Geom
import CoreLean.LAHatCube
import CoreLean.LAA2Lift
import CoreLean.LAIIFC1

/-! # The hypothesis `hKan` of `VpairQ_grid_crit3` in one setting

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy", the constituents of the third kind: for a set of
cells `Y₀` with the enlargement `Y` and a constituent `□` of `F₃(Y₀)`, the function `𝖪_□` at the critical pair
`(𝐔^Y, J)` is holomorphic at the field `𝓗°(p)` of the lift `σ = (Y₀ ∖ Ĉ_□)` for every `p` in the polydisc of radius
`e^{κ₁}` (`critKf_analyticAt_F3`). The constituent is a good cube `□` of the step with `Ĉ_□ ⊂ Y₀` (`mem_consK3top`), so
`□₀ ⊂ Y^{∼−2}` (`cube0_sub_tildeNeg`) and `Y(σ) ⊂ Y₀ ⊂ Y^{∼−2}` (`ySigma_sub_cells`, `centre_sub_tildeNeg_enl2`), and
`critK_analyticAt_lift` applies with the data of the cube from its gauge (`IsCubeGaugeOf`) and the representative of
`lem:layer-pair`(iv) (`critCubeData_of_gauge`); there it is moreover continuous in a parameter of the old terms and the
field (`ParamCont`, `prop:localised-action`(iv)). The statement holds in each setting of a grid map; the second setting is
the instance at `S'`, `τ(Y₀)`, `τ(Y)`.
* `critKf_analyticAt_F3`. -/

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

/-- **`hKan` of `VpairQ_grid_crit3` in one setting** (see the module documentation). -/
theorem critKf_analyticAt_F3 (hG : G.LieInput) (hGc : IsClosed G.mats)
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
    (hjY : 1 ≤ n → ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ centreYc S n mw hmw' hC Y →
      n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
    (hAdY : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', (TT).ef b.site ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) ∧
        (TT).ef b.plus ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y)) →
      γ'.length ≤ (TT).L ^ n → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖)
    {η : ℝ}
    -- the rows of the constraint field
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n) (hη0 : 0 < η)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb) (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    -- the cube and its function
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM' : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb)
    (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hM6 : 6 ≤ S.L ^ S.mM) (hR27 : 27 ≤ S.R) (hΩ2 : S.Ω (n + 2) = ∅)
    (hL15 : 15 ≤ S.L) (hββ : β = Q.βd)
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    {α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁') (hsm : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀) (C₁₇ : ℝ)
    (hC₁₇ : 0 ≤ C₁₇) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1)
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 α₀' α₁'
        (RetainedSmallField.baseSite S m k.1))
    -- the gauges of the cubes are gauges of `prop:cube-gauge`
    (hgg : ∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
      RetainedSmallField.IsCubeGaugeOf Q n (Nat.succ_le_of_lt hn) k.1 C₁₇ (gg (Fin.last n) k))
    (U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
    (hUY : UY = AverageHolo.moveC U₀ (aC S • F))
    -- the representatives of the cubes in `Y^{∼−2}` at the critical pair (`lem:layer-pair`(iv))
    (hqd : ∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
      RetainedSmallField.cube0 S n k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      RetainedSmallField.CubePairRep Q (n + 1) (Nat.succ_le_of_lt hn) (RetainedSmallField.cube0 S n k.1) α₀' α₁'
          (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S n k.1) UY (current (aC S) hG UY))
          (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1)) U₀)
          (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S n k.1) F) ∧
        ∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ y : BPt (RetainedSmallField.derivedSeq S hG Q.P Q.mc (n + 1) (Nat.succ_le_of_lt hn) Q.mc_le
              (RetainedSmallField.cube0 S n k.1)), g' (crd S 0 y.val.2) = 1) ∧
          ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1)) μ →
            RetainedSmallField.derivedMinimiser S hG Q.P Q.mc (n + 1) (Nat.succ_le_of_lt hn) Q.mc_le Q.m₁_le
              (RetainedSmallField.cube0 S n k.1) U₀ UY μ x = (UY.gauge g') μ x)
    {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
    (T' : ∀ j : ℕ, RetainedSmallField.RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T' j).E)
    (hC1 : Cct * (2 * η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1)
    (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁),
    ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
        (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y)) k (hk : k ∈ GridMaps.WGrid.F3 S n mw hmw' hC hmn Y₀)
      (Cc : Finset (Tor (ellT (TT).L (TT).mT))), consCc S n mw hmw' hC hmn k = Cc →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (S := TT)
        (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc)
          (finT (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y₀ \ Cc))))
        (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc)
          (finT (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y₀ \ Cc))))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
            (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
            critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT)) ≤ c₁₂ →
      (∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc)
          (finT (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y₀ \ Cc))))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
            (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
            critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT) c‖ ≤ Bb) →
      ∀ p : centreSigma0 S n mw hmw' hC hmn Cc → ℂ, (∀ i, ‖p i‖ < Real.exp κ₁) →
      AnalyticAt ℂ ((RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) k)
        (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
          (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y₀ \ Cc))
          cset bset rM g
          (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
            (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT p) ∧
      RetainedSmallField.ParamCont Q α₀ α₁ E₀ κ
        (fun E' β' H => RetainedSmallField.critKf hn Q OD E' β' cZ gg UY U₀ F k H)
        (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
          (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y₀ \ Cc))
          cset bset rM g
          (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
            (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT p) := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hA⟩ := critK_analyticAt_lift hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, ?_⟩
  intro S n mw hmw' hC hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hn Y κ₁ β B δ θ ccube cE γ RX
    c₁₂ C₁₉ hPF UY hJ hadmY AT hC₁₉ hL h27 hθ hr hc1 hL9 hβ hN hN4 hjY hAdY η hRM hRMT hcO hbO hη0
    Bb hBb0 hηB Q hSL hSame hϱ hM' hβd h10 hM6 hR27 hΩ2 hL15 hββ OD E βo cZ α₀' α₁' hα₀' hα₁' hsm C₁₇ hC₁₇ h16 gg hgg
    U₀ F hUY hqd α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T' hET hC1 hC2 Y₀ hY₀ k hk Cc hCc h𝔟k hBbk p hp
  subst hCc
  obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
  have hY₀L := Finset.mem_powerset.1 hpow
  obtain ⟨hkK, hsub⟩ := Finset.mem_filter.1 hk
  obtain ⟨c, rfl⟩ := RetainedSmallField.mem_consK3top hkK
  have hn1 := RetainedSmallField.one_le_of_mem_consK3top hkK
  have hjY := hjY hn1
  have hsub' : hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n c.1) ⊆ Y₀ := hsub
  -- `□₀ ⊂ Y^{∼−2}` and `Y(σ) ⊂ Y₀ ⊂ Y^{∼−2}`
  have hk0 : RetainedSmallField.cube0 S n c.1 ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) := by
    have h := cube0_sub_tildeNeg S n mw hmw' hC hmn hn.le c.1 Y₀ hY₀L hsub'
    rw [henl] at h
    exact h
  have hY₀Y : centreYc S n mw hmw' hC Y₀ ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) := by
    have h := centre_sub_tildeNeg_enl2 S n mw hmw' hC hmn Y₀ hY₀L
    rw [henl] at h
    exact h
  have hYs := (GridMaps.ySigma_sub_cells (T := TT) S.mM n hsub' ((GridMaps.finT_liftF_sub (T := TT)
    (σ₀ := centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n c.1)))
    (σ := Y₀ \ hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n c.1))).trans
    Finset.sdiff_subset)).trans (Set.preimage_mono hY₀Y)
  -- the data of the cube
  obtain ⟨cc, hwh, hdec, -⟩ := hgg c
  obtain ⟨hq, hder⟩ := hqd c hk0
  have hCD := critCubeData_of_gauge Q (Fin.last n) (Nat.succ_le_of_lt hn) c C₁₇ (gg (Fin.last n) c) (hgg c) U₀ UY F
    hq hder
  exact hA S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hn Y hPF UY hJ hadmY AT hC₁₉ hL h27 hθ hr hc1
    hL9 hβ hN hN4 hjY hAdY c hk0 _ hYs h𝔟k p hp hRM hRMT hcO hbO hη0 hBb0 hηB hBbk Q hSL hSame hϱ hM' hβd h10 hM6 hR27 hΩ2 hL15
    hn1 hββ OD E βo cZ cc hα₀' hα₁' hsm C₁₇ (gg (Fin.last n) c) (fun q U A' => (hwh q U A').1) hC₁₇ h16 hdec
    (fun q U A' => (hwh q U A').2) U₀ F hUY hCD hα₀ hα₁ hα₀a hα₁a T' hET hC1 hC2

end RetainedUnit
end CoreLean
