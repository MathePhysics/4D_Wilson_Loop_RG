module

public import CoreLean.LAFourthConcrete
public import CoreLean.LAFieldQCrit

@[expose] public section

/-! # The fourth term at the critical pairs of two charts, with the field bounds

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair". `VpairQ_fourth_concrete2` is
`VpairQ_fourth_concrete` with its hypothesis on the fields at the critical quadruple derived from `crit_fieldBounds`:
the rows of the constraint field at the critical quadruple lie in the layer `n` and their sizes on the sets `Z(Ĉ, σ)` of the
lifts read by the fourth term (`Y(Ĉ, σ) ⊂ Y^{∼−2}`) are at most `B_b`,
`20C₁₉c₁e^{112κ₁}B_b ⩽ η`, the transports of `𝐔^Y` along the short paths of `Y^{∼−1}` are bounded by `2`, and the
sites of `Y` lie in blocks of scales at least `n`.
* `VpairQ_fourth_concrete2`. -/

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

/-- **A cube of a constituent of `consK3top` is a cube of the step.** -/
theorem level_of_mem_consK3top {S : SeqDom} {n : ℕ} {m : Fin (n + 1)}
    {k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}}
    (h : (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ RetainedSmallField.consK3top S n) : m = Fin.last n := by
  obtain ⟨k', he⟩ := RetainedSmallField.mem_consK3top h
  exact (Sigma.mk.inj_iff.1 (Sum.inr.inj he)).1

section TopCubes

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

/-- **The scales on the cubes of the step** from those on `Y`. -/
theorem top_cube_scales (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hn : n < S.k) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (hjY : 1 ≤ n → ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ (centreYc S n mw hmw' hC Y) →
      n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x) :
    ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ RetainedSmallField.consK3top S n →
      RetainedSmallField.cube0 S m k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∀ x ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1),
        (m : ℕ) ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x := by
  intro m k hmk hk0 x hx
  have hm := level_of_mem_consK3top hmk
  subst hm
  have hYsub := tildeNeg_two_sub_walk S n mw hmw' hC hmn (centreYc S n mw hmw' hC Y)
  have h40 := RetainedSmallField.cube4_sub_cube0 S hn.le k.1
  exact hjY (RetainedSmallField.one_le_of_mem_consK3top hmk) x (hYsub (hk0 (h40 hx)))

omit [NeZero N] in
/-- **The transports on the cubes of the step** from those on `Y^{∼−1}`. -/
theorem top_cube_transports (hn : n < S.k) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (UY : Config N (SequenceAverages.N0 (TT)))
    (hAdY : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', (TT).ef b.site ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) ∧
        (TT).ef b.plus ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y)) →
      γ'.length ≤ (TT).L ^ n → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖) :
    ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ RetainedSmallField.consK3top S n →
      RetainedSmallField.cube0 S m k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1) ∧
        b.plus ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1)) →
      γ'.length ≤ (TT).L ^ (m : ℕ) → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖ := by
  intro m k hmk hk0 γ' hγ hlen Z
  have hm := level_of_mem_consK3top hmk
  subst hm
  have h40 := RetainedSmallField.cube4_sub_cube0 S hn.le k.1
  have h21 : RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) :=
    RetainedSmallField.cubeCompl_anti (TT)
      (RetainedSmallField.tildeIter_mono (TT) (piSide (S := TT) S.mM n) _ (show 1 ≤ 2 by norm_num))
  exact hAdY γ' (fun b hb => ⟨h21 (hk0 (h40 (hγ b hb).1)), h21 (hk0 (h40 (hγ b hb).2))⟩) (by simpa using hlen) Z

end TopCubes

/-- **The fourth term at the critical pairs of two charts, with the field bounds** (see the module documentation). -/
theorem VpairQ_fourth_concrete2 (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
    (rM g : ℝ) (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (hcO : ∀ c ∈ cset, c ∈ cO S n)
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κ₁) (hc₁₂ : 0 ≤ c₁₂)
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT
      KT c₁₂ C₁₉ a₃ a₅)
    (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (UY UY' : Config N (SequenceAverages.N0 (TT))) (Tr Tr' v : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hcrit : ∀ b : supportBondSet (TT) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)), UY' b.val.1 b.val.2 = (UY.gauge v) b.val.1 b.val.2)
    (hcur : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) μ x →
      current (aC (TT)) hG UY' μ x = Ad (v x) (current (aC (TT)) hG UY μ x))
    (hJ : ∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC) (hJ' : ∀ μ x, current (aC (TT)) hG UY' μ x ∈ G.lieC)
    (htr : ∀ x, Tr' x = v x * Tr x) (hgv : ∀ x, RetainedSmallField.GoodConst G (v x))
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      ⟨UY, 0, 0, (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY)⟩)
    (hadmY' : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      ⟨UY', 0, 0, (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY')⟩)
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (hrowG : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
      rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move (UY.gauge v) ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (RelativeAverage.AdF v (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY)))) (transA S n Tr' A)) =
      rowAd (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) v (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) (transA S n Tr A))))
    (hsm : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
      16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) (transA S n Tr A))) ≤ c₁₂)
    (hsmg : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move (UY.gauge v) ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (RelativeAverage.AdF v (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY)))) (transA S n Tr' A))) ≤ c₁₂)
    (hsm' : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY'))) (transA S n Tr' A))) ≤ c₁₂)
    (q₁ : Quad (TT) N) (K₁₂ K₃ : Finset (RetainedSmallField.ConsIdx S n)) (hK₃ : K₃ ⊆ RetainedSmallField.consK3 S n)
    (Kf₁ : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (A₁ : Form1 N (nn (hS S) S.mT S.k n))
    -- the old terms and the cubes of the step
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hM6 : 6 ≤ S.L ^ S.mM) (hRS : 27 ≤ S.R) (hΩ2 : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L) (hmM : 1 ≤ S.mM)
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    {α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁') (hsmc : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀) (C₁₇ : ℝ)
    (hC₁₇ : 0 ≤ C₁₇) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1)
    (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), RetainedSmallField.CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1)
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 α₀' α₁' (RetainedSmallField.baseSite S m k.1))
    (hgw : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', (gg m k).w q U A' = (cc m k).w q U)
    (hdec : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) α₀' α₁' q U A' →
      ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
        ∀ x ∈ RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1), (gg m k).w q U A' x = wr x * wc x ∧
          ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')))
    (hb : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U' A', RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) α₀' α₁' q U' A' →
        sp S.L S.k (m + 1) * RetainedSmallField.sup1On S (RetainedSmallField.cube4 S m k.1) ((gg m k).h q U' A') ≤
          C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        sp S.L S.k (m + 1) ^ 2 * RetainedSmallField.supGradOn S (RetainedSmallField.cube4 S m k.1) (fun _ _ => 1)
          ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        sp S.L S.k (m + 1) ^ 2 * RetainedSmallField.holderGradOn S (RetainedSmallField.cube4 S m k.1) (m + 1)
          (fun _ _ => 1) Q.βd ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        landauFieldNorm (S := RetainedSmallField.derivedSeq S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le (RetainedSmallField.cube0 S m k.1))
          (fun _ _ => 1) (fun _ => 1) ((gg m k).h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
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
    (hUY : UY = AverageHolo.moveC U₀ (aC S • F)) (hUY' : UY' = AverageHolo.moveC U₀' (aC S • F'))
    (hq : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ K₃ → (RetainedSmallField.cube0 S m k.1) ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) α₀' α₁' (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S m k.1) UY (current (aC S) hG UY)) (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) U₀) (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S m k.1) F))
    (hq' : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ K₃ → (RetainedSmallField.cube0 S m k.1) ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      RetainedSmallField.CubePairRep Q (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) α₀' α₁' (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S m k.1) UY' (current (aC S) hG UY')) (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) U₀') (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S m k.1) F'))
    (hder : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ K₃ → (RetainedSmallField.cube0 S m k.1) ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
        (∀ y : BPt (RetainedSmallField.derivedSeq S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le (RetainedSmallField.cube0 S m k.1)),
          g' (crd S 0 y.val.2) = 1) ∧
        ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
          RetainedSmallField.derivedMinimiser S hG Q.P Q.mc (m + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le Q.m₁_le (RetainedSmallField.cube0 S m k.1) U₀ UY μ x =
            (UY.gauge g') μ x)
    -- the old terms are regular terms, and the field bounds at the critical quadruple
    {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
    (T : ∀ j : ℕ, RetainedSmallField.RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T j).E)
    (η : ℝ) (hη : 0 < η) (hC1 : Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1)
    (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁)
    (hββ : β = Q.βd) (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ (TT).L) (h27T : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ0 : 0 ≤ β)
    (hN : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
    (hjm : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ K₃ →
      RetainedSmallField.cube0 S m k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∀ x ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1),
        (m : ℕ) ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
    (hAdK : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ K₃ →
      RetainedSmallField.cube0 S m k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1) ∧
        b.plus ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1)) →
      γ'.length ≤ (TT).L ^ (m : ℕ) → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb) (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    (hlayerR : ∀ (Z : Set (Tor (ellT (TT).L (TT).mT))) c,
      rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) (transA S n Tr A)) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    (hBbR : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), (Sum.inr ⟨m, k⟩ : RetainedSmallField.ConsIdx S n) ∈ K₃ →
      RetainedSmallField.cube0 S m k.1 ⊆ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∀ σ' : Finset (centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1))),
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)))
        (finT σ') ⊆ (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn
        (RetainedSmallField.cube0 S m k.1))) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) (transA S n Tr A)) c‖ ≤ Bb),
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY'))) K₁₂ K₃ (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY' U₀' F') Y A₁ (transA S n Tr' A) =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) K₁₂ K₃ (consCc S n mw hmw' hC hmn) Kf₁ (RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) Y A₁ (transA S n Tr A) := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hK⟩ := VpairQ_fourth_concrete G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, ?_⟩
  intro S n mw hmw' hC hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF Y UY UY' Tr Tr' v hcrit hcur hJ hJ' htr hgv hadmY hadmY' A hrowG hsm hsmg hsm' q₁ K₁₂ K₃ hK₃ Kf₁ A₁ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ α₀' α₁' hα₀' hα₁' hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ U₀' F F' hUY hUY' hq hq' hder α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hjm hAdK Bb hBb0 hηB hlayerR hBbR
  subst hββ
  refine hK S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hn hlev h3L hR8 hcO hκ hc₁₂ hPF Y UY UY' Tr Tr' v hcrit hcur hJ hJ' htr hgv hadmY hadmY' A hrowG hsm hsmg hsm' q₁ K₁₂ K₃ hK₃ Kf₁ A₁ Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM OD E βo cZ hα₀' hα₁' hsmc C₁₇ hC₁₇ h16 cc gg hgw hdec hb U₀ U₀' F F' hUY hUY' hq hq' hder hα₀ hα₁ hα₀a hα₁a T hET η hη hC1 hC2 fun m k hmk hk0 σ' s hYs hs => ?_
  have h1 := hsm _ σ' hYs
  have h2 := retainedTripleSetLayerNorm_nonneg (S := TT) (ZSigma hD S.mM n (centreYc S n mw hmw' hC
    (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1))) (finT σ')) (fun _ => 1) (fun _ => zero_le_one)
    (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)))
      (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) (transA S n Tr A)))
  have h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC
      (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1))) (finT σ')) (fun _ => 1)
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)))
        (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' (centreYc S n mw hmw' hC Y)) UY))) (transA S n Tr A))) ≤ c₁₂ := by
    have h4 := mul_nonneg (Real.exp_pos (112 * κ₁)).le h2
    linarith only [h1, h4]
  have h40 := RetainedSmallField.cube4_sub_cube0 S ((Nat.lt_succ_iff.1 m.2).trans hn.le) k.1
  have h21 : RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) :=
    RetainedSmallField.cubeCompl_anti (TT)
      (RetainedSmallField.tildeIter_mono (TT) (piSide (S := TT) S.mM n) _ (show 1 ≤ 2 by norm_num))
  exact crit_fieldBounds_lvl S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g hn Y hPF UY hJ hadmY
    (transA S n Tr A) hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN hN4 hBb0 hηB m k (fun x hx => h21 (hk0 (h40 hx)))
    (hjm m k hmk hk0) (hAdK m k hmk hk0) σ' hYs h𝔟s (hlayerR _) (hBbR m k hmk hk0 σ' hYs) s hs

end RetainedUnit
end CoreLean
