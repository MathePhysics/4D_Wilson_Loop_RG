module

public import CoreLean.LAIII22
public import CoreLean.LAIII36
public import CoreLean.LAIIFC6
public import CoreLean.LACritKBound
public import CoreLean.LAIVField

@[expose] public section

/-! # `prop:localised-action`(iii) at a pair: the constituents of the third kind

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "The constituents of the third kind", at the pair of (ii): the
quadruple is the critical quadruple `q^Y = (𝐔^Y, 0, 0, p)`, the cubes are the good cubes `□` of the step
(`consK3top`) with `Ĉ_□ ⊂ Y₀`, `Y₀^{∼2} = Y`, and their functions are `𝖪_□` at the critical pair (`critKf`).
For such a cube, `□₀ ⊂ Y^{∼−2}` (`cube0_sub_tildeNeg`) and `Y(Y₀ ∖ □̂₀) ⊂ Y₀ ⊂ Y^{∼−2}` (`ySigma_sub_cells`,
`centre_sub_tildeNeg_enl2`), so the quadruple is admissible on `Y(Y₀ ∖ □̂₀)`; the field of a lift has the bounds
`eq:cube-field` on `□^{∼4}` at the configuration of the restriction of the critical pair (`crit_fieldBounds`), the
transports of `𝐔^Y` being bounded by `2` on `Y^{∼−1}` (the configuration is not unitary, so `fieldBounds_decay` does not
apply); the data of the cube are those of `lem:layer-pair`(iv) (`critCubeData_of_gauge`), so `eq:constituent-cube`
(`critK_bound`) bounds `𝖪_□` by `F_cη` (`cubeFc`), and `𝖪_□` is holomorphic at the fields of the lifts
(`critKf_analyticAt_F3`). One term is then bounded by `consTQ_bound_loc` (at `σ = Y₀ ∖ □̂₀`, written as the set of the
lift `liftF σ₀ σ`, `finT_liftF`), and the sum by `third_part_le` (every cube is at the scale `n`, so the weight `ω`
of the scales below does not enter).
For `prop:localised-action`(iv) the statement records moreover, for every good cube and every term, the parameter
set, the admissibility, the bound of the rows, and, at the fields of the lifts, the holomorphy of `𝖪_□` with its
continuity in a parameter of the old terms (`ParamCont`) (`forall_field_of_fieldQ`).
* `cubeFc_nonneg`, `third_pair_le`. -/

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

/-- **`F_c ⩾ 0`**: the number of `eq:constituent-cube` is nonnegative term by term (`L^β > 1`, `L > 1`, `δ > 0`,
`κ > 2⁹(6 log 2 + 1)`). -/
theorem cubeFc_nonneg {C C₂₀ c₁₅ mα δ L LM β κ E₀ Bβ : ℝ} (pns : ℕ) (hC : 0 < C) (hC₂₀ : 0 < C₂₀) (hmα : 0 < mα)
    (hδ : 0 < δ) (hL1 : 1 < L) (hβ : 0 < β) (hLM : 0 ≤ LM) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) < κ) (hE₀ : 0 ≤ E₀)
    (hBβ : 0 ≤ Bβ) :
    0 ≤ RetainedSmallField.cubeFc C C₂₀ c₁₅ mα δ L LM β κ E₀ Bβ pns := by
  have hL0 : 0 < L := zero_lt_one.trans hL1
  have h1 : 0 ≤ 1 / (1 - (L ^ β)⁻¹) := by
    have : (L ^ β)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hL1 hβ)
    exact div_nonneg zero_le_one (by linarith only [this])
  have h2 : 0 ≤ 1 / (1 - L⁻¹) := by
    have : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
    exact div_nonneg zero_le_one (by linarith only [this])
  have ht : 0 ≤ RetainedSmallField.tailC := zero_le_one.trans RetainedSmallField.one_le_tailC
  have hsc : 0 ≤ RetainedSmallField.scaleW κ C C₂₀ mα δ L LM := by
    have hd : 0 < κ - 2 ^ 9 * (6 * Real.log 2 + 1) := by linarith only [hκ]
    unfold RetainedSmallField.scaleW
    generalize κ - 2 ^ 9 * (6 * Real.log 2 + 1) = d at hd ⊢
    generalize RetainedSmallField.tailC = tc at ht ⊢
    positivity
  unfold RetainedSmallField.cubeFc
  generalize RetainedSmallField.scaleW κ C C₂₀ mα δ L LM = sw at hsc ⊢
  generalize 1 / (1 - (L ^ β)⁻¹) = x₁ at h1 ⊢
  generalize 1 / (1 - L⁻¹) = x₂ at h2 ⊢
  generalize RetainedSmallField.tailC = tc at ht ⊢
  positivity

/-- **The constituents of the third kind at the critical pair** (see the module documentation). -/
theorem third_pair_le (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : RetainedSmallField.SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p)
    (hδp : 0 < δp) (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (c₀ a Cct C C₂₀ c₁₅ CM : ℝ) (pns : ℕ), 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < C ∧ 0 < C₂₀ ∧ 0 < c₁₅ ∧ 0 < CM ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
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
    (rM g : ℝ) (hn : n < S.k) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    {κ₁ B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ
      ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    -- the critical quadruple, admissible on `Y^{∼−2}`
    (UY : Config N (SequenceAverages.N0 (TT))) (hJ : ∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC)
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      ⟨UY, 0, 0, critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY⟩)
    (AT : Form1 N (nn (hS S) S.mT S.k n))
    -- the rows of the constraint field at the critical quadruple
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
      (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
      critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT c ∈ G.lieC)
    (h𝔟s : ∀ Cc σ : Finset (Tor (ellT (TT).L (TT).mT)),
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC Cc) (σ : Set (Tor (ellT (TT).L (TT).mT))) ⊆
        (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) σ) (rowsQ S n mw hmw' hC hG cset bset rM g
          (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
            (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
          AT)) ≤ c₁₂)
    (hlayer : ∀ (Z : Set (Tor (ellT (TT).L (TT).mT))) c,
      rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
        (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
        critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb η : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ Cc σ : Finset (Tor (ellT (TT).L (TT).mT)),
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC Cc) (σ : Set (Tor (ellT (TT).L (TT).mT))) ⊆
        (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) σ) (rowsQ S n mw hmw' hC hG cset bset rM g
        (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT) c‖
        ≤ Bb)
    (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    -- the setting of the walks
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L)
    (hN' : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
    (hjY : 1 ≤ n → ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ centreYc S n mw hmw' hC Y →
      n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
    (hAdY : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', (TT).ef b.site ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) ∧
        (TT).ef b.plus ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y)) →
      γ'.length ≤ (TT).L ^ n → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n) (hη0 : 0 < η)
    -- the pair setting and the cubes
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM' : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hββ : β = Q.βd)
    (hβb : β ≤ P₀.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hM6 : 6 ≤ S.L ^ S.mM) (hR27 : 27 ≤ S.R)
    (hΩ2 : S.Ω (n + 2) = ∅) (hL15 : 15 ≤ S.L)
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    {α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁') (hsm : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀) (C₁₇ : ℝ)
    (hC₁₇ : 0 ≤ C₁₇) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1)
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 α₀' α₁'
        (RetainedSmallField.baseSite S m k.1))
    (hgg : ∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
      RetainedSmallField.IsCubeGaugeOf Q n (Nat.succ_le_of_lt hn) k.1 C₁₇ (gg (Fin.last n) k))
    (U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
    (hUY : UY = AverageHolo.moveC U₀ (aC S • F))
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
    -- the reference coefficients and the geometry of the cubes (`KCube_bound`)
    (c₀c : ∀ (k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k})
      j (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q (RetainedSmallField.cube0 S n k.1) j hj)
    (c_u : ∀ j (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q univ j hj)
    (hCM_M : C ≤ (S.L : ℝ) ^ S.mM) (hδM : 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM)
    (hℓ : ∀ j ≤ n, 32 * (RetainedSmallField.ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (hsmall : ∀ j ≤ n, 3 * StepCubes.stepSide S n + sp S.L S.k j ≤ ellT S.L S.mT / 2)
    {α₀ α₁ E₀ κ Bβ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a) (hE₀ : 0 < E₀)
    (hBβp : 0 ≤ Bβ) (hκ9 : 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ)
    (hCM' : CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁)
    (T' : ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T' j).E)
    (βj ℓr : ℕ → ℝ)
    (hRef : ∀ j (hj : j ≤ S.k), Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q hj (c_u j hj) (T' j) (βj j) (ℓr j))
    (hℓr : ∀ j, 32 * (RetainedSmallField.ngR S n j * sp S.L S.k j) ≤ ℓr j) (hβw : ∀ j, βo j = (N : ℝ) * βj j)
    (hBβ : ∀ j, 1 ≤ j → j + OD.Nt ≤ n → |βo j| ≤ Bβ)
    -- the sizes of the fields against the radii
    (hC1 : Cct * (2 * η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1)
    (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁)
    (hC1' : C * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1)
    (hC2' : ∀ j, 1 ≤ j → j + OD.Nt ≤ n →
      C * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁)
    (hNt : (S.L : ℝ) ^ OD.Nt ≤ S.L / min α₀ α₁)
    -- the numbers of the sum
    {κe d : ℝ} (hκe : 0 ≤ κe) (hκκ : 5 ^ 4 * (κe + 1 + Real.log 2) ≤ κp - 1) (hd0 : 0 ≤ d) (hdY : d ≤ Y.card),
    (‖∑ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
          (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
        ∑ i ∈ (RetainedSmallField.consK3top S n).filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀),
          consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g
            (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
            (RetainedSmallField.critKf (S := S) hn Q OD E βo cZ gg UY U₀ F i) (Y₀ \ consCc S n mw hmw' hC hmn i) AT‖ ≤
      Real.exp (14 ^ 4 * κp) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 *
        (RetainedSmallField.cubeFc C C₂₀ c₁₅ (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) β κ E₀ Bβ pns * η)) *
        Real.exp (-(κe * d))) ∧
    -- the data of every term at `g`: the parameter set, the admissibility, the rows, the holomorphy, and the
    -- continuity of `𝖪_□` in a parameter of the old terms at the fields
    ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
        (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
      ∀ i ∈ (RetainedSmallField.consK3top S n).filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀),
        Y₀ \ consCc S n mw hmw' hC hmn i ⊆ centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) ∧
        WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
          (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
            ((Y₀ \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) :
              Set (Tor (ellT (TT).L (TT).mT))))
          (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
            (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) ∧
        Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
          (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y₀ \ consCc S n mw hmw' hC hmn i))
          (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
            ↑(Y₀ \ consCc S n mw hmw' hC hmn i)) (rowsQ S n mw hmw' hC hG cset bset rM g
            (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
            AT)) ≤ c₁₂ ∧
        ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g
          (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
            (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
          AT κ₁ (consCc S n mw hmw' hC hmn i) (RetainedSmallField.critKf (S := S) hn Q OD E βo cZ gg UY U₀ F i)
          (Y₀ \ consCc S n mw hmw' hC hmn i) ∧
        ∀ t : (Y₀ \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) → ℂ,
          (∀ c, ‖t c‖ < Real.exp κ₁) →
          RetainedSmallField.ParamCont (fun j => (T' j).dom) E₀ κ
            (fun E' β' H => RetainedSmallField.critKf (S := S) hn Q OD E' β' cZ gg UY U₀ F i H)
            ((paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
                (Y₀ \ consCc S n mw hmw' hC hmn i) ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam _ t)
                (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
                  (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
                  ↑(Y₀ \ consCc S n mw hmw' hC hmn i)) (rowsQ S n mw hmw' hC hG cset bset rM g
                  (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
                    (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
                  AT))).val -
              (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
                (Y₀ \ consCc S n mw hmw' hC hmn i) ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam _ t)
                (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
                  (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
                  ↑(Y₀ \ consCc S n mw hmw' hC hmn i)) 0)).val) := by
  obtain ⟨c₀₁, a₁, Cct, hc₀₁, ha₁, hCct, hAn⟩ := critKf_analyticAt_F3 hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀₂, a₂, C, C₂₀, c₁₅, CM, pns, hc₀₂, ha₂, hCpos, hC₂₀, hc₁₅, hCM, hKc⟩ :=
    RetainedSmallField.critK_bound G hG hGc hconn hN R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol β hβ0 hβ1
  refine ⟨min c₀₁ c₀₂, min a₁ a₂, Cct, C, C₂₀, c₁₅, CM, pns, lt_min hc₀₁ hc₀₂, lt_min ha₁ ha₂, hCct, hCpos, hC₂₀, hc₁₅,
    hCM, ?_⟩
  intro S n mw hmw' hC hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hn Y κ₁ B δ θ ccube cE γ RX
    c₁₂ C₁₉ hPF hc₁₂ κp hκ1 hκ₁ UY hJ hadmY AT h𝔟 h𝔟s hlayer Bb η hBb0 hBb hη hC₁₉ hL h27 hθ hr hc1 hL9 hN' hN4 hjY
    hAdY hRM hRMT hcO hbO hη0 Q hSL hSame hϱ hM' hββ hβb h10 hM6 hR27 hΩ2 hL15 OD E βo cZ α₀' α₁' hα₀' hα₁'
    hsm C₁₇ hC₁₇ h16 gg hgg U₀ F hUY hqd c₀c c_u hCM_M hδM hℓ hsmall α₀ α₁ E₀ κ Bβ hα₀ hα₁ hα₀a hα₁a hE₀ hBβp hκ9
    hCM' T' hET βj ℓr hRef hℓr hβw hBβ hC1 hC2 hC1' hC2' hNt κe d hκe hκκ hd0 hdY
  have hβ : 0 ≤ β := hβ0.le
  have hβP : Q.P.βb = P₀.βb := hSame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hβd : Q.βd ≤ Q.P.βb := by rw [← hββ, hβP]; exact hβb
  have hsm₁ : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀₁ := hsm.trans (min_le_left _ _)
  have hsm₂ : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀₂ := hsm.trans (min_le_right _ _)
  have hnk : n ≤ S.k := hn.le
  -- the critical quadruple has `𝔤^c`-valued entries and a zero second entry
  have hv : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
      (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY) :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ _ => (G.lieCSubmodule hG).zero_mem,
      fun _ => (G.lieCSubmodule hG).zero_mem, fun μ x => by
        change critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY μ x ∈ G.lieC
        unfold critP
        split_ifs
        · exact hJ μ x
        · exact (G.lieCSubmodule hG).zero_mem⟩
  -- the number `F_cη` of the cubes
  have hFc0 : 0 ≤ RetainedSmallField.cubeFc C C₂₀ c₁₅ (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) β κ E₀ Bβ pns :=
    by
    have hδ0 : 0 < P₀.δ := by
      by_contra hneg
      have hM0 : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by positivity
      have : P₀.δ / 4 * (S.L : ℝ) ^ S.mM ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (by norm_num)) hM0
      linarith only [this, hδM]
    exact cubeFc_nonneg pns hCpos hC₂₀ (lt_min hα₀ hα₁) hδ0 (by exact_mod_cast (show 1 < S.L by omega)) hβ0
      (by positivity) (by linarith only [hκ9]) hE₀.le hBβp
  refine ⟨?_, fun Y₀ hY₀ i hi => ?_⟩
  swap
  · -- the data of one term at `g`
    obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
    have hY₀L := Finset.mem_powerset.1 hpow
    have hCY := (Finset.mem_filter.1 hi).2
    have hσ0 := sdiff_sub_centreSigma0 S n mw hmw' hC hmn hY₀L (consCc_lat S n mw hmw' hC hmn i)
    have hY₀Y : centreYc S n mw hmw' hC Y₀ ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) := by
      have h := centre_sub_tildeNeg_enl2 S n mw hmw' hC hmn Y₀ hY₀L
      rw [henl] at h
      exact h
    have hYs : YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
        ((Y₀ \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
        (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) :=
      (GridMaps.ySigma_sub_cells (T := TT) S.mM n hCY Finset.sdiff_subset).trans (Set.preimage_mono hY₀Y)
    have hadm := hadmY.mono hYs
    rw [← critQuad_move] at hadm
    have hu : ∀ X : Form1 N (SequenceAverages.N0 (TT)), formP (S := TT) Set.univ X = X := fun X =>
      funext fun _ => funext fun _ => if_pos (Set.mem_univ _)
    have hAn' := fun p hp => hAn S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hn Y hPF UY hJ hadmY AT
      hC₁₉ hL h27 hθ hr hc1 hL9 hβ hN' hN4 hjY hAdY hRM hRMT hcO hbO hη0 hBb0 hη Q hSL hSame hϱ hM' hβd h10 hM6 hR27 hΩ2
      hL15 hββ OD E βo cZ hα₀' hα₁' hsm₁ C₁₇ hC₁₇ h16 gg hgg U₀ F hUY hqd hα₀ hα₁ (hα₀a.trans (min_le_left _ _))
      (hα₁a.trans (min_le_left _ _)) T' hET hC1 hC2 Y₀ hY₀ i hi _ rfl
      (by rw [GridMaps.finT_liftF (T := TT) hσ0]; exact h𝔟s _ _ hYs)
      (by rw [GridMaps.finT_liftF (T := TT) hσ0]; exact hBb _ _ hYs) p hp
    have hFQ := fun Pr : Form1 N (SequenceAverages.N0 (TT)) → Prop => forall_field_of_fieldQ S n mw hmw' hC hD ωH KH
      ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g
      (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
        (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
      AT κ₁ (consCc S n mw hmw' hC hmn i) Pr hσ0
    refine ⟨hσ0, hadm, h𝔟s _ _ hYs, ⟨Set.univ, fun X => by rw [hu], fun t ht => ?_⟩,
      hFQ (fun H => RetainedSmallField.ParamCont (fun j => (T' j).dom) E₀ κ
        (fun E' β' H' => RetainedSmallField.critKf (S := S) hn Q OD E' β' cZ gg UY U₀ F i H') H)
        (fun p hp => (hAn' p hp).2)⟩
    rw [hu, hu]
    exact hFQ (fun H => AnalyticAt ℂ (RetainedSmallField.critKf (S := S) hn Q OD E βo cZ gg UY U₀ F i) H)
      (fun p hp => (hAn' p hp).1) t ht
  refine third_part_le S n mw hmw' hC hmn hnk Y (RetainedSmallField.consK3top S n)
    (Finset.filter_subset _ _) (fun i σ => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
      (consCc S n mw hmw' hC hmn i) cset bset rM g
      (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
        (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
      (RetainedSmallField.critKf (S := S) hn Q OD E βo cZ gg UY U₀ F i) σ AT) hκe hκ1 hκκ (mul_nonneg hFc0 hη0.le) le_rfl (by rw [mul_zero]; norm_num) hd0 hdY
    (fun _ => RetainedSmallField.cubeFc C C₂₀ c₁₅ (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) β κ E₀ Bβ pns * η)
    (fun _ _ => mul_nonneg hFc0 hη0.le) ?_ ?_
  swap
  · -- every cube is at the scale `n`
    intro m k hk
    obtain ⟨k', hk'⟩ := RetainedSmallField.mem_consK3top hk
    simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at hk'
    obtain ⟨rfl, -⟩ := hk'
    rw [Fin.val_last, Nat.sub_self, Nat.zero_sub, pow_zero, mul_one]
  intro Y₀ hY₀ i hi hCY
  have hn1 := RetainedSmallField.one_le_of_mem_consK3top hi
  obtain ⟨k, rfl⟩ := RetainedSmallField.mem_consK3top hi
  have hcc : consCc S n mw hmw' hC hmn (Sum.inr ⟨Fin.last n, k⟩) =
      hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1) := rfl
  have hσ0 := sdiff_sub_centreSigma0 S n mw hmw' hC hmn (Finset.mem_powerset.1 (Finset.mem_filter.1 hY₀).1)
    (consCc_lat S n mw hmw' hC hmn (Sum.inr ⟨Fin.last n, k⟩))
  have hk3 : Sum.inr ⟨Fin.last n, k⟩ ∈ GridMaps.WGrid.F3 S n mw hmw' hC hmn Y₀ := Finset.mem_filter.2 ⟨hi, hCY⟩
  rw [hcc] at hCY hσ0 ⊢
  obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
  have hY₀L := Finset.mem_powerset.1 hpow
  -- `□₀ ⊂ Y^{∼−2}` and `Y(σ) ⊂ Y₀ ⊂ Y^{∼−2}` for `σ ⊂ Y₀`
  have hk0 : RetainedSmallField.cube0 S n k.1 ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) := by
    have h := cube0_sub_tildeNeg S n mw hmw' hC hmn hnk k.1 Y₀ hY₀L hCY
    rw [henl] at h
    exact h
  have hY₀Y : centreYc S n mw hmw' hC Y₀ ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) := by
    have h := centre_sub_tildeNeg_enl2 S n mw hmw' hC hmn Y₀ hY₀L
    rw [henl] at h
    exact h
  have hYs : ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ Y₀ →
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)))
        σ ⊆ (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) :=
    fun σ hσ => (GridMaps.ySigma_sub_cells (T := TT) S.mM n hCY hσ).trans (Set.preimage_mono hY₀Y)
  -- the data of the cube
  obtain ⟨hq, hder⟩ := hqd k hk0
  have hCD := critCubeData_of_gauge Q (Fin.last n) (Nat.succ_le_of_lt hn) k C₁₇ (gg (Fin.last n) k) (hgg k) U₀ UY F
    hq hder
  -- `σ = Y₀ ∖ □̂₀` is the set of its lift
  rw [← GridMaps.finT_liftF (T := TT) hσ0]
  have hσ'Y : finT (liftF (centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn
      (RetainedSmallField.cube0 S n k.1))) (Y₀ \ hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1))) ⊆
      Y₀ := (GridMaps.finT_liftF_sub (T := TT)).trans Finset.sdiff_subset
  have hσ'0 : finT (liftF (centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn
      (RetainedSmallField.cube0 S n k.1))) (Y₀ \ hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1))) ⊆
      centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)) := by
    rw [GridMaps.finT_liftF (T := TT) hσ0]; exact hσ0
  generalize hσ'd : liftF (centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn
      (RetainedSmallField.cube0 S n k.1))) (Y₀ \ hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)) = σ'
    at hσ'Y hσ'0 ⊢
  have hadm := hadmY.mono (hYs _ hσ'Y)
  rw [← critQuad_move] at hadm
  have hu : ∀ X : Form1 N (SequenceAverages.N0 (TT)), formP (S := TT) Set.univ X = X := fun X =>
    funext fun _ => funext fun _ => if_pos (Set.mem_univ _)
  refine consTQ_bound_loc S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn _ cset bset rM g UY _
    (RetainedSmallField.critKf (S := S) hn Q OD E βo cZ gg UY U₀ F (Sum.inr ⟨Fin.last n, k⟩)) AT (hPF _) hc₁₂ hκ1 hκ₁ hv
    (fun _ _ _ => by simp) h𝔟 (finT σ') hσ'0 hadm (h𝔟s _ _ (hYs _ hσ'Y)) Set.univ
    (fun X => by rw [hu]) (fun t ht => ?_) (fun t ht => ?_)
  · -- holomorphy at the fields of the lift (`critKf_analyticAt_F3`)
    have h := (hAn S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hn Y hPF UY hJ hadmY AT hC₁₉ hL h27
      hθ hr hc1 hL9 hβ hN' hN4 hjY hAdY hRM hRMT hcO hbO hη0 hBb0 hη Q hSL hSame hϱ hM' hβd h10 hM6 hR27 hΩ2 hL15
      hββ OD E βo cZ hα₀' hα₁' hsm₁ C₁₇ hC₁₇ h16 gg hgg U₀ F hUY hqd hα₀ hα₁ (hα₀a.trans (min_le_left _ _))
      (hα₁a.trans (min_le_left _ _)) T' hET hC1 hC2 Y₀ hY₀ _ hk3 _ hcc (by rw [hσ'd]; exact h𝔟s _ _ (hYs _ hσ'Y))
      (by rw [hσ'd]; exact hBb _ _ (hYs _ hσ'Y)) (liftExt σ' t)
      (norm_liftExt_lt σ' (Real.exp_pos _) ht)).1
    rw [hσ'd] at h
    unfold fieldQ at h
    rw [restrLift_liftExt] at h
    rw [hu, hu]
    exact h
  · -- the bound `eq:constituent-cube` at the fields of the lift (`crit_fieldBounds`, `critK_bound`)
    have ht' : ∀ c, ‖t c‖ < Real.exp κ₁ := fun c => (ht c).trans (Real.exp_lt_exp.2 hκ₁)
    obtain ⟨hl, hFB⟩ := crit_fieldBounds S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g hn Y hPF UY
      hJ hadmY AT hC₁₉ hL h27 hθ hr hc1 hL9 hβ hN' hN4 (hjY hn1) hAdY hBb0 hη k hk0 σ' (hYs _ hσ'Y) (h𝔟s _ _ (hYs _ hσ'Y)) (hlayer _)
      (hBb _ _ (hYs _ hσ'Y)) (liftExt σ' t) (norm_liftExt_lt σ' (Real.exp_pos _) ht')
    unfold fieldQ at hl hFB
    rw [restrLift_liftExt] at hl hFB
    rw [hββ] at hFB
    refine le_of_le_of_eq (hKc S Q hSL hSame hϱ hM' h10 hββ.symm hβb hM6 hn hR27 hΩ2 hL15 OD (Fin.last n)
      (Nat.succ_le_of_lt hn) hn1 k C₁₇ hα₀' hα₁' hC₁₇ hsm₂ h16 (gg (Fin.last n) k) (hgg k) U₀ UY F hUY hCD _ η hη0 hl
      hFB E βo cZ (c₀c k) c_u hCM_M hδM hℓ hsmall hα₀ hα₁ (hα₀a.trans (min_le_right _ _))
      (hα₁a.trans (min_le_right _ _)) hE₀ hBβp hκ9 hCM' T' hET βj ℓr hRef hℓr hβw hBβ hC1' hC2' hNt) ?_
    unfold RetainedSmallField.cubeFc
    ring

end RetainedUnit
end CoreLean
