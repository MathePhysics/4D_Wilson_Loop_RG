module

public import CoreLean.LAIII32
public import CoreLean.LAIII40
public import CoreLean.LAIII42
public import CoreLean.LAIII43
public import CoreLean.LAIII41
public import CoreLean.LAIII44
public import CoreLean.LAIII45

@[expose] public section

/-! # `prop:localised-action`(iii) at a pair: the constituent part of the potential

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds" and "the constituents
of the third kind", at the restrictions of (ii): the constituent part of `𝐕(Y; q, A)` at a representative
`q₁ = (𝐔, J)` of the space of `Z ⊃ Y` (`repQuad`, `= Quad.move U (A', K, ψ, p″)` with the real part `U` and the form
`A'`, `repQuad_eq_move`) and at the critical quadruple `q^Y` of `Y`.

`VconsQ_pair`: with constants uniform in the setting, for the constituents `K₁₂ ⊂ consK12` and the good cubes of the
step, `|𝐕_c(Y; q, A)| ⩽ (C₁F_d + C₂F_a + C₃F_c)η₁e^{−(4/5)κd_n(Y)}` (`VconsPair_le`), for every size
`η₁ ⩾ 2·20C₁₉c₁e^{112κ₁}B_𝔟` of the data at `q₁` and `η₁ ⩾ 20C₁₉c₁e^{112κ₁}B'_𝔟` of the data at `q^Y`:
* the terms treated directly (`first_kind_pair_le`): `q₁` is admissible on `Y`, so on every `Y(Ĉ, Y ∖ Ĉ)` with
  `Ĉ ⊂ Y` (`ySigma_sub_cells`); for a term `(j, X, z)` with `X̂ ⊂ Y`, `X ⊂ Z`, the restriction of the representative
  to `X` is a representative of the space of `X` at the scale `j` (`direct_terms_iii_rep`), which bounds the form `A'`
  and the transports of `U` on `X` (`pairRep_form_bounds`, `moved_hol_le_two`); `eq:constituent-direct` is
  `triple_bound_pair` (`F_d`), and the holomorphy of `𝖪_𝔠` at the fields of the lifts is `consKfP_analyticAt_F12`
  (`consGoodAt_of_fieldQ`), the functions of the constituents which are not live vanishing (`consKfP_eq_zero`);
* the action terms (`second_quad_le`): `eq:constituent-action` is `pair_bound_pair` (`F_a`), at the configuration of
  `q₁` (`pairConfig`), the sites of `X'` lying in `Z` since `X̂' ⊂ Y`; `𝖪_𝔠` is entire (`KAction_analyticAt`);
* the good cubes (`third_pair_le`, `F_c`), with `d_n(Y) ⩽ #(Y)` (`PairTerms.linearSize_le_card`).
For `prop:localised-action`(iv) the statement records moreover, for every constituent and every term, the hypotheses
of the term (`ConsGoodAt`) and the continuity of `𝖪_𝔠` at the fields in a parameter of the old terms (`ParamCont`).
* `VconsQ_pair`. -/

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

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The constituent part of the potential at a pair** (see the module documentation). -/
theorem VconsQ_pair (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : RetainedSmallField.SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p)
    (hδp : 0 < δp) (hCt : 0 < Ct) (hCs : 1 ≤ Cs)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (βh : ℝ) (hβ0 : 0 < βh) (hβ1 : βh ≤ 1) :
    ∃ (a₆ c₁₅ cζ a₆' c₁₅' cζ' c₀ a Cct C C₂₀ c₁₅'' CM : ℝ) (pns : ℕ),
      0 < a₆ ∧ 0 < c₁₅ ∧ 0 < cζ ∧ 0 < a₆' ∧ 0 < c₁₅' ∧ 0 < cζ' ∧ 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < C ∧ 0 < C₂₀ ∧
      0 < c₁₅'' ∧ 0 < CM ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    -- the walk sequence and the families of `prop:parameter-field`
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
    (rM g : ℝ) (hj : n < S.k) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    {κ₁ B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ},
    (∀ Yc, PFConclusions hG S.mM n Yc κ₁ βh B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅) →
    0 ≤ c₁₂ → ∀ {κp : ℝ}, 1 ≤ κp → κp < κ₁ →
    -- the setting of the walks and of the step
    0 ≤ C₁₉ → 2 ≤ (TT).L → 27 ≤ (TT).R → 0 < θ →
    (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) →
    0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2) → 9 ≤ (TT).L →
    4 * (TT).L ^ n < SequenceAverages.N0 (TT) → 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT) →
    4 * (S.L ^ n + 2) < SequenceAverages.N0 S →
    2 * S.L ≤ S.R * S.L ^ S.mM → (TT).L ≤ (TT).R * (TT).L ^ (TT).mM →
    (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
    27 ≤ S.R → S.Ω (n + 2) = ∅ → 15 ≤ S.L → S.L ^ 2 ≤ S.L ^ S.mM → S.L ^ 3 ≤ S.L ^ S.mM →
    10 * S.L ^ S.mM < S.L ^ S.mT → 6 ≤ S.L ^ S.mM →
    -- the pair setting and the old terms
    ∀ (Q : RetainedSmallField.PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → βh = Q.βd → βh ≤ P₀.βb →
    ∀ (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
      (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
        RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → α₀ ≤ a₆' → α₁ ≤ a₆' → α₀ ≤ a → α₁ ≤ a → 0 < E₀ →
      α₁ / 2 ≤ 1 / 88 →
    ∀ (T' : ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T' j).E) →
    ∀ {Bβ : ℝ}, 0 ≤ Bβ → (∀ j, 1 ≤ j → j ≤ n → |βo j| ≤ Bβ) →
    -- the representative `q₁` of the space of `Z ⊃ Y`
    ∀ {Zq : Set (Tor (ellT S.L S.mT))},
      RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) (n + 1)) Zq →
      centreYc S n mw hmw' hC Y ⊆ Zq →
    ∀ (q : RetainedSmallField.PairOn (N := N) S Zq) (Ux : SupportedConfig S (RetainedSmallField.fineSet S Zq) N)
      (A' : RetainedSmallField.XBonds S Zq → Mat) (K : Form2 N (SequenceAverages.N0 S))
      (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) {α₀' α₁' : ℝ},
      0 ≤ α₀' → 0 ≤ α₁' → 6 * α₀' ≤ S.L * α₀ → 2 * α₁' ≤ S.L * α₁ → α₁' ≤ 1 / 88 →
      Real.sqrt N * α₀' ≤ 1 / 512 →
      RetainedSmallField.PairSpaceRep Q (n + 1) Zq α₀' α₁' α₀' q Ux A' →
      -- the restrictions to the domains of the terms treated directly are arguments
      (∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
        (RetainedSmallField.restrictPairTo S Zq X q, RetainedSmallField.restrictRealTo S Zq X Ux) ∈ (T' j).dom.arg X) →
      LieCQuad G (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p) →
      (∀ μ ν x, K μ ν x = -K ν μ x) →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
        ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) (repQuad S n mw hmw' hC q Ux K ψ p) →
    -- the data at `q₁`
    ∀ (A : Form1 N (nn (hS S) S.mT S.k n)) {Bb₁ : ℝ}, 0 ≤ Bb₁ →
      (∀ Cc σ : Finset (Tor (ellT (TT).L (TT).mT)),
        YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC Cc) (σ : Set (Tor (ellT (TT).L (TT).mT))) ⊆
          (TT).ef ⁻¹' centreYc S n mw hmw' hC Y →
        Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) σ)
          (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) σ)
            (rowsQ S n mw hmw' hC hG cset bset rM g (repQuad S n mw hmw' hC q Ux K ψ p) A)) ≤ c₁₂) →
      (∀ Cc σ : Finset (Tor (ellT (TT).L (TT).mT)),
        YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC Cc) (σ : Set (Tor (ellT (TT).L (TT).mT))) ⊆
          (TT).ef ⁻¹' centreYc S n mw hmw' hC Y →
        ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (repQuad S n mw hmw' hC q Ux K ψ p) A) c‖ ≤ Bb₁) →
    -- the critical quadruple `q^Y`, admissible on `Y^{∼−2}`, and its data
    ∀ (UY : Config N (SequenceAverages.N0 (TT))), (∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC) →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
        ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
        ⟨UY, 0, 0, critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY⟩ →
    ∀ (AT : Form1 N (nn (hS S) S.mT S.k n)) {BbY : ℝ}, 0 ≤ BbY →
      (∀ Cc σ : Finset (Tor (ellT (TT).L (TT).mT)),
        YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC Cc) (σ : Set (Tor (ellT (TT).L (TT).mT))) ⊆
          (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
        Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) σ)
          (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) σ) (rowsQ S n mw hmw' hC hG cset bset rM g
            (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
            AT)) ≤ c₁₂) →
      (∀ Cc σ : Finset (Tor (ellT (TT).L (TT).mT)),
        YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC Cc) (σ : Set (Tor (ellT (TT).L (TT).mT))) ⊆
          (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
        ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) σ) (rowsQ S n mw hmw' hC hG cset bset
          rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
            (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
          AT) c‖ ≤ BbY) →
      (1 ≤ n → ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ centreYc S n mw hmw' hC Y →
        n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x) →
      (∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
        (∀ b ∈ γ', (TT).ef b.site ∈
            RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) ∧
          (TT).ef b.plus ∈
            RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y)) →
        γ'.length ≤ (TT).L ^ n → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖) →
    -- the cubes of the step at `q^Y` (`lem:layer-pair`(iv)) and the reference coefficients
    ∀ {αg₀ αg₁ : ℝ}, 0 ≤ αg₀ → 0 ≤ αg₁ → (S.L : ℝ) ^ S.mM * (αg₀ + αg₁) ≤ c₀ → ∀ (C₁₇ : ℝ), 0 ≤ C₁₇ →
      16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αg₀ + αg₁))) ≤ 1 →
    ∀ (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
        RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αg₀ αg₁
          (RetainedSmallField.baseSite S m k.1)),
      (∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
        RetainedSmallField.IsCubeGaugeOf Q n (Nat.succ_le_of_lt hj) k.1 C₁₇ (gg (Fin.last n) k)) →
    ∀ (U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S)),
      UY = AverageHolo.moveC U₀ (aC S • F) →
      (∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
        RetainedSmallField.cube0 S n k.1 ⊆
          RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
        RetainedSmallField.CubePairRep Q (n + 1) (Nat.succ_le_of_lt hj) (RetainedSmallField.cube0 S n k.1) αg₀ αg₁
            (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S n k.1) UY (current (aC S) hG UY))
            (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1)) U₀)
            (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S n k.1) F) ∧
          ∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ y : BPt (RetainedSmallField.derivedSeq S hG Q.P Q.mc (n + 1) (Nat.succ_le_of_lt hj) Q.mc_le
                (RetainedSmallField.cube0 S n k.1)), g' (crd S 0 y.val.2) = 1) ∧
            ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1)) μ →
              RetainedSmallField.derivedMinimiser S hG Q.P Q.mc (n + 1) (Nat.succ_le_of_lt hj) Q.mc_le Q.m₁_le
                (RetainedSmallField.cube0 S n k.1) U₀ UY μ x = (UY.gauge g') μ x) →
    ∀ (c₀c : ∀ (k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k})
        j (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q (RetainedSmallField.cube0 S n k.1) j hj)
      (c_u : ∀ j (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q Set.univ j hj),
      C ≤ (S.L : ℝ) ^ S.mM → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      (∀ j ≤ n, 32 * (RetainedSmallField.ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) →
      (∀ j ≤ n, 3 * StepCubes.stepSide S n + sp S.L S.k j ≤ ellT S.L S.mT / 2) →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (βj ℓr : ℕ → ℝ),
      (∀ j (hj : j ≤ S.k), Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q hj (c_u j hj) (T' j) (βj j) (ℓr j)) →
      (∀ j, 32 * (RetainedSmallField.ngR S n j * sp S.L S.k j) ≤ ℓr j) → (∀ j, βo j = (N : ℝ) * βj j) →
    -- the size `η₁` of the fields
    ∀ {η₁ : ℝ}, 2 * (20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb₁) ≤ η₁ →
      20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * BbY ≤ η₁ → 0 < η₁ →
      η₁ < c₁₅ * min α₀ α₁ / 3 → η₁ < c₁₅' * min α₀ α₁ / 3 →
      (2 + cζ') * ((S.L : ℝ) ^ 2 * η₁) ≤ 1 / 512 →
      Cct * (2 * η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αg₀) ≤ 1 →
      1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
      C * (η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αg₀) ≤ 1 →
      (∀ j, 1 ≤ j → j + OD.Nt ≤ n →
        C * (sp S.L S.k j / sp S.L S.k n) * (η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αg₀) ≤ min α₀ α₁) →
      (S.L : ℝ) ^ OD.Nt ≤ S.L / min α₀ α₁ →
    -- the numbers of the sums
      15 * κ + 1 ≤ κp - 1 → 2 + 2 ^ 8 ≤ κ / 20 → 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ / 10 →
      5 ^ 4 * (κ + 1 + Real.log 2) ≤ κp - 1 →
      (S.L : ℝ) ^ 4 * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ≤ 1 / 2 →
    -- the domain and the constituents of the first two kinds
    Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset → Y.Nonempty →
      RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y) →
    ∀ K₁₂ : Finset (RetainedSmallField.ConsIdx S n),
      K₁₂ ⊆ RetainedSmallField.consK12 OD (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset →
    (‖Vcons (lat_piSide_finite (S := TT) hmn).toFinset K₁₂ (RetainedSmallField.consK3top S n)
        (consCc S n mw hmw' hC hmn) (enl2Cells S n mw hmw' hC hmn)
        (fun i σ => if i ∈ K₁₂ then
            consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g
              (repQuad S n mw hmw' hC q Ux K ψ p)
              (RetainedSmallField.consKfP (S := S) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q)
                (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1) i) σ A
          else consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g
              (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
                (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
              (RetainedSmallField.critKf (S := S) hj Q OD E βo cZ gg UY U₀ F i) σ AT) Y‖ ≤
      (((2 * (2 * S.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ) * (3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * η₁) *
          ((S.L ^ S.mM + 1) ^ 4 : ℕ) * (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom *
          (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) +
        ((4 ^ 4 * (2 * (S.L ^ 3 + 3) ^ 4 + 1) : ℕ) : ℝ) *
          (Bβ * (28800 * Real.sqrt N * (2 + cζ') * (α₀' + (2 + cζ') * ((S.L : ℝ) ^ 2 * η₁)) * (S.L : ℝ) ^ 2) * η₁) *
          Real.exp (256 * κp) *
          (16 * (S.L : ℝ) ^ (4 * S.mM) * ((OD.Nt + 3 + 2 : ℕ) * (S.L : ℝ) ^ (4 * (OD.Nt + 3)))) +
        Real.exp (14 ^ 4 * κp) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 *
          (RetainedSmallField.cubeFc C C₂₀ c₁₅'' (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) βh κ E₀ Bβ pns *
            η₁))) *
        Real.exp (-(4 / 5 * κ * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y)))) ∧
    -- the data of every term at `g`: the parameter set, the admissibility, the rows, the holomorphy, and the
    -- continuity of the functions in a parameter of the old terms at the fields (at a real pair for `K₁₂`)
    (∀ i ∈ K₁₂.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y),
        Y \ (consCc S n mw hmw' hC hmn i) ⊆ centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) ∧
        WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
          (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ((Y \ (consCc S n mw hmw' hC hmn i) : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
          (repQuad S n mw hmw' hC q Ux K ψ p) ∧
        Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
          (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y \ (consCc S n mw hmw' hC hmn i))) (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y \ (consCc S n mw hmw' hC hmn i)))
            (rowsQ S n mw hmw' hC hG cset bset rM g (repQuad S n mw hmw' hC q Ux K ψ p) A)) ≤ c₁₂ ∧
        ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (repQuad S n mw hmw' hC q Ux K ψ p) A κ₁ (consCc S n mw hmw' hC hmn i)
          (RetainedSmallField.consKfP (S := S) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q)
            (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1) i) (Y \ (consCc S n mw hmw' hC hmn i)) ∧
        (∀ t : (Y \ (consCc S n mw hmw' hC hmn i) : Finset (Tor (ellT (TT).L (TT).mT))) → ℂ, (∀ c, ‖t c‖ < Real.exp κ₁) →
          RetainedSmallField.RealCont q (fun j => (T' j).dom) E₀ κ (fun E' β' H => RetainedSmallField.consKfP (S := S) hG Q OD E' β' cZ
              (fun X => RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0)
              (fun _ _ _ => 1) i H)
            ((paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (Y \ (consCc S n mw hmw' hC hmn i)) ωH KH ω0 K0 ωT KT a₃ a₅
                (extendParam _ t) (repQuad S n mw hmw' hC q Ux K ψ p)
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y \ (consCc S n mw hmw' hC hmn i)))
                  (rowsQ S n mw hmw' hC hG cset bset rM g (repQuad S n mw hmw' hC q Ux K ψ p) A))).val -
              (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (Y \ (consCc S n mw hmw' hC hmn i)) ωH KH ω0 K0 ωT KT a₃ a₅
                (extendParam _ t) (repQuad S n mw hmw' hC q Ux K ψ p)
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y \ (consCc S n mw hmw' hC hmn i))) 0)).val))) ∧
    ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
        (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
      ∀ i ∈ (RetainedSmallField.consK3top S n).filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀),
        Y₀ \ (consCc S n mw hmw' hC hmn i) ⊆ centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) ∧
        WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
          (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ((Y₀ \ (consCc S n mw hmw' hC hmn i) : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
          (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) ∧
        Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
          (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y₀ \ (consCc S n mw hmw' hC hmn i))) (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y₀ \ (consCc S n mw hmw' hC hmn i)))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT)) ≤ c₁₂ ∧
        ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT κ₁ (consCc S n mw hmw' hC hmn i)
          (RetainedSmallField.critKf (S := S) hj Q OD E βo cZ gg UY U₀ F i) (Y₀ \ (consCc S n mw hmw' hC hmn i)) ∧
        (∀ t : (Y₀ \ (consCc S n mw hmw' hC hmn i) : Finset (Tor (ellT (TT).L (TT).mT))) → ℂ, (∀ c, ‖t c‖ < Real.exp κ₁) →
          RetainedSmallField.ParamCont (fun j => (T' j).dom) E₀ κ (fun E' β' H => RetainedSmallField.critKf (S := S) hj Q OD E' β' cZ gg UY U₀ F i H)
            ((paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (Y₀ \ (consCc S n mw hmw' hC hmn i)) ωH KH ω0 K0 ωT KT a₃ a₅
                (extendParam _ t) (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y₀ \ (consCc S n mw hmw' hC hmn i)))
                  (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT))).val -
              (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (Y₀ \ (consCc S n mw hmw' hC hmn i)) ωH KH ω0 K0 ωT KT a₃ a₅
                (extendParam _ t) (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y₀ \ (consCc S n mw hmw' hC hmn i))) 0)).val)) := by
  obtain ⟨a₆, c₁₅, cζ, ha₆, hc₁₅, hcζ, hTB⟩ := RetainedSmallField.triple_bound_pair G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆', c₁₅', ha₆', hc₁₅', hF12⟩ := consKfP_analyticAt_F12 hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cζ', hcζ', hPB⟩ := RetainedSmallField.pair_bound_pair (N := N) hG
  obtain ⟨c₀, a, Cct, C, C₂₀, c₁₅'', CM, pns, hc₀, ha, hCct, hC0, hC₂₀, hc₁₅'', hCM, h3⟩ :=
    third_pair_le hG hGc hconn hN R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol βh hβ0 hβ1
  refine ⟨a₆, c₁₅, cζ, a₆', c₁₅', cζ', c₀, a, Cct, C, C₂₀, c₁₅'', CM, pns, ha₆, hc₁₅, hcζ, ha₆', hc₁₅', hcζ', hc₀,
    ha, hCct, hC0, hC₂₀, hc₁₅'', hCM, ?_⟩
  intro S n mw hmw' hC hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hj Y κ₁ B δ θ ccube cE γ RX
    c₁₂ C₁₉ hPF hc₁₂ κp hκ1 hκ₁ hC₁₉ hL h27 hθ hr hc1 hL9 hN' hN4T hN4 hRM hRMT hcO hbO hRS hΩ hL15 hML hML3 h10 hM6
    Q hSL hSame hϱ hM' hββ hβb OD E βo cZ α₀ α₁ E₀ κ hα₀ hα₁ hα₀₆ hα₁₆ hα₀₆' hα₁₆' hα₀a hα₁a hE₀ hα₁88 T' hET
    Bβ hBβ0 hBβ Zq hZq hYZ q Ux A' K ψ p α₀' α₁' hα₀' hα₁' h6 h2 h88 hsα hrep harg hv hskew hadm A Bb₁ hBb₁0 h𝔟s hBb
    UY hJ hadmY AT BbY hBbY0 h𝔟sY hBbY hjY hAdY αg₀ αg₁ hαg₀ hαg₁ hsm C₁₇ hC₁₇ h16 gg hgg U₀ F hUY hqd c₀c c_u
    hCM_M hδM hℓ hsmall hκ9 hCM' βj ℓr hRef hℓr hβw η₁ hη₁ hη₁Y hη₁0 hη₁c hη₁c' hsh hC1 hC2 hC1' hC2' hNt hκp hκ20
    hκd hκκ hLω hYL hYne hYd K₁₂ hK
  have hn : n + 1 ≤ S.k := Nat.succ_le_of_lt hj
  have hβd0 : 0 ≤ Q.βd := hββ ▸ hβ0.le
  have hκ0 : 0 < κ := by
    have : (0 : ℝ) ≤ 2 ^ 9 * (6 * Real.log 2 + 1) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      positivity
    linarith only [this, hκ9]
  have hT : ∀ τ ∈ (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset, τ.Mem OD :=
    fun τ hτ => (Set.Finite.mem_toFinset _).1 hτ
  have hT' : ∀ τ, τ ∈ (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset ↔ τ.Mem OD :=
    fun τ => Set.Finite.mem_toFinset _
  -- the numbers `ω^p`
  set ω := Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) with hωd
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ 1 / 2 * (θ / 2) * (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by positivity
    linarith only [this]
  have hωp : ∀ p : ℕ, 0 < ω ^ p ∧ ω ^ p ≤ 1 := fun p => ⟨pow_pos hω0 p, pow_le_one₀ hω0.le hω1⟩
  -- the quadruple `q₁ = (e^{ia₀A'}U, K, ψ, p″)`: its real part is a gauge field
  have hq₁ := repQuad_eq_move S n mw hmw' hC q Ux A' hrep.rep K ψ p
  rw [hq₁] at hadm h𝔟s hBb ⊢
  have hUG : ∀ μ x, supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux μ x ∈ G.carrier := fun μ x => by
    unfold supportedConfigValue
    split_ifs
    · exact hrep.real_mem _
    · exact G.carrier.one_mem
  have hU : (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux).IsGaugeField := fun μ x =>
    G.unitary _ (hUG μ x)
  -- the sets `Y(Ĉ, Y ∖ Ĉ)` of the constituents with `Ĉ ⊂ Y` lie in `Y`
  have hYs : ∀ Cc : Finset (Tor (ellT (TT).L (TT).mT)), Cc ⊆ Y →
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC Cc) ((Y \ Cc : Finset (Tor (ellT (TT).L (TT).mT))) :
        Set (Tor (ellT (TT).L (TT).mT))) ⊆ (TT).ef ⁻¹' centreYc S n mw hmw' hC Y :=
    fun Cc hCY => GridMaps.ySigma_sub_cells (T := TT) S.mM n hCY Finset.sdiff_subset
  -- the domain of a term with `X̂ ⊂ Y` lies in `Z`
  have hXZ : ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD →
      hatCells S n mw hmw' hC hmn X ⊆ Y → X ⊆ Zq := by
    intro j X z hτ hsubX
    obtain ⟨-, hjn, -, hXl, -, -⟩ := hτ
    have hXc : RetainedSmallField.IsCubeUnion (TT) (piSide (S := TT) S.mM j) X := by
      have h0 := hXl.isCubeUnion
      rw [GridMaps.gridSide_eq_piSide] at h0
      exact h0
    have hmono : centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X) ⊆ centreYc S n mw hmw' hC Y :=
      fun x hx => by
        obtain ⟨c, hc', hxc⟩ := mem_iUnion₂.1 hx
        exact mem_iUnion₂.2 ⟨c, hsubX hc', hxc⟩
    exact fun y hy => hYZ (hmono (cubeUnion_sub_centre_hat_le S n mw hmw' hC hmn hjn hXc hy))
  -- the cube of an action term with `X̂' ⊂ Y` lies in `Z`
  have hcubeZ : ∀ j z, hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) ⊆ Y →
      ∀ y ∈ DirectAction.cubeX S.L j z, y ∈ RetainedSmallField.fineSet S Zq := by
    intro j z hsub y hy
    rw [← GridMaps.WGrid.fineSet_actCube S j z] at hy
    obtain ⟨c, hc', hxc⟩ := mem_iUnion₂.1 (ef_mem_centreYc_hat S n mw hmw' hC hmn _ y
      (show (TT).ef y ∈ RetainedSmallField.actCube S j z from hy))
    exact hYZ (mem_iUnion₂.2 ⟨c, hsub hc', hxc⟩)
  -- the form `A'` on the domains of the terms (the restrictions of the representative, `½α₁`)
  have hFB : ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
      (∀ μ y, y ∈ RetainedSmallField.fineSet S X → y + unit _ μ ∈ RetainedSmallField.fineSet S X →
        sp S.L S.k j * ‖RetainedSmallField.formValue S Zq A' μ y‖ ≤ α₁ / 2) ∧
      (∀ μ κ y, y ∈ RetainedSmallField.fineSet S X → y + unit _ κ ∈ RetainedSmallField.fineSet S X →
        y + unit _ μ ∈ RetainedSmallField.fineSet S X → y + unit _ κ + unit _ μ ∈ RetainedSmallField.fineSet S X →
        sp S.L S.k j ^ 2 * ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ)
          (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux) κ
          (RetainedSmallField.formValue S Zq A' μ) y‖ ≤ α₁ / 2) := by
    intro j X z hτ hsubX
    have hXZq := hXZ j X z hτ hsubX
    have hq := RetainedSmallField.direct_terms_iii_rep (Q := Q) hτ.2.1 hn hXZq hZq hα₀' hα₁' h6 h2 hrep
    have hbX : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
        x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S Zq) μ := fun μ x hx => ⟨hXZq hx.1, hXZq hx.2⟩
    refine pairRep_form_bounds S hq (fun μ x hx => ?_) (fun μ x hx => ?_)
    · exact (support_config_value_on S (RetainedSmallField.fineSet S X)
        (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux) μ x hx).symm
    · exact (RetainedSmallField.formValue_on S (RetainedSmallField.restrictFormTo S Zq X A') (μ := μ) (x := x)
        hx).symm
  have hα0 : 0 ≤ α₁ / 2 := by linarith only [hα₁]
  -- the constituent functions: holomorphy, and continuity in a parameter of the old terms at a real pair
  have hgood : ∀ i ∈ RetainedSmallField.consK12 OD
        (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset,
      consCc S n mw hmw' hC hmn i ⊆ Y →
      ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g
        (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux)
          (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p)) A κ₁
        (consCc S n mw hmw' hC hmn i)
        (RetainedSmallField.consKfP (S := S) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q)
          (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1) i)
        (Y \ consCc S n mw hmw' hC hmn i) ∧
      (∀ t : (Y \ (consCc S n mw hmw' hC hmn i) : Finset (Tor (ellT (TT).L (TT).mT))) → ℂ, (∀ c, ‖t c‖ < Real.exp κ₁) →
        RetainedSmallField.RealCont q (fun j => (T' j).dom) E₀ κ (fun E' β' H => RetainedSmallField.consKfP (S := S) hG Q OD E' β'
            cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.pairConfig S q)
            (fun _ _ => 0) (fun _ _ _ => 1) i H)
          ((paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (Y \ (consCc S n mw hmw' hC hmn i)) ωH KH ω0 K0 ωT KT a₃ a₅
              (extendParam _ t) (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux)
          (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p))
              (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y \ (consCc S n mw hmw' hC hmn i)))
                (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux)
          (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p)) A))).val -
            (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (Y \ (consCc S n mw hmw' hC hmn i)) ωH KH ω0 K0 ωT KT a₃ a₅
              (extendParam _ t) (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux)
          (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p))
              (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y \ (consCc S n mw hmw' hC hmn i))) 0)).val)) := by
    intro i hi hCY
    have hσ := sdiff_sub_centreSigma0 S n mw hmw' hC hmn hYL (consCc_lat S n mw hmw' hC hmn i)
    by_cases hl : RetainedSmallField.ConsLive S n i
    · by_cases hpair : ∃ j z i', i = Sum.inl (RetainedSmallField.OldTerm.pair j z, i')
      · obtain ⟨j, z, i', rfl⟩ := hpair
        refine ⟨consGoodAt_of_fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g _ A κ₁ _ _ hσ
          fun _ _ => RetainedSmallField.KAction_analyticAt _ _ _ _ _ _ _, fun _ _ => ?_⟩
        exact RetainedSmallField.ParamCont.real q ⟨fun {_} _ Ef βf Tf _ _ hβc _ Hc hHc y₀ _ => ((RetainedSmallField.KAction_param_continuous (hβc j) (OD.φ j) j z i' _).comp
          (continuous_id.prodMk hHc)).continuousAt, RetainedSmallField.KAction_linRel (OD.φ j) j z i' _ _⟩
      · have hk : i ∈ GridMaps.WGrid.F12 S n mw hmw' hC hmn OD
            (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset Y :=
          Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hi, hl⟩, hCY⟩
        have hF := fun t ht => hF12 S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g _ _ A Y
          (fun _ => hPF _) hv hskew hadm hC₁₉ hL h27 hθ hr hc1 hL9 hβ0.le hβ1 hRM hRMT hcO hbO hBb₁0 le_rfl hN4T
          (by omega) Q hSL hSame hϱ hM' hn hRS hΩ hML hβd0 hββ OD _ hT' E βo cZ (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1) hα₀ hα₁ hα₀₆' hα₁₆' hα₁88 T' hET
          (h := c₁₅' * min α₀ α₁ / 3) (div_pos (mul_pos hc₁₅' (lt_min hα₀ hα₁)) (by norm_num)) le_rfl
          (lt_of_le_of_lt hη₁ hη₁c') hZq hYZ q Ux A' hα₀' hα₁' h6 h2 hrep harg hUG (fun _ _ _ => rfl)
          (fun _ _ _ => rfl) i hk (fun j z i' h => hpair ⟨j, z, i', h⟩) _ rfl
          (by rw [GridMaps.finT_liftF hσ]; exact h𝔟s _ _ (hYs _ hCY))
          (by rw [GridMaps.finT_liftF hσ]; exact hBb _ _ (hYs _ hCY)) t ht
        exact ⟨consGoodAt_of_fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g _ A κ₁ _ _ hσ
            fun t ht => (hF t ht).1,
          forall_field_of_fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g _ A κ₁
            (consCc S n mw hmw' hC hmn i)
            (fun H => RetainedSmallField.RealCont q (fun j => (T' j).dom) E₀ κ (fun E' β' H' => RetainedSmallField.consKfP (S := S) hG Q
              OD E' β' cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.pairConfig S q)
              (fun _ _ => 0) (fun _ _ _ => 1) i H') H) hσ fun t ht => (hF t ht).2.1⟩
    · have h0 : ∀ E' β' H, RetainedSmallField.consKfP (S := S) hG Q OD E' β' cZ
          (fun X => RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0)
          (fun _ _ _ => 1) i H = 0 := fun E' β' H => RetainedSmallField.consKfP_eq_zero hG Q OD E' β' cZ _ _ _ _ i hl H
      refine ⟨consGoodAt_of_fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g _ A κ₁ _ _ hσ
        fun _ _ => ?_, fun _ _ => ?_⟩
      · rw [show RetainedSmallField.consKfP (S := S) hG Q OD E βo cZ
            (fun X => RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0)
            (fun _ _ _ => 1) i = fun _ => 0 from funext (h0 E βo)]
        exact analyticAt_const
      · refine RetainedSmallField.ParamCont.real q
          ⟨fun {_} _ Ef βf Tf _ _ _ _ Hc _ y₀ _ => ?_, RetainedSmallField.LinRel.zero fun E' β' => h0 E' β' _⟩
        simp only [h0]
        exact continuousAt_const
  -- the constituents of the first kind
  have hm : 0 < c₁₅ * min α₀ α₁ := mul_pos hc₁₅ (lt_min hα₀ hα₁)
  have hFd : 0 ≤ 3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * η₁ := by positivity
  have hK0d : ∀ j X z (i : RetainedSmallField.GIdx S n),
      (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X → RetainedSmallField.zetaSite i x = 0) →
      ∀ H, RetainedSmallField.consKfP (S := S) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q)
        (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1)
        (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) H = 0 := fun j X z i h0 H =>
    RetainedSmallField.consKfP_eq_zero hG Q OD E βo cZ _ _ _ _ (Sum.inl (.triple j X z, i))
      (fun ⟨x, hx, hz⟩ => hz (h0 x hx)) H
  have hKBd : ∀ j X z, RetainedSmallField.OldTerm.triple j X z ∈
      (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset →
      ¬ RetainedSmallField.TreatedByBox S OD (.triple j X z) → hatCells S n mw hmw' hC hmn X ⊆ Y →
      ∀ (i : RetainedSmallField.GIdx S n) (H₀ : Form1 N (SequenceAverages.N0 (TT))), (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) X j (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux) βh
        (η₁ * ω ^ (n - topX S n X - 1)) H₀ →
      ‖RetainedSmallField.consKfP (S := S) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q)
          (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1)
          (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) H₀‖ ≤
        3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * η₁ * ω ^ (n - topX S n X - 1) *
          Real.exp (-(κ * RetainedSmallField.linearSize S j X)) := by
    intro j X z hτT _ hsubX i H₀ hH₀ hF
    have hp := hωp (n - topX S n X - 1)
    have hτ := hT _ hτT
    have hη : η₁ * ω ^ (n - topX S n X - 1) ≤ c₁₅ * min α₀ α₁ / 3 :=
      (mul_le_of_le_one_right hη₁0.le hp.2).trans hη₁c.le
    have h := hTB S Q hSL hSame hϱ hM' hn hRS hΩ hML hN4 OD E βo cZ (RetainedSmallField.pairConfig S q)
      (fun _ _ => 0) (fun _ _ _ => 1) hα₀ hα₁ hα₀₆ hα₁₆ T' hET hZq q Ux A' hα₀' hα₁' h6 h2 hrep j X z hτ
      (hXZ j X z hτ hsubX) (harg j X z hτ hsubX) i H₀ hH₀ (mul_pos hη₁0 hp.1) hη (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux)
      (fun _ _ _ => rfl) (hββ ▸ ⟨hF.sup, hF.grad, hF.holder⟩)
    exact h.trans_eq (by ring)
  have hAd : ∀ j X z, RetainedSmallField.OldTerm.triple j X z ∈
      (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset →
      hatCells S n mw hmw' hC hmn X ⊆ Y → ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) X ∧ b.plus ∈ RetainedSmallField.fineSet (TT) X) →
      γ'.length ≤ (TT).L ^ j → ∀ Z : Mat,
        ‖Ad ((Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux)
          (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p)).U.hol γ') Z‖ ≤
          2 * ‖Z‖ := fun j X z hτT hsubX =>
    RetainedSmallField.moved_hol_le_two (S := TT) (X := X) (i := j) hU hα0 hα₁88 (hFB j X z (hT _ hτT) hsubX).1
  have h1 := first_kind_pair_le S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g
    (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux)
    (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p) A hPF hc₁₂
    hκ1 hκ₁ hv hskew (fun c => rowsProj_mem hG _ _) OD _ hT Y hYL hYd
    (fun i _ hCY => GridMaps.admissible_mono hadm (hYs _ hCY)) (fun i _ hCY => h𝔟s _ _ (hYs _ hCY))
    (RetainedSmallField.consKfP (S := S) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q)
      (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1)) (fun i hi hCY => (hgood i hi hCY).1) hAd
    hU hβ1 hα0 hα₁88 (fun j X z hτT hsubX => (hFB j X z (hT _ hτT) hsubX).1)
    (fun j X z hτT hsubX => (hFB j X z (hT _ hτT) hsubX).2) hC₁₉ hL h27 hθ hr
    (fun Z c h => rowsQ_support S n mw hmw' hC hj hRM hRMT hG cset bset hcO hbO rM g _ _ c h) hBb₁0
    (fun i _ hCY => hBb _ _ (hYs _ hCY)) hc1 hL9 hβ0.le hN4 hn hRS hΩ hML hK0d hη₁ hFd hKBd
    hκ0 hκp hκ20 hκd hLω
  -- the constituents of the second kind
  have hBbη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb₁ ≤ η₁ := by
    have : 0 ≤ 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb₁ := by positivity
    linarith only [this, hη₁]
  have hK0a : ∀ j z (i : RetainedSmallField.GIdx S n),
      (∀ y ∈ DirectAction.cubeX S.L j z, RetainedSmallField.zetaSite i y = 0) →
      ∀ H, RetainedSmallField.consKfP (S := S) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q)
        (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1)
        (Sum.inl (RetainedSmallField.OldTerm.pair j z, i)) H = 0 := fun j z i h0 H =>
    RetainedSmallField.consKfP_eq_zero hG Q OD E βo cZ _ _ _ _ (Sum.inl (.pair j z, i))
      (fun ⟨y, hy, hz⟩ => hz (h0 y hy)) H
  have hFa : 0 ≤ Bβ * (28800 * Real.sqrt N * (2 + cζ') * (α₀' + (2 + cζ') * ((S.L : ℝ) ^ 2 * η₁)) *
      (S.L : ℝ) ^ 2) * η₁ := by positivity
  have hKBa : ∀ j z, RetainedSmallField.OldTerm.pair j z ∈
      (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset →
      ¬ RetainedSmallField.TreatedByBox S OD (.pair j z) →
      hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) ⊆ Y → ∀ (i : RetainedSmallField.GIdx S n)
      (H₀ : Form1 N (SequenceAverages.N0 (TT))), (∀ y ∈ DirectAction.cubeX S.L j z,
        sp (TT).L (TT).k j * ‖fun μ => H₀ μ y‖ ≤ ((TT).L : ℝ) ^ 2 * (η₁ * ω ^ (n - j - (OD.Nt + 3))) ∧
        sp (TT).L (TT).k j ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC (TT))
          (RetainedSmallField.pairConfig S q) ι.1 (H₀ ι.2) y‖ ≤ ((TT).L : ℝ) ^ 2 * (η₁ * ω ^ (n - j - (OD.Nt + 3)))) →
      ‖RetainedSmallField.consKfP (S := S) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q)
          (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1)
          (Sum.inl (RetainedSmallField.OldTerm.pair j z, i)) H₀‖ ≤
        Bβ * (28800 * Real.sqrt N * (2 + cζ') * (α₀' + (2 + cζ') * ((S.L : ℝ) ^ 2 * η₁)) * (S.L : ℝ) ^ 2) * η₁ *
          ω ^ (n - j - (OD.Nt + 3)) := by
    intro j z hτT _ hsub i H₀ hH₀
    have hτ := hT _ hτT
    have hp := hωp (n - j - (OD.Nt + 3))
    exact hPB S n hn hRS hΩ hML3 Q OD E βo cZ (fun _ _ => 0) (fun _ _ _ => 1) q Ux A' hrep hα₀' hα₁' h88 j z hτ
      (hcubeZ j z hsub) Bβ (hBβ j hτ.1 hτ.2.1) hsα η₁ _ hη₁0.le hp.1.le hp.2 hsh i H₀ hH₀
  have hUe : (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux)
      (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p)).U =
      RetainedSmallField.pairConfig S q := by
    exact (congrArg (fun Φ : Quad (TT) N => Φ.U) hq₁).symm
  have h2 := second_quad_le S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g
    (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux)
    (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p) A hPF hc₁₂
    hκ1 hκ₁ hv hskew (fun c => rowsProj_mem hG _ _) OD _ hT Y hYL hYd
    (fun i _ hCY => GridMaps.admissible_mono hadm (hYs _ hCY)) (fun i _ hCY => h𝔟s _ _ (hYs _ hCY))
    (RetainedSmallField.consKfP (S := S) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q)
      (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1)) (fun i hi hCY => (hgood i hi hCY).1) hUe hC₁₉ hL h27 hθ hr
    (fun Z c h => rowsQ_support S n mw hmw' hC hj hRM hRMT hG cset bset hcO hbO rM g _ _ c h) hBb₁0
    (fun i _ hCY => hBb _ _ (hYs _ hCY)) hc1 hn hRS hΩ hML hK0a hBbη hFa hKBa
    (κ := 4 / 5 * κ) (by positivity) (by linarith only [hκp, hκ0]) hLω
  -- the good cubes
  have hD0 := RetainedSmallField.linearSize_nonneg' S n (centreYc S n mw hmw' hC Y)
  have hDY : RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y) ≤ (Y.card : ℝ) := by
    have hne : (centreYc S n mw hmw' hC Y).Nonempty := by
      obtain ⟨c, hc⟩ := hYne
      have hcc : c ∈ cell (piSide (S := TT) S.mM n) c := by
        rw [mem_cell, sub_self, norm_zero]; exact div_nonneg (piSide_pos (S := TT) S.mM n).le (by norm_num)
      exact ⟨c, Set.mem_iUnion₂.2 ⟨c, hc, hcc⟩⟩
    have h := PairTerms.linearSize_le_card (S := S) (Nat.le_of_lt hj) hYd hne (C := Y)
      (fun c hc => (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (hYL hc)) rfl
    exact le_trans h ((sub_le_self _ zero_le_one).trans_eq rfl)
  have h3' := h3 S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hj Y (fun _ => hPF _) hc₁₂ hκ1 hκ₁
    UY hJ hadmY AT (fun c => rowsProj_mem hG _ _) h𝔟sY
    (fun Z c h => rowsQ_support S n mw hmw' hC hj hRM hRMT hG cset bset hcO hbO rM g _ _ c h) hBbY0 hBbY hη₁Y
    hC₁₉ hL h27 hθ hr hc1 hL9 hN' hN4T hjY hAdY hRM hRMT hcO hbO hη₁0 Q hSL hSame hϱ hM' hββ hβb h10 hM6 hRS hΩ
    hL15 OD E βo cZ hαg₀ hαg₁ hsm C₁₇ hC₁₇ h16 gg hgg U₀ F hUY hqd c₀c c_u hCM_M hδM hℓ hsmall hα₀ hα₁ hα₀a
    hα₁a hE₀ hBβ0 hκ9 hCM' T' hET βj ℓr hRef hℓr hβw (fun j h1 h2 => hBβ j h1 (by omega)) hC1 hC2 hC1' hC2' hNt
    (κe := 4 / 5 * κ) (by positivity) (by linarith only [hκκ, hκ0]) hD0 hDY
  -- the sum
  refine ⟨(VconsPair_le S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g _ _ OD _ K₁₂ hK
    (RetainedSmallField.consK3top S n) (Finset.filter_subset _ _) _ _ Y A AT
    (add_le_add h1 h2) h3'.1).trans_eq ?_, fun i hi => ?_, h3'.2⟩
  · ring
  · obtain ⟨hiK, hCY⟩ := Finset.mem_filter.1 hi
    exact ⟨sdiff_sub_centreSigma0 S n mw hmw' hC hmn hYL (consCc_lat S n mw hmw' hC hmn i),
      GridMaps.admissible_mono hadm (hYs _ hCY), h𝔟s _ _ (hYs _ hCY), (hgood i (hK hiK) hCY).1,
      (hgood i (hK hiK) hCY).2⟩

end RetainedUnit
end CoreLean

end
